import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s25549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119856096297004) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 963886874261880860) (lf 15235063971) (lf 15235063971)) (node (lf 101553901350691461298487312) (lf 5460866824533992112136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 7010528451209908797478) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 1053958870366240852) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1026932876501614668) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603545) (lf 6124985642184786214924) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 1071965570348073030) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 92369177706520) (lf 1204243) (lf 1204243)) (node (lf 13624713411) (lf 1026937269984591924) (lf 13624713411) (lf 13624713411)) (node (lf 15101264080) (lf 7010438369321756573716) (lf 15101264080) (lf 15101264080)) (lf 3490121)) (node (node (lf 119307817394313) (lf 8486484142194890063896) (lf 119307817394313) (lf 119307817394313)) (node (lf 48933703852041) (lf 1035953265466703944) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196226605860028488) (lf 8781505945485701529622) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3441023))) (node (node (node (lf 1204359) (lf 123154362794036) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 1080983764853276700) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 6051207670890045292552) (lf 5839167571) (lf 5839167571)) (node (lf 974951) (lf 972868785286086694) (lf 974951) (lf 974951))) (node (node (lf 918813498284261508) (lf 1008926172627337306) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686383) (lf 1117024660258488432) (lf 16174686383) (lf 16174686383)) (node (lf 103972048137830297584074776) (lf 7453160222693544607756) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3244321)) (node (node (lf 46731190542357) (lf 954846689523761176) (lf 46731190542357) (lf 46731190542357)) (node (lf 125907840311491) (lf 1117012562409111604) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7231844334202947633172) (lf 15504007331) (lf 15504007331)) (lf 3277151)) (node (node (lf 119857170497674) (lf 11274715164) (lf 119857170497674) (lf 119857170497674)) (node (lf 129207314784459) (lf 8855419052257054507084) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999)) (lf 954846689523597323))) (node (node (node (lf 4630618117) (lf 123154631229498) (lf 4630618117) (lf 4630618117)) (node (lf 96768366002340) (lf 1144040757645852700) (lf 96768366002340) (lf 96768366002340)) (node (lf 48933972254741) (lf 720650714149552136) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 7453340386469849055280) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 319511) (lf 1117012562409111596) (lf 319511) (lf 319511)) (node (lf 52232909840411) (lf 7305649320498383061004) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 84023517438318590189256710) (lf 954846689523875864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630687883331) (lf 1117024657037197364) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 909808494898135060) (lf 61029942616135) (lf 61029942616135)) (lf 3342697)) (node (node (lf 6375596059) (lf 116553870114844) (lf 6375596059) (lf 6375596059)) (node (lf 936861435992506508) (lf 8486511196778003169364) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735759) (lf 972862188216320026) (lf 140203907735759) (lf 140203907735759)) (lf 3489890315))) (node (node (node (lf 581639) (lf 136348502523976) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 131952670539828) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 7674737322161552801800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 7969885260326791331908) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 83565836730392) (lf 3288473609) (lf 3288473609)) (node (lf 8523341883) (lf 125351037042740) (lf 8523341883) (lf 8523341883)) (node (lf 12839366270349736509468) (lf 7674737324360576057356) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3440955)) (node (node (lf 18143619751945) (lf 8486421091800106762264) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166964805) (lf 981896874993221704) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365720617126) (lf 7453223278585886048278) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391859)) (node (node (lf 10625756950164884619280) (lf 117653516124188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027448519) (lf 9372063002007264231514) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 8781559994178788212768) (lf 62129856913489) (lf 62129856913489)) (lf 126450682527755)))) (node (node (node (node (lf 155659) (lf 136347495268363) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1035944469373550620) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353743) (lf 7453115184498247565320) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 7453340380972290916390) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 1144030862645379156) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 1117009267095699540) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 7231790286609372577804) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 936859780147445834) (lf 3178773) (lf 3178773))) (node (node (lf 10134659219) (lf 954855490180513816) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 7969669061156398088212) (lf 123709555343520) (lf 123709555343520)) (lf 3342667)) (node (node (lf 972865490711134344) (lf 8486511163792654336024) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 99135754527527676485861384) (lf 1080990361923141704) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1630363545429098538) (lf 7969885235038023893014) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 83571943637016))) (node (node (node (lf 1597579) (lf 126450682724363) (lf 1597579) (lf 1597579)) (node (lf 127004935774371) (lf 1035951066443415580) (lf 127004935774371) (lf 127004935774371)) (node (lf 14430150867) (lf 7305586267904576503816) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 792726999885283370) (lf 16712130775) (lf 16712130775))) (node (node (lf 385041) (lf 1117012562409111563) (lf 385041) (lf 385041)) (node (lf 16174686353) (lf 123151745187884) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930391) (lf 6125012663782550487052) (lf 136904298930391) (lf 136904298930391)) (lf 3227941)) (node (node (lf 83418980732527781374738436) (lf 83567715975192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907840311429) (lf 1053965465221333044) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 720657311219318804) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 2214830107) (lf 116559507521564) (lf 2214830107) (lf 2214830107)) (node (lf 8634058124478226456714) (lf 9150593979034708475980) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856897103) (lf 720660609754202138) (lf 62129856897103) (lf 62129856897103)) (lf 981868290979348504))) (node (node (node (lf 10000343173) (lf 131948912001035) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1144050653250650140) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 747672311242735624) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884563509310) (lf 7969903263730184568880) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1433735) (lf 1035953265466703883) (lf 1433735) (lf 1433735)) (node (lf 991285) (lf 116553870164020) (lf 991285) (lf 991285)) (node (lf 120410617757850) (lf 7305658327697637818380) (lf 120410617757850) (lf 120410617757850)) (lf 3211569)) (node (node (lf 7895918115861830975622) (lf 954846689523990552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 98531217821732469624815622) (lf 123151745351738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 6272586621870053474326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539307)) (node (node (lf 10805829787) (lf 125351036878876) (lf 10805829787) (lf 10805829787)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 738678306127511584) (lf 131407411994799) (lf 131407411994799)) (lf 9060286492))) (node (node (node (lf 1630343) (lf 981896878281670732) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 123156577386554) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 7674755336560062316552) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 7969930296323065118788) (lf 3211529) (lf 3211529))) (node (node (lf 5436219409) (lf 918817891967795224) (lf 5436219409) (lf 5436219409)) (node (lf 139650795946142) (lf 139646433034292) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825498701855) (lf 7969903243938975268876) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 48930482233353) (lf 7896161310237346398232) (lf 48930482233353) (lf 48930482233353)) (node (lf 57729796874311) (lf 963886874261880904) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 747680007824130070) (lf 57731273498697) (lf 57731273498697)) (lf 3252619)) (node (node (lf 10805780625) (lf 126450682888220) (lf 10805780625) (lf 10805780625)) (node (lf 16040714439) (lf 9150639026026098540640) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138960) (lf 747687705076613156) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 136348502523932)))) (node (node (node (node (lf 548883) (lf 9060286516) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 1144030862041055260) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132506252353681) (lf 5903624711100845686792) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 7305793449980110340134) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 1008923973335646294) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 1117012565630582874) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 7969660049559096819724) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 130849266532446) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 1026913084218572824) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 1035945568885194804) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7010456383720266088468) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 50031738724379) (lf 9371954879332323426328) (lf 50031738724379) (lf 50031738724379)) (node (lf 99739700883462732043010058) (lf 1117024657037197384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962059) (lf 909809595080851478) (lf 131407411962059) (lf 131407411962059)) (lf 83571943833624))) (node (node (node (lf 7158066364012550996100) (lf 136347495333899) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144037459110920220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698602707) (lf 675614717204676616) (lf 14698602707) (lf 14698602707)) (node (lf 1144050661371723990) (lf 882798992432857130) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 647199) (lf 1026943869403299936) (lf 647199) (lf 647199)) (node (lf 483379) (lf 139646432870444) (lf 483379) (lf 483379)) (node (lf 123709622493337) (lf 7305604284502109274124) (lf 123709622493337) (lf 123709622493337)) (lf 3260711)) (node (node (lf 83572884127876) (lf 981868287690702872) (lf 83572884127876) (lf 83572884127876)) (node (lf 1026932878448541828) (lf 1035953265466703924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1603338648727093284) (lf 7453277320681902964756) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539301)) (node (node (lf 2214830093) (lf 136350717116444) (lf 2214830093) (lf 2214830093)) (node (lf 44535388921925) (lf 9372026965513663807564) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361574202983892762670) (lf 747682206847385626) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1080947482513244184))) (node (node (node (lf 11074117765) (lf 139647305891898) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 11274879028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118761551593620) (lf 7453340364479616499720) (lf 118761551593620) (lf 118761551593620)) (node (lf 17114775742) (lf 7453367415764194721854) (lf 17114775742) (lf 17114775742))) (node (node (lf 1695919) (lf 1117019159478976523) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 125351036928052) (lf 34638576050203) (lf 34638576050203)) (node (lf 745549) (lf 7305676342096147333132) (lf 745549) (lf 745549)) (lf 3326257)) (node (node (lf 1253401) (lf 1035911484024619032) (lf 1253401) (lf 1253401)) (node (lf 127008023044291) (lf 1008922871206674490) (lf 127008023044291) (lf 127008023044291)) (node (lf 127008828350631) (lf 693636812295585814) (lf 127008828350631) (lf 127008828350631)) (lf 3309935)) (node (node (lf 12819095707) (lf 136347495333916) (lf 12819095707) (lf 12819095707)) (node (lf 7449747535) (lf 9150666041026793046100) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 7453340377673756033056) (lf 140203773452463) (lf 140203773452463)) (lf 116557561364508))) (node (node (node (lf 9740205143286557491204) (lf 1117004865827602443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449485359) (lf 119858042454088) (lf 7449485359) (lf 7449485359)) (node (lf 972895731106496662) (lf 936823495592640520) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326217) (lf 909835982688829510) (lf 3326217) (lf 3326217))) (node (node (lf 14026940557) (lf 1008889885857382424) (lf 14026940557) (lf 14026940557)) (node (lf 1450145) (lf 1008918473160097844) (lf 1450145) (lf 1450145)) (node (lf 105785658228184424395685918) (lf 936825694615896076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162439)) (node (node (lf 84122774184073) (lf 8486457120597125791768) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259986953) (lf 1053958868151468104) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 7305676347593705472022) (lf 66528037642341) (lf 66528037642341)) (lf 3449251)) (node (node (lf 1008894837821472912) (lf 963882476215304220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 62127843434573) (lf 9150621013826612281444) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175186096) (lf 792723701350400036) (lf 16175186096) (lf 16175186096)) (lf 11275395124)))) (node (node (node (node (lf 1138821) (lf 117656804573236) (lf 1138821) (lf 1138821)) (node (lf 92370051022980) (lf 1117010363385823260) (lf 92370051022980) (lf 92370051022980)) (node (lf 8855446076609906966672) (lf 7453151213295266594824) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800679) (lf 891803992664358950) (lf 8523800679) (lf 8523800679))) (node (node (lf 81000833945388945089052676) (lf 1080981565829988363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369155862660497424) (lf 1035953269895905380) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769417) (lf 5682272791614206427148) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 14161240211) (lf 1116985076766146584) (lf 14161240211) (lf 14161240211)) (node (lf 55530505183301) (lf 1008926169741606964) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 693635713455046676) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 85232590831888008332066826) (lf 9150620972045170425880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 120410416455883) (lf 8043744298613848326220) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857656139946) (lf 972859989864153110) (lf 130857656139946) (lf 130857656139946)) (lf 83571943997464))) (node (node (node (lf 2483101701) (lf 9328721978) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 1117018059967332380) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (node (lf 16712122584) (lf 7969903260431649685546) (lf 16712122584) (lf 16712122584))) (node (node (lf 1187975) (lf 1080987064931844192) (lf 1187975) (lf 1187975)) (node (lf 417831) (lf 1117004865827602476) (lf 417831) (lf 417831)) (node (lf 1117012018962530456) (lf 7010483400919983849484) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3195179)) (node (node (lf 116558232961156) (lf 1053925882802372632) (lf 116558232961156) (lf 116558232961156)) (node (lf 56629748359235) (lf 1080990361923141684) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909249589412) (lf 7969885233938512265236) (lf 125909249589412) (lf 125909249589412)) (lf 3457383)) (node (node (lf 4228128799) (lf 136347495268380) (lf 4228128799) (lf 4228128799)) (node (lf 114912724082885) (lf 8265123246295321624660) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090799) (lf 7453340374375221149722) (lf 132507192090799) (lf 132507192090799)) (lf 1143997877296545816))) (node (node (node (lf 13221798021) (lf 123151745351687) (lf 13221798021) (lf 13221798021)) (node (lf 128654538793098) (lf 119858042454068) (lf 128654538793098) (lf 128654538793098)) (node (lf 48934106488855) (lf 7969876220142187741192) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 909831584642318398) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 1144042957541720170) (lf 2214731789) (lf 2214731789)) (node (lf 1414162721943142426) (lf 112155286896692) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794653) (lf 792710507210866700) (lf 794653) (lf 794653)) (lf 3522869)) (node (node (lf 48930482233367) (lf 1143997876692123672) (lf 48930482233367) (lf 48930482233367)) (node (lf 1035945575395639430) (lf 1026943867054456890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1108016365720846534) (lf 7453205264187376533526) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441009)) (node (node (lf 18143888220177) (lf 125351036928028) (lf 18143888220177) (lf 18143888220177)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 7674755349754201849888) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 119856096296988))) (node (node (node (lf 684626317392527492) (lf 981901276328181844) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243495) (lf 128654135607368) (lf 4228243495) (lf 4228243495)) (node (lf 1108003719927611542) (lf 5534689831825006821388) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260685) (lf 936857581124190278) (lf 3260685) (lf 3260685))) (node (node (lf 11879587985) (lf 1080947480969052184) (lf 11879587985) (lf 11879587985)) (node (lf 5033730115) (lf 1117004865827602484) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 5903633724897170210836) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 119307280507017) (lf 8265105198911463276568) (lf 119307280507017) (lf 119307280507017)) (node (lf 57730333745221) (lf 1053959967663112264) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044900) (lf 792716004769005590) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3416479)) (node (node (lf 2886000675) (lf 1035940071326973980) (lf 2886000675) (lf 2886000675)) (node (lf 62128917192781) (lf 9372063008604333998182) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 891802893152731172) (lf 974947) (lf 974947)) (lf 136350717239416))))) (node (node (node (node (node (lf 155653) (lf 126450682658827) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 981901273039798300) (lf 11476983971) (lf 11476983971)) (node (lf 101553901350691461298454544) (lf 5682227753418909384712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 7305676356389798494246) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 1117009264881107028) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1117004869049188428) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 6272559594774731063308) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260687) (lf 1071965570348154950) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 92369177755672) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 1035944469373550644) (lf 14161584323) (lf 14161584323)) (node (lf 15101264032) (lf 7231799298206673846292) (lf 15101264032) (lf 15101264032)) (lf 3162443)) (node (node (lf 720660063086346376) (lf 9150566928849641881624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 57729796874249) (lf 1080989262411497544) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 7674728322658879438870) (lf 1925227) (lf 1925227)) (lf 3473791))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 1597575) (lf 1597575)) (node (lf 125355601207428) (lf 1117012562409111580) (lf 125355601207428) (lf 125355601207428)) (node (lf 5704933443) (lf 6124994647185017716744) (lf 5704933443) (lf 5704933443)) (node (lf 974935) (lf 972868785957175334) (lf 974935) (lf 974935))) (node (node (lf 112159850864778) (lf 1053962168901124186) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879653521) (lf 4832264236) (lf 11879653521) (lf 11879653521)) (node (lf 123709622509781) (lf 7674521151578461880332) (lf 123709622509781) (lf 123709622509781)) (lf 3277089)) (node (node (lf 46732801155093) (lf 1008889885857513496) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377182403) (lf 1144034160575987764) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 7305631310497920057364) (lf 15772442819) (lf 15772442819)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 11274764316) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 129207314800843) (lf 9150566957436944203852) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 7231844337501482516506) (lf 62129856929895) (lf 62129856929895)) (lf 963853892201398296))) (node (node (node (lf 2483200005) (lf 126452897726522) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 1117021358502264860) (lf 92919873962120) (lf 92919873962120)) (node (lf 119311307530437) (lf 7453223270889304653832) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 7453367408067613327408) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433739) (lf 1144037459715145824) (lf 1433739) (lf 1433739)) (node (lf 974887) (lf 1117015860944044076) (lf 974887) (lf 974887)) (node (lf 14698561738) (lf 7453223273088327909388) (lf 14698561738) (lf 14698561738)) (lf 3457325)) (node (node (lf 87421443301523) (lf 1008889885857628184) (lf 87421443301523) (lf 87421443301523)) (node (lf 56630687948871) (lf 1144046255204073524) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029942616103) (lf 936830092662407188) (lf 61029942616103) (lf 61029942616103)) (lf 3391851)) (node (node (lf 4228112407) (lf 117653515960348) (lf 4228112407) (lf 4228112407)) (node (lf 114362968260748) (lf 8634085149367948017748) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203907735727) (lf 972862188887408666) (lf 140203907735727) (lf 140203907735727)) (lf 9328558108))) (node (node (node (lf 1122439) (lf 136348770959432) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 136350717116468) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511405016791359471638) (lf 7969885227341442498568) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 891820484667686980) (lf 3350935) (lf 3350935))) (node (node (lf 5435957257) (lf 83566373601304) (lf 5435957257) (lf 5435957257)) (node (lf 11732696719070832476190) (lf 126450682888244) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332690034775) (lf 891789699013197836) (lf 53332690034775) (lf 53332690034775)) (lf 3473723)) (node (node (lf 2214797333) (lf 8633995044390051610648) (lf 2214797333) (lf 2214797333)) (node (lf 57729259987013) (lf 1008918473160097864) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 738672809240461334) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424627)) (node (node (lf 10805829785) (lf 119852807815196) (lf 10805829785) (lf 10805829785)) (node (lf 16040730831) (lf 8634103170363527299168) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913457) (lf 936836689732173856) (lf 62129856913457) (lf 62129856913457)) (lf 128649974218763)))) (node (node (node (node (lf 286731) (lf 139647305891884) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1053958868151468060) (lf 1351717) (lf 1351717)) (node (lf 132506252353741) (lf 630578721601978376) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 855775194974240806) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 1144030862041055243) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1144030864859971668) (lf 16040452267) (lf 16040452267)) (node (lf 48934106505241) (lf 7305577262904345001996) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195157) (lf 972888576495386698) (lf 3195157) (lf 3195157))) (node (node (lf 10403094675) (lf 963862689435271192) (lf 10403094675) (lf 10403094675)) (node (lf 15235342531) (lf 1144030862041055284) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 675621314945531924) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 972865490711117960) (lf 8634085116382599184408) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1663051) (lf 1117019159478976584) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 891795195900248086) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83564762955787))) (node (node (node (lf 1335443) (lf 131950455947316) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 1053965465221333020) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698586323) (lf 7453160220494521352200) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 7305766430581369323562) (lf 17114783975) (lf 17114783975))) (node (node (lf 647185) (lf 1117012563684425818) (lf 647185) (lf 647185)) (node (lf 1080961229026295952) (lf 125351036878892) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622509721) (lf 6272586616372495335436) (lf 123709622509721) (lf 123709622509721)) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 918817891967991832) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 125908377182341) (lf 1080987063388209204) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 7453223277486374420500) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424613)) (node (node (lf 15944730714125) (lf 123156577386524) (lf 15944730714125) (lf 15944730714125)) (node (lf 8634058123378647646346) (lf 9150611993433217990732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324327) (lf 7453223280784909303834) (lf 69826438324327) (lf 69826438324327)) (lf 1008889888475185176))) (node (node (node (lf 11074084997) (lf 136348502523962) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 116559507521580) (lf 58827831877675) (lf 58827831877675)) (node (lf 118761551708356) (lf 7453250292487068925960) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204310388927) (lf 909823888060923952) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695879) (lf 1117018059967332363) (lf 1695879) (lf 1695879)) (node (lf 991257) (lf 117653516009524) (lf 991257) (lf 991257)) (node (lf 120410617757850) (lf 7453232280287582666764) (lf 120410617757850) (lf 120410617757850)) (lf 3244337)) (node (node (lf 963853893275631750) (lf 963853888912949272) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98531217821735768226848774) (lf 136347495497786) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 7231817313704694988822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162479)) (node (node (lf 10805829783) (lf 126450682724380) (lf 10805829783) (lf 10805829783)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 7453232291282698944544) (lf 140203773485263) (lf 140203773485263)) (lf 9328721948))) (node (node (node (lf 9739988966106397196292) (lf 1035940071326973963) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 136350717116474) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 909801897828368392) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 936856480941473860) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 954846689523630104) (lf 9731940489) (lf 9731940489)) (node (lf 1564849) (lf 954875276826345524) (lf 1564849) (lf 1564849)) (node (lf 69825364451415) (lf 909804096851623948) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 5972959257) (lf 8043735262827291246616) (lf 5972959257) (lf 5972959257)) (node (lf 44535120453641) (lf 981901273039798344) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 747680008495218710) (lf 66528037642343) (lf 66528037642343)) (lf 3375481)) (node (node (lf 123705863905425) (lf 128649974579228) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138928) (lf 7453250307880231714852) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 136347495137291)))) (node (node (node (node (lf 548899) (lf 4832264203) (lf 548899) (lf 548899)) (node (lf 10773348927598900822020) (lf 981902372551442460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1080987069898670284) (lf 6051198663690790535176) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147495) (lf 7453367402570055188518) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 1008923973604081750) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1035951070872649824) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 666609716973174796) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 12013723795) (lf 1035920283473330200) (lf 12013723795) (lf 12013723795)) (node (lf 55530236715075) (lf 1080981565829988404) (lf 55530236715075) (lf 55530236715075)) (node (lf 6913024067) (lf 7231817312605183361044) (lf 6913024067) (lf 6913024067)) (lf 3342673)) (node (node (lf 32437673615379) (lf 8486529178191163850776) (lf 32437673615379) (lf 32437673615379)) (node (lf 99740291179273090748661770) (lf 8043735291414593568844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 7969930271034297679894) (lf 131407411765419) (lf 131407411765419)) (lf 83572212269080))) (node (node (node (lf 1089541) (lf 139647037456436) (lf 1089541) (lf 1089541)) (node (lf 1035923583082487942) (lf 1035953265466703900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14430134467) (lf 675614717875765256) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7453376411968333201450) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1035951068658057312) (lf 647215) (lf 647215)) (node (lf 12013813906) (lf 136347495383084) (lf 12013813906) (lf 12013813906)) (node (lf 136903762026649) (lf 7453178237092054122508) (lf 136903762026649) (lf 136903762026649)) (lf 3309863)) (node (node (lf 954846693886673028) (lf 1008889885857579032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1026937276495052932) (lf 1080989262411497524) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 7453340371076686266388) (lf 125909316706469) (lf 125909316706469)) (lf 3359079)) (node (node (lf 1302559) (lf 3490021404) (lf 1302559) (lf 1302559)) (node (lf 5436448843) (lf 8043744303011894837332) (lf 5436448843) (lf 5436448843)) (node (lf 132507192090855) (lf 7010528444612839030810) (lf 132507192090855) (lf 132507192090855)) (lf 1080947480969019403))) (node (node (node (lf 13221601413) (lf 112159514787912) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715875) (lf 112161460944948) (lf 129204361715875) (lf 129204361715875)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 17114710206) (lf 7453376422963449479230) (lf 17114710206) (lf 17114710206))) (node (node (lf 7600842271574581133446) (lf 1144040758250029158) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 131948912001076) (lf 32439015923739) (lf 32439015923739)) (node (lf 745501) (lf 7453250294686092181516) (lf 745501) (lf 745501)) (lf 3391797)) (node (node (lf 1677910037) (lf 1053925882802536472) (lf 1677910037) (lf 1677910037)) (node (lf 127008023109831) (lf 1117009263874179130) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 693636812966674454) (lf 135805726941351) (lf 135805726941351)) (lf 3342703)) (node (node (lf 12819095703) (lf 139646432870428) (lf 12819095703) (lf 12819095703)) (node (lf 5302214727) (lf 9372062998708729348180) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 7453367399271520305184) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 117656804573212))) (node (node (node (lf 9740205143287027277830) (lf 1144026463994478603) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 123156577386568) (lf 3154468903) (lf 3154468903)) (node (lf 1108004270019068054) (lf 936823496263729160) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178765) (lf 909835983359918150) (lf 3178765) (lf 3178765))) (node (node (lf 10805715081) (lf 1026904284635299864) (lf 10805715081) (lf 10805715081)) (node (lf 12752126112) (lf 1026932871938015284) (lf 12752126112) (lf 12752126112)) (node (lf 105785658223678075989245982) (lf 972854492306014220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 119307280507029) (lf 8855392002071987912728) (lf 119307280507029) (lf 119307280507029)) (node (lf 48933703852101) (lf 1080980466318344264) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227529) (lf 7453250300183650320406) (lf 62129454227529) (lf 62129454227529)) (lf 3473785)) (node (node (lf 1335331) (lf 981896874993221660) (lf 1335331) (lf 1335331)) (node (lf 62128917192783) (lf 9150666049822886068324) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124760752) (lf 7453340379872779288612) (lf 132507124760752) (lf 132507124760752)) (lf 11274715147)))) (node (node (node (node (lf 1204357) (lf 119855827861556) (lf 1204357) (lf 1204357)) (node (lf 125355601207458) (lf 1008926169741606940) (lf 125355601207458) (lf 125355601207458)) (node (lf 1080987069898670224) (lf 7969660047360073564168) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800663) (lf 7674755353052736733222) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000834017446539126980612) (lf 1117010364392734806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369155862660481040) (lf 1117018063188721764) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 66526963769369) (lf 5903633720499123699724) (lf 66526963769369) (lf 66526963769369)) (lf 3277083)) (node (node (lf 7748434236364146507923) (lf 1144006674530418712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55531042054213) (lf 1026940568519524404) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 6051252713483388846100) (lf 15369789603) (lf 15369789603)) (lf 3277145)) (node (node (lf 120407194820755) (lf 9150638986443679940632) (lf 120407194820755) (lf 120407194820755)) (node (lf 129206509478091) (lf 9150548943038434689100) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857655943338) (lf 1071939182069006358) (lf 130857655943338) (lf 130857655943338)) (lf 918817891967762443))) (node (node (node (lf 4630585349) (lf 116557561364538) (lf 4630585349) (lf 4630585349)) (node (lf 97318121824393) (lf 1053968763756265500) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 7453205256490795139080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040054) (lf 909820589526040618) (lf 2040054) (lf 2040054))) (node (node (lf 1302673) (lf 1080987063388209163) (lf 1302673) (lf 1302673)) (node (lf 417815) (lf 1008922871206674476) (lf 417815) (lf 417815)) (node (lf 1117015867454570648) (lf 7231844329804901122060) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244331)) (node (node (lf 116558434312324) (lf 1080947480969248792) (lf 116558434312324) (lf 116558434312324)) (node (lf 56630151028807) (lf 1117019159478976564) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909249589412) (lf 891794096388620308) (lf 125909249589412) (lf 125909249589412)) (lf 3178857)) (node (node (lf 6375612447) (lf 3892740124) (lf 6375612447) (lf 6375612447)) (node (lf 112713566560397) (lf 9150566961834990714964) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 7674755346455666966554) (lf 140203907735783) (lf 140203907735783)) (lf 2953019403))) (node (node (node (lf 73735) (lf 123154362794056) (lf 73735) (lf 73735)) (node (lf 128654337392778) (lf 123156577386548) (lf 128654337392778) (lf 128654337392778)) (node (lf 47834326425623) (lf 882780300064096264) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 909831585313407038) (lf 3227907) (lf 3227907))) (node (node (lf 3288473613) (lf 1144046255204073483) (lf 3288473613) (lf 3288473613)) (node (lf 11584834533905444192282) (lf 116553870278708) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 696397) (lf 7453340366678639755276) (lf 696397) (lf 696397)) (lf 3227961)) (node (node (lf 1677910025) (lf 7822338305145354944536) (lf 1677910025) (lf 1677910025)) (node (lf 1035945575865442438) (lf 1117015860944044090) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108016365720846502) (lf 7969714098252183502870) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457393)) (node (node (lf 53328528777241) (lf 136347495383068) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731143) (lf 9150612001129799385178) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 7969903254934091546656) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 123154631229468))) (node (node (node (lf 756683911430455428) (lf 1008922873824018516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 131952670539848) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 5682263784414951669772) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 972886377472131142) (lf 3293453) (lf 3293453))) (node (node (lf 14027071633) (lf 1116976278524887064) (lf 14027071633) (lf 14027071633)) (node (lf 5033746499) (lf 963886874261880884) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 6124994653782087483412) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 88520954912905) (lf 9150548914451132366872) (lf 88520954912905) (lf 88520954912905)) (node (lf 48933166948361) (lf 1117010363385823304) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 7453340372176197894166) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359103)) (node (node (lf 11208532131) (lf 1053954470104891420) (lf 11208532131) (lf 11208532131)) (node (lf 62128917192777) (lf 9150666053121420951658) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 7969903257133114802212) (lf 974899) (lf 974899)) (lf 3490021387))))) (node (node (node (node (node (lf 286725) (lf 126453166161964) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 1008922871206674460) (lf 12013854883) (lf 12013854883)) (node (lf 123709085573325) (lf 5903588682303826657288) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 7453250308979743342630) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 1117009263874179083) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 1008922876038611028) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 7969930299621600002122) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 92369177870360) (lf 1812111379) (lf 1812111379)) (node (lf 15235326147) (lf 1053958868151468084) (lf 15235326147) (lf 15235326147)) (node (lf 15101198496) (lf 7305586274501646270484) (lf 15101198496) (lf 15101198496)) (lf 3195211)) (node (node (lf 972865490711134356) (lf 9371927857734559154200) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 57730333745161) (lf 1117018059967332424) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030076604459) (lf 7969876227838769135638) (lf 61030076604459) (lf 61030076604459)) (lf 3506559))) (node (node (node (lf 1204363) (lf 125351036878859) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1144034160575987740) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 6272568599774962565128) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 91266445197350) (lf 17114800375) (lf 17114800375))) (node (node (lf 112159649513604) (lf 1080983766665396314) (lf 112159649513604) (lf 112159649513604)) (node (lf 16174686377) (lf 116553870114860) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043093) (lf 675616916899020812) (lf 136903762043093) (lf 136903762043093)) (lf 3293473)) (node (node (lf 46732801187861) (lf 1116976278525018136) (lf 46732801187861) (lf 46732801187861)) (node (lf 125908377247941) (lf 1026943867054456884) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 7453205263087864905748) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 18143888236565) (lf 11274879004) (lf 18143888236565) (lf 18143888236565)) (node (lf 8043708269824413548682) (lf 8412724216084984234060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 7305631313796454940698) (lf 69826572574827) (lf 69826572574827)) (lf 981868290710913048))) (node (node (node (lf 4630814725) (lf 126453166161978) (lf 4630814725) (lf 4630814725)) (node (lf 96768366002312) (lf 1144042956669141020) (lf 96768366002312) (lf 96768366002312)) (node (lf 119311307530389) (lf 7305658325498614562824) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640414) (lf 7453376415266868084784) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1695883) (lf 1144037459110920203) (lf 1695883) (lf 1695883)) (node (lf 4228177943) (lf 1035953265466703916) (lf 4228177943) (lf 4228177943)) (node (lf 14698561690) (lf 738667311682322444) (lf 14698561690) (lf 14698561690)) (lf 3522861)) (node (node (lf 118207768879251) (lf 1116976278525132824) (lf 118207768879251) (lf 118207768879251)) (node (lf 98530627489893313900199942) (lf 112155286896698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 81370840547348) (lf 57731273252903) (lf 57731273252903)) (lf 3441003)) (node (node (lf 6375596055) (lf 119852807651356) (lf 6375596055) (lf 6375596055)) (node (lf 112713499443340) (lf 8855446078252865290324) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773485287) (lf 7305649331493499338784) (lf 140203773485287) (lf 140203773485287)) (lf 3892543499))) (node (node (node (lf 1237127) (lf 139647037456456) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 139649252048948) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215052822) (lf 891787499318853640) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3482023) (lf 891820485338775620) (lf 3482023) (lf 3482023))) (node (node (lf 3288604689) (lf 83566776254488) (lf 3288604689) (lf 3288604689)) (node (lf 17114325167) (lf 131948912115764) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 8781541968785162420236) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 1677893641) (lf 8855355973274968883224) (lf 1677893641) (lf 1677893641)) (node (lf 40136939708425) (lf 1053954470104891464) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454243941) (lf 7305658333195195957270) (lf 62129454243941) (lf 62129454243941)) (lf 3473779)) (node (node (lf 123705863954585) (lf 123151745351708) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 972865487422292000) (lf 62129856716849) (lf 62129856716849)) (lf 128652189450268)))) (node (node (node (node (lf 548875) (lf 3892740107) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1080980466318344220) (lf 55528894341157) (lf 55528894341157)) (node (lf 123709085556881) (lf 5534689829625983565832) (lf 123709085556881) (lf 123709085556881)) (node (lf 135255098540210) (lf 855775195645329446) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1269899) (lf 981902375571374166) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1117010366607327318) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 7453151215494289850380) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227925) (lf 1071967769371410506) (lf 3227925) (lf 3227925))) (node (node (lf 12013707411) (lf 981877087944785944) (lf 12013707411) (lf 12013707411)) (node (lf 14161633475) (lf 1008923970718318644) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 1269787) (lf 8855446045267516456984) (lf 1269787) (lf 1269787)) (node (lf 58829979623499) (lf 1080992560946430024) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 891795196571336726) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83572212072472))) (node (node (node (lf 1597587) (lf 131948911951883) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 1080987063388209180) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 17114783959) (lf 7453340383171314171946) (lf 17114783959) (lf 17114783959))) (node (node (lf 647179) (lf 1144034161180262490) (lf 647179) (lf 647179)) (node (lf 434227) (lf 131948911951916) (lf 434227) (lf 434227)) (node (lf 136903762043033) (lf 7010456379322219577356) (lf 136903762043033) (lf 136903762043033)) (lf 3211559)) (node (node (lf 117108257235091) (lf 954846689523826712) (lf 117108257235091) (lf 117108257235091)) (node (lf 1026937276964839618) (lf 1117015860944044084) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603338648727339044) (lf 7453232284685629177876) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457381)) (node (node (lf 1946378253) (lf 126455112319004) (lf 1946378253) (lf 1946378253)) (node (lf 8634058124478159274122) (lf 9150621000632472748108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 6272640667264605274138) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1008889885857349643))) (node (node (node (lf 13221568645) (lf 136347495383051) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 123156577386540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761551708308) (lf 765686710423339016) (lf 118761551708308) (lf 118761551708308)) (node (lf 17114775790) (lf 909823888732012592) (lf 17114775790) (lf 17114775790))) (node (node (lf 1433759) (lf 1144039658134208523) (lf 1433759) (lf 1433759)) (node (lf 8120606745) (lf 119852807700532) (lf 8120606745) (lf 8120606745)) (node (lf 794715) (lf 747674510937079820) (lf 794715) (lf 794715)) (lf 3260721)) (node (node (lf 963857191877664902) (lf 1008889885857742872) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 98531217821735768159698950) (lf 1080976068271767610) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214755541699262988326) (lf 7453178242589612261398) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260783)) (node (node (lf 12819112095) (lf 128649974415388) (lf 12819112095) (lf 12819112095)) (node (lf 5436465223) (lf 9150621005030519259220) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 7453250305681208459296) (lf 140203773485231) (lf 140203773485231)) (lf 112155286536203))) (node (node (node (lf 79791760533807327459983364) (lf 1053954472319729740) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 112161460944968) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 909801898499457032) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 936856481612562500) (lf 3260681) (lf 3260681))) (node (node (lf 10805715085) (lf 963853888912588824) (lf 10805715085) (lf 10805715085)) (node (lf 1564833) (lf 963882476215304244) (lf 1564833) (lf 1564833)) (node (lf 105785658228184424664186958) (lf 909804097522712588) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3457347)) (node (node (lf 5972893705) (lf 8265096191712208519192) (lf 5972893705) (lf 5972893705)) (node (lf 57730333745223) (lf 1008922871206674504) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243913) (lf 8781397859094644441110) (lf 62129454243913) (lf 62129454243913)) (lf 3408249)) (node (node (lf 15100813465) (lf 136347495497756) (lf 15100813465) (lf 15100813465)) (node (lf 44535523156041) (lf 9372063005305799114848) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 765702103586127908) (lf 132507191877809) (lf 132507191877809)) (lf 136348770959388)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292929076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 1026938369496236060) (lf 125905424130211) (lf 125905424130211)) (node (lf 1008921229322190992) (lf 6124985639985762959368) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 7969885243834116915238) (lf 8121147479) (lf 8121147479))) (node (node (lf 42334217805837) (lf 1053959967663112203) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 1080987067146436704) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972287513) (lf 666609717644263436) (lf 48933972287513) (lf 48933972287513)) (lf 3326231)) (node (node (lf 14161207443) (lf 1053934681982844952) (lf 14161207443) (lf 14161207443)) (node (lf 46734412128323) (lf 1117010363385823284) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504023779) (lf 7305604288900155785236) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 50031738740763) (lf 8855464059666025971736) (lf 50031738740763) (lf 50031738740763)) (node (lf 99740291233317385855918090) (lf 8265096220299510841420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207851638955) (lf 936831192845123606) (lf 129207851638955) (lf 129207851638955)) (lf 83571943882776))) (node (node (node (lf 872488965) (lf 139646432870411) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 1053967664244621340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 5903651732698609958920) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 891806191687614506) (lf 8121032793) (lf 8121032793))) (node (node (lf 81605370723245044590002182) (lf 1035951066443415563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557072917) (lf 131948912115756) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930329) (lf 6051252709085342334988) (lf 136904298930329) (lf 136904298930329)) (lf 3326247)) (node (node (lf 116558434312338) (lf 1026904284635496472) (lf 116558434312338) (lf 116558434312338)) (node (lf 1026937276964839556) (lf 1117018059967332404) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369781444) (lf 882786897133862932) (lf 15369781444) (lf 15369781444)) (lf 3408231)) (node (node (lf 2214846491) (lf 116553870049308) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 8634040113371674230868) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735787) (lf 7453250302382673575962) (lf 140203907735787) (lf 140203907735787)) (lf 1116976279532273688))) (node (node (node (lf 11074183301) (lf 116557292929096) (lf 11074183301) (lf 11074183301)) (node (lf 95668988559498) (lf 116559507521588) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232775721031) (lf 7453367386077380771848) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162371) (lf 891817186803892286) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 1117021358502264843) (lf 1187857) (lf 1187857)) (node (lf 1414164371814629418) (lf 136347495383092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 765688909446594572) (lf 794709) (lf 794709)) (lf 3424565)) (node (node (lf 18143619768329) (lf 1080947480969412632) (lf 18143619768329) (lf 18143619768329)) (node (lf 963883583311200390) (lf 1117010363385823290) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143297191) (lf 6051252714582900473878) (lf 131407143297191) (lf 131407143297191)) (lf 3375473)) (node (node (lf 855771900802187414) (lf 116553870163996) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 6375989323) (lf 8412697199984778100822) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 7453376406470775062560) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 117657073008668))) (node (node (node (lf 92919001391241) (lf 963886877550231636) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228243499) (lf 125355600674888) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 972852293282758664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7969930297422576746566) (lf 3195149) (lf 3195149))) (node (node (lf 11879456905) (lf 1035911484024258584) (lf 11879456905) (lf 11879456905)) (node (lf 1597507) (lf 1035940071326974004) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1071933684510949388) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 88520954929289) (lf 9150539907251877609496) (lf 88520954929289) (lf 88520954929289)) (node (lf 57729796874309) (lf 1117009263874179144) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 765694407004733462) (lf 66527500738633) (lf 66527500738633)) (lf 3187075)) (node (node (lf 2617548835) (lf 1008918473160097820) (lf 2617548835) (lf 2617548835)) (node (lf 53331750395977) (lf 9150639029324633423974) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124760752) (lf 7453367401470543560740) (lf 132507124760752) (lf 132507124760752)) (lf 123156577706080)))) (node (node (node (node (lf 1335429) (lf 119852807651339) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 1035947767908483100) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080987069898653840) (lf 5682272789415183171592) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1040503) (lf 7969903258232626429990) (lf 1040503) (lf 1040503))) (node (node (lf 112709673787525) (lf 1144031962157006934) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702697) (lf 1117019162700349542) (lf 11879702697) (lf 11879702697)) (node (lf 66526426767385) (lf 7231799293808627335180) (lf 66526426767385) (lf 66526426767385)) (lf 3178785)) (node (node (lf 1220629) (lf 83566373732376) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 1053962166686400564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 6272613642368306118676) (lf 15772475619) (lf 15772475619)) (lf 3178845)) (node (node (lf 86871821664394) (lf 9150666008041444212760) (lf 86871821664394) (lf 86871821664394)) (node (lf 120410282221763) (lf 8486484170782192386124) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207784521898) (lf 6125039693076896153626) (lf 129207784521898) (lf 129207784521898)) (lf 918817896196046872))) (node (node (node (lf 1409392645) (lf 117657073008698) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 1080990361923141660) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 7969714090555602108424) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 909820590197129258) (lf 16712122584) (lf 16712122584))) (node (node (lf 1433745) (lf 1117015861950873696) (lf 1433745) (lf 1433745)) (node (lf 516135) (lf 1117009263874179116) (lf 516135) (lf 516135)) (node (lf 1117015867454554264) (lf 7305631306099873546252) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3260715)) (node (node (lf 2080579607) (lf 1116976278525083672) (lf 2080579607) (lf 2080579607)) (node (lf 56630687899719) (lf 1144040757645852724) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369535652) (lf 891794097059708948) (lf 15369535652) (lf 15369535652)) (lf 3228009)) (node (node (lf 2080595991) (lf 4832264220) (lf 2080595991) (lf 2080595991)) (node (lf 114912724033677) (lf 9371927890719907987540) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058063) (lf 909811793433018394) (lf 132507192058063) (lf 132507192058063)) (lf 9328492572))) (node (node (node (lf 188423) (lf 123151745351691) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 125355600674868) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 882780300735184904) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 8781560010671462629438) (lf 3252619) (lf 3252619))) (node (node (lf 5435957261) (lf 1144050653854679160) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 117653516124212) (lf 1564735) (lf 1564735)) (node (lf 696349) (lf 7453367388276404027404) (lf 696349) (lf 696349)) (lf 3359035)) (node (node (lf 48929945346057) (lf 7896125281440327368728) (lf 48929945346057) (lf 48929945346057)) (node (lf 8486466157489704943750) (lf 954875276826345544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 720658410059857942) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023)) (node (node (lf 10625473221738958618640) (lf 112155286896668) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7449862223) (lf 9150621008329054142554) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 909815091967901728) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 125351036682251))) (node (node (node (lf 756688309476966532) (lf 1035944469373550603) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7449600047) (lf 136350717116488) (lf 7449600047) (lf 7449600047)) (node (lf 48934106603593) (lf 5903624713299868942348) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 972886378143219782) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 1143997876691763224) (lf 14027202705) (lf 14027202705)) (node (lf 97322144410151951708749891) (lf 981901273039798324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332287299617) (lf 6272568606372032331796) (lf 53332287299617) (lf 53332287299617)) (lf 3408201)) (node (node (lf 119307817394325) (lf 9371909843336049639448) (lf 119307817394325) (lf 119307817394325)) (node (lf 57729259970569) (lf 1080987063388209224) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 855766398881218582) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3383707)) (node (node (lf 11476967587) (lf 1080976068271767580) (lf 11476967587) (lf 11476967587)) (node (lf 101553310987325458780586000) (lf 9372063010803357253738) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 936838888755429412) (lf 811059) (lf 811059)) (lf 9328607276))))) (node (node (node (node (node (lf 548869) (lf 128652189450284) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1026937269984591900) (lf 15235080355) (lf 15235080355)) (node (lf 132505178595533) (lf 6051162634893771505672) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 7453277330577507614758) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 1117009265149542484) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1053958872312397908) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348761) (lf 7010429357724455305228) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 936859779476357194) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 918826693161484312) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 1080980466318344244) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 7453160227091591118868) (lf 123709555343520) (lf 123709555343520)) (lf 3244363)) (node (node (lf 972861642219094152) (lf 8412724187497681911832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99135754527527676485877828) (lf 1053968763756265544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1630363545429098570) (lf 882787997316579350) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539327))) (node (node (node (lf 1335435) (lf 126452897726516) (lf 1335435) (lf 1335435)) (node (lf 96218610196643) (lf 1026943867054456860) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107586627) (lf 7231799291609604079624) (lf 6107586627) (lf 6107586627)) (node (lf 16712130791) (lf 7453277332776530870314) (lf 16712130791) (lf 16712130791))) (node (node (lf 139275) (lf 1117012563415990362) (lf 139275) (lf 139275)) (node (lf 132503030800529) (lf 117653515960364) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441764505) (lf 6051225687487578062860) (lf 119311441764505) (lf 119311441764505)) (lf 3195173)) (node (node (lf 83417800140907063963435012) (lf 83566776451096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 117111747289221) (lf 1035951066443415604) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 18143888236557) (lf 112161460944924) (lf 18143888236557) (lf 18143888236557)) (node (lf 8634004080183119200394) (lf 8855446073854818779212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 7453205266386399789082) (lf 69826572574823) (lf 69826572574823)) (lf 981868287690473483))) (node (node (node (lf 9463472261) (lf 128652189450298) (lf 9463472261) (lf 9463472261)) (node (lf 96768365985928) (lf 1117024657037197340) (lf 96768365985928) (lf 96768365985928)) (node (lf 117112149942421) (lf 7453232278088559411208) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640382) (lf 7674755358550294872112) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302663) (lf 1144037459983581280) (lf 1302663) (lf 1302663)) (node (lf 434201) (lf 4832313396) (lf 434201) (lf 434201)) (node (lf 14698496154) (lf 6272640659568023879692) (lf 14698496154) (lf 14698496154)) (lf 3178801)) (node (node (lf 711652314142883974) (lf 918817891968155672) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 98531217785703672605851654) (lf 116553870278714) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 5903651740395191353366) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 6375858207) (lf 123151745187868) (lf 6375858207) (lf 6375858207)) (node (lf 114362968211596) (lf 9150593983432754987092) (lf 114362968211596) (lf 114362968211596)) (node (lf 131407411994831) (lf 7453223284083444187168) (lf 131407411994831) (lf 131407411994831)) (lf 9328607260))) (node (node (node (lf 1368199) (lf 963882479772155980) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 116559507521594) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311441748167) (lf 891787499989942280) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 909834883848290372) (lf 3178761) (lf 3178761))) (node (node (lf 5436088337) (lf 83567715778584) (lf 5436088337) (lf 5436088337)) (node (lf 17114325151) (lf 136347495497780) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701911) (lf 7674755338759085572108) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 2214797321) (lf 9150503878454858579992) (lf 2214797321) (lf 2214797321)) (node (lf 48933703852103) (lf 1080976068271767624) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 7453232285785140805654) (lf 66527500755045) (lf 66527500755045)) (lf 3506547)) (node (node (lf 15100813471) (lf 125351037042716) (lf 15100813471) (lf 15100813471)) (node (lf 16040714443) (lf 9150621011627589025888) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 7453232293481722200100) (lf 62129454063665) (lf 62129454063665)) (lf 136347495137287)))) (node (node (node (node (lf 286739) (lf 9328607284) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 1117009263874179100) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 132505178579089) (lf 5682263782215928414216) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 8781505954281794551846) (lf 2023543) (lf 2023543))) (node (node (lf 1400971) (lf 981902375839809622) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 1035947772337766490) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 7674512144379207122956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 972891875701358672) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 1008898685709058072) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 1026938369496236084) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 6272586620770541846548) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 32437673631771) (lf 9150593950447406153752) (lf 32437673631771) (lf 32437673631771)) (node (lf 58829979639883) (lf 1117021358502264904) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 7674755344256643710998) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 92369178386456))) (node (node (node (lf 1597603) (lf 136348502523956) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1117015860944044060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 7453367404769078444074) (lf 16577781975) (lf 16577781975))) (node (node (lf 385055) (lf 1144034161448697946) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 136347495333932) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930389) (lf 7231817308207136849932) (lf 136904298930389) (lf 136904298930389)) (lf 3227943)) (node (node (lf 117108257235077) (lf 963853888912785432) (lf 117108257235077) (lf 117108257235077)) (node (lf 954875284410613892) (lf 1144037459110920244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 7453250299084138692628) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)) (node (node (lf 18143888187405) (lf 131952670539804) (lf 18143888187405) (lf 18143888187405)) (node (lf 1679437) (lf 9150639015030982262860) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 7453232287984164061210) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1035911486239457304))) (node (node (node (lf 10000375941) (lf 136348770959418) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 136350717116460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112082825364) (lf 7453277314084833198088) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243271870) (lf 8781560002974881234992) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1695903) (lf 1117019160485757030) (lf 1695903) (lf 1695903)) (node (lf 171531867422744) (lf 123151745237044) (lf 171531867422744) (lf 171531867422744)) (node (lf 745557) (lf 8781397853597086302220) (lf 745557) (lf 745557)) (lf 3309873)) (node (node (lf 963857191810515078) (lf 1026904284635660312) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 127007486173379) (lf 1117004865827602490) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143526567) (lf 7674539171474529533974) (lf 131407143526567) (lf 131407143526567)) (lf 3285391)) (node (node (lf 10671579287) (lf 131948911951900) (lf 10671579287) (lf 10671579287)) (node (lf 6376005711) (lf 9150639019429028773972) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 7453277327278972731424) (lf 140203773452495) (lf 140203773452495)) (lf 116557292929052))) (node (node (node (lf 9740205138888510980100) (lf 1117004865827602439) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 116559507521608) (lf 4228259887) (lf 4228259887)) (node (lf 135804116066455) (lf 7969930263337716285448) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 1071964470836527172) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 981868287690506264) (lf 11879456909) (lf 11879456909)) (node (lf 12819243169) (lf 981896874993221684) (lf 12819243169) (lf 12819243169)) (node (lf 105784551419033653416149022) (lf 8781559983183671934988) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195205)) (node (node (lf 88520954929301) (lf 8412670144302153367576) (lf 88520954929301) (lf 88520954929301)) (node (lf 48933166964745) (lf 1026937269984591944) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 7010528442413815775254) (lf 66527500755017) (lf 66527500755017)) (lf 3424633)) (node (node (lf 15100813457) (lf 954875276826345500) (lf 15100813457) (lf 15100813457)) (node (lf 53331750412365) (lf 8855473108646722584676) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186128) (lf 7453277329477995986980) (lf 16175186128) (lf 16175186128)) (lf 139647305891868)))) (node (node (node (node (lf 1106053) (lf 116553870114827) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 1053959967663112220) (lf 125905424130181) (lf 125905424130181)) (node (lf 1080978823360118928) (lf 7305577260705321746440) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991351) (lf 891803991993270310) (lf 991351) (lf 991351))) (node (node (lf 80999653353768227677749252) (lf 1053959969877868630) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 1117015864165466208) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 8781316788803793485836) (lf 66526426865689) (lf 66526426865689)) (lf 3162395)) (node (node (lf 12013756563) (lf 1080956279747117080) (lf 12013756563) (lf 12013756563)) (node (lf 55531042021443) (lf 1144031961552699444) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 7453178241490100633620) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 85231410240267290920763402) (lf 9150611964845915668504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99740291233317385788735498) (lf 9150539935839179931724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857656139978) (lf 972859989193064470) (lf 130857656139978) (lf 130857656139978)) (lf 83572212318232))) (node (node (node (lf 1409359877) (lf 9060286522) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 1080989262411497500) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698569923) (lf 7453178234893030866952) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 7674755355251759988778) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1187979) (lf 1053965465221333003) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 136347495497772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008925627905638552) (lf 6272613637970259607564) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162411)) (node (node (lf 954846693886673028) (lf 1035911484024455192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630279) (lf 1144039658134208564) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 7674737328758622568468) (lf 15369781412) (lf 15369781412)) (lf 3424615)) (node (node (lf 2214846487) (lf 123151745122332) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 9150548947436481200212) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 7453277323980437848090) (lf 132507192090831) (lf 132507192090831)) (lf 1116976279800709144))) (node (node (node (lf 13221666949) (lf 119856096297032) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 117659019165748) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 52232775720983) (lf 7674728314962298044424) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 7674755366246876266558) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 1144042956669141003) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629402) (lf 139646432919604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794701) (lf 7453277316283856453644) (lf 794701) (lf 794701)) (lf 3473717)) (node (node (lf 2214797335) (lf 1116976278525247512) (lf 2214797335) (lf 2214797335)) (node (lf 1035941177349128326) (lf 1117012562409111610) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 7305631311597431685142) (lf 135805189808295) (lf 135805189808295)) (lf 3408241)) (node (node (lf 1318945) (lf 123151745237020) (lf 1318945) (lf 1318945)) (node (lf 7449731147) (lf 9372062999808240975958) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 7674737335355692335136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119852807454731))) (node (node (node (lf 6198790635083801870468) (lf 981901273039798283) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468971) (lf 126455112319048) (lf 7449468971) (lf 7449468971)) (node (lf 1108004270018969750) (lf 1071931485487693832) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244301) (lf 936857580453101638) (lf 3244301) (lf 3244301))) (node (node (lf 14026940553) (lf 1053925882802176024) (lf 14026940553) (lf 14026940553)) (node (lf 4765294659) (lf 1080976068271767604) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 5682272796012252938260) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 119307817394327) (lf 9371900836136794882072) (lf 119307817394327) (lf 119307817394327)) (node (lf 44535120437257) (lf 1026938369496236104) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 7453277321781414592534) (lf 66528037642313) (lf 66528037642313)) (lf 3219847)) (node (node (lf 2885984291) (lf 1026932871938015260) (lf 2885984291) (lf 2885984291)) (node (lf 62127843418185) (lf 9150666050922397696102) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174940336) (lf 7453376408669798318116) (lf 16174940336) (lf 16174940336)) (lf 131952670539783)))) (node (node (node (node (lf 1597573) (lf 119856096297012) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 1053962166686400540) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 909818391173873702) (lf 7986798679) (lf 7986798679))) (node (node (lf 79174300680324) (lf 1144031962425442390) (lf 79174300680324) (lf 79174300680324)) (node (lf 132503030849705) (lf 1117021361723605098) (lf 132503030849705) (lf 132503030849705)) (node (lf 103972048106303450790821912) (lf 7305586270103599759372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211553)) (node (node (lf 29139004497941) (lf 83567715909656) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747289283) (lf 1080983764853276724) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7010483405318030360596) (lf 15504007363) (lf 15504007363)) (lf 3162463)) (node (node (lf 119857371897994) (lf 9372062965723380514840) (lf 119857371897994) (lf 119857371897994)) (node (lf 129206375243971) (lf 8634058123372137234508) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 6272613645666841002010) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 954846692946640920))) (node (node (node (lf 2483134469) (lf 119856096297018) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 1117019159478976540) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5704933445) (lf 720650713478463496) (lf 5704933445) (lf 5704933445)) (node (lf 2040024) (lf 8781559999676346351658) (lf 2040024) (lf 2040024))) (node (node (lf 1695889) (lf 1117015860944044043) (lf 1695889) (lf 1695889)) (node (lf 516119) (lf 1117010363385823276) (lf 516119) (lf 516119)) (node (lf 1794139) (lf 7453205258689818394636) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 5838675991) (lf 1143997876691959832) (lf 5838675991) (lf 5838675991)) (node (lf 56630151012419) (lf 1117021358502264884) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455)) (lf 3309929)) (node (node (lf 4228112411) (lf 112155286732828) (lf 4228112411) (lf 4228112411)) (node (lf 114362968260804) (lf 8412724220483030745172) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192058031) (lf 909811794104107034) (lf 132507192058031) (lf 132507192058031)) (lf 9060122652))) (node (node (node (lf 319495) (lf 131950724382792) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 126455112319028) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 7453376393276635529224) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 7674737355146901635140) (lf 3293443) (lf 3293443))) (node (node (lf 2214731785) (lf 92369177509912) (lf 2214731785) (lf 2214731785)) (node (lf 4228341807) (lf 123151745351732) (lf 4228341807) (lf 4228341807)) (node (lf 630813) (lf 7453376395475658784780) (lf 630813) (lf 630813)) (lf 3391803)) (node (node (lf 5972893719) (lf 8265060162915189489688) (lf 5972893719) (lf 5972893719)) (node (lf 44535120453701) (lf 963882476215304264) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 720658410730946582) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359091)) (node (node (lf 87046200935750735069642768) (lf 116553870278684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027448523) (lf 9150639022727563657306) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 909815092638990368) (lf 1974385) (lf 1974385)) (lf 125353654517788))) (node (node (node (lf 756688309946753158) (lf 1053958868151468043) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702699) (lf 1008918477992099916) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 6051198665889813790732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 108858631241798) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252833928) (lf 92369177640984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13356277955) (lf 1008922871206674484) (lf 13356277955) (lf 13356277955)) (node (lf 123709622460577) (lf 6493929535256949604372) (lf 123709622460577) (lf 123709622460577)) (lf 3457353)) (node (node (lf 119307280490633) (lf 8265123213309972791320) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333810761) (lf 1117015860944044104) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196226605860044872) (lf 855766399552307222) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408255)) (node (node (lf 12013838499) (lf 1117004865827602460) (lf 12013838499) (lf 12013838499)) (node (lf 101553901283135817486237712) (lf 9372063014101892137072) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1666396739890462770) (lf 1071946878650482724) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116557561364524))))))
set_option maxRecDepth 524288 in
private def p25549 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe047ae4fe78a4600c27f2c161034a3e147a94fe3857a3812361c75d0d853f767ee82f29fc31a640ee4fdd857a3f727efc0e11ea53f76076826f00f23f1c6238daf00b603841688fdb02a205bc696803700d6199c3ba86b71fa13f6e0e58fd780ca051c0768fd69fb303b404f4fd78036027e045809e9fab01940e58175028d01e67e3807905e53f4e08081090d7a3f367e681a7034a32327e6ccbf035634927d1c26f1e7f039414a4edd9dba093235ec087037e0b447e681968d5703cc3554699810e1a8c34f874f0eee1af434c8fa28d733cfc35c407980ca072c0ba8147003601e27bbcf77049d01e6032817501e601e27ddced51a593ca67dd84fb1e513f46043808b04a207dc7a58de69f9f3d9c696435d80d20d727e6c69b04a13f2e21884c89efb16d4329469b9efa1a6a7e4c0fb082d3f1e7e18e091f8b0b046bd4fc3857a0afc6b347098dd21c22774c04b1dd11a5e3ba869680f7018c03d4fc1821600c275fc04b1d7d3efe0e580d2843b07ec10e4ea7811e3a9a756c04d1d593ef60798f309f7703a41e780b4883b15b420e46838d0602d27dcc0fd07c2034a78fc0651e3d3ede02d8f149f6b17941ff4fb38de2199a7d8c2fb1f293ebe07e8faa9f5b1bcc382c7770e093eae047827f01a50ea604883a89f53016c05a867d0eea199c03780050ef13e9e07c81f09e7302d479c8140875b02441d64fa580ce0a040694f5d80e63d740f04fa384a2003c0cb4fa1806a026a7cfcf5b0d753e4e07083d31f253e761e5805b05f60dac1a34f9b81c20f642a28f928d031a0405a4f998e160ffa340c6811eb601ba7b7c05b007207dc7b782508d0f1a1c05a4f9780b605540a04f958b0a0e5a7c9c3710cbb016c32e4f918cfa02d278cc0b50cfa1dd47ac47799e3208923b0c7790ec217fa7c7c05b007201aa7c6cf5b0d953e2e27d84028dcf1d3c3734f8989f602d4794cf2903c11afe39186be8df71ba437d467f8cfe02d275dc0b508063aec33e4f87850a17ba7c2cf5d03b93e0e0fd82189f033d6c33b475b80ce1d6a7bfc77f0dbf1de436f4f7d8e9e1af27bdc063009203d403d4f79849a3dde04b8f758d7e1c8c33d4f73811603bc7a54f7183da1422330c6610e253dbe35f80150e46197a7b6c28104591d6e140875a8edf1dc43b746858d0a02d23c2c7190e4a1e1276ec6b71dba0a52324c61b09ce19227b5c1d105d13d1602380eb00c63d127b4c2b105c20b5a7b3c0ed1e251dee3be877b1e053d960ba807c9ec70f8c0694f6181d61aaa7afc7750d6d1abe3b486ae9ebb1a847adc7690cd53d4e02f8f529eb31b1c14c46dd8efa1b727abc0cf05d13d5635c8f3f052d3d4e01b806a9ea31ddc33a4f4f9e2e0a5a7a6ce9d0e4d3c8e2ff8f230e4d3d2e028809e9e8f021c02f81f91e8e09343568f378eee1ae2520c05f1e8d1ace0da81a7016a026433e87750ce51aae0458047013d198e2d28a408cc302d433186868caf1aac35986570cc2199c37c8f368deb1a0405a465d816a19f434086570cba199c37a8f379e6e01ba7a4c7690de93d1e0fc82249e8b054403c4f4385f611741a64ed580923b527a0c097052a19d479fc7770d913cf60488f3b87be034a348c7690d213ce634887690d011b3e33086ce9e6f001c1a34f1381163c4a347c7750d1d3cd602e803901be055478ac06b016a3c543334f338e9e1a6a792cf250d553cc603180789e5f1dd4355407780c601da796c7770d311bc63ba86f09e57021c13580e503ba02d4794cf150d39067e046819e9e4f04240a34f258eea199a345c7770d153c8e3be875e8447023c1114f21808e3c7e0ba80789e3b19843594f1b8efe1d0e3bc87429e331acc05a86610d09088e14482588437086c00e82228347023408881a29e2f02d43638f158eea19f2789c04f013d3c4605d80bd05d11d6e0fd822c80fb018c03e46658cca1d6a74fc6110c8e3a7c31b4f0f803e00bc10c4eb1809a3ac2786c3eb077d3c2e04681a29e13129431e4f07840a081c3064f058c2615bc31b4f038c221922369c7790da53c0630f833d08bd3bfe10080308ec71d8c2ff4efd881e17d277dc6270c751b563b886d49df30aa415080d29def04fc2304ef585120952779c28704ad3bc619283be9ddf0e841df441d8c8a17a43bd877d0ea9104e20980bf08393bb600d802d065d3bae0fe82549dd3018c07a823d00ed3b9e04883e5060e0eb2772c10902613b8e7718c6f06d2318a771ced918e60db46304ee1852e3b7e3558edd8eea1b1a76dc0bf019e07c276cc37f06ce319a76bc06906ae18bc1aa4ed580c603cc0bd80788d271d3c3494ed3818a032c018420183fe080430644718c5e11c403483e506ad3b4603483e506a93b3e03486390c4e18a41ae4ec780c603ec7634ecd821e10ea765c0f3039605d40f84ec981e6018c763c18100f11c7e3ba871e9d8b05bc08481329d87189431e4ec18c4e18f275fc06301ea08f403d4ebd8de23aee3ba870a88ef11dc30184709d7311cc238862f1d6d3aae04883011d553ade1f08eb580d20bfc1ab4eb387c2106a758c06301ee01ea757c06307c20d5a756c06301ee01e2755c3b907be0e92754c3e106a93a9e14582589d4b080c12a4ea38eda1ca63bc87289d43155474b4e9f8ed63a763be877a9d3712d431e4e99885a10bc0184e9784060a1c11a4e9589060fd4749c33d070d) (q (ReplayFast.packedGroup 6 0x19a4336868b0e363f6400d8053029e37d4229844106f604ac164849e86873d1c0e68f671fae0d0a38cc0e104d6097470e4015813607e404380150e323d5465f825f01b63b727aac1511eaa035406d8c091ea6330c7b78ed519193d560fc80871f223d546044f9182a203cc7a98f909eab097c76e4e1f82a21b2233dc545079a1de200ac09b002a035406d8719197e302433d804b1e3e3e6a35fc2f7068d19ee06d8cc31f363dbc7938c8c86870b046b08f6f1a0d005604d81f904d601e438c8015197e30ec12f824d0d7e19ec1a18e1f0582317e6ac8c5583a61d3e0848146868732fc7e68f551a4900560fc805f04d6021c7cb8c0904be1d3c126853f0d761afc348867b1f3e3c9c61581bd020e0504342845306860f2462f835d05ea0bfc00a804118a93e7e6048feb1eaa30627cbced501e63e440258f3102ea3e6c12f8f969f370b046504f9783f209ac12686bf0cf60b046838ca1007a06ac04b4f9585223e4e1f480d29f2307e47c5c087049e3b7412f8cc29eab00f404b471981361c640278f67187603ac7988e1f82e2359a38cc7191ec230ea70dc26b1eaa09326b3c2c11ab11c667b08c191ede3d1c62146c9808e3cc22ffc7190bfd026e04d8dcb01ca359c62386c900b603940da826b010e059c1278de700a2027c0788e1b1c3e01cc7bcc6670cda19bc39286a30d9e07841f982989eeb06d40d280370ce93cd60788ec5877a028270fc3831c3d38760fb8039049a3e7c0354d678136372c0728f610d93332c0d3825f04d6021c79a80051db90fb601f81f7012e3dd4126424f810e09747c5409b80f23de466580db04be09ac04d8d2d035600f479a41ad80963ef204dcccb01b6097c76a8c47006a026c0a8806b0cd23d440d6409b9f22379c02a81cd006a016c06d825f04d6021c14a8f350d961b243638f5b1ea23cdc035806f0136093c0b6815b031e38746b3872502123b140a483ed0946386c07d81f09f23036c12f80871f1707dc76e4f85860a0c0c3064f799ef23d1c6f34f799ede3f3a7bbc62d0c993dbe135825d0086083e0fb82b5049a083c35486ba9edb06ac7a14f5d81f610520d6c1ad012d3d4e0258f309e9703c404f4f4780a23f627a1c1050d793ca60748f289e83016c7ae4edd84d63b7279ac0831e811de602f87788d6703643594ed980923cc23bec0871edd1dde0448f928eeb09b47cd465780c2195a3b8c1b71e6911c623884728d7b09d435e4769879e3e2a3b3c26f05311d960448f948ec702247d8475f87aa3d0a3aec0691f711d4e0db8f968ea3020c7d0474f84e63d1a3a5c3811db101be02d806e80d7016c035407180b601c2036c05b00d901ce02d8072832f02140cb409b8106026a126c087049906660428198869301841a4434780c20d1a04bc083012d0e4e0448392868b01841a2434d80c20d321a5c0610695089602f8224828301740a0439181120e421cac08907290266041809884a3021c128439781120e5a127c087049d1d1e3b887628e6f1dc439b47178ee21c5a395c7710e55196e3b4865a8e7b1da439e46db8ed21b6a354c7690d511a363b4868c8e4b1dd47c846558eea1952381c7750e951bae3ba87028dcb1bac37246d98dd61b62362c6eb0d891c6639287188e031c9438042fd8eba0bf23a0c75d0e8d1ce63ae87388dff1d7437f472d8eba1cb232fc77d0cbd1cce3be87328dd31ba43a9473f8dd21d02389c6e90e251c8e39187508e431c8c39f471d8e9e1c8238dc74f0e351a8e3a786a28cb31ddc32c46ef8eee1bba353c7770d4d17fe3b385fe8ddb1d942ff465f8ebe17fa270c71d09c10bf637682fc802b197c00a465b8cb6005232cc6590029195632a80148ceb037c02d86749e4306d47f14f0980ce3db277ac6291e113bce0478ef29dd7023c77a4ed1811e3baa754c0691d513ace07b8eb2874b02441d240a581160292750c0671d4108b6033822c874f02441d343ab81220eaa11ac067046908c60338230845f019c117423380ce08ca12ac08f04a9095e047825684b3023c12c4ea5811e3a9212dc08f04b50d5e0348356828f01940a3414d80ca05320a7c065029d01fe031807e8143022c05040a38116028a0a5c065029505260328148833b02340ce41a1811a06821acc06906b10d6e034835a86ab01a41aa4e97860e3b42720c04d1d911ae60338e968d6f011c0758f308cfb0a447b140799f8e01e433e8e088d3703940da8fe48cfb0bcc71681f91b720214720826d1e4e34cc33e8cdb01b6097c01e81ab1ef119f66dc8f271a6638b40fc80851c8209b404580ed016a31440708fdb02a23d4c33387750d6e093412e8f4b1be50fc62678128816b03b40328f2080f33f1c03c8fdd1fd209bc05a83f11b5e32cc6da8da70106097c0fc824d0d723e8a1f8c2bd07e119d67c2806a8cd733a42358cde87e302141378e05188e372c66582d101c2069c01a825f1eed02d634d8db519a6312c7938d2f02ca06ac7028c4b01c2017c0df8085006e09bc7a986670cd219ac3ba87770ed219f433a86cb016a026414c83af0792177c1f88fc91c6d1a6e13780870d3636bc61b8cb303f2038412f8edc8d373c9c13781bf05a20af434d4feb983206ac604469b810e332c696825f020a06ac127869b032d3c9e0e5806502de3c9a7eecfdd1fd30af47034fe3810a04140d281969fbb3f747f14f5d89fa) (ReplayFast.packedGroup 6 0x335c723808b008e3cc40bc8e490d1a39147268f9106da290435a80a10df60ef41a382f71c851a36724804701160b046bb81d300c60f8406982911c9a18d405083bd0b36390c1bc863f171d083e29f835681d7381c6db82c11aee373c0da808504e6017c10781711a6204140d280eb02f2392407b8e4709fa077c34e8f990e4903ae0b88d3102f239240758cd7007a074c03181f904e6393434d868d1c8a0db43e583168d37017c33f87250ef21a2c34e8f910252077c24787ca8d1b3924726863507921a340148ecf0fd903ae031827300be022c075868d0e4a1a740ef84f91c951a360e983c901a60a44727867b87ba392a18bc3c907b63e5a107ce071b6e0b046bb81d31b9e06d40fc808504e6017c35b8cd7034e049c79880bf01ee391c726820f0cf63912107c12b1f3211ac3928e4b1c921a7427c81de82570524016835481bb012c03d40b581e600547138e0704e60b046bb8175025602d4020ccd701ba391c7568e4300823b547988d31009637bc0b7c261041d04ae00a8e271c0e36dc1608d7702ea03cc13980b519ae3cc4093c049009634c46f781ab07d902d600a8e07058202d46bb409b80860ad4093401580f2026c00a8db5010a04ac0a8816f1896059c0b6815b02ca373471c8d731a5e0734084814908d638ec71981c10eea38f20b7c15102de37340b181571a5e31546b9416f82de35cc07981511faa093e00d8f3082df054c76a8d2e8257026c00a8db500f205bc6e681b50256312c1278cd3057300d40d38674849f017c136808501ca06d41278e370d363d2a127ce3b079e3e22095cdcd1b6a0b046b981d3025636d46e680e5058235cc0da81a703ba1a84346869f1ea20ae40d381711a5e041412742b99b6a37340d380e5028e04040848d2f049f00f404c84db025104ae66980eb011609b41608d7303a6018c0da80e5010a017c16e82b90d6e05c46978105034a0774350869f0d4a1a743578f2d0d9e1c94790829507920b5406986e305221b0c71f8267008604aa0d4cf6119a505be04d801502de035406d80e119a6312c02382c1035105be03c809b002a36d4127831719a605bc0e08e3a8e330894009834687e30bfc1aa416f989600d403586690d16199c34b82c11ae607340b787190036051a0b7c16f1a5e04140d583f08e330b046b981cd189600d403586690d16051c79381011a5e06ac09382b51ede37aa18bc015013636d41278718858709b42a185e30b5904ae15c82c30d4e1a2c02f81f5056a084c11286590256143418b85470846302617e86ec8e33312c34d8fd88d57145c2ce469b810a017c019804f00a2014c0358d2f1bd638bc334810503ea0ad434586a70cb204ac18b821287e30fc40cc424f802a36d43558cd3049e00cc024804b1a5e37ac08281ab04c60ad404b81270cef1a3433b424f802a026c7de8175058235ca0d4cf1f1ae5005604d81f9002a097c06d80871db9005600a8cb3035205441278f9f02ce1adc61b424f82a203b47b38d1702ca1b2461b41a98136005465981a9049e16a60dd8dbc87e705c4798424f81ca093c6d58051010e3d8461b83f31a2e3c4c0788dbb1f4236fa1f9c0e504da017c7ef86670cda19bc39286a30d9e027c0f0829901e20fcc6dd41a9802a32cc6d386ab186e1c647a38daa802b026c03c8015188606a40a8815702c6328462a8c8c835307e40728f8b036a31a4604869b191a01540d485a898d33e6c0fc80e51f1606d40eb804b0b523f340b88ee48b5307e40728f8b04da017c79581dd07921a8435286af0d9e290414c853f0bbe16a467782910682175a621c015013601e47b08c4302ce06d40728c6b009e0b0478980bb01e235047d08f411a7e31a4039836b1b2204247458173029211ac7384d419b1e350474281731dc935060728d4100e60e147444d4181ca19b435181e109f23a1a69fc0e5010e09b402f8f7898d71c640da869b1a56014404f80f11a7e3504634c08704da017c7944c43988605440ab81631856315460c4c4381ca093c6218051010e06d4136805f013e03c46348f2918d50fb613083ec9f930abc16a4fc799be1514676409b9b5e026c7024fb981e200cc01d8ec51c853ec601783309f43035413583830bce01cc1a1866e9f3f00546d34ee184da150c2f18ee104493e661e78e4a9f2f034c1488e4e9f23150c2a28e4f1f2a39127aac7251f31317e015822086871b3c14c43418b3a145c2928220802b026c0fc826b00f200540708341068632fc12f8035049a1aec7ad871f00d519ae0358073006a3e6c673810907020dac33581488e9f0f3c675434385da01e21a0c01500f20d0c1a0871f82ca34940a8815b18bd0d061a1801501c2026c135807906820b046ac81d30e3e03c46ec874f02e6376c1c080730cde1b3c14c85e71bbd1c7e38c8dc700a2027a276c53f06b90d061a180150e32371c02880e1013607e402f826b010e01e469281051fbe00dc33386690cde3cbc7af871f0caa1a2c3678a4104a2144c31082d31eaa04a421182c10ec20a646ac873503a6027c05e80f105d2376432085e50bce152426784d5079a0d042768ddc9edf051c015824504313d560c7809f0e4a03c470ecdd9079e37721a1c015013601e41a18f6702ca03841278f471a5537ee7ad806e88830fa475a434386863d1c38c81cd058235840bb816f1bf634ac0828fdf006e))) (q (ReplayFast.packedGroup 6 0x349406c8c8c832701040fc8015012602a4169833b1ec2064c0ba8ee9067f0af46998cdb02de37ca0c9c1931f890cee6288f431831064e0fc82c503250b4e19d82bd05a50cee03c8cd71ec21a7a169cd33034a37420eec5c10c99024e00a82eb0125063e300863a82e70fa41ab4093812601040b8c2bd1c59024e0208015012605c40b9818f19660bbc6d385a9006a06c433a418f82e6063c17785a91b4d063e077808b05061064139808700be1c941e482c107de35320b9c17305de07040da8ddc82e7063c139808700be0bbc0ee80bb01fa109c1698035006e32fc6738c8d1e8233a40b9866b19d6199c1e7872485a709cc043805f00d6199c3928e1d05721d3c67341dd84e60a0c043805f03ba199c33687250d460f2421381d307de00940a382d3006a00dc2898cbe85a70a0c0fc8273067607743338f2f04a2109c0e9805f010e1c941e483ef004a053c229814714821884336871b0d4619a43458f5105a619fc15c833f1a4a05cc6ed8ddf070a18d424f84d5094119fe65f8f750a270784646817319d213e467544279f360ae46b341dd80d601cc01d803519ba3e6c6768371070a0e0c66f8ce919ce0bfc2358ea8831f0bbc141808b01de09cc02f8087031e199c39283c907de359c2118f7503b9108e0778f1287df01940e980d2831f03bc1f74171831e05c402044198cce3e3c7b98daa87df01ac019809e862b18b4328418f81260104139808700be00540c780ef01f203f43ba831519b6395c01a806b0cce1c941e78e58862b1dd413981f905a20cec12842fd8ce21c4c201419399423db4683418f8126010413981f9010e017c00a877d07de06fc3ba841919b600d403586670cd23cbc7af8f510d162904128862105a6063c0c98f270132195469985130252108c18a86ed05fa151472d4419837e1dd413981f91ece34cc082803700d6199c3348f5f0d1609440c7809b1e8e37ca1f7c0150082024c3be827303f2021c02f84270676094416882d319b600d403586670cd219b479787251ea21a2c3518a410792188419f8d331e4e37440d3809903be0ebc27a83ef1cae10642f68e5d0a86396a19fc697067d0cee139808700be1aec79b8f5b0d5e19fc035807314820f2401d8035067614fc66e8eb519bd109e00a804101261df42138c091ba23dd47898d329813022c0328273010e017c0e58f671a6600dc03586670e4a0f2406982851cba0f7472c442784e607e4043805f05a2094435d8f371ee63d6c357867f1f1e01ac0398a41079200ec19d853f1bea3ad46fb433f820a06ac32a8199013204a4289833f084e0c54604477d84e607e41608d7b05a2094435d8f5b1f1e01ac6b080351ee63282049c01505d6024a34dc5cb0c991a661778da68ce7145c29a41dd8582341a0cbc5b50b35024e020809302e30af46dc4093808209cc0fc80150d36313c3ba809302e2314461d82d10d7a065c34c80030ce61df20b8c27307da05c475f8df282e309cc1f681f91eda0b146348c6b02e23ba40ee8dc68127024c13981f9034e3f3461d8dd100920b146ac8fd302e204c2627c1f919ae33bc6288f6d189d33be13983ed19de37cc11e804b1eca3f12677c1f90d7a04047ea8fc299af024c0d5817b18a219e47f5417b857a34cc024817b05823b946bd4c6b83ba3492634c1dd1ab1313e33c8c18988701947df469b8d3601023bac1bf036a374234dc69b0d3f0af466d469b9ec201e615e8c50808300546d78079188e0104665869b0eea1a7c6e5477d8132135c0ef469f836a1a7c01a86748eeb0054177869a8d3f069c1778dca8d3701e462380411996035c7028daf1c1209d4168869f0d521a6c6e546c981a21052354c2f100291a7e0208daf199600540d382f11b9519e67938fc28083005403c8c471b5e19e46e5869f0d5200e402046a9836a19d20cbc2d104ea1a5c7af8197001e094234fc0ef034a3c4c696419785a206fc0cb4679802a01e47028daf024e311c7b98de7007203bc13a82d11fa21aec7ad80711f9e3f4435d86a9007207dc08282b50efa084c189809f00a6384a0eec27505a21a6a093c2ef1c1101e66d78e0500f2372c7b08ccb002a049c06c81a7036a025e01f8261012e19e435181dc8d3706d47f0467b81ea3cc203cc01505de01e20b7c03d02dd0c5e2db80d2824f3afc6f340b581ea1b2203cce051b5e00547048f61199601e46f3823d00963d947e1407983ee3db47dd40419ee6379a00ac079002a36dc05a8041189e059c0ad81651b9e35dc7938d3080830544703812701aa01046e781631db234c2020c0d502a2389c1398f450081049e0a88e071c4e07e404282731e8a335c0938dcf036a058c0b581571a6239246bb810903a60524725846b1c9a39142a283d90ef1049e7038273024e05447de40b5802a36dc7138e0700f202d462782c11aee0bb46e781b5062e0ae466b431781be06d40e9831701e2391c7ba8f411a6239240848173028d0c5e04580df036a074c032808504e6017c33d8e45062e1c94333806b00e63ee41b58e468cf7022c06f81b5010a09cc02f869b1c8e3ee4075806b1c9e199c33d87248d37037c0da81d3010a09cc02f8f751f3234c439281090cce01cc1c0814f08d63922346c109029d19f602c832e81d7074c032867c816b005405a8dcf00c6381c713827300f20b046bb81d301d6035405580d901ce) (q (ReplayFast.packedGroup 6 0x3756048808b08160f0a68ec50f0a591f663ec88a3049632aa65bc091011a131a655c08f195632dc0d381ab1a3932de655808b011e320c0d28cb69b9f02440468dce9ba733dc63c81a719f1373e21584c89b7f34341628cf71a8e06bc64c4d9f8852129c2264d9d806a01aa686c08b011a367468681af1951343e0608025029e051c6e78d9f1a1e134c6df4dd184960b642c48dcd8e821b8a6dfcdbd0fd9367e01280c11b9a053a687cdbd115532ae045808f011a32ac6cf81af1a1d368617088ae87db0f4c1f64cb98122023c0cb4cad8116023465c8cac9a3f07b42814cb99b7e347c0d58cb8995b32b46d04dcf804a03040a78dcd103f373c164881e9b9f134c3e1c2c90f853736048808d1f95372e048808b0785371e2da85f49a230b244074cad9a2206bc6564dbf834a069c6434dbd8c5212b431e4dbb850207ec11b822e9b73021c13586849b6f0f4c17d834d1f5a0e5a6dac3d705f6151c1a64107820e345a6d7c08907aa1c926d5c279038e1bd26d3c4f709e1364630c86469b1f03e46c2c1cd01a535ee1f4835a9aef09fc7684d738aea15c45c44b838ad615bc2b38b828ef71dec3b54d5980ca35626b3c3b5076232222f5c5eb1ac319943b94127824e0d120aecc9102ba31e26acc06908ed35361f4864c9a8303ec0768c8e86770f341b5833b069534fe2c280409a670e041bb8d849a63155411a4d2f811e0a240694d2d8b323b9a695c103020e31ea68bc05d1e71093613581f704ba0932683c3db0a820d1a677c0d1017e08bc676c01d00f533ae2f2829899d3073c088814e90070f944014ce7850208ec1554cd7882e1412468c4b50c7d22d6286852c90fb152c3f0c7330e4d04ee21884c4826b04ec00d81348cb3169432343358fc2196446884dd09b222d443e84af066932fe215844a98570a2c76848c9895e32ca401c30706ad0cd619a8cbf0c06112c6154335866a200a414c52b0d2f1cac3a2433599ae1a5c6158311023a0c9446488290106021c10682670d821b5439582b70bfa14ba196c32d003e0cd266fc301065d3376300853699af335c6154cdb8c5218f266bc44d0c0632fe32c863d11a132ce215844c99430e8404d4c6b8856113a634c42b18ab0c942274c518482145c14785dc989f0a942f84c4b8c0e14dc29a805906060cba623c429089930ee2058c37854a17da615c87d09ba1f82604c3a1099121ae192853a8efb042c0ce4775881614222c5c5a50b151d3e28b85968e3f0e84261470d8a3600c2376c6ef0e191af628d851900611aee21584c28d5307440ce469f8822141234cc5c301a51a5e34b886a8d130e84263868909851a5e26f87e08d171b1413346898c06194433fc1d1008519e628b85368ceb0abc16c466b8112021c32a465b8ede1d1232cc2c910511956287858c8b530ac417082da8a270a247b5449f80be1be47a48f1d0dea109e0058224883302241eb872487e7006c10c43ed85f60dc419fc34706773ecc03742d3807603841be806e835314742cb417180760d941a381279f6601b2082c1111fa902d60e781110339029e2f085410b59026e21884c280f3042c0e4819c808f0dfc31a857e808706740cf81190985010612e81f71c35005600a80410086011c62582f102ce3732023c15101ea0bc46e681631db234ba021c04102a200540218127008e037c06b807905a6056c15e8d5918aa374203cc1a91ece0412023c0a7024e010c0208151002a011c04d80791875026e09380d50082054476c404784e605440b88ee901aa05447988047083202d406c809a8617114c27841278d52049c020830b0082010c09386a902ce0af46e843398a4a3f9a185c1670e3d0b4e0b281671a4906a617782bd02ca34ca093c043008205440538127187605c403cc07902ae315461541719876058c60c4127802a03d4021804102a23b640938da702c6345a093c1511dd203d41398e1f1f9a02d41f68d2b02c6371a05acc8d02c632fa053c0430082005405a80a705de01e205aced505de19e462840a782a23ba405382ef04e60cfa053c0f91c3d010e0208043188e1aa40b38dca81270c2c184860c80870054020815101ea3b640208d2d0086058c6e54043802a01040a88ee91bce34b46d781f70086332c7b681268087054405a4041802a01040498043014e312c06f8dcd05de05c20bdcf250449029e02180930d52373406c81a88087024c00a804301be029c1788da6814f024c02180d701be010400a80a7197e041615e82ef19b5029e04980d51e26024c0218041002a05ec141808b01c6037c0fc80a70152035402f82ef1a4a376408280371ace074c075875d1bc237542a38a410d5a196417b8dd300a63b120c9cf85065d05ee049804301c6037c02081f9014e02a402f86a91ba234946ec82d1020a00dc12886bb1eb61abc32d82f500e2290419c853f1baa05be1f083568087024c0208015008630dc15e8db91ec232cc06c8698808700541758042814310a4225409b997e05bc6e340438126010404d8043057a109a021c0430082024c03c804f01aa0af416083f31af5026e0218041023a05ec03c4043808207e404980a70152035400a82d30676064c24f82bd1a66374408280e71cae3afc6f9804703f2017c021809b0d1202847978655077a290417a8e510a7e3abc17b8e52893f106408286bd084f336c06c8dd08833) (ReplayFast.packedGroup 6 0x22be0328063184e0d7c616488786d2221a452c021002e04e425881308cc3145429a44018cc21002451c5a70a9122861b7836b06e23a3a44fc1f90ef1225e1398a40911f223c1c083831cf9223e73a83851cf1221e1b18c568d67145429b4561810a1aca2aec5610c021572094c1af025122064408da5035632f2440c1af034a32c243cc3a10b2d21d617d8390820f06f408346778cee304460081a7181d19de33b8c05035630d233bc1af034a300a298c20d0a6104a604c867702510cfe0098005067d214e429886780ca018c433417185ee05c2436c62908eb01a4032842908e91e563ca863e82bf057c60f4867908a219c0b1886982ae3032433c065108a018c42bcc1f02a63042099c021002e04ca422c16702ca056c67c47958f2a05440328853108a056c0b38d5c90a7031c05c81f0908b01940318c3102ae30fa421c2e905e520de41b8e7f0a863a0241bc5450a8e3a423cac79510a212b43e784b300ce019431d862710a6231c4228837067a234c1708842906f21440338065118e2194170883690a7031c06482e88f9f01a403380651b160b0470b479590a2032406387b905d2019c03288c705c21e523c4c7cf0f111e663d78799067a1e8a3c7c78f058e1fc2428c6250c75213e28a855e908f0c6c70848459122135443a45ff8c3e17fc780421383ea1bcc37c86a70e42084c164857c90830074116406d8cda1bdc1b58345000e01b22cac5930b2a156241fc26d0ef1195e32b8224907b11ac0bc814890770bdc1b08344905307d440fc27b0449203e1fe880b9bf61c3a03ec04d00f9201e14682e8900b0c041d248019e0e08b23ffc05d038a1a123fec30f0c191fbe05c80b70602015c01847ed822a11b40a747e58656015429d47d583de1f523efc3e70b220c3c1d34473816a11ca3ecc4a3188e140c7938dda8fab1034282479f8f3e1f544798123140d1f5608f812512dd1e7e49a89c902422c023c4c7890f3e04943c847cf8faa1efc09187ce8fab048408f88148fa301940a4802501a51f2e2dd87c78c561932309c6130c6d1f0e287852a8f7b10c4261880308f11ea60e68d2e8f3b184431b47978a2e1aac61585968f1b0e841e243b58a6e14d402c8cde83b7169428788290b0d05ee2d185110b0d0306259863c805305ec0374015802a00a4688884e805300546f381db005218ec68780c3018218a4312881f107a0ba445782bf118d00a66f380151a1e031406180c1076a18f4313862510ae21141748851108e17742d58028876b00541da883d0e5b18a431d43b5802a076c4208d0f018202dc00c83b51b9e12cc41f879703e23cc42718ddc876b00543e38de70ffa343c0128019107604e4045808f076a1cb467d8c7919fa0af412f8d0105de33fa396c125101d0ed6045808d193620020edc7c70c7e12bc26e883a8053360415e8d6c802b076c3968de7002a0ed431e88570052201a1dac7bd095e13743ff40298b06343c06280c30182189c31288050bba0ba440585ab05c236041608e0e802b379c2548d0f0186030404780150faa00a43f2824b076a18f431282e90fde0b843e143b5816e009400c808f095e12d4099878d1e6204fc67e8165184900a625487d5016e024401480250032023c35588570fbe18f425784b50fa204cc3c687cb1e620ccc09f831b1a06059461340159bce12a468780c3018202343d484bf0322005431e862510ae0ba46a883b50496225c27588d8876b023c0468dad057a36ca00ac08d0116326404a80250032023c25784b50266200427f8d51002a372c43688670f3a092c09f8d48802b02dc00c8f31012200a4047808d0b061aac65580150666219c3ce813f07691ea625487ed0fb2092c42988570c7a12bc65587a890af02440478cac8f53343c0458025003212d40998cb7111e21e443487a9012a048409f8c7890a7228c6e784dd11011fb665b82dd1b421f6e31286508fb3379c68780c30182023c3e182e90c4a32dc31e84af09ba21e23e1ce01058235ba396c7c30e5a134c3f6472d996e22aa0edc7c303b623043968dcf099a22aa396c7c303b6230426a888683b7214c6f08de71a1e076c6e78ef5113e1f520edc1db0fb613543e841db90a637846f38d0f018a030c06080b7004a006466d889f1b7a07c409988010e5a064417488a10fb221e43d488571972076c09088a508360fec693489f811a36c44474853812202342638de110a618ea400c08d0116326468682c11a8e33da3ecc0c1016e009400c8801111e3bd46de81f102661f62449c3f70bd1214e3148625111e224c272889e876b022c04683b510d2214c2608c1d1a9e0ddc6a543b5876a328c1d88c9c876b0ed41db8d82857306d415c4de78186009c77d82349bc3343c06180c1004e023466d863b0c4e189411a82e9115e354446382e11b4206443f748c79afa0b0470548af918e228427388ae918f138c27588c69bbf12cc31f4ddd827e35740b38c309b6306446a8cd51058236c266dc63b103f02440468603099512a62548cda8f871f0c6e7881e9bb710a431684728f871f0c26e84d3196e21e26e9ce9d0c8d32ae048808f0d56022c0148019195536fe2d08652993332641608ca8995b18042ce4cab86660f12396ccab195a0b446df46d78e5a1b5a64dcdd3034a06ac64d4c478946311a6ecc4191eb136fe045808d1b7e32b26a3c1af1a8d)))) (q (q (ReplayFast.packedGroup 6 0x25f27d6c2b30c193e8e2608db6821b0434087860c9f43189c2af4495886e0e9a240cb1309122b9223ecfa108fa12542408b7a976b24b424e8ada96f3124c24e896896e32de45b884891769156e317855a9f432edc4ba848b16e911f64ab847d12f53e7e16389189f3708345274f9985fe0d627cbc50f0b0d3e4e1228f5304813e462b48bf69def13ac77b4f8b8b4a17ac3ce4ef7884a3bda6b9c5a31ae53dbe287820d055a3dba724cf8b099e39227c5cbbb09b62e8a7c4cf231a013e1e206840501a5391e1648e469f070b2c4944cab8ae62b9a28fc62f0c1a147c6554ea586223a927bccb0d09122b7a7bac31f089d11863c284609ee70b2c49d4dd385922d0a532c2c914c91d566e987549edf197c3938d1c8e8f0ab431187469edb1c043974f6b8a1a1d826a7cd4f1ecf143c2c44ac58a222b127b2c0691f2510ee017843a916b15a445a4f598a6a016410c4f57819e10527aac11502953c361c58f0c9e8f1d542f44f458c7618fc31484b69e87139c6c54f418e4215f279cc7330ea93cb628a85389e4f16942f44eb996ba135c5b64e2f842e14f26a3c4910926125c4a64aff9e4e3ae2247caff15ce2cb42478b0895ff2bfc6a38e2e95ff2b7c2498afe9e570d542ae4f2980c6019c1224f2587f20fec56c4f21890a2b7278fc3e71c113c6e28885a30b113c4e2bb856d167517662af855904561762779c29305e53b9625d844a9bcf10a46f34ddb9bb60f12771c27f04ad3b761928ecf86020e9a762c2cd193918e630184430c713aee163897e9d6b0f8c20d4ea5883e112a751c55f0ab63a461f483549d1f080410c4e8b861e14d2744c30107552ca64e684d916513a1e26c89d29d0b17f415b4e819cfa2f642698a2e9cfb133426c8a229ce318bc25d4e6581a23d5a4e3ce65138e134c58c4e65899a13644e24e5d9d4618da297c6d50e560adc728852e9cb713643f44e598a36085429b4e5789322b62729c62f0c193946188811d089d2ea659684d913a12e965d289ff09ae28ba5d2c4df09b22ea24fbcba509ae13644fb4ba5974a137c5134737857a1d1439b854a9c9f393c57884df138d393e26b84d9137d3936215805900aa113a725c4d315f936462d58e051e3636426b6cd6d04ad2ee66d383aa940b2ee426684d314092ee65dc84d9140539262688b969c5b13747164e47859624d26b6c51b1ad9391608e82b69c5b133c26a8a1a8c8b16ac30c86449bdf38b46f74e4388ba324a71fc7210df138f600e8f089c77139c3224e398ee61ce42a44e37966a15a459d4bc789b22f1a386c53d0a6e0ca43864e3389b22bfa717c49915b52f2626c8bc89c5b3e1c2fb4e278c0618ea70fc12311cd387626a89c69c370a942fa4e1388161412708c40b0a01383e20585ee9c170a9c14f80d29c1318943264e0787d616842fa47fd861a1ff2702c5110b56161a700c60309892e56197853a93eb27d45ca89ef09ae28125cac4d909be2e524fac4db09aa13744fa4dfb941e137c5cb4df7874e36061ef8d809beb0f7c1d34b7988fe124c5bc4df3860e0f941d34def87ce17726f5c3b907be112c216842b0759379e316860c9bc302fc1d64a998ade2a6232dc3df0a01184e0bd865b0c253776165893e9bb70eb41ef83c69b970244225844d06023f026d9c10b026136c603c85029b5b00b400f81369b570c3c1d64da7861e0c0429a46138ad6184a6d2c5770c6d068e0e781a29b43082c29d4d8f81f6106a6c5c6190b4e1912447c6270ab110d621a860c8e97223c3a54d8381d23d526c0c3e70be9336e66d81889ae70cf42a4458f8a2216ac2c74d6f8e8e1d142c64d6d83fa14ea6aec5a51d3d35462c585a51a9f1d043c186469a97169c6c84d49851617c26a3c48f09222b9a407c0e3101d21f62b2887c91471864451406d81c601b2698c0e919d5349e02f8daa9a230f3c6d3433b81c60cea053c3db014d343e07b8ed891430fac450488786e2221a686c5671ae534261418d8e9a0712ac68f416182c23dd23b4c0e70ed1337e07287668ecb0f5c3b2476387a61d8a3afc0610ebd036611c8cde807b00f406c480783a6201a673c0f519cd34062b288b499ff0a3c698475181ae1d42436c2891da11f8e252886c8fbb0a1c75247bb8106021c3f187bb0d161f7267ec05104410ea61d483a708560c042274cfb8a8e0cfa345c66b041a1a2a33ac085010e19d23a4c20d04cd1a2e345874899f312bc31e4cf7850208ca66fc04b1f051d6e11b875a86930bdc1a44cdb829a1a340c5465784ba3e8a19fc33f0cad32f602a813893e7133c26e84db13e532c64b584d311d52fc62b9856d0aee2fc2450c36b1809223e4478ee28e97223c639874b18e9223e450888e970715942b9857117152e065c28b83170132b621584c4995714840184ca385fe3aa264ec93f0592267a04bc0af0152069c04b4c9b84063bca64cc16701be01aa18ec04506ea14a418e4c3f8a460e7c2cb45d583f608d22e9c5d301a2175243ec50d116a169c43e4c3584de03a42f38eba985b014c04f4c1b9836056c684481f8a8e207a457c065115e0d941b58d82985707d441f4c27867a22ca612c5b30ab9307e40c833d104d30760e28c0f88ba0502602cc0506ee0df473c4c059cbe0e0c73240d9835e036404c4c03818e00840ce4129807a03640944a418a6a2366303844e918312f425d8429089d) (q (ReplayFast.packedGroup 6 0x21f607b807e90f727a42b98a3c90cb24cc49784e7127d218610182870459216e0888fde90a70ad40b181af11c5212e0a6814b0176093a423c3e5060e0d72419c54310521ad439f857a8427151410983469057127c1a38827801a004c3bc481b87ba16c2084c1090295206614782329023074c0a6465b8cb6130a3fac28f0ba91fa61e583fe8fa7181c26247cf90fa0af43d147b98a6a3f141dc8b948b6f36042db85968c273c3430947a5854a1acc2fb85f10a6e0f8c62847a39a963d3468047958592297a3bdc0591fad02360e4808d01f63cea3a5c0e91f691a0602d86808c7b0ec418e4459879a116441d449b811e0a1c069448787a60bec1a2420984b2095410485968193145c2cc4023804603243a58e5a88c316d42cc40c990a2032222dc4b31d850646064817d08b61e4401182cb105e1e5476184e30322206a22dc02305920b1c3da87951d86138c3d28191908e12da0bec819058e1e8a065c0e100dd0326230845b00460324164806700ca018c41984e70fea0b2c46387910fe2032c0c140c988c2116c0c88023059220cc27387f5106611ec273877b05961e443f8817d019220442bb882a8193032406382a51085118601184d90fa5116e22d889b08ae18ea22dc46108b60544429446188b60544444445b88b6008c72d819100461e5425984e70f9d116e24d80228323115c011806500c606440c3845b08c2121c24dc7b510b61e52243c4871835118631e889a88b70194031818708b61e8c24d8c1a88b70194031818700ce121460d885b0fd1064622d8191113a115c0118461090a121c46e80c10f71118622d806700ca11843f4ce210582365a230c84710f5116e41381918042005c09c88470322223426987d28323211c43d8795018e008c010845b114e1fa4785886508c211646e081911095118603288611b2d116e30d8023090a019c71080651b2e01a473d845b08c1218624188609113008400b8130908f10ac42344ad8b260e9a22bc4ad0592115a413c0230f9f135444444ad895a206401187cf09c6224440d47cf915a01a403387cf1c2e12b4456862b183e20423e7c62b104e01943e785470582366c32582bd1af922b601184ad103220cc27387cf004612b440c883309ce115c242806700c622bc4568c48915f183c032806308c2116c61888ad915a0dc440848ad8fea1dea230c7f51e060b042304457895a008c22b882f10321e5431284e710652086160846288af008c4108457095a1e54312887b1123180c423488386ca39b243dc023115a139c272888c90b71ee427387a2904312b442d80231042237444d84e70192031c03380650fea0ba4463486589ce1f3a42dc0230c4a18ac44d8861119e0cf43e786250c06138c453884798061312410c02300d2019c03287950c4e0b1c41088d310ca1ee444e833d090612cc70a82c11b11208630180c709ce13943d1888d096632cc40ac77d09891fd603380650f7f0afc15e8d68895b019c03280630c5212b43a5882f058e1fe43da84a703121eae17882448e970b2401184d90f7d12b631481538046054c22bc4d51105054e164802309aa2052099c139030d008e4108023059222f2065c2ef0489008e065806700c6216c22b802311221f8c6ac84ad0f56054c0ad81331829115e065806900ce01940318c231aca0dc46b5402390b6032c3ca87f500d2019c031845d08ae3854622815b0f5612cc0118e2d1166091470c856d054a22e2011c87b10b601a40338023002e22c4199884681970b0480f87f51f421eac0338063048a032c05c874b054a106a3a5c85b00d2018c01180170e9622bc25984ad066622447168c26a03f1fd40338063048a01a40328d8d1df60a9442d88b30ada22e27d0c2c7104138b628a806900ce3e8243ec61910f934c61388d30940b38b4502476784de1a143678766824f1ac4336806b000a0892036c15500da0dac34987530022000c0934107810a041a80ec04b1dfd174631585d10c9d406e3158650a033015c197501781f63d8a80ac1ef201d404e258844c8d33170434c50118732130a807c2e705ca034a806c4b11a3d1dee3bd879c8ac716643ee85628117022c04883c4a017023404884c8a013200c0b783bea00f0a3c2f850058c06181408d5003864a14d2800c3291c5d3ffe28c83230a693ff629e85370a320cba7fdc5530c192e5628b83b517293ae675c84d509b62d8a7fcc42b085e3c2a7fbc24b04c93fd657e84d115d53fce528849914b53fc602a82189fdf0c941e34fed864610b42274feb8b66166221ac62f08693fa63ee8fe6972b3f3c5ca4fd781223f5a7f3c55d0ab63a5a7f2c27f04b13cae2ad8f2a9fc709fc14285989fc3092c16a4f5781763d5a2eec5dd1f813f7e0e781489fbb016429a4fdb83fa096a7acc60903fe3d6260dcc1b02ca054c6174fd9839e04440a343f380560fca7ebc30100613f4e1808d8107492e563a785171f8a00740178b948013050400487249f973f2c557430d861a0e927e8c45d020d3f3e28b874f0b3a07f47e24fc18bee3f042f84fcd822a18327e5cad504962cfa7e2c59d0b72095279ac0531e693f0e0a281828bbb02f405f85dc9f830f8c20a48c3851e08ba248c4911292126c5b64491892e12444a648ad918622b4271889c9e0310942758f009f7f297c2b78a509f77185c31b4fb9926213ac497497d89c6) (ReplayFast.packedGroup 6 0x9746488c8f18fa13f42838a4c8c7b30f41aa80bf00f515ee0fd8239045d14a61ec8c92859b0714649404585ee40d41e6801508b2084c2948c8501d2179c166854519020a3c02283450af60f9c64683b10dda18f22bdc0f3188611de7218c78808b14a402282f70de61bbc31e8c8d0df619c437c8721206a1284600845904260f9c64285e708ee15ea250c0e300dd11de2a08c970a8a320414780670df619c47a48015079a018407482d3205e300407980d30366073437a826f190d0b3671e83468427116418e8c911c82322417b818101e640d41e68ee918fe3cec0228213190208ec03b801d118614fc796834714ba244437c82cd1e81116618e8c911c82322417b8181192e001c2f08c851dd240b218ec0f30942322417b845920723214025831d192e1784816431d9e7631fc64482f7066e11ec00a9035079a0a146498455068a1bcc377863d063a32341d783e70fbe310c29c847716ed128600a80f3206a018c1e68061009a40e400682fb191a40ec25083e7206e1514640828f01a606cc0e68c93190e13dc61a8d09190940de81a83cd206d40ee81a83cd192e150481d9037a06e0d2a81dc5e10a821be43908046a07340d41e684a1068a40de22a8c929a1303cc03182851a12310c643871b857e31e2250cf490e1e1bdc38d80f3206a0f34649845509ee1f4464286350942054403b823b19020af441dc2ef190d1f4607485e7080511660038c970bce40d4074845907ce324c646845507623af42434459800e325c2f3903501d20f3422c8f490e1e100c27b8c9288b30bdc0799035079a116441d834718f2114c2a281cb02ea1f441478c80a06b0dac1b3835f180240ce6488e41191140c614583e70b260e9c0178256a05f022464680871906001c2a28c971902164c64d4841908201ea816c54119123cec1b18d071c7b38fc2bd4db7847638f403d47638a820bec2c287631b6e1c1c22e84551e9231e46488d0706c60dc46448c0102f23ab2815c3691d2e322a44fc087113d40a60438089190632341ef8d2e9ab7012c07b8c951ab60db47988c9102f2408a6adcc950bc6012c2a383db1ab6039463e8ec7192218d42bf873b0de23cbc8144d5b992a178c13d8d5b0a8e0f6c7a486af20530d1c009881ea04f03a413d836b1845409664488b1877222c212cc0e5037609627f5c1f303f2320c144825685870b0c436c3dd192509662f1854304da00a4043800b1906089414486b504b21ba42c185ac805309b43bc8c2b03f231fc4368c828003150c7f58001001600a21e5c08907963ea2811c2c118f11d2e1628c78843b3254003c54106d2179407483cd000e0d1c7a4821c800f17940748369079a001c10ec70f0e95001e17b8c890026001c2f2827101d2408c14b854106d20f347ad86af0e7a01bc112857b18023204293804d043a31fc12e8c831936160c05387030e161d2a10ec2390439408e2a0836904e2179407483cd0d961b1c3688f490e061c4c1a585af0806139c6495021990a09c42f280e906d632541a18e698df219bc683800700dd1d2e3a584d70805356e36582989a8f05e4648836d192934461b88c948e9b09f41e8835506ae114c235853f1926324432181c70b5e344438e874c900f1ae464d8d65100d31be0ee80d298b30a9c2fb80f7048d25b64b68c5906d639a24b6c35f06ca31ba248c4911a8e127424c896c987b11a4233860c82db4084119415f82be30f40ad8d5a82bf05b40af50218baa091a405c0e310160ec280fc3cd09fa0d9c20147e9803e0d5a09cc05702710ec61d887e89fd709ec7d44fe3809a01ea463c3dd0ee11efe3df88c69353135426c89a89fbf045c0ce48699fc6215e2dc85f0908b2114434885698bb0dac1af8c5c9f6b0ed41964fb1895e18fa7d0c2f110cd3e362058f858bee3e0617885049e9b07b4179408b864a022a602c6050c1215625cac371180922064408b949e7731fc2948c889e2f3d241a34d658c5614746b24b51805e00b415949d7884a0e343a387450b0d236619288d910d527565a889d709aa27525a8c4d909ba2d4272ec43709851f0e72e87c2945f283c26a8a2e940f136426a8a069e1b0f1c1e183110716076a781c08f01221aaa767c4fb037607823a8cf810ea139ee1cd85969cdb0f9c2614e5b8926125c4944e2d9e4614aa710cfb300e138660f285029c2f15cc4ab4e15927a08344cb4dc1941e048c4e84da9828e368e01582349b37170c2f848a781d2229a6cbc2af1b03092c16c4d7d8a3a166267bc81919ee17c26b9c1c91f4d35a626580b508f135962e285589ab300747d84d45859224ca698c325089534562b68d729a03016c02e8061185133ee07085e7111132ee14a8f8e995f015c2254c5185c20ac416a4c498a3a3faa622c10b021e1312618c5b30351309e2a2882a98470f6c67d4c1f87c20d6a60dd00f0ca1305618c852a9807140407d8502834b300c0d581a51975300e65781af1b452e566458d23034e345252fc1af035636a251eca9b1f36298a46ec6a30d9905ae0ab816702d630ba469c02b1dd5233e0158130917b043409848b99a16351422e8d3c852b3e3414a48b3822a053a458c3df1d9d22be0ce889d80362272456c2b105ad21a60b181d7108a21a2453c2711e2e34c244ec02d0661226e6438c79058a3202448c02f005a0acc7c2488d8962140a444c26b0531))) (q (q (ReplayFast.packedGroup 6 0x21c13b80e90e7615e460044e98bc60a62063c0cf017603340638c01015209dc13e82711906321c64282030f52074c0e88c7d18f234ac64981551aee31fc01c806b0cce1a3c11a8753183a114c64581830aa20fc464485391e760df44a74107810a041c7db845300760fc464443cb84f60f241f083e50b5e324c6478c8d0706038c1e584e908051cfe2a083711c420d2a39dc1cd18fa231c6494579845233b223bc5790aaa11da2bcc453005e0d7423bce4319150de61018c8308a600bc13b8c9719261174645855506bb0fa41ae406d84ee325c1358c8503ee01b21a4c371016602a413482fb069214fc11a85d5005631fc01c806f0cce1bc41a2845308ee0db60e9814e869302a41a4836d19090d261b882fb01660d1c37d8671066e02a413580731906056c4038c78863b005418e8c83015209a407e8fa50eba0f8c1ef8c8b192e32342a0834918020db63ad8a4d18fd0d2611d8860863b09ac13b8c85192e03f41f18fa485ef03e462141df879a00e41c184a10ce21c4c07181df192e178420184d707fd077e1e680390706128433386f107ce32346498f9d090e115422e8c9118f214fc06780390706128433686a301c60a046d4815102ee31f40dd84fb03be137c40741998332137c1c842c381c6059c767424f8fba320a109cc8905ee40b203fc23b043a321200cc07f0032321c07982bf049d060606e8c7e808b011475740e9857e321a03fcc81030201fc64880e919163b2400f8e9108d6408a074c07f1922324c7208c890302320464a801501e6018c2a2836305ee0f641a386f91e923c74387889719060a2c22c8c790396310c80b83e7191e32341098c8501d2179c1d8407f8302320400a80f300c60c7464783e300fe1d2c641407f9902325403f8c8b0a8a060418e8c8f058632241bc801501e6018c2bc80cd0522321c1b682c5112e31e435a86fb0692114c0a6457987c61cec80b431d8302325400a80f300c60c7464583e90af2034c39dcc43039a226a2bcc18102eb3204148804680ff06041f4807f002a03cc22c8c7902ea310c7a98285048111661608c8085870b0c640418199020604161c36d009a3ef20c0cc951902325c2a1827b00fe3224419818119220de422c823d190a18d42bf873b1e5e1c0c15e8225190e3fac2c182c28303325c4198c89192a32042a1818116ce31fc79d845910520dd435a8c8f0e7e13fc2bc863311812d9e0c081ac9067322464a8c810a8601fc07985df0bc2178c6478c85047a31fc79d88290d6a1bec39f88331922060427f8c931d660f74645836305ee4082419c3790c6a15f222ccc7f1e7620ca03fcc8101e601fc1b6c1752045011e15e8c86808b007c03d401981e6006403d8019051a07340798063047208ec63f8c85192a005402380d319160db41f18c8f008a0c74819436d992e11642a085e3191e3b1c1ef8c931922323431a836d08aa121c71f857e80330a340e680630032012c0268c7f19122d9c11d8c85192a011c64582f7008a323c80b8c970bc640b25b3cc95051a0074117804d1912012c0238f3b1e5a322c1b18a74808f018c07981cd002a0a3406983e1191e0fa464b85e107ca323464983c905de32142f980e9008e32447208c890782359c1ba8b66808f18d41bf84f708061c3c39e8581008e149c29f857b1e760bfc026833306b2311c5be4f5f86fa3d3e1ab82ff19111d2e3d4828b190e310c3a54d83802a15142a18c8b1f2a325a127cc791faa05d4127474d992e17941e880e90a7e09a4068874d18f201740e182c519020a1c6418db90e4616bc3b8c64319251d361a8874c8d4f021c0fc883e867717946c1424d859a31e2108c41b191d07de04385551916018464a80d5017e02ec05e80b703ee300407b80f32082323c63e8c85079a179c135825d209e3d3a0fbc1f7041615546458c950a7e035405f803906e201bc1f686670cd219bc6468f5f06761a9c3678c8504d609741268211052e160c79d85e70602323c1dc83a6867703f4647833b079a0f446458555192d0cee07c8c7d01fa323c06a80bb007214fc043905319160cec229877104ee325c2a7855308ee30d60a781131f991dc602d87710e4a31e40da8c34a0a703e463e80d500b6021c2aa8c9704ee4146392904f8376324a826c0fd209740bc647406d81fa323c81782c1190202f40368c8b209608d2036c0f918fa03d460080fd191e0354721806ca09700bc05f8356a09305440aa8b77828e31e2377c45308ba1bba082c1c5038206ec63c8c7b18fa04145bb8c00a08f1bc4822cea10d72322c29f8d110695410e2c182568d23150c64a400f801e0892004c70f0e161a44004504180c603d4069503f89f6324a81ec1b904de1c927d9c371068e3ecc039503b810e09d437a503990da325a7d7c26d04e632147d78c82a06f3504817c3cf1925409e1838ea8a0430d1c683853f0a8a325c640823b1186007403b4f4186d2325271ecc7902f23242684c54519292dde81a8061190a03a401c806f0cce1bc45bb8c8104da409c64b83e7192632346d78487038a07042298c79186b33a463d4b77a06a3214074803900de199c3788b770a7e408464b83e719263234243845d08aa31e464881771b512dde7ce8c8d07ce087464b4a4d80720fb2377c14f18f11bb60fd8c7f19da18f600e802f040e081431e80f301ee03d464282031906) (ReplayFast.packedGroup 6 0xac0718c8f07be32346498c9505f613041b883470ec61bcc641870507df410c1cb43378fda075c6008c9707b614fc04283ee83af325c1ed8061066e021400c81d718fa321464a81b501ca1a1434ac6cf09d1148608a8113005608d43f68c97045a008401280c701a61484600807f01ee323a290c0250042031c06980d5022a044c01582350fda325c1ed853f022231ec04281f704ee0fbe688865c84ef070464941f7805609a42908277192e08d40fb8c79022604543f641f7804a09a401080c703ee09dc64b802b0a4208d42e380d3192a16cc1168801191604041f786951802056c403cc1d19251a5600c823b01ee01d463e8c85191e055c2f3836912a90fbe01282690042031c0fb8277192e00ac29082350b8e034c64a853f1002322c05980a90d2a1a4c37d866d063a0da42bc8c92863b323c6a080f718fa30040aa837100e509f6688807284ef200429080a904d200ac2d08271190a09dc6468c8b046a08b43ad853f03ae31fc6008a4d192909de1388c8504ee320c13e8c870b42200464581f70a4209a4012802b018e08d4116875b03ae31fc6008c951aca165418e8513200a323c15181df07dd200629088071002325a403c02b19fd200601282690042031c4008c8d07ca034c290802b04e23214151822c90030e2c0fb852104d200ac11a8cff035107de29081f7192e09dc13acc9b190507de2908269005608d40fb85cf04d200ac0638257190609d4153c2e9190d07de29082690042009401580c701a6095c641826b190a0a9c0fb87ff8eb631fa153c5d7054e08ba3f6c54f1ff514866408279190e09cc4698c8287ff09ec64b80c707c63eba1e5c54304f6089435a87130dd20f2a166c5210b4200bc01580c7059a31e40a787ed06a618bc7838f2a859b0f4407185210a7e1684017805d059a0b046408281040608a42ab88011906325404382770bc21a1439287230e1616b42c18585191a0f9469683a708620ebc81583fe8fbb031c64a80150fba0a8c7d247dd87d2077c64547a987a209f437a44fd803231f464884fd07d61a7464281bb0a0e0f3c07187a9100614fc2aa8c9519020dfc42e8c2a8f530fac1f48c8d0f5232042aa835705fe32241e08d6706e62d8a3d4c089079e038c02f826d185636bc29f870b06ae0bfc6448d6706e60ff234ec3e9018e0a1400a904088ef09b407281b703ea08943588f1d0e3a324c1e787ff09f6227c0448c83191a164c74b8ee708a612fc2774011990207d4645881f0d621ad434986fb0022324c22a845d1c7900461ed8547069a0d2c0088c9302a230746a38c7884230a147b141d7847615720e7c28d05e5039e063826904e2410464240e381c6039c23b4107803e3cc2063c0c71902011c0638107190107361628c86836717b420d410783a6408a063c0c7020e31f400c81cb0e763002083c0c7039a075c0838c010476055c63c81d305e5041e0b380c7839a06cc1088c8504763004083805b0f52321c649866d1eb61a8c34e8c7d01be078407482c309ea31e464781cf18f6021436685ed192e031c1ee86f48d9b033c05d841a8d3b072c38d4211842214e607280e108ef31f400c8c00820f1a7434781cd0366074c0e887dd18f234ac64581070282325c23b8cfe84231a7434781b30a721b2c3668f5b0d461ea4600801918fa078440382111915201e00c82930fba0bca108c4f5039a325434e8703100e14fc2aa8211192e041c63c81d3190e324c32183dd04e216ba403c0cf019a08d401783568a730a4c0e688070a72322c12381fb19fe32542748c968a73201c60087a91eb6016c34e868f036603343ee8c8704de14e42ea8c950a7e324c1ec86f5001a3eca29ccc010a7231fa403c69d0d1e07340668019047231f464a8c7f09d2325c4038c8304063a8464580610fba321c12b8593191a02241e9903c8fbb06cc0e981d118f234ac6078c928d3b07340d986670d3a1b1c3d48c01003208ec11c8c7d190a31fc07281e109ea1f7435c8c83100f09ac12e8f3e8fbb073464a823b190a006463e80e509d2325c066853f045215542a98c8b0422337c4448c871906074c0e882570b2a31e463d8c930b06323422e8fa28423033c05d85df0bce0842274c27109d11ea664a81cd0fba321411b8c7f00721ea464c807118fa0dc40e58c8b18f215540838c968fbb073406780cd01c20b4c0398f8f19120e141b88c7f1922322c2ea855507e2325c235810718f11ea6035807101c60df41b88c8f0e97322475b8c8a8a730384137824f9976097412741cd839a1ea460041e58c86246a0e6c1cd039631f40b381e5039a072c63e80df00b6324c0e98c87036602ec066806b0cde3d6c367822d10c207ec6418c7f0cae40ec64283dd079e0aac64b85ed191d0796066803918fe07ec11641cd8f5231e460081cd0a7231e20e6c15b019a08b463e81cd190e072463d820319060b4448181e514d213644d145399802037c0aa8539192e1d2c0fd8c7f007201ac333868f01d206cc0e884771a5605023d4c0bb019a21023a5c0cd04591cee0ad8c788af311741a5410781d207340e88c7d18f6324c083808502aa0d0c600410783a231ec6498085020e0d0e1ee823b192a321413885e301ca0d0c3ff410799260f740e88c7b010a06cc0678c0101be031c7e881071915031e0638c948a7302ec066822d10c208cc0fd8c8318fe)) (q (ReplayFast.packedGroup 6 0x307400180708257005429c8c8501c6323c06380df18fa03541778c87057a3204033812b0422325c649865303c9038629c80e08333031c06a80e3191e005429c8c850422325c3ae80d319160f7c04682fb191904ae00a8539190a038c64780a901aa031c033828104763e94108875d18020f7c64b8c9319163234321854105f6023437c87231036160c2c28c830406095a08cc6a918f504067858c7a811b0dc4683407f818e019c33786cf002a034c7d2828f190a325c29c84e880bb03f41084029851e0a440e68c80802704ac64585290026324a012c15b00e5004e0128c7b0232045c0958c8b002631e4015845d03323204014828d046a08b43f68c9700ba14e4642875b047631fc64a8c010072056c39f405d804a31ec014802b0332320414682350232045c3f6820f1906021c64b853f045a004c63c81c50256322c22e805d03ee04040108d170d0e01fc37d8c8f0ebe32340ab808d18f9083e3e38512837b127c413834c804b004c63c802508b105061408234804b004c63c8025051a03a2012cda3031a004c0958141037a323c0c68029051a083c0098c790256322c0808021004a031c1f19017192a034c63e831d01ee199c600868f02aa201a0dec231190a0634014828d041e004c63c81bd010a04ac645805d03ee0f3434286cf192a179c14c4231831a00a4146820f002631e40de80850256322c0fb802b0462323c784875b00fe08ec63f8c970fba3002118c18d0256004c0108025018e03f41088140841f04ac009865d0283401460285590c0e046a095c12b005300a4643412b825606646408555028208ac2ab80c70385075e1f08c8e838719341744141802631e422c81410256004c63c805d005615547848861045a325c64a8c8519060a342f18539190e070c6dc81b58d9e22220ccc013204505060098c7901d2050460083c900420094063819901a60a4481c419981ee412a0a0c01318f2056c05580b1079204ac29f801318f207dc080802d06aa114c0a08693024e32042aa903882eb321c6978c82825700b41ab801318f200ac068823508b100a638d80138052004c64b8115851e05d2009c0290026038664282811902029e141804680270454089802b002632040538c8b01c20cdc11840e1814e322c0098c8100520344016822b06ad029e0888c7b0052004c640828d190e0a1c64182d1014e14e404281f701c2300402d83db0d061b9c3b882e281c300a40098c81051a006477940138a72029c01480d1022231ec04281f7005a324c1ee801318020384645820f0a72227c6418289008d038629c8547185631fc10e8d5b191d004e053805f022231ec04281f70dea3d243428f1d018e03846458547103e004c002834d1e2a114c0a8814c81c3029c0888c7b010a07dc01480d1018e03840a2812b192a11ac1c28c90828b3ea4340853f01cb00ec7a740e1805a05141aa40a7822209dc63d4029822231ec13b80250042031c05380d301ca31f46a080e1192e0bdc64283d101aa154464381d71902044463d8085033200a2072c0e1192e21b40888c7b036a06640708c97004a008406380a701a603540eb8c8100be02140fb802b0d0a1c8c072889f05f106660cc8c8b014e00b410740e58c8203920ccc199191a038464b80250042031c05380d301aa154464381d71902017c0888c7b010a04540fb802d0a8e0f6c1538c7d036a1a1439186f30b0616c432082e88333038464b80250042031c05380d301aa075c640805f022231ec04281f700560f5c07286410332322c2a382a718fa06d4342889f0e460be664190430b610a9e06a80191a8240d46118c008333029c016835501ca19040708c9707ae009401080c7014e034c06a81d71902017c0888c7b010a07dc2298c9303821304341871d09e5038607080e5818e154415340e1804a008406380a701a603542a88c8703ae320402f811118f6021408a811303ee00b401586410c96183464981c101c232341ea8daf09821a0c34386c70e3a1c24279845301ca095c641889f0a7e175c2ef8ef905323212072c5830a3a0e5c1ae82fb191503862c886f2814f075c64080e1014e320c0fc83c9022231ec04281f701ca322c1f48c93192e0704348877881cb075c64080e1014e320c1e4805f022231ec04281f70202039464b83e7192632340e084c105f61a0c3438f330e120662072c3c9022231ec0fb8c930a8e070444f40e18aa2321c0eb8111022a038c32e8c8f07be132c0728c0101c2037c64281d985de31f2072cc7b01c6323c1ef8c8d192613041f08c970aba006463e80e5190a32040718c8f07c2322c2a38a1d151e076411e8981002231fa053c11118f609dc1e481d71902017c0888c7b010a07dc34286870e461c241f78c9705f20f941ef8c8b191e1d8c2c180a719291d8e015825685f3044463d808503ee0f240eb8c8100be1a1c38483ef0056095c64683c9010a07dc02f86870e12160c3a782f90982324a17cc3c9005a006c1cb839505f20ebc1988c8887df0f2401583e907ce322c6498c8d09820bec1f746f3898a0eb232ec021004a031c06a80e301a60f8c647455183ae0af4640452190da227a03fc3db00fe30041b5865d0a8232520ebc115022600ac11a81d719160cde2a885570c19075e08a8113005608d43f68c970a7e08b40888c7b03ee14840eb8c010de609dc19b46f387b6) (ReplayFast.packedGroup 6 0x3d42f080091d7e3f8c10940118022029c642801918fa324c1f08c8f09f600240578505152502be1f28c8d07c2323c05f8009192a3afc7f18f3b0782359c7968a80814f00441f28c8d0112006463e8c9303760f8464784fb192a178407183c9017e1684004829304e217cc3fb84011fc6359a008c015018e004464080a7190a03d47d240a78012004464086ed192632542f1801501ce002400c8c7d014e321c146822c814f0f743218cdf0b5e1c0c3634011992a0054073801918fa324c0dd80a7190e02bc64285390bc6004466f40af9926029c6438643003231f40dd83dd002a039c03180c701ea3eac6418897113e1ac435a80e30e3a1ba464785af1036177c2c2841b191a13d41859026814f0f7464a8015003231f40638259190a0a0c820401180be005403180130d961b1c3578419044a20a464681f318fe0c1c0258030801300540638009190a08ec64080af01c6323c00880a70eb900460048c85018e0054008829d208100466458009190a08f463f823b1902031c64a801500c602bc0718c8f00ba325c2a188290d6a1bec00983df191a324c6da875f08a631e40088148815f0024642823b190203d464a8015003231f40318013018e045482083c902f202bc1ff827b04f209cc6478c97190e320c34e83371b06322c6468c9306d20bec27d83470dee1c7437784f109de1904260851318f505e664a8015018e0024642811520820f2411d8c81003231f40318179192e017434e8c8f1916324c1b48545037620aa0bccc95002a031c0048c85022a41041e4823b1902017c11e8c7f003231f42a188290d5e05e482786f482f3325464085430b42022419a8c8d07ca157208ac009190a08ec6408c95003231f41348285050609fc64b8c871906150c0dc85208013325400a8063018e14e40048c8f01ee05e41f080d304d2045464b81cf0472320402f8543067613a464986cb0d9e0f7435784270d09073e08a8c97002a018c0048c8f01ee031c0bc83e101a60a4c00c8c7f041e073c640420f992a178c1348539003231f42a181f5044a3b84357825d0d96320c66f8289190d045600a80630012323c07b80c702f20f8408a80d282f3002464780f70a72005400c8c7d00c6031c645820f02f2325c1f180d3051e0a2c1488c811906321c04381f9037214a441f417982f2322c0048c8f192a006463e85e304e208441098ead02a2324c0dd80ad11ba0d12108c009191e08e46ad8c8082f300246478c8b041e13d40bc420f81ee325400a8063018e15142a08c81192e0a3c7b14179991605e463c8009191e03dc00a8063018e14a4107808701120cd46418c8d07be034c24d828b0ab9083e00c8c7d041e321c137806101ee14e464a903d0d8e02b427485df1d6a325a107c06101ee14e464a8015003231f403180c7205203ac64b85e304e20f6c05690510d8d05e6149801905e600246478459018e018c07b9029002a006463e828d01a6324c1f18343192d002600c8c7d001232040bc8c79036e055c64a85e70a72006463e831d03c21a94367888919be084464141798026031c0a3831d003231f40048c81047231fc64a85e70a7205440bc8c9106fe18d41078c8b203e1c3c38886db0e7a1b3c1678581041a0a6a107cc9519220dfc1f5801918fa324c28383cf037613f442e885902b3229c64b4009992a179c00c8c7d0026031c136800918f20c740058c8b015a1b44389883d19220dfc11840ad8a720a62005c26d079a0da42a287d10e1e3d243578718801309b429c8c95003231f40db800919160f341b48c2680130c7400c8c7d036e09b402f8c950bce14e4004902f1e31002600c8c7d036e09b402f8539192a0224056800b191a0c1c1f2820f19220dfc0ac87d10e1e0024357845309da0892107c089191a0f94183808518f6021c641801918fa005403180131d2e200c76b84670a7e40741628c7f190e11dc10743458a72078219dc019209e31f219bc3e7050a410218ec019207e31f217cc3cd06be1afa17bc01918fa0f346498f4109f607da0f2cc8b190209b407183c9043a325c1f38c8d19263d040f28d091055079600980c70376071463e8c790032079460084870df619c403982e382a2051a101c1bb18f904161498c9707ce32346498f4105f6022403080e30792004c06381fb040631fc641826b020a1bd47a486ef0689041606880c702090b4664285e70a720fa41f28c97191a08d40fd820318fe34fc64142c38706016c044827107920cec3408d6700660bfc76942a799260f3c0718dbb18fe00e415383e907ca325c6468c9507061784037880b0ce2322438982ff080613dc648835908ce11a47838234854f005413bc0c71f4a087e07c8c7d02ce087a118c7691925087e64a80fd191e03e463e80d5070601cc33686a30586324a108c2031dd6321a0aec5390026031c7ad807302a2051c0ae41f78fa232520ccc36f06f61d2a095ceb7191102ae28b853a8153019406f8c7d0a7232140718c8f015602a406a80c7002a0384108875d0332325c6458c930df215041b88f1d0e4207940958c910c6a1cfc2be8033000a00e4293822518fe32040fd8237043d04ae06f8c7d02ee04aa0f2c013018e114c22a814902ee32420e6cc930e7631e400a8539190a038c64780c701c21d746458371015607340cc857900ce151464041cd86e21bdc37d86930ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1478c970082323c037821d191501be003828f192e002c0208c8f0bca0a1c64182690a720a4c0048c01192a17cc1c18a7b00de08ac63f880300f501be01c825d052a01ba020c007050e320c1478c97001614e40048c01192a178c03f8c7f008201c42c185850d9632347ad88b105a6322203fc00b000e0a3c64b8c950bc6002460082871906019c00981fb00f602343bd8c8906fa01fc53d8c49100629dc2a08c8a811b0024600828f192e14e41158803191613a41b886cf1cd101fe0048c010a7222c464482d3036a19ba03dc1fb001600246008007050e320c1478c9701a2030c0338013191a161403f82d31912016401882ff060a322c2cf83710a8229e41158b8680c3017c62488b0800f001c0308c8a800f001c6478067018e0f8400a80d280c300246008d1100c101de13884ff0532177c2d18413075e0e4a030c007191e019c64a800b0a72002460080c7002a034c1f18c970d2a39a2003c06700160a4c0638c95002a034c03082d11916001c082823480c300246008c950706002c2f383eb0a720a4c00980c700ee322c2aa83e506a6325c2f98c93191a29ec114814f00c20b0a03bc53f001230040058007192e0f9c2e38c8d1f3a1be43678cfb04e901c613580a6801732140058c9480c3071463c405f8772105a025c1c1020101168248c7c80230e0427b82fd0941002e0048c01018e0054005853f0022320403382771b7631fc0228c8b0a82325c02e804a808b0a040048c01054e075a008c00b002a031c2a18545192e322c1428f648017002c0338c8100ca408a005c00b192e00540638045190200447d580d3190603841418087112e321c357886d1a4e324a022c0450016325c00a80091802004c0638fa500c2322c1b88077191e0f7c64682fb011a1bec338875b18fe00e402f807105c6073203bc0e300be1ffa030c3c90502005400980c70eba0f941a78353191e324c646806100660b347694061811200246008281002a031c3ae8c8f07061784071805b094219bc3388f5b0e421c4c2bf8769080618cc63e84f509ee324425d817718f207143d4883a808b00540048c01018e01146408277050236ec63f806100be322c3ae82a7191d01860048c01018e073405481511b51017e0048c0100720fb464683df0097077c64740458016325c00a80091802031c13d80111f56034c64180e1112e3cbc333804519160f6c00c4045801230047af800918020394037401184f600540048c01018e03441e480110032322c3ae8c8f0bc20f2c0fc8c831aee07d463f401986e20cfa008c0091802004c06381cd05c602a2005c015018e0a1406980c7002a0174647800918020f9c64683e919163e7437d86711e92022464983c90706038c0058c8100de002460080390ffd002e0048c010026031c6938073190e41240ec4009809614fc005800900be3212004c04b0a7e01146458009192a00440578c8e8023002c025853f008a322c0088c97192a005403180c7079a0da42f3807b051e034c1f382f7191a1c3c17d8f168017012c0088c97001632042a9854f192a03d464280f7191e01146458369079a14fc063801918f20c743e8870f1e920d2c2298c348033002c6408c9501ea321407b8c8f008a322c1b483cd01aa012c29f8061003231f40318013036e01dc3e8870f0e163d241a382f90696003417d8c890e4a323402683791fad01de07b831d191d002e0228c8b00163252025c045191632540258c8100ee002e07a80f7190a323c18e800a80ef01146458c95009632042a28011192e005400c8c7d00c6031c03b807b190a017419b8c8f191a0f341b482fb19260d1c75e876880f732040228011192e005403180c700f6034c1f181e5191d01ee64a8045191615140088c97003231f414582911906321c44b8edf19bd01de0228c8b192a012c64085450022325c00a801900c6031c02f8c850bce323c1f180d305220bca02fc0451916004464b8009192a005400c8c7d00c6031c02e8337191e323407183cd06d20bec6498347037613ec37b8f490d461c3c0f083fd02a2359c02680768097004464b8009103101160088c9700120114025807b18fe017c640863d1185017e64a8011192e1a74642804501ee323c2f3805e80f7012c64a8011192e1a74642804501ee323c2f380bd0af6320402fc26d00be1c4436780ac80bf012c64a8011192e1a74642804501ee323c2f3853907d201ec1ab404b992a004464b869d190a011407b8c8f0bce14e400a8063002614fc2aa8c8104da017c36586d10d5e1c4c11281f303ea31fc025803100f70bfc1838c89191a0dd41d8405f8022325c34e8c85192a1554640826d008a03dc64785e7015901160088c970d3a32141f48009002a006463e8063018e034c134828f05160a446408c83190e07e4022853f044a1abc36586570301011600c8c7d0022325c1488c8703720a2c64180870d3a321464a828f1902017c13485390012011464785e719be1b1c81787248023002464a80110a7e150c2a08c811916037463f857b017a01ea06ecc95002215046458543190214fc00480dd017a18f411740dd992a0024008853f0a82322c2a1807b1901029e12e829680f701ec67787e8808b03dc0224011814e323c64a801119160024057ceb119120d8c0048eb101ee325406e8f3b14ea3cb453b40a78022322c64a8007190a) (q (ReplayFast.packedGroup 6 0xe0018bf100f615d42b78bee80f72fc45f9852717e23e4203bc02f04aa096c1458c3e80e70e840cb407182fe343a037c30f075501b62da864e80d70a7c6cd40618b720c5a02dc327089d012e26e89e2808f00b400f8130808b0114501811f15f901160908123138900160028cd9198a097466a4041948e047c5a0403b9d56140201cc96d06ee318a019c16b02bd00a621586111966113c23d83110f850096157820d1b2e092c3a481ab056d00662148d30802717f4285832510d6113c1058e448023092c628400f87421672006c09f017a03c47778256801728bc26e8bc680130efc7a583c4800f0a446c24005800a38a41308df0800b098c12f8dec80072e046868b83172100060038c7901d20064640800718f2000c00080050eb631fc0368c8305462182002c0191902001c63c80091802002c63e8155000602cc00080d5190a03fc138826b000a325c6418c8b192a1ae41a4853f0aa632340b885952049002e001800101f232141358c8304e2325c1368c810166001c63c800918020014645800b0cce390c823400b800235040048c0101f232140028c8b06d6001c63c80d500490016001826b190609c464b826d1d423202001c001001640dc0058009000a323463e85291916001c63c8c010022320400186670d1e3cbc74b880308a614fc0078752800b0f54649400398fa0044640800718f200246008155001a000407f800b0a52322c06a806b000a000c6448eb7194614fc22981270d261d4a008c00b0a52322c0088c7f03f633fc81c4011800e31e40048c0102aa0034642800101aa093a006c00b209a0002005c00718f20024600815b0052002c00c8c8100260044642800101aa0024600805b1e2a00cc01d8039001a3222009c013010a0462014c0070499006600390228023001c63c800101f231f40db80fd191e035405f80091802016c3928f150cce000c01d80731a2e32241b5845307e2322a006cc7f03f6000405e80b9016e00246008013046a14fc0188fd705fe32346458777192900160048c010076000406a80091802004c063800500d63504022400b990e1c6c003c0010012300410f800b001a322c2358c91190a001c640826d0012300400080d500320e046478d41002231f40cc86a302d214fc0934019801600346458c9308d632440048c01190a0574350870f0022323c1e784f703ed0046005800d1916324c2358c91190a0024600800101f631f40b481bb09f20d12006c0110cce32140038c8104da002c2298d09001900460048c010002035400980c7028e054413e40078026031c0038146801b00346494007990a002c00080d5017a02e405b80091802004c00c8c8b08d611b42378c911e0e324c11a8cff06a2325c0188c9507ba00cc2f18011000d00660a8800101aa002460080190cce09f200cc6f10016321422980091802324c1ec801904e209ac64b9045190500660048001017a003429f816c801b0f64378800101aa0024600805b06960d341b5800d1a82080c39240079a82062a000c0071902408c000800b8026031c0a74001808209340008c8f00520064645800b001230042358c9119260e0427b815d0e1e07da020c001191e00a400c8c8b00d2002c0038c8104da00246008539018e0104641804b191200ec1bb8681011232341f28d2f008d012e00c8c8b05fe0104641808f0002323c00c8c8b00d2002c063804b06ae34bc0698355190e0a2c3a6404b8012300402d800b0a72001c640826d0032322c1f28c8d192636bc3638001191e0fa46758c968083000464780290032322c0058007190209b40048c010a72016c043889f0dea14fc7ad800519120bfc0b98158800b00ec1bb84a0800300a400c8c8b00d2002c0038c8104da0024600853900b6031c1f08001192a0054069828b1906021c00286f5113e3d6c29f82d3025500160008019191601a41f080c7002a034c14880408003006464580091802002c29c800500c214fc75b8c89007600043838f5b00e201aa000c01919160f84030853f06ae0bd40008c8d192e031c0348005008234bc64180130eca12fc0258c9280c300046468c970032322c1f080c700d200140208d2f190616140038c8103f200a4005826d0026225c35686b51e6e1c1437482510b5a177c20b83af072a12fc0ca8100800b000464680890032322c1f0802900d2002c0038c8104da14e40638061113e00140ba40618016001c640826d0a72000464680890012300402d80290d0e1c2464b84190d8e006464583e1028a14fc75b8357183e066464482f5192200ec2358f1518f2055403b8c7c800b00a40058007190209b40048c010a72016c00980c70ef200141628f1505c631e2020cc87038e324a000c0070032322c0058c970082321c0148c8104da002460085391d2e0b1463c846b1922324c0e38c95070a0002020c01919160c1c1f0802900d20024600800b000e320429c80c71a5e320c75488030a7e018444b86a719123cbc01d866701960dec648846b049900a60208c790032322c03480c710da325c64983cf07aa323c64680291e7901060038c8119260f3c1ee8c8f192e005407580468033004c0638019016201040378453029d01c600980c702a204f45bb4019800e320468480091802002c136853900323252037c5290016001c640826d0a7234240de4041800e408c64040078016) (ReplayFast.packedGroup 6 0x403c60d86530c062adc2d084c50e3e06346e88b8e866713545bf430b86162dcc13f830500ca012c19880170562217c3ea80af171201a428684051836403c3018653156a131438f85a1031a37445c6433189aa2df2185c30b063b0c3c18bc4dd09aa2792187cb6d09b2277a186c3a102090c2e00b83050ae2012c13f8cb70faa02bc03484050616306c80787570eb2180c307862d0ca61d0c3b7871f0986168431b838b1f2e2dc2034c50500d21402185c0170faa0fac20285e9201e36fa13fc30704fe2d72183c4dd09b62772182cb6f05ef13744f340af802e18ac0578c1a80cb01945a388390096136c5a282f705ff005c31287db0faa0b9c60d8f1f02290be63e58e111c2601a60f6806880cb01945a542f789aa2d2217ac2c91f050b8e74b85628097012c5b584d313bd012e267804a85a70b2456d42cf805610ea15cc6030d360c320fbc4df09a62d820c8c2c915b105f61d0867f098d056e312842b1c121f6c65686bb0b22079430640b98c4a12bc05c4137802e0ce205cc017196e001c3264069897218b409d8fd90f79019e2e287c680cb0b24563406387421c7c26384390339008e18f844a804336942bb8d611125005e011801702fa019425487e31e89005e00b802300ca0b3c0ad401788a6008c0328021002e064409b81f70f120ae43c780b900d2019c03187aa80d30194313802300d2219c3d787990f6215b469e42b98c7601920fbc85509ba1f22011c06505c636f401141678a2234520adc63f00c9055e61981671abd01960fb8017004201940988fa102ae019417c4157905e019416387b482a7055c15c413382b6055c620406580ca04cc17a815283ef3ca43fc82c90fe104ce45282f680cb019409982d303ee008a17ec64b05e50be6164879085ef019403181ed03050bd601184a703ed0b8e25a82d2817302e4033863f054a12d47c942d380ca018c0f68188827b047409e42d18a1a0cf429587e111450b3e25787e303210b3615f82bd1ad50a061408e0c858b168c2f442c390f2181c38f42b3859226f2012c7270e621b7436286d900490a9e53e8a9b0ad22a720dec1bd18e6220c73c41bd914206f4633429f864a29020bbc10d088e05da14dc51b03f614da14cc6971f2d0a5e5038bbf09ba289a14ac09500010a3674c844e845b0a3c116428b887210dc01842398a2e08e407f4287888e3b32003c6510a06001c2804139997a04e429d421d843a27f426c8ba6850b0f9c25642839cde38c42c28e6685030b046bf427f89be136c4ef427d89be256a13dcdfb09ba136c4ff4279906e3892095caaf058e2492093c12b024d09de043808319a109d620585f7078603bc139c3c3185a0efa138c4cf144509be136850d1e4509ae13589fe84db15a42868c1484d7134451141a9874206a2134cd310c0e21aa130c483084a138c2ff41478ad20cf430f87270e5e1ccc38081471c0e3a4a12ec5a10381096e2698b1e84b318b417f8d4d06ad09462698a58849f24b426e88e2849b238c11dc4d3126104ce00b802100c604ca11cc5c90351035e06b8d9c808b01144b58125126108c62698b22844b08946e08121023e2c22112c97511f6049449e41df8946077c623421f96b613644ed40418082267210ec4d709be28b2109cbc91421084626e8e1c80fb1adc03e887d078d083e20585f684071db436f88ac81d306ec04dc0e9013507e6218813b0c5a11ca094c103025107de22b847481d310c4074813a83eb1ae411a828f019107ce3ef84c283cb07447ef41e18f7a02d409d41df9b6204ea0eec4311eee04ec31686bb016a11e43de85c51be507662da8f7683af1094275845e839f0b8432441cd85922b7a0e3c4df14350716096812f0061001e07d80068233186408c41c18c3638ea0dec36918b906ee1ce8e5c83730f4c43a412381fa048a0dbc0f51b6d06d60bf8ed8836718b40ee41a18c363bda076c0ed08f906661648f9e832f15d454c418185fe0c2422741799d2e328c1e1417780aa3bfa02bc131026a015c65f417583c60bca0b8c05306020eec198405f87be017a01cc03912da0dbc1b3836118ad00e601c817106f60dcc63041719cbe0e0462940398072398203dc6010c1201ea0b4cf6d1d29057e0c684c882b30564594415d91661a34226415982ba2cfc0ac815e82bb05740b4416b808e0cc20b4c9cd09ba134c2808b1d02d22c120acd00d02b105a665f88b10d75057e1658938800f0f8c00340e581ca112a0aec4af02b32c1426e89cc82ab10b40238f7482930c9433041478a1a15a42a44039807239d20a2cc03082e140209ec52d0dae0372095c12b17ee16ac5fd412b8b4a169c5fa412797f22ffc2d18bfc82470f8c0d941198a2216ac2a541158086131a082c5c50351040608982b281ff16742cb828b0bb503e63aa85e881db03b42448b7881db03b4246849716d103b64a4847f129502a622480a881d713fc7ae40e9816a11c2073c3f3197903962808aff0a05038e28a8e5281c3015c2248eed026d037615782b681ab0a3411a40cb89b226d2063c2b10ec1030e10687290da63a14296400f801e181c60440b388561c7a006c517001e02ac3c681fd00a20032058d00f062902be31585cf0c9902b626181a08153015c6d68332814f03b4051409387be0e92047c24b1e350236244833d1c723c1203fc5891b9a0b5203dc09306b1))) (q (q (ReplayFast.packedGroup 6 0x1df465641e58c160794262449f9fca090224dc2ff0a09125e5e184d91415125650084d3176511e623c8be2890f134c26f8b9e88fb261c26c88f288f3136451a447793b213645ac447582960424217844c83a7336c0e9818888e7136c474447189a62e4a237c46f09aa1374514446f9782136450441c387c6070a22fc2c9139d115622a8a0d09b22f1222ac4d509ba28b20b6c16d048910661528247048a401c2ea438189b2135c4d3430f861e0e0416489c08703137c1648aea861f137426d82c9137d0bd622f89a915090b4e158838084233d5c187401785920b4c20c82d30592005c571856715c208441f782f485a7084400b82c90ade272c169856f09be2bd2169c56f0aea2cc41f7846e8423084417141f38c0207ca108c2c90ade0844169801708aa2c0c152820f09b62bd2108c211063911be1658936842315bc00b82c904222c0a201c06b04690b4e00b82c91f7d005e00b82e2843b08744fe84d11441087626f84d3174107960f28650802f005c2bb821d05a640341dd440195ee137c4e743bb85923dca10ec01707760b4c28a90030aee08721bac159155a2b4c0088b4285d32e544438c5306ea31820e2c1c51b3d005e17483bb0d660b4c33085152006005c20185bd1dba403435d840088d7092c04a8cd288030b242008469937e13444e2440185920b2c26f892a86a70b241658900802f19847ff86b3002a14543178017188d0d161648e4e85d30eec35982d30cc211a4169866106561acc00a87cb08520ba41528f5907e60d12174c515200617dc7ab8661065618bc20083530b7e0ba41ec44018d66145462784010ab511a620185bd1dba1aec1e0c2c9138d0eee2ba82d30776403472343bb8aea0b244e484d907810eae258839c85a70eac16983ab077615dc1648b0688cf0c543ea83328757119c16483aa88cf0eec2bb82c909ba273a22fc4dd09aa26aa229c4dd09aa28c2201c5f10eb60f6e2f78ca30ab90eee1dd86610f961acc1ed8403054a17dc4588453140a083c1648ff488a71acc72c866100b2005414584c28807082c5458a871496299c30882e10022092c37186e50d861e1c1328647052616842f843db8776198422f82a50bee22c41ed820f1896130c4f943db8776198422f82a50bee22c462785bf0b7a0f6c30184c314090f6e00a83bb0cc21acc4588e5900b21454448845308060f6c502828b0336132222fc3bb0d661454787845f1f1a100a22fc2c909aa296a115c0bd04563e4a1ddc45d05920eec26e89c888bb18cc2ba82b283e7181c0f9864c87b700541ed4457842238cc4e0445588ae115222cc42f088d115e2bb856b15c5115659c856f15c9114e00a86b3088f396410b8030887707842194437880a1412155c0cd01760aaa219c1c52025109e0f385048837134c26f8b9c88332b6426f89bc880714d433e853687fb18241fe42a18a2e1ee2117c22f11860a842f84401853608621ffc3210a690be629e832105f10ff67ac853687e30f942fb43ef802a0fb67ff8325053e14d428d81c487d3129c00c43e5881e101c06943e1882217da1eece0f081637bc13a43db868e034c20785f6869700bc12a4197832e0d2c0cb8a74841308242cd43d9882a3d7407e82f287ab07b428243d189623dc21e7c1831fc6113a1e6c27f0bed0f0e63588af19590d4e2de83530ab10126024844e85130f24144431f87861134225831f03890f0e21681e1038a0c9c228409d8786130c04e828a8797137c2688a02879332bc22643c195be15d459243bb95b615d458043b185ba01fa1bcc433068907de0fb837913c50dce5b284df13d50ace17189ed06e60acc4f684dd16e90b8e16482e305920b2c1d8900d12510ec61648adb075713744de40e58852311c25180e4873b07b43ba43978496353a1cac2e10dba22b40c68cac870b21847f3437d8b4a3e5a032c85100c907360e88cac80cb0734032837d16fd0e0e1548efc80cb073403282b395ce0b1c8068956839b0e0c15984d90399057e1c5815e87070194164900d1f050e061258d6e86ff0d9c179437d89b227b2171c9bd09b22b7a082c5c50a3a041431582e286f710a41a24007800e193202bccb3188a015a1bcc4d113b90dce26c8b7e86e3092c32a436f839605321b4c2ef0ca10d9e00a833286c7175c329436195ce24a42468adc86bb12345af4355895e3b0a1a8c2430cf609021a7c2430482013433d434d8242387a1a5c56714ed0d261548348816306cc05843498616194a0bbc0ef0145005e00b8176851b005c146428b802e0a2a003c017000d071600b81c4868f005c7054345802e147a030c01700c102c600b80b08687005c79e433f802e1dea02ec01700b90cee00b8c6e8673005c35e4337802e306a199c017201d0c5e00b9014861f005c80b430b802e1a6217fc0171f0d0be600b870c8513005c6e5427f802e3be2069c01701a500c600b803083c3005c74c4121824a0484494406590a20192039c4c5092a131a032c065009609fc03989df05f213645b640738096019413f82f9062d01b62da83a100e621e41048601051201b2034c62d03c10196025806500d20c2c17f830e8617012c0348065062e0bfe65b82fe860f143430f8f88860b137447340699d7201943128e9b060e25241638ada80cb0194025830504fe0c2c5ba8333002e0ac443187d5015e2e2c034850d080a) (ReplayFast.packedGroup 6 0x17121a4c40b1c26371c0f382ef0691132e25884ca84ff102c2138dd5070617d4139839904fd18161d082748bff2b4c1ca825a843b079c10e4025804a34722fec05518be04c215cc6070571138e21581f309c50c3e1648a5286070b241878e4e84fb0c0c13e88ea8be7396c5da45e785922972187c30f201a10b22f2c2dd05263d32216c2c905960f2649584df11c50c5e10680951989055e152801502ae0bcc2e0801506ce0c5c34f416b889a0f240b5844a804710b4011409d816e027211cc0d104710f0e656877d078513f627e8df48bc7380432645e184962b3a2edc5a71125174626c89c88a4703dc7e0451f96a21ff215cc2b90b2d13a635d8cb3197e0c04250448d8646112a239c10d0271117e62c8fc087670ecc24e848d13c10d76239849d06b9106e0c685c685b30ac416c417b82f60c3a1d4c4d9164d0e1e1648a5a87030b247f9417b82f60e040bd900d06a5094612889a086e70b24530415783ce055a10ec1ef00c105ee187817b0d661e94152806b1cb2148a0e3cb2b09322b920bdc17b0cf20dcc10e817b08f619e41b981c7196632fc19184a086e711ec234842b0cb632fc76e86ba843b0b2472b8af082f70d142e6817b06e608741c3876b07522ec41ca8b4c875305ec26f845e870f1e746e9437382f619e42e686b307521f6430b819106e61c5439a82c916722c7c5898ae50a22109419e84e886e706443ec861705922ce458f8b130a2210940638ad283230b240ac417b8d66106c2e6867908d203940c8817b062232fc63584b1008e12820c8c0e506e606441c382c915e90e1e2d1808d05922bb21b9c159058e40344b1417b9f761dcc33286ff0eda1d0c30b84df070e0dcc0bd89e8870f00841fb851f070e28ec19e8a1688d30b24234441b8d661f6433c83a90c2e106a1d4c0cd085613140ce86bb0b7e00b41d48df507ce1414243c2ed0ca5106e0fb85d1090e106c25685a30119174626f84d1004228742d18a1e8b9f0b2459745718c663b146ee41cb9ef21264790418b8ea2035a0a7c18b030e072c0a740f39fc603cc0c240ff874221e407f857107c609ca2e6c679002d172e1f186528b9317342e580d28b8f0ac46c0456785ca1742260cca10c5a10c47bb86510522175c26083e71ad113864308d7c84d709ac26f856687030e0427045c5884a3daa238cc6908e116fe066877c8b7b2a5c26c89b08b630e843cb43638ce6005a066c0cd019e0b9c1b145af89b2237a2d6ca4309b22fa22cfc9b909b22b0a1a3c5b519720f941a3459b947213645f24599865214ea032c1bd00c9165651f84df1759164626183a7019e2052290c33d0a4113be5db8bcd067a2dd21fcc59d0b2e173476840d5846a035427742239d4e088c32741d1833e074432843f587ea0fe22c2cddb009e3d2c04f83bf017e36aa2c0c4c3079727cc1e5454b80c2166211bc2370be10b1630982c488a714342a5421388a6084a2bfc5b50c9915f649184d911c115ee124818d001d15e65e684dd147d0b0e2d082c28883200c22085968ab735ec60f85ee86af200c1ab802f0ab515ae75f856a87c33d4c75f83e08aeb3b640a0419b833613122a4c4cf09ba284a291c2350481148628685490fc214b21cfcbcf0a422d4a03bc52300ee0e7a2b8c0bd017e176a2adc5230ab509c61388bbb09a6283a0a0c2470282090a2b5c0751f8114fe29f85770aea26522b3c4d31745158e3138e708abf12dc39684bc86af0d5c0b9880301a208222aecc490a3a30c42d98fe88ab73f142cb455991e2135c47445579962137426788ee873f0e7c2ce45558496276a2a9ca9109a626c21c6c38d153d153e2a78c32886b30f42af41a5910219dc1b281a50002154c0d38d1286f310d41bc80308aa734841b28d2282a731d46cc8de519e6054c6e145519b2634cc61743858b6630c41c28c4887f325544a383f91299153e6ca83771b0d0fd61fa898d07ee257a2a6ce971af61d3a29fc99d0ae6265a1fac3f507f62592182c8df09ba242209bc5990b36024409b415783de0c2a099c13302ad0b0652184dd179d07c605e80cd03e10a0e2a6828306ca14fa14ccd990582388a01bc2991a3900d601b803500010ba61828948837b0ba40de454d98da31342c28c768a7f3a0c73985851c6914e619284128a532044328438d95060e34548452184962af2138c4dd04e1147e2d1866286370c6c2108e2c8a0f3b6c6c744ad9732134c4f8447188e2236220dc41b13f1071e26b84d1038d11c61928fed1bb6014404f80bf01e20eb477843cb879611c44f7446988d2137c25644fd805a067227dc23113a513e627c89c5099e270227cc4dd1c9513de4e984dd1615138653f84df13550e4627086eb0721023630a808c89e7142c6d044f18416099a277c28f0c9d13b604588d910d604b40978338892f125c26a84dd1455129e1708d4a8143129c050447f88fe124c2448afa88ff2b7423f8ada84b7096c4e74347868e17d2274c8210a99138e0f2860c811b144404644cb8a1e14ac752865e898f0b846ae447392ba12244a343b391da1224473434d87f60b120bdc17b07660b12090c121069a26f2181c4dd08e50a9e3168006832f065c153425984b23e620ebc61b03ad079630281e4850f0c0c14344c18c5a35321ffc51907fd02362b7808c82cf187c0b344ad89a62bba243c48713f5128635d83a7019e)) (q (ReplayFast.packedGroup 6 0x3e641ac8c1f005a052c2a843a7874e2b8c2b28ae0874f15cc2b68b30859b00744674281859a0a021a8c351155d0c5e10d89b11536293c531831715050d0e7cd8a9a867f172c7c040c381860aca198c2c9058e255a174c2c71209080648284b314dd030e180820106620cfc3bf82c70c7618043018efb12a20ba47d8894d09ae251c801894f0aca030c48f433f8662080431d86291df62144163895908ba25347d882e8866326f426c84dd15be3ec456d431d8b4e187474e87331a960af4229430195ca0c041648b9086030c044aa8ddf0c7e2dcc25a833086030b1c5724285850a2b72144c2e100fd0a1616482c716f6252c100c63f1bbe12d418e41ff8a3a30c474b888e83eb0b2453e41c9819e10fa0e2cf9f14c502467c2817307be0e9c28b86730cf22014180809108223ed4434842b195a0d0c0e4811701ca140c0e284af189218c2080c1ff0201071614281119aee17c2048c3a70ce619e41ef88050a2e3ed47ae8415085632b407b8117012207ec19f8289021604440fa81830ac502461d3867306020f7c28b8679100a3ed42158cad022e3b5c612841501fa03dc7ae85cf1eae05cc0488ce90c6205b43df8cad19d2071422484b3108a177448741c5995a10ac0e2828881230e9c33983df0a2e20147da8cad1eae02440e2c02b033902460b983a70a2e19cc33c83df100a3ed42158cad022e18a431783011dae105407e80f71eba173c048833f05120714085811108f605b442289051236246448189130ade0b843058e9e822f18341008117067d0e9e6fa88b11d1505ce7be8da7074e0f9c329416f82e605bc2f7425583fa09546bb88571fb508860fe82208bc311ec0a343858a3a0e1211cc6ab04723b421decc4702a20ef422784511eaa13fc42242cf859e08022eec91b09ce242a2e7c0bd0d91171653684d114e116fe26d8908820f0d6c1ac80bf020d011e0238358893f3f6c24f45b991b205ea2c4ce15124915c6015801b0441152e0288dda891b1374537443b896210ec0f0848c8a6312c41eb45219392134c58d44a389460062184c84706b20c2426145098f0a362a1dfc847183e0efa27dc4df1755132e28b80fe898f13745e544818ada176a162c6370ee61994162445d929625547a1895088b312ec1eb43bf9f320efa21fced10a95109e28b9002883b13b40bd44058856393474741678ada059a1ebc02304d2116469843c58a2e21e21d5c07b1f3214d21c8c5a708390df626e8b0886eb290c0928bce86a32af409289b8869f13744ba40cb81962aec26e89b683b713644d7418183b623fa023c04703010d364dc811f12490c6615285dd189d0c4e1cc811485c702fc1cd840504e5090e1068242854f263426c88f884db216c65642438ad214820b4c31902d209b2012c20d0049059e0b3834c827b082c09e41799d2e05e41e241679e72059a0fcc2ed0935076e1068900839713644774187816609320abcb2b020b13644e740cb89aa032a061c729018639442984049869e090c024835081e703cc0c340c7a0164044069409b845233f2038c42b202100de17382e506660cec30085b68053117401b82c9005201c404d80c708f6072c0fc89c6818f0b2c16487d9201a24bc24482e281370c0c23d802305c6122458b809b09f501c601b82c9005218cc038848f002a11ec153847e80e3076c58540378592185c1818071006e18dc3b68743138e10ac059815909860e2c32a85bf09b2178201bc0710606031c00a803705960b2408282e302b21f6427a843d0c2e0ebc31b87c30eda1dac18883130e520f5c1c884d3159a24c415884ca820b0b2418180c700e20b2c30b86370eda1a243ec81050b8a134c8068930818f01c416480290ae2274c26c900d0b9d00de18180710592185c00a80c7006e055c0ac850f0c6e1db44e387430856130c1c583990b0e16842c441578606031c01b82c900da271a063c071059200a4181857113a60eac26c85ce80e30b2422b837505920df40ac81570606005428786170c6e1f0c3b680e900e21d0c06387d5015e10fc552808f1605055e164830306ea115c01bc157006e0d4a1bec30306ea0b2434484f886eb0b2401484f684ff172473d41578816055c70d424d89620f446f586ba838f12c42844029859200a44e382cb0592071c014900d0499076e24982e2838f00a40b8c2c909f103a64e784dd160d00a601483030a4e03a4164827f02b2076c21584c307160dd423d8cbf1bd6071c0b88f0c84ff16e418141db8592115a074c02906060b2413f815901d2077c21584c307160dd423d8481197e0c440ed43758f3a1db43b5874306fa17fa074c37508f603a423f437582b219043ce876d00e21b7c263837484ff0b2418183a10d76328403882e108fe109a038c9bb09ba2b22014c30300520d4c31a803788160f52014c303054a09fc30282c902b2115c215802909860e2c62785f70b4237ac03880370416091a1d4c3a913951816152820f060509fe181827f0c0a18d61c382c90c2b13644d0427f86061904152827f0b730e8416486bb08ad109e1618e9e84ff0054205827f084e08742dc88428c2733342a38ce28c1739542a38e0c8bc3178455445bf9376092c4d9458987060ccc32943d7885631ac26287d5015e16fa1c8c7430a1e26ec4d989c30496031c21285890caa0f5c1c845c5937627144e589c30562) (ReplayFast.packedGroup 6 0x264405482e1128502a60208047058e21444c8890f1df6262405480e11316144449182891285038602382c7008218ec31489791df6262431f894d067a11ec301890f10a22644063898d1a9615b43c087830e2e19940eb85db12fe1c7c4af40c78c76180477d8041054a10642fb85b701ee117420a40a98b42169c627898c808f010431d863f0c5212dc02089331df6296c02384190c7618a4586813f0c022c9c31f8adf1096041c19e8d8d0ad22c948018045186d011e02089330c7618a4586813f0c7e11ec77d8b2710a22cbc5958acf094e1e0400587170342030c0238b19067a15b41368d8c812b00a4723404580823d5c29a814d01c23ab44228edb01d501060228041012a23ec31d862711ea02a4479850d11ce15a425488ed067a183c7d888eb0aae0c6c17a830905763632054c0a90082011404a88fb11ce18ec31388f5095223b419e860310a223f47d883ab0aae031c47c871f0b4e15b42e98e82818f09d41d083dc81530104022809511f63ec413e4045808202a47d8827d01523ec402080451f1a13744b94045815201040638fb1026a18ec30786270952039402284dd12e1039626e8968808b177c061856d10a20cf426e892112ee169c121896f075625047418d3d09a6174c1248044818f3ec4020824e8153010404a80a9132e137c4b381991876267449e82ad124a162407280c70fb225ec0848983084a0c1c0c38067128a266c70b8024821324943db8689128a1f544cd80af17060092063c925132e267c2698983128a255c161853f004a266a054c041012a137c4b38199187624f415680a9193a1edc17c801b1cb20ffc06380e5053e400c19281e1021613142c240e5808202541a740c78a2e1a248018983099e25d2054c945133a2494320861d05c2134c4c1829713363f847bf865881372464428891a812b0b240148e470c6601040cc88e30f26025417c8e59013608ec00d828b0d1240440cd87d5002e119c1b3814d018e0a0414786528137249c158891d08aa24ec3198c9d05c2134c49882970196056204ac3c900830b2c02080e5008212a413c84dd058e2c22024c35303890106165811f058e2abc165811f058e09e41be82cb023e0b1c58a813f14c6010413c809502922cd4024820f1682026c0958ae70ae608ac0848d7902ae097c7688d7481373d84122809b048d012608f82c705962c54054804102922cd409f8a6305460a945a0804908463d8404f83bd00360c9c573814b0ae6153a054c48b06c1012608f82c70596298c1528b410082052459a8b15027e04ac024847519563662024c11f058e0b2c53182a516820a8c59a8b15027e09e45738573021202a4685816502c606ac6198d5f1aa608f40db81e71ff20122054c0a9036a153c27f813282133f641b7810914be34640d38d2882570b2c08f82c7162a04fc5738573194a212c0848c0b02ca000204ac11f058e0b2c13c84df15f1010608f82c70596298c08f82cb058e2b9c16382cb023e2c5409f818704f2122c19e8225008e0a541318165012a01047898d8d1096319a04ac2a5083204ac10786b710962be404a8c9e852b061c58a833d044a011c0848d8d1b1238dc7898449168214f41f0841884c7061c58a833d04c634f420c8f131681089625c8225026a0d6469c4279858e0b2c4e841ad9d5a141208fcfb1026a3bec16381ad0186047c52889bd054a10641078aa30d6e0a5456c41ad858e3ec40d689c309ba2bea131c107109634120d6cfb11df60b1c09f826316060cf427c8efb1f622c0c09a863f06120bd46828d8d02ca058c2b48c291aae1e7c0d68e410a79098e1638efb04c60cf426e89ca84c7108409f8fb10c7e11ec31d860f058e180c42884630e2a1b7c26e89d309f213140c68f691375096e13c86430c1506661a981991279055e6b182631af103a6074840102ae00a45994157864a055c006825a82af158c0ab8325197e12c41dd456382ae0eec2a8c471064a12c409780230013376c04f8de10011125e30b8da4809f013c6d9446f88aa24ea007c24b001d115622a82a51201115622a8efb1f1a240420c845d01ee17da22ecefb0c7618fc20c86030abe3cc476c805a88ab3e3449e835300520a9449a90010bee103c79884550292002a22bc63b0c7e18043149003096d115620c835288a73ac414d43b794320cf44f6432d8a2216ac14442f59fb23d54262428984960ac414442d59cde33d41db8e8c853717dc75f8536821f04d4098810f089508b614d822c85870b0c12442978cf20e8411c40cb8496032a109c0290bcd032e2d282d500fe1b942fc87870cb1003e2878d4f0bf601fa005c00b08aa003c2d082f48017003c2d0800b042627d450285a70b4a11bc0d48496801f003c14b800b04260cb424b80cb13aa0e5e30e82e1072d0cb60058213140a27d44ea82498c3a0b84323877f0dbe31442bd8f68801f002c109861d140a27d406589d505c20cb4323877f0dbe31447b48011049206340078496865b27d4502800b042616841e284970b4a115417acc4f05e9002e22b82c910a2002a17cc3ff088e0be2090c02d113a31ac1d2411f824225244ef811f15b504e609c8182830f28fc0c384d917cd061e0c38bdd09a628fa0c3cb3b0b2a15e40c382c71331017e1dc8eab00be104c6ac832d113a1fbc464443f951a0b2452b411b8c0e182408d4359820e)))) (q (q (ReplayFast.packedGroup 6 0x64c1fb8145072204244894145835a006c2758501028a24341ef86ba836f06b41a984a9123106b62d7890e83370fec30d84e70721026e213891103263bd40cd89130ad2242c19e863301363ec42ad890f09ce39fa0b5c16b121e05a40c9416b875e187c02c8527095e0ab40c9816b083e09ba0d5c0031219068e0d181db1529022e045853082d315a40b440d1819e03420d3c08b07ad03a60748b40834b11ec31f80a881a303440e141a38346245c0f681a5096a140a0d2c3731541068e1638a608343177c0614193934a12340d08a51032612cc17441a18c7e064e0fa8a5082c7121414241218186006c16482c7024229f4539863f09aa0802090c0c30036048409cc43d0015048606182c70592006c090886312ae2dd46278c37054a0fb41f18fc107b201d478885bb08310486061801b0c7618fc4288efb0c0214d4090855f018e0c9418c41218186006c064411195c20b1c16482f7129e2e146ef8b6e81cb044433c40af81ca2cb431f80af008d039609c81a115520484727801702b20b2c499863300522c941c38b271046058c59582a5200201ac1f68c371cb205b4247823501ca3b1c765829882c703ac03941219c9e00a459289c70242003209cc193027219cc0b141a18342064a065c2e10195068609c866082c7058c0c9c0291649058e00589c70856393c597801702b204e469886bb08f60e2c3ce876d0e8638143308b268273393c090c325001503f628b8fcf1b4e0e9406880bf03910326057863e80e72b3c03982c916b501ce567863f015e01ca05cc151008d02be259800a80e70b1c4a1406780ce21ec51940678ad215b451b405d8c2633d2021cedd18d5000e0ab81630a06141402e8e090f8e3ddc32685e30ca6180c173836705ca130c0ce877d0faa104407e80f701e200ac0218eeb0192000c09084b880bb14140b180af01761f5402e8067008601ca02ec505015e1f540f980bb01ee01740f2850300d2068405c84b11e9a192c3068439116604e205cc0af00d21f5402e8503017212e417e84e281731414057806905ea1f5407b80b90325068605780bb017a141420880690faa03c407b805d0a06000c17a83c3032704d4422827c800712d4001816d06060c5a057c05d02c60dfa02ec50502c632dc2f680fd00ba02bc0668689082d058e06781630a0a0f7c08a4163819e04541f38486811b0f9c35d407b90d605ea037c2c900b301641278019127a238c1aa84d9126500661e4806f126a093c493846f123a238c4948019092e1db436f84d3126210ac05984c508360562037c05900de01ec49e4061885613146358e4d1b650166480805900c23bec49b406180b2093c77a893f0c3224a4030893b011a24cc1fd88650721023602c8929049e018449d893f095e023449a8109126e058c3018629089624bc18881a082c7016467c824e8213189c67c408d849e0164257892900c224ec49f879302c60f5c1fb892a80b324a4127893f00c224ec49e806f126a01641e4814900320c942518937125e169c04681930212056202cc93d00de24d4127879300b211641e441a18ae60b420c9c92f00c224ec49f89311f721424780406188aa064c030892a832711540c9892a833716cc0ff419389ae24cc00d893500de3ec449e4163895e12a40b18ec1126d058e497861b1252058c698842b1f720e420b1c92f0c3624a42ef83911f720514215865a82131e342158c6b009e302203dc07b12661364471407b91c6093c26980b9126101be293809480c3136c496405991c6136412784d31266077c4984019925211ec24485f3003224ba026c6250c5a12e2021c4fd0085006e026801b1f1a014c261404d9b4e0132029c42b189501367c6815700c237d4282401b8082058c25584b11f1a006c30085370a6a3bb40c0832f009a055c029401b9f1a058c25884ab009a055c00d85370a6a0604776832f00a732f40c18f0f054a0db47a6401b82c612c47c6801b009a3ff428a851b0832086200dc157009a006c0298e2f0a7a015402880590326194428d8061021214541178163095601ec7c6806f0a1612d402681570a0a0bcc2f685c5034a066c4d88017135a0a0c12d8a4483370594187801705a9064e0b184ab009a055c1b6818280b3068c0c1405382c612d428a8f8d00b205ec029851909624064255807b0a3601340ab81830346050404889b083033f7429b416382ae140a026cf8d02ae058c0c085370a7a1824300804d111a064a0c0c1631f1a055c0308ebf0be217dc204841111a2140c23d84b1030239242d0801705e6005416e83331d3e0b24118418182ae140c23d85f7082210242f885a100c2060400b82f3002a0b741998e9f0592274a0c0cf8d1c9105965218a1913a2288c4eb89fe82c7055c1f081ad0a79055e0f6804080c33c0c030840b02c6055c17881639c2601820abc21d0be902460ab888080c319e43cb81630be23c0c2fb841100c2145c29a80911f6a07347e9416382c60bac04841638a2e19e46bb859c822304440644157830e2a3419e8a7c826707f4084412b9dea002a08fc1811221042612b8ee31a9103860a880e081d7092c15886210a22168c047873700fd039615282f30bee17c417382910c9603dc19d40a982a202a2070c4d7008d02a616582c700822ea2023c041008e02a416382cb165902a66a2898e808f01044288047058e) (q (ReplayFast.packedGroup 6 0x2ebc55c824b169d031e80680588173135c18740ab8906051a054c5b501c9029e163896a8147377c468800a811b028c5f0808d1bbe2ef426e8a2481470b24591408d808a2612044c62f109d021e037805c810b39b4329404390a202140218552810b010c041c2c904a101e61648a5480cb26c45278a83071a2a7c2358a6a8087020c3288065010a116c18a81e303d210ac6e7862b0ca602342e48819098a130c67480790086065c140406580ca0216428804880cb000c032800a8107000c005406585e60c5421580032036194c26284c30612048c674808300ca03d40da83ce80cb060c224877d08460f1c155817300c9020e2628ce903123dec0c24081808a017647d804789b2011a009c0ab01da020400980a3010a038410b805d002602240418087186e09547a58cd519a63aac1b140a3808a01bc00940858026017420e82c9014d0206076801305960b2404280a3005202e42ef80190152085c10a80c3002602046d284930932205c21d80ae8153004c2e6841d0c6e204c24988168147185c009405d802600a402e80a9104a203406388350006028a063c0130c6603a40418087018e1b8c37286c30f0e129c19a86b309e21fea02ec0ed002600a4042861705922094409801b00ba02bc24c863681db004c16487f280bb313c61b8013002e17341b185170aba1fd42208f35066a03b41d0805c8157004c01480aa81c30b2441640858eda1b7c042808701520b6440640c7810a021c2d440b9802602ae164882481530b2400940a7902e133c40e40a3828a02ba039c42b0015004e00980730c7e12bc25a80a3008a1e82051c63f096a1374022878a80e71fac03984dd110901ce3f588090146235403988cb010a02240418087106221346cb86e30d861d04063826709e61632039c0a311aa20240398830814720c43f588090106021c42686750dc61b0c3a484dd1196221406384f1015501ce04180870d15004e00980730146133445440a3899a028c02287a6814718fc25984cd10ee13743eb4073917e028c31f401381720384009807309b21f12009c1390c7e004c051c00b096602a2009c0a3002618fc26b800b096602cc022879a802718fc0448087014e051433a86e30e82004c43f858b1115004e33a86e309ae1b943c387410dc21b540448087094a10ac08288d710e619ac2c680131199041604480870b16073c44a40a78112021c05788c5116e19d46e6858a8147041405188db11762124042808705620b8416d86e50f0e192444c8dbd105a0b1c3d9405d866a020c043805d0256331c66490310a82333a051c0a71df618ec051833506ae1804434815101da0e8c09f415184661754152845e827f0cd40428083010e01740958ca9198e144c81883d90bdd017619a80ed0106021c66a903100b904ae04185430a8a33942c9827681db02240418fc71995029e713871e8147029c0bb80ed014504160448087020a02bc4628073116e19d437187410b1e3bec19a4105820a13643dd87c0820b041426c84d70f99041622b83ef001503863f584d9117d02e605c885109b21faa063c083010e1d2446584df064a21c205cc8bf0016116c054c0450f59026e00a85f5043a1412022c2c70152011477d8155083218ec312862902a2031c083884b02b202e409f809b167a2ac45748ad7067a092c6b88c9b093d02e65888b17154e0cb4565409b81c202e416380a91df6026a070c0b909ce04fc1638151015201140aa80c702b2069431d860f0c8a1e0438b846509b20cf44de4045817213d416380a902a218fc77d81050c762144300862908ae04ac02280c31e4a056c0b1819b01c22bd20b1cb3d032615b419e81590a9a39e20adc4d715d904ae05c82c709ae2bda082c0b9058e0414163812b0ba202e2095c0b9015213d409582c7015205ac0a88efb017213d431f84b7018606640b189cb137614340b382b102b209840ad89c4833302e416384d9138505ae0b580c301720b1c05483fb1d0e3bec04d85a7063a3d1a0c9cb3d02ce2c5a0b5c2c701523bec1d3416389b202e20aac0b9058e18520a2c4d90f8104be76a844e82430d3455741118c3a188c5eb40ed9e220bca04dc4d91395008e0f5840d038d00260118471064a04bc65f8008809700a4076812108f6012c088814514262854268809b0959051608884df09a62e6404d8bd48223152424a404b81da048423d8489009607dc088809b8aa2026a076c12101da11ec65f900d0766137c1ae8325012903b6090847b0c66347c076412182420b2405741218932058a08fc1550b09043e020810e81370c94238826900aa026a087c07309b22392084c01b0015026e087845080fb0684180809b12a6016403e80c705d1026e02c807d0242214477d863b0c7e04444ac89510c0618a415680470082143c2d58285096e247c0e0820d0a5e1e0203ec33100b100ce01980398072246c0a2819906aa06b201cc305033200e4488811f00fa068c3e789131d8212bc0d6407d80fa0c140cc8ef51216026c77d89070212244a03ec915120623fc0cc832d00f90516484800b099e06aa084c03902d6244203ecefb122500e602481ad0072246c001890d06aa133c4844039835a06dc485801b0346186c0848907032601f418284af064a008c65f866120122434489803909d60fac1c84109836e242c2df81ad0036068c1d7861b095e) (ReplayFast.packedGroup 6 0x15b4026401f809a01cc011806300ca01f45ed8ac104d62c84106801f011a15cc740808517be0b8c5ab807705c21e8c0c3851d011a2d5c170861d11560114548805d07a212c41f5831f01f208a42d08f2a810b0ab40658b56803f0194011807d17b6018c2b98073144622ac5908ac1008a01741358e81003e2f7c0128b5680e70194039407d80460194548806500460204032802300fa2e8c0428bd9011609c2042c065004639f203ec0650046137c511406582e20f0416482cb018d018e031806500e7008c138406380c60b240398023201a0202039c0231d0101a645a804c80cb0b24031404b8a2e400c025406380462c7c59080291636006c4e340238c7e008c25a84af00c6029c011863f096a011426e88ee80c7271426e8afc804703240118ebb015d008e02281ca803f12c418f85250056007470c802304fe172400f80d280c315b42bb818680af0ddc026405586d60132029c213147901361598045014601f2025c5170a6e085462782a1186d012610b80e4805b001c00580030c4a09c200fc253026d001e0258057009a01840038015005a007c0b8847107d2018c1668ff0805b119c18a82ed086d007e0168057009a012c00f8061009202fc0298ef100150126016804d000e012c030801f1eee09cc1f38052805b01340038015005a012475a8f7680930054003801f00c2012c02b804d03a2005c31980f101f603dc02a806908e6019410b821500e60de417c81131f860122039c06501ee0a8c05e85d50489019602b801f009a018405f80bd000e005401686b30bae193202ac01f00ae145428d80d501ee0a8c122402d986e103c058400780c2015c026804b000e00b428c80550a66002c2c2847080ab018c005402d80ae001c28a801500c2013400d80cd005a0b940fc402d803e1942003c0570a6e013402b806100aa019400f8069001611cc00a8633005a12e4003402d802a07b417c802d00e6060c06c8ebf1d463d3406682e5093501ce0808fcc80d301ec23881a7042a04342228fac80cb015c00d80330015015602b804b009a018402a817100c701ec27685b9064a047a02ac06100ae013400f83f300c611c402a8131020a111400440639e1e018402b804d003e012c16782190652152a030c05700c2145c03d804b02e1018602680570a2e400c02680570a2e0fe41cd8f03003e0cdc3ea800a809b012c2344049892212f40a9401f80c60124030860300960054026801d003e10cc1e5404d809a012c30180610092018c02b817b0c020fe41da803b896200ec225404d802a018c0268057009205ec030801b0c5618b4301804b019a0f2c1e884b10876112c0ae82151d620622031c049085901360ab80608093015c030862d0c02012c00a804903ce07bc0f682f1033e053429a832506420ca409a8f31009a4014018806306a60854113823e80c7079c17f85008093015c300853500ae018400a806306420194020804305e6111c151829d1d7e0cfc02480d280cb337402b406385ca0b9c24d406180960f0202bc02900960b2429040538a3e0eb2027c3830665012e025804f0ca20b9c0318302809f012c301871f0605012e014804f000627dc029805700961684329864d0706180c808836680af000c03984c48097014c3e58029009e000c0c680b5009618b43de404b802e012c30b86370eda1d0c36f8073098611e423b838b00c1014e014804f002e000c03984c5031a130c1c580570b42014c2b384c10c2e012c31b876d08f211dc36f874300c3171c562858680af00a40278003002e3ddc329861700960b7431b820308ed014e001804f00e6131402982e7022a0e642eb80570ae2067202bc2e7009e13147ef82eb0fda09041094053a03619442eb86030109013e001804f001501460228086809f014402b804f00a3000c01983ef082610ac02984e900a231ac0bf84c31be606f406140538ce6014619280030689013e01980030c6632b40288c6b00c2013c3be817b0d9a3fba028c003064a077425d4039808a00e2024c14303aa042c0c140338152014419283230066180403280530091019629b801b1d7e148c14d40498066180429b801b00a20c940548e890266189419580a501ea18ac20c403380a20c9419580a9009200cc0d98ef51dba088c0ee80150f9602c415485f701ee10640528e8f02f60192019c0a900a20c94191803300a701a435d40338ca20b9c07680150f9602dc15485f701ee1064028832b0152012400d832500a600543e580ed0ca20b9c05b8033055217c42d081d104b20294747853702f6142c19c811b0a520304048816480670aa42fb80f705ce1124346841903a600ca05bc0d3061603442f7405380a602dc06283670ca1014e1b485f10bee170c108404986460c9430386390852014c2178287088614dc00a844708a6053c02440699bee0bac0b9405181520144635842b0986369c2508cbf0cc201a400d83ef2006063c25d410580aa3a3a028c10500a2048c29e85c106ce14d4303866101ee146c22784191fe1048e08280510b82005417383cc820b1944300853480a3006c0768c4f015235b400a8e0900a2048c2fa8f4b0ca60b9c1f2810482470bac329405180a2180432640519c12006c0768c4f015235b429d87e500a211c4082cbb901eb01941c384cd05922962076c2e50b86194a072c59902f5004e009876681c3))) (q (q (ReplayFast.packedGroup 6 0x10ac0388309003a3f6c7538e1b09860ee40138dea803b0ac43e580f10a22380c15e807f1c5616840274011809a0044156803b002a006400280810f9603c42888013011a00cc01082a50f9603c4012831100a215a4050807304c2007c2158c6b027a0072012c03300421f2c07885690c42004c04682a51c5a14ac20f87310db20b1c0438025023a0374105823f00ea02c40558072804b367c22685e100e50046156803b0066008400c82a50f9603c42ef820d002201342b488b50e621b6415b811d004a18847b7841f089a113c6cf847b0622051c062402580420094063802e802300ec0198010805f008410685110056007c017872b00d100be106824b055e1b0437087450e923fdc2e38fe11ece0dc406d819505be3762015c20d055e10ac29786e10e8a171c0af8370804f12ec00ec44b089e05fc11f4005800a004c064400580321f2c0358235004e001415283f0800b02ec00c804300421f2c078803b009a15a40358235005e05bc10382051bce00ac00e85d50d72027c15282e702ea00140a582cd01f222e403940438f96396420140198f9633dc3e580f1003202a42da821b00a615fc30085971006065c6fc8de90a8e37fa00cc0670f96002401d8033032e008407980188077004c00540298c9a19442d083b080331f2c078850d0a5a1c9c36e8079055a010c16e8fe100dd004e00180131c22006400d80110962034a009c0190036008401d80090052000c00f85df017202fc05287d9016e038404182af084a083405a850f0c461d1c16986c10dc20e3c13287491fc2365c06d81bf0025029600c802901821374052403b8b6a00a400c80fb01fa02e42bf800305720064300859700760b1c04340fd99720d2207dc02d0afd00a600184d1003d001e00380288043001c01040e1800e038207cc007024103de003811081eb001c1db40f3800e0d0a078c007030d03a60038fca81cf001c27740e5800e16f2071c00717510366003821e81ab001c2cf40d3800e09c2068c00704f5033600381268197001c74040c9800e2e92063c0070fcd03160038b548187001c58a40c1800e2e5a05fc007157102e60038af8816f001c5cd40b5800e21ba053c0071361029600389fe8147001c523409b800e26e204ac00715a902460038abc811b001c561408b800e2faa044c00717d902160038bd28107001c5a74081800e2aca03ec00716a501ee00389da80f3001c5354077800e2922039c007157d01be0038a4e80cf001c5314065800e2a22031c00717a1002600380090022018c52184d3003e137c160824d175d018e00385ac8013001c1608051000e290c26f85ad175e12c4004405d8ad20132025cc6b003d0126261801e806332b400f402986a20e7c7e581250aaa0dd2010ca39098e004451c80631472166c1e884b1197e1aec1dc84fa80333b0c25a8045095e000c2ab401780ce0132008c0950101001e3198011000e014400d801707de0d1200bc0110212001e003800b0052064401880110292185c19280070092005c31982c901d20b141d44007802200c40108045000e022c03740078052012400b80070322011431982c9003203a427b8d5d0bca3e2a024c0110062008423d81a70096002a018c031004200440bd8215042e005402e83448063002c0148011004205ec10b80650062181c28c8015067201cc0248591079501ce008802102f6001c03281ed00ea08f47a68e6519ad01260f681831f8633a43e983ca8063004429a8fb518961602014c01100423c0c28b8031005205ec02480070a2e19cc7da823880cb011413e4049842a012402ec43b008100a601880210022145c0248f030c6600a403d808b02920c942518215051a001c31888bc8053001c01482c909ed00a60088031002e00a4025c04505920064681847e80530114014804b07d60b241ea8018805318cc014404b8592184431b87730cca17a42d083c509f100c6008800b084e0d1200bc633009a15dc00b8029859203a200bc011002e18cc02885cd0042006c0148419009615aa014c517186216cc11b8fe680430054014800714ca184401c804d0042005c31b87730ed6199474e81910062068c79386591f160fec16e82931e9a0e1a018c191005218cc0038a650c22005c31b876b1d3a1dcc39c801100360e1c01887950b56046415e8e9e806300e428a86b30cc23c3c1f9818107fa00c40fd805d087e09741ed405d9e1e0fcc01881fb0a2a0dec071862f086a0224073846d01e50086014804d004215dc2b78373070a1e52014c633009a12241c08065087d00860038a650c2200e431b87730cca00a403c8073004202cc00f84cd201a0e1a010c633002200e420e800700420dcc1c28631080a03f2010c30f0022145c0038a650c22013401084810b421e543a7805d1fcd01ce014807900720044032838707d202e2014c43d0016001c53286110c6e004401c801b03da068c26d830f0052020c0d4817d0b420bcc14985ea80cb340c01c40298a2e03fc267801e80230b2400880290c2e013459980651b4a1dac0038b37139213742698b01003e0e545684065893a12642448019015e340c587406389a6007a008c04d002211ec24e8499003202bc1ce8302802300a45558213054a018c00889c909be2bcc205809a8023001c59b801702b21e743b686df00222b42031c5d1015d017611684e08047) (ReplayFast.packedGroup 5 0x16c025804508260fd400f80191bc633c44298dfc801f000c00a863b0c02180c77d863f0966113c29a82cd0bfa0502006c003002a214477d863f09663ec400d8edb06de0d6c0078fa705de35cc15286cd006200340018851003635cc0188ce7008a007c3df400f800618fc2598fb103e2005431d86031df604bc0b6400d8042003462d8c71001e3192006c00d00ae0154731400d9cd6003473b4021808a007a00ac0150005007e00f897d1321007e27584e512f1007601180ea800b02b4002401b9dea000a00ccd3b1a6a003c6a14017821e23d447088fd065a23da009c0031df6000c00980151bbe3ab420c40159bbe00e2009c0130a72017c31f84430092134c00b40139f6203c400980410036008c0d1832b002a396421d401381e20174010401187120132007c35f009900361b2804c80130cf40264007897e067a002c4c9003d000e0018005008a4034043400380320014068800318760092001c02901a2034c0018009000e1374161807a800f000c004802901a2034c161807c800700ac0038021000a034c00180290b4a003426e807d0022003a006c007004200ac014839700f5001e00280d301a2006c012800d0d6614542d880030a6a004c07b820b005200741c5800700221374170807a800f002432c8d510efe001c07486d3055a0ada00ec0d301a20064002801b004a003428a801d00061acc2d880270bb2180c261402b813613740484029800a034c001808509ba01da013c0cf0625009603184dd0145007628a85350d6639640098e9702f2328c04e8c2c8033029c26e8064801b0144002800d01a6000c2ef84cb019a177c00280d30006174c026806101e2340c1df8e8301ce137407a400d87de0142002c019019603240058325001a0024002814901b21aec078838b05c2364200cc0d90042038c00280c90016032c16180090a1e00ac06a4005800a022426c8076800b002c065842b1b9e032400280e300320114072808701aa03640dd82ad003a0084012830d0012143c01540258042083421580f10a1a14bc3a2808f0166002200ecc5509da04b42234019814613640454013886204ec31781170985004604282e100f900164288013000a0024008806d0191004600280090b6a0064008857f0c0211842cb8e1b01da0d2c0494011800a002465c85b50032004c15281d91c3603b41c1840704120d1c2bf80371d56180c00581751dc900163e580f10b061444008809501d20ac4002802d0051001600880950562160c07487cb01e21444002862d00510016019802100220254158858301d2004c057801500320a943e580f10a220014061804d04c205a419e801f0172)) (q (ReplayFast.packedGroup 4 0x141c02c8ca300260fac2248019002200d464c86670cd21bac7a88001056a058401e8cc3194e001c66040018006005c31f800d089200241f584b31d5a004c00d8ca31f6200e4007853900be104c1d786cd029a011408780590a0e00640088035193219a47a880df000206c404c4011800618fc259804500b20abc680800d08920c4421e847b00221bf436f801d182e00046098c0d183200fc1e982bf05ae3f2404b8560803b0ad46108129180d006600c8c39056a304200cc6cd029a104c1d780190002348c68d8d2501ae062c17d83d30cce08343758995132600741c94019856a32d46e28d5501ae040c333868f183a372200bcefb0005001e00381b88013000c31f84b300720024001863f09663ec4022857c8013011461b800300123bec001863f1f6212cc0068059064a000c42882a708fa083402388f50f9e23f200ac00310a2134c00b40098012000c006863f1c8212cc7d881f11df60bc40b6400f80063bec20c4009800618fc259801b001a3bec7cc84491f6230dc1fa8559001e005400484df12b900564c484d712c1003e69b8ce1035e375a006c0030c7e12cc00a8efb0c7621443018601001a003c1798535089e3c442fe82cd0ae9003e001800d002a18ec30188511df618fc2598fb100360a8c152800f0d6e19ec0838ee91db2) (ReplayFast.packedGroup 2 0x6000446880408003002c0018001001a30b4077863f017a12cc35b801702da00e2000c003002e18fc006844309663ec40048ead008a00e400785390826017c1938001044215c41a0801500090006001863f0966005c022800d1f62002401c8ead001e043c00d86cd029a104c1d7853900be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25549 : (runProg 6 (evenMask 217) (s25549,get4 s25549 0) p25549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h46 h64 h94 h96 h100 h111 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s25549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4224 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5012 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2054,Z6713,Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z7569,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z194,Z4576,Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5142 u20 20),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2246,Z6888,Z2246,Z2246⟩,⟨Z3385,(R Z7831 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R Z4752 u20 20) u90 90),Z387,Z387⟩,⟨(R u65 Z1692 65),(R Z5376 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7044,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3658⟩,⟨⟨Z590,Z4878,Z590,Z590⟩,⟨Z1836,(R Z5693 u100 100),Z1836,Z1836⟩,⟨(R Z2692 u20 20),Z7264,(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4286 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5033 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u57 Z2086 57),Z6750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7627 u111 111),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4624,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u96 Z1217 96),(R Z5190 u20 20),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2267,Z6911,Z2267,Z2267⟩,Z3471⟩,⟨⟨Z453,(R Z4774 u86 86),Z453,Z453⟩,⟨Z1744,(R Z5395 u90 90),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z7074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3754⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4905 u20 20) u78 78) u90 90),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1905,Z5729,Z1905,Z1905⟩,⟨Z2825,Z7298,Z2825,Z2825⟩,Z4011⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4396 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5050 u78 78),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2151,(R Z6791 u116 116),Z2151,Z2151⟩,⟨Z3211,Z7699,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5290 u86 86),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2310,Z6952,Z2310,Z2310⟩,Z3530⟩,⟨⟨Z515,(R Z4816 u93 93),Z515,Z515⟩,⟨Z1779,(R Z5415 u90 90),Z1779,Z1779⟩,⟨Z2619,(R Z7160 u111 111),Z2619,Z2619⟩,Z3800⟩,⟨⟨(R u7 Z720 7),(R (R Z4942 u78 78) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1973 u118 118),Z5769,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2859,(R Z7392 u111 111),Z2859,Z2859⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4506 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5085 u20 20) u90 90),Z1082,Z1082⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,⟨Z3326,Z7799,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4734 u78 78) u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u27 Z1566 27),(R (R Z5357 u90 90) u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u46 Z2370 46),Z7017,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3593⟩,⟨⟨Z557,Z4854,Z557,Z557⟩,⟨Z1820,(R Z5655 u100 100),Z1820,Z1820⟩,⟨(R Z2664 u116 116),Z7209,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3835⟩,⟨⟨(R Z783 u32 32),(R (R Z4993 u78 78) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2010 71),Z5837,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,Z7478,Z2884,Z2884⟩,(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4247 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z5016 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,⟨(R u121 Z2962 121),Z7599,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4586,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5155 u20 20),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,Z6893,Z2250,Z2250⟩,⟨Z3412,(R Z7835 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z415 65),(R Z4758 u20 20),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7049,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3670⟩,⟨⟨(R Z597 u92 92),Z4884,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1844,(R Z5699 u100 100),Z1844,Z1844⟩,⟨(R (R Z2741 u54 54) u61 61),Z7274,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4295 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z947,(R Z5037 u78 78),Z947,Z947⟩,⟨(R u121 Z2112 121),Z6757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R Z7641 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4643,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1228 96),(R (R Z5201 u86 86) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2274,Z6919,Z2274,Z2274⟩,Z3491⟩,⟨⟨Z462,(R (R Z4787 u90 90) u100 100),Z462,Z462⟩,⟨Z1757,(R Z5399 u90 90),Z1757,Z1757⟩,⟨Z2576,(R Z7080 u116 116),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R u46 Z656 46),(R (R Z4911 u20 20) u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1921,Z5736,Z1921,Z1921⟩,⟨Z2831,(R Z7305 u116 116),Z2831,Z2831⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4411 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R Z5056 u78 78),Z1023,Z1023⟩,⟨Z2177,(R Z6815 u111 111),Z2177,Z2177⟩,⟨(R (R Z3234 u61 61) u64 64),Z7719,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4675,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R (R Z5330 u90 90) u93 93),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6964,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3546⟩,⟨⟨Z541,(R Z4839 u100 100),Z541,Z541⟩,⟨Z1789,(R (R Z5525 u93 93) u100 100),Z1789,Z1789⟩,⟨Z2634,Z7176,Z2634,Z2634⟩,Z3809⟩,⟨⟨(R u71 Z733 71),(R (R Z4946 u78 78) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,⟨Z2864,(R Z7408 u111 111),Z2864,Z2864⟩,(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z5108 u20 20) u93 93),Z1129,Z1129⟩,⟨Z2223,Z6869,Z2223,Z2223⟩,⟨Z3352,Z7808,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z344 7),(R Z4740 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z5362 u90 90) u100 100),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨Z2411,Z7023,Z2411,Z2411⟩,Z3613⟩,⟨⟨Z564,Z4859,Z564,Z564⟩,⟨Z1824,(R Z5663 u100 100),Z1824,Z1824⟩,⟨Z2669,(R Z7224 u111 111),Z2669,Z2669⟩,Z3854⟩,⟨⟨(R u96 Z801 96),(R (R Z4997 u78 78) u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u71 Z2022 71),Z5848,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7499 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4266 u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z5020 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2076,Z6733,Z2076,Z2076⟩,⟨(R u57 Z3019 57),Z7605,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4594,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5170 u20 20),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,Z6897,Z2254,Z2254⟩,⟨Z3425,(R (R Z7852 u111 111) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R Z4762 u20 20),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R Z5385 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z7059,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨Z609,Z4888,Z609,Z609⟩,⟨Z1893,(R Z5705 u100 100),Z1893,Z1893⟩,⟨Z2757,(R Z7281 u116 116),Z2757,Z2757⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4307 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z5041 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2121 121),(R Z6761 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u91 91),(R Z7665 u116 116),(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u7 Z315 7),Z4650,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5207 u86 86) u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2281,Z6925,Z2281,Z2281⟩,Z3503⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4791 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1761 u100 100),(R Z5403 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7122,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u46 Z667 46),(R (R Z4919 u20 20) u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1925,Z5751,Z1925,Z1925⟩,⟨Z2851,(R Z7329 u111 111),Z2851,Z2851⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4420 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R (R Z5076 u20 20) u90 90) u100 100),Z1049,Z1049⟩,⟨(R (R Z2188 u110 110) u122 122),Z6850,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7770,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4703,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R (R Z5334 u90 90) u93 93),Z1461,Z1461⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6975,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3551⟩,⟨⟨Z546,(R Z4844 u100 100),Z546,Z546⟩,⟨Z1805,(R Z5544 u93 93),Z1805,Z1805⟩,⟨Z2655,(R Z7185 u111 111),Z2655,Z2655⟩,Z3824⟩,⟨⟨(R u71 Z745 71),(R (R Z4950 u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1987 7),Z5786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z7455,Z2869,Z2869⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4547,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1139 7),(R (R Z5130 u20 20) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2237 u111 111),(R Z6875 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3359,(R Z7820 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z364 71),(R Z4744 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5366 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2426,(R Z7028 u111 111),Z2426,Z2426⟩,Z3642⟩,⟨⟨Z574,Z4863,Z574,Z574⟩,⟨Z1828,(R Z5668 u100 100),Z1828,Z1828⟩,⟨Z2677,Z7231,Z2677,Z2677⟩,Z3861⟩,⟨⟨(R Z806 u78 78),(R Z5003 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z2033,Z5855,Z2033,Z2033⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7520 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R (R Z4126 u20 20) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4278 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z5027 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2080,Z6742,Z2080,Z2080⟩,⟨(R u57 Z3029 57),(R Z7616 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z269,Z4611,Z269,Z269⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5178 u20 20),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2259,Z6901,Z2259,Z2259⟩,Z3443⟩,⟨⟨(R u65 Z431 65),(R Z4766 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1724,(R Z5390 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2541 121),(R Z7066 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨Z621,Z4896,Z621,Z621⟩,⟨Z1899,Z5717,Z1899,Z1899⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7288 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4376 u93 93) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5045 u78 78),Z999,Z999⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7674,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4662,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5266 u86 86),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R Z2292 u100 100),Z6937,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3519⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4795 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1768,(R Z5409 u90 90),Z1768,Z1768⟩,⟨(R (R Z2610 u116 116) u122 122),Z7154,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3789⟩,⟨⟨(R u7 Z713 7),(R (R Z4935 u78 78) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1951,Z5761,Z1951,Z1951⟩,⟨Z2855,Z7364,Z2855,Z2855⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4485 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5080 u20 20) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2198,Z6859,Z2198,Z2198⟩,⟨Z3319,(R Z7784 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),Z4720,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5352 u90 90) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6990 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3570⟩,⟨⟨Z553,(R Z4848 u100 100),Z553,Z553⟩,⟨(R Z1815 u100 100),(R Z5566 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2660 u116 116),Z7196,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3828⟩,⟨⟨Z769,(R (R Z4973 u78 78) u93 93),Z769,Z769⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2875,Z7474,Z2875,Z2875⟩,(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4560,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5134 u20 20) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u111 111),Z6884,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3376,(R Z7825 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z368 71),(R Z4748 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1666 1),(R Z5371 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z7038,Z2461,Z2461⟩,Z3649⟩,⟨⟨Z581,Z4869,Z581,Z581⟩,⟨Z1832,(R Z5676 u100 100),Z1832,Z1832⟩,⟨(R Z2688 u20 20),(R Z7246 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R Z5007 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2044,Z5868,Z2044,Z2044⟩,⟨(R u57 Z2939 57),(R Z7550 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4182 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4235 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5013 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2055,Z6715,Z2055,Z2055⟩,⟨(R u121 Z2956 121),Z7571,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4582,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5146 u20 20),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z6889,Z2247,Z2247⟩,⟨Z3386,(R Z7832 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4754 u20 20) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),(R Z5377 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7045,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3661⟩,⟨⟨(R Z593 u92 92),Z4881,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1837,(R Z5695 u100 100),Z1837,Z1837⟩,⟨Z2719,Z7267,Z2719,Z2719⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R Z5034 u78 78),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u57 Z2091 57),Z6751,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7628 u116 116),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4636,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u96 Z1225 96),(R (R (R Z5196 u86 86) u90 90) u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2269,Z6912,Z2269,Z2269⟩,Z3472⟩,⟨⟨Z456,(R Z4777 u86 86),Z456,Z456⟩,⟨Z1746,(R Z5396 u90 90),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z7075,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3756⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4907 u20 20) u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1911,Z5730,Z1911,Z1911⟩,⟨Z2826,Z7299,Z2826,Z2826⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4402 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5052 u78 78),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2164,Z6800,Z2164,Z2164⟩,⟨Z3231,Z7706,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z325 71),Z4670,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 (R u27 Z1350 27) 28),(R Z5296 u86 86),(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6953,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3531⟩,⟨⟨Z520,(R Z4819 u93 93),Z520,Z520⟩,⟨Z1782,(R Z5416 u90 90),Z1782,Z1782⟩,⟨Z2620,(R Z7164 u111 111),Z2620,Z2620⟩,Z3803⟩,⟨⟨(R u7 Z722 7),(R (R Z4943 u78 78) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5770,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2860,(R Z7393 u116 116),Z2860,Z2860⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4508 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R Z5086 u20 20) u90 90),Z1088,Z1088⟩,⟨Z2213,Z6865,Z2213,Z2213⟩,⟨Z3328,(R Z7800 u111 111),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4735 u78 78) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1577 u32 32),(R (R Z5358 u90 90) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2402,(R Z7020 u116 116),Z2402,Z2402⟩,Z3594⟩,⟨⟨(R u28 Z558 28),Z4855,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1821,(R Z5656 u100 100),Z1821,Z1821⟩,⟨Z2665,(R Z7213 u116 116),Z2665,Z2665⟩,Z3837⟩,⟨⟨(R u96 Z790 96),(R (R Z4994 u78 78) u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u71 Z2013 71),Z5839,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2885,(R Z7480 u111 111),Z2885,Z2885⟩,(R Z4107 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4252 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5017 u78 78),Z864,Z864⟩,⟨Z2070,(R Z6729 u116 116),Z2070,Z2070⟩,⟨(R u121 Z2963 121),(R Z7602 u111 111),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4587,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5156 u20 20),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2251,Z6894,Z2251,Z2251⟩,⟨Z3413,(R Z7837 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z418 65),(R Z4759 u20 20),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1701 65),(R Z5381 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z7051 u116 116),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R Z598 u92 92),Z4885,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1871,(R Z5700 u100 100),Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7275 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4302 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,(R Z5038 u78 78),Z950,Z950⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),Z7653,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1231 u86 86),(R (R Z5202 u86 86) u90 90),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2275,Z6920,Z2275,Z2275⟩,Z3498⟩,⟨⟨Z464,(R Z4788 u90 90),Z464,Z464⟩,⟨Z1758,(R Z5400 u90 90),Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z7089,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z657,(R (R Z4914 u20 20) u78 78),Z657,Z657⟩,⟨Z1922,Z5741,Z1922,Z1922⟩,⟨Z2836,Z7314,Z2836,Z2836⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4414 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5063 u20 20) u86 86),Z1032,Z1032⟩,⟨(R (R Z2183 u110 110) u122 122),Z6823,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3255,(R Z7720 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z329 71),Z4687,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 (R u27 Z1404 27) 28),(R (R Z5331 u90 90) u93 93),(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6965,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3547⟩,⟨⟨(R Z543 u91 91),(R Z4840 u100 100),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1790,(R (R Z5530 u93 93) u100 100),Z1790,Z1790⟩,⟨Z2635,Z7180,Z2635,Z2635⟩,Z3818⟩,⟨⟨(R u71 Z736 71),(R (R Z4947 u78 78) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,Z7417,Z2865,Z2865⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4535,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5113 u20 20) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,(R Z6871 u111 111),Z2224,Z2224⟩,⟨Z3353,(R Z7809 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),(R Z4741 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5363 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2413,(R Z7024 u111 111),Z2413,Z2413⟩,Z3620⟩,⟨⟨(R u28 Z565 28),Z4860,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1825,(R Z5664 u100 100),Z1825,Z1825⟩,⟨Z2671,(R Z7225 u116 116),Z2671,Z2671⟩,Z3858⟩,⟨⟨Z802,(R (R Z4998 u78 78) u100 100),Z802,Z802⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,⟨(R (R Z2900 u54 54) u64 64),Z7506,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4267 u90 90) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u20 20),(R Z5021 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2077 u100 100),Z6734,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3020 57),Z7606,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,Z4596,Z247,Z247⟩,⟨Z1182,(R Z5173 u20 20),Z1182,Z1182⟩,⟨Z2256,(R Z6898 u111 111),Z2256,Z2256⟩,Z3427⟩,⟨⟨(R u65 Z427 65),(R Z4763 u20 20),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1715,(R Z5387 u90 90),Z1715,Z1715⟩,⟨(R u57 Z2521 57),Z7060,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩,⟨⟨Z611,Z4889,Z611,Z611⟩,⟨Z1894,Z5709,Z1894,Z1894⟩,⟨Z2761,Z7283,Z2761,Z2761⟩,(R Z3988 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4310 u90 90),Z35,Z35⟩,⟨(R Z968 u91 91),(R Z5042 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2123 121),(R Z6762 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z7667,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4654,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z5233 u86 86) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2284,Z6926,Z2284,Z2284⟩,Z3505⟩,⟨⟨(R Z488 u78 78),(R Z4792 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1762 u100 100),(R Z5405 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2596,Z7139,Z2596,Z2596⟩,Z3784⟩,⟨⟨Z705,(R (R (R Z4921 u78 78) u86 86) u90 90),Z705,Z705⟩,⟨(R u46 Z1926 46),Z5753,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2852,Z7334,Z2852,Z2852⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4472 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1062,(R (R Z5077 u20 20) u90 90),Z1062,Z1062⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7776,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4706,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1464,(R (R Z5337 u90 90) u93 93),Z1464,Z1464⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6976,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3564⟩,⟨⟨(R u28 Z549 28),(R Z4845 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1808,(R Z5549 u93 93),Z1808,Z1808⟩,⟨Z2657,(R Z7186 u116 116),Z2657,Z2657⟩,Z3825⟩,⟨⟨(R u71 Z748 71),(R (R Z4951 u78 78) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1990 7),Z5788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,Z7462,Z2872,Z2872⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4551,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5131 u20 20) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u111 111),(R Z6876 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3372,(R Z7821 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z365 71),(R Z4745 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5367 u90 90),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2427,(R Z7032 u116 116),Z2427,Z2427⟩,Z3644⟩,⟨⟨Z576,Z4865,Z576,Z576⟩,⟨Z1829,(R Z5669 u100 100),Z1829,Z1829⟩,⟨Z2678,Z7232,Z2678,Z2678⟩,Z3862⟩,⟨⟨Z811,(R Z5004 u78 78),Z811,Z811⟩,⟨Z2038,Z5860,Z2038,Z2038⟩,⟨(R (R Z2927 u116 116) u118 118),Z7533,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R (R Z4127 u20 20) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4282 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R Z5029 u78 78),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z2081 u100 100),Z6744,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3030 57),Z7618,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z270,Z4614,Z270,Z270⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5181 u20 20),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2261,Z6902,Z2261,Z2261⟩,Z3446⟩,⟨⟨Z436,(R Z4767 u20 20),Z436,Z436⟩,⟨Z1726,(R Z5391 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z7068,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩,⟨⟨Z638,Z4899,Z638,Z638⟩,⟨Z1900,Z5723,Z1900,Z1900⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7291 u111 111),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4384 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R Z5047 u78 78),Z1002,Z1002⟩,⟨Z2131,Z6787,Z2131,Z2131⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z7675 u111 111),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4663,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5270 u86 86),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R Z2293 u100 100),Z6938,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3521⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4796 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1771,(R Z5410 u90 90),Z1771,Z1771⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7155 u111 111),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3793⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨Z2856,Z7383,Z2856,Z2856⟩,(R (R Z4055 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5081 u20 20) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2204,(R Z6860 u111 111),Z2204,Z2204⟩,⟨Z3321,(R Z7785 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z337 7),Z4727,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1473 u61 61),(R (R Z5353 u90 90) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7003,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3583⟩,⟨⟨(R u28 Z554 28),Z4849,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1816 u100 100),(R Z5570 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2661 u116 116),Z7198,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3829⟩,⟨⟨Z771,(R (R Z4977 u78 78) u93 93),Z771,Z771⟩,⟨(R u7 Z1996 7),Z5826,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2876,Z7475,Z2876,Z2876⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4562,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1148 7),(R (R Z5135 u20 20) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z6885,Z2242,Z2242⟩,⟨Z3378,(R Z7827 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z369 71),(R Z4749 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1672 1),(R Z5373 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z7040,Z2463,Z2463⟩,Z3651⟩,⟨⟨Z583,Z4874,Z583,Z583⟩,⟨Z1833,(R Z5678 u100 100),Z1833,Z1833⟩,⟨(R Z2689 u20 20),Z7259,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3880⟩,⟨⟨(R u65 Z840 65),(R Z5008 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2047,Z5869,Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z7553,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4191 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4236 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5014 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2058,Z6716,Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z7572,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4583,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5150 u20 20),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z6890,Z2248,Z2248⟩,⟨Z3388,Z7833,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4756 u20 20) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1695 65),(R Z5378 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7046,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3663⟩,⟨⟨(R Z595 u92 92),Z4882,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1838,(R Z5696 u100 100),Z1838,Z1838⟩,⟨Z2735,Z7268,Z2735,Z2735⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4291 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5035 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2095 57),Z6752,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R (R Z7630 u111 111) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4640,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R (R Z5198 u86 86) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2271,(R Z6915 u116 116),Z2271,Z2271⟩,Z3473⟩,⟨⟨Z459,(R Z4782 u86 86),Z459,Z459⟩,⟨Z1755,(R Z5397 u90 90),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z7076,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨Z653,(R (R (R Z4909 u20 20) u78 78) u100 100),Z653,Z653⟩,⟨Z1919,Z5732,Z1919,Z1919⟩,⟨Z2827,Z7300,Z2827,Z2827⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4404 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5053 u78 78),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2166,Z6811,Z2166,Z2166⟩,⟨(R (R Z3232 u61 61) u64 64),Z7712,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4671,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u27 Z1358 27),(R Z5298 u86 86),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6957 u116 116),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3534⟩,⟨⟨Z523,(R Z4824 u93 93),Z523,Z523⟩,⟨Z1787,(R (R Z5521 u93 93) u100 100),Z1787,Z1787⟩,⟨Z2623,(R (R Z7170 u111 111) u116 116),Z2623,Z2623⟩,Z3805⟩,⟨⟨(R u7 Z723 7),(R (R Z4944 u78 78) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5771,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2862,Z7404,Z2862,Z2862⟩,(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4510 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5087 u20 20) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2214,(R Z6866 u111 111),Z2214,Z2214⟩,⟨Z3335,(R Z7801 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4737 u78 78) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1588 96),(R (R Z5360 u90 90) u100 100),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2404,Z7021,Z2404,Z2404⟩,Z3596⟩,⟨⟨(R u28 Z560 28),Z4856,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1822,(R Z5659 u100 100),Z1822,Z1822⟩,⟨Z2667,Z7220,Z2667,Z2667⟩,Z3839⟩,⟨⟨Z791,(R (R Z4995 u78 78) u100 100),Z791,Z791⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,(R Z7484 u116 116),Z2888,Z2888⟩,(R Z4108 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4259 u90 90) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5018 u78 78),Z882,Z882⟩,⟨Z2071,Z6731,Z2071,Z2071⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7603 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4590,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5163 u20 20),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,Z6895,Z2252,Z2252⟩,⟨Z3415,(R Z7842 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z421 65),(R Z4760 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1703 65),(R Z5383 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨Z599,Z4886,Z599,Z599⟩,⟨Z1879,(R Z5702 u100 100),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7276 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4303 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R Z5039 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3056 121),Z7654,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4646,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5205 u86 86) u90 90),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2278,Z6923,Z2278,Z2278⟩,Z3500⟩,⟨⟨Z470,(R Z4789 u90 90),Z470,Z470⟩,⟨(R Z1759 u100 100),(R Z5401 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7101,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u46 Z661 46),(R (R Z4916 u20 20) u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨Z2848,Z7320,Z2848,Z2848⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4415 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5066 u20 20) u86 86),Z1046,Z1046⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6827 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7721 u116 116),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1410 28),(R (R Z5332 u90 90) u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6969 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3548⟩,⟨⟨(R Z544 u91 91),(R Z4842 u100 100),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1791,(R Z5539 u93 93),Z1791,Z1791⟩,⟨Z2637,Z7182,Z2637,Z2637⟩,Z3822⟩,⟨⟨(R u71 Z739 71),(R (R Z4948 u78 78) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1984 7),Z5781,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,Z7428,Z2866,Z2866⟩,(R Z4079 u78 78)⟩⟩,⟨⟨⟨Z163,Z4540,Z163,Z163⟩,⟨(R u7 Z1135 7),(R (R Z5127 u20 20) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,(R Z6872 u116 116),Z2230,Z2230⟩,⟨Z3355,(R Z7810 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z362 71),(R Z4742 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5364 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2422,(R Z7025 u116 116),Z2422,Z2422⟩,Z3627⟩,⟨⟨(R u28 Z566 28),Z4861,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1826,(R Z5665 u100 100),Z1826,Z1826⟩,⟨Z2672,Z7226,Z2672,Z2672⟩,Z3859⟩,⟨⟨(R u96 Z803 96),(R (R Z5000 u78 78) u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2031,Z5852,Z2031,Z2031⟩,⟨Z2914,(R Z7510 u116 116),Z2914,Z2914⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4274 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,(R Z5023 u78 78),Z894,Z894⟩,⟨(R Z2078 u100 100),Z6735,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3021 57),Z7614,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z267,Z4607,Z267,Z267⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5175 u20 20),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2257,(R Z6899 u116 116),Z2257,Z2257⟩,Z3430⟩,⟨⟨(R u65 Z428 65),(R Z4764 u20 20),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1717,(R Z5388 u90 90),Z1717,Z1717⟩,⟨(R u121 Z2535 121),Z7061,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨Z615,Z4891,Z615,Z615⟩,⟨Z1895,Z5710,Z1895,Z1895⟩,⟨Z2764,(R Z7285 u116 116),Z2764,Z2764⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4311 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),(R Z5043 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2125 121),Z6764,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3091 28),(R Z7671 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z317 7),Z4655,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1302 28),(R (R Z5255 u86 86) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2287,Z6932,Z2287,Z2287⟩,Z3506⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4793 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1764 u100 100),(R Z5406 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7149 u111 111),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3786⟩,⟨⟨(R u7 Z707 7),(R (R Z4927 u78 78) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z5757,Z1928,Z1928⟩,⟨Z2853,Z7337,Z2853,Z2853⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5078 u20 20) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2194,Z6857,Z2194,Z2194⟩,⟨Z3317,(R Z7780 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z334,Z4715,Z334,Z334⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5338 u90 90) u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6980 u116 116),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3566⟩,⟨⟨Z551,(R Z4846 u100 100),Z551,Z551⟩,⟨(R Z1813 u100 100),(R Z5557 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z7188,Z2658,Z2658⟩,Z3826⟩,⟨⟨(R Z754 u111 111),(R (R Z4969 u78 78) u93 93),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u7 Z1992 7),Z5790,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2873,Z7468,Z2873,Z2873⟩,(R Z4088 u78 78)⟩⟩,⟨⟨⟨Z184,Z4554,Z184,Z184⟩,⟨(R u7 Z1143 7),(R (R Z5132 u20 20) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,(R Z6879 u116 116),Z2239,Z2239⟩,⟨Z3373,Z7823,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z366 71),(R Z4746 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1659,(R Z5368 u90 90),Z1659,Z1659⟩,⟨Z2454,(R Z7036 u116 116),Z2454,Z2454⟩,Z3645⟩,⟨⟨Z577,Z4866,Z577,Z577⟩,⟨Z1830,(R Z5670 u100 100),Z1830,Z1830⟩,⟨Z2680,(R Z7236 u116 116),Z2680,Z2680⟩,Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5005 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2041,Z5864,Z2041,Z2041⟩,⟨(R (R Z2928 u118 118) u128 128),Z7540,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4162 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4283 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z913 u86 86),(R Z5031 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2082 u100 100),Z6748,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7619,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z286,Z4618,Z286,Z286⟩,⟨(R u96 Z1213 96),(R Z5185 u20 20),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2262,Z6909,Z2262,Z2262⟩,Z3469⟩,⟨⟨Z440,(R (R Z4768 u86 86) u90 90),Z440,Z440⟩,⟨Z1735,(R Z5393 u90 90),Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z7070,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3742⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4901,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1902,Z5727,Z1902,Z1902⟩,⟨(R (R Z2770 u118 118) u125 125),Z7294,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4388 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,(R Z5048 u78 78),Z1008,Z1008⟩,⟨Z2136,Z6789,Z2136,Z2136⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7676 u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4666,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5275 u86 86),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R Z2294 u100 100),Z6939,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3522⟩,⟨⟨(R u27 Z499 27),(R Z4797 u90 90),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1773,(R Z5411 u90 90),Z1773,Z1773⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7156 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3795⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1963,Z5767,Z1963,Z1963⟩,⟨Z2857,(R Z7385 u111 111),Z2857,Z2857⟩,(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4487 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5082 u20 20) u90 90),Z1077,Z1077⟩,⟨Z2207,(R Z6861 u116 116),Z2207,Z2207⟩,⟨Z3322,Z7786,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z338 7),Z4730,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R (R Z5354 u90 90) u100 100),Z1553,Z1553⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7010,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3589⟩,⟨⟨Z555,Z4850,Z555,Z555⟩,⟨Z1817,(R Z5653 u100 100),Z1817,Z1817⟩,⟨(R Z2662 u116 116),(R Z7199 u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩,⟨⟨(R Z779 u32 32),(R (R Z4991 u78 78) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1997 7),Z5830,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2877,(R Z7476 u111 111),Z2877,Z2877⟩,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4571,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u7 Z1149 7),(R (R Z5136 u20 20) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2244,Z6886,Z2244,Z2244⟩,⟨Z3382,(R Z7828 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R Z4750 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1680,(R Z5374 u90 90),Z1680,Z1680⟩,⟨Z2472,Z7041,Z2472,Z2472⟩,Z3653⟩,⟨⟨Z585,Z4875,Z585,Z585⟩,⟨Z1834,(R Z5690 u100 100),Z1834,Z1834⟩,⟨(R Z2690 u20 20),(R Z7262 u111 111),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),(R Z5009 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2052,Z5871,Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z7558 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4200 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5015 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2059,Z6717,Z2059,Z2059⟩,⟨(R u121 Z2961 121),Z7582,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4584,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5153 u20 20),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2249,Z6892,Z2249,Z2249⟩,⟨Z3390,(R Z7834 u111 111),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R Z4757 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),(R Z5379 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u111 111) u128 128),Z7047,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3665⟩,⟨⟨(R Z596 u92 92),Z4883,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1839,(R Z5698 u100 100),Z1839,Z1839⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7270 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4294 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z944,(R Z5036 u78 78),Z944,Z944⟩,⟨(R u57 Z2100 57),Z6756,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3046 121),Z7637,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4642,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1227,(R (R Z5199 u86 86) u90 90),Z1227,Z1227⟩,⟨Z2272,Z6918,Z2272,Z2272⟩,Z3489⟩,⟨⟨Z461,(R (R Z4785 u90 90) u93 93),Z461,Z461⟩,⟨Z1756,(R Z5398 u90 90),Z1756,Z1756⟩,⟨Z2560,Z7077,Z2560,Z2560⟩,Z3775⟩,⟨⟨Z654,(R (R Z4910 u20 20) u78 78),Z654,Z654⟩,⟨Z1920,Z5735,Z1920,Z1920⟩,⟨Z2830,Z7301,Z2830,Z2830⟩,Z4019⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4408 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5054 u78 78),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2171,Z6812,Z2171,Z2171⟩,⟨(R (R Z3233 u61 61) u64 64),Z7718,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4672,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u27 Z1397 27) 28),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6959,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3545⟩,⟨⟨(R Z540 u91 91),(R Z4838 u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1788,(R (R Z5522 u93 93) u100 100),Z1788,Z1788⟩,⟨Z2632,Z7173,Z2632,Z2632⟩,Z3806⟩,⟨⟨(R u7 Z725 7),(R (R Z4945 u78 78) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5772,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2863,Z7405,Z2863,Z2863⟩,(R (R Z4068 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4520,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5105 u20 20) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2217,(R Z6867 u116 116),Z2217,Z2217⟩,⟨Z3351,(R Z7806 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4739 u78 78) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1589 96),(R (R Z5361 u90 90) u100 100),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2407,Z7022,Z2407,Z2407⟩,Z3610⟩,⟨⟨(R u28 Z563 28),Z4857,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1823,(R Z5660 u100 100),Z1823,Z1823⟩,⟨Z2668,Z7221,Z2668,Z2668⟩,Z3840⟩,⟨⟨(R u96 Z794 96),(R (R Z4996 u78 78) u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u71 Z2019 71),Z5845,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,Z7495,Z2897,Z2897⟩,(R Z4113 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4260 u90 90) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),(R Z5019 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2072,Z6732,Z2072,Z2072⟩,⟨Z3018,Z7604,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4592,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5167 u20 20),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z6896,Z2253,Z2253⟩,⟨Z3422,(R Z7844 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R Z4761 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R Z5384 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z7056,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨Z602,Z4887,Z602,Z602⟩,⟨Z1885,(R Z5703 u100 100),Z1885,Z1885⟩,⟨(R Z2745 u61 61),Z7278,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3978 u20 20)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4306 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,(R Z5040 u78 78),Z966,Z966⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),Z7661,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4648,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),(R (R Z5206 u86 86) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2280,Z6924,Z2280,Z2280⟩,Z3501⟩,⟨⟨Z481,(R Z4790 u90 90),Z481,Z481⟩,⟨(R Z1760 u100 100),(R Z5402 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7112,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z663,(R (R Z4918 u20 20) u78 78),Z663,Z663⟩,⟨Z1924,Z5748,Z1924,Z1924⟩,⟨Z2850,Z7326,Z2850,Z2850⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4416 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5071 u20 20) u86 86),Z1047,Z1047⟩,⟨(R (R Z2187 u110 110) u122 122),Z6833,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7722,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4702,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R Z5333 u90 90) u93 93),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6970,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3550⟩,⟨⟨(R Z545 u91 91),(R Z4843 u100 100),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1803,(R Z5540 u93 93),Z1803,Z1803⟩,⟨Z2652,Z7183,Z2652,Z2652⟩,Z3823⟩,⟨⟨(R u71 Z742 71),(R (R Z4949 u78 78) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1986 7),Z5784,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z7438,Z2868,Z2868⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4545,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5128 u20 20) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2235,Z6874,Z2235,Z2235⟩,⟨Z3357,(R Z7817 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),(R Z4743 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1640 96),(R Z5365 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2423,Z7026,Z2423,Z2423⟩,Z3633⟩,⟨⟨Z573,Z4862,Z573,Z573⟩,⟨Z1827,(R Z5666 u100 100),Z1827,Z1827⟩,⟨Z2674,Z7229,Z2674,Z2674⟩,Z3860⟩,⟨⟨(R u96 Z804 96),(R Z5002 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2032,Z5854,Z2032,Z2032⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7516,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R Z4120 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4275 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R Z5025 u78 78),Z906,Z906⟩,⟨(R Z2079 u100 100),Z6741,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7615 u111 111),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z268,Z4608,Z268,Z268⟩,⟨(R Z1205 u20 20),(R Z5176 u20 20),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,Z6900,Z2258,Z2258⟩,Z3441⟩,⟨⟨(R u65 Z430 65),(R Z4765 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1720,(R Z5389 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z7062,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨Z620,Z4892,Z620,Z620⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7287 u111 111),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4374 u93 93) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R Z5044 u78 78),Z997,Z997⟩,⟨(R u121 Z2126 121),Z6773,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7673,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4659,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5256 u86 86) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2290 u100 100),Z6934,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3517⟩,⟨⟨(R Z490 u90 90),(R Z4794 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1765,(R Z5407 u90 90),Z1765,Z1765⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7153,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3787⟩,⟨⟨(R u7 Z710 7),(R (R Z4930 u78 78) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,Z5759,Z1931,Z1931⟩,⟨Z2854,Z7347,Z2854,Z2854⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4484 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z5079 u20 20) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2196,Z6858,Z2196,Z2196⟩,⟨Z3318,Z7782,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),Z4719,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5339 u90 90) u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6986,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3568⟩,⟨⟨(R u28 Z552 28),(R Z4847 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1814 u100 100),(R Z5564 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,Z7195,Z2659,Z2659⟩,Z3827⟩,⟨⟨Z758,(R (R Z4972 u78 78) u93 93),Z758,Z758⟩,⟨(R u7 Z1993 7),Z5816,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,Z7469,Z2874,Z2874⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨Z188,Z4559,Z188,Z188⟩,⟨(R u7 Z1145 7),(R (R Z5133 u20 20) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2240 u111 111),(R Z6883 u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3375,(R Z7824 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z367 71),(R Z4747 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u1 Z1663 1),(R Z5370 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z7037,Z2459,Z2459⟩,Z3647⟩,⟨⟨Z579,Z4867,Z579,Z579⟩,⟨Z1831,(R Z5674 u100 100),Z1831,Z1831⟩,⟨Z2683,Z7242,Z2683,Z2683⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5006 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2042,Z5866,Z2042,Z2042⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7546,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R Z4177 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4284 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z914 u90 90),(R Z5032 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7621 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4620,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1215,(R Z5188 u20 20),Z1215,Z1215⟩,⟨Z2266,Z6910,Z2266,Z2266⟩,Z3470⟩,⟨⟨Z452,(R (R Z4772 u86 86) u100 100),Z452,Z452⟩,⟨Z1743,(R Z5394 u90 90),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z7073,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3750⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4903,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1903,Z5728,Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z7295,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4392 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1017 u92 92),(R Z5049 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u46 Z2141 46),(R Z6790 u111 111),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7677,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4667,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5283 u86 86),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2295,Z6940,Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u27 Z503 27),(R Z4798 u90 90),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1777,(R Z5413 u90 90),Z1777,Z1777⟩,⟨Z2613,Z7158,Z2613,Z2613⟩,Z3799⟩,⟨⟨(R u7 Z719 7),(R (R Z4941 u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5768,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2858,(R Z7386 u116 116),Z2858,Z2858⟩,(R (R Z4058 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4504 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5083 u20 20) u90 90),Z1079,Z1079⟩,⟨Z2210,Z6863,Z2210,Z2210⟩,⟨Z3325,Z7798,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4733 u20 20) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u27 Z1564 27),(R (R Z5356 u90 90) u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7016,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3591⟩,⟨⟨(R u28 Z556 28),Z4852,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1819,(R Z5654 u100 100),Z1819,Z1819⟩,⟨(R Z2663 u116 116),(R Z7200 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3833⟩,⟨⟨Z780,(R (R Z4992 u78 78) u100 100),Z780,Z780⟩,⟨(R u71 Z2007 71),Z5833,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z7477 u116 116),Z2878,Z2878⟩,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4575,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u71 Z1158 71),(R Z5141 u20 20),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,Z6887,Z2245,Z2245⟩,⟨Z3384,(R (R Z7830 u111 111) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z386,(R (R Z4751 u20 20) u86 86),Z386,Z386⟩,⟨(R u65 Z1689 65),(R Z5375 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2498,Z7042,Z2498,Z2498⟩,Z3656⟩,⟨⟨Z587,Z4876,Z587,Z587⟩,⟨Z1835,(R Z5691 u100 100),Z1835,Z1835⟩,⟨(R Z2691 u20 20),(R Z7263 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3882⟩,⟨⟨(R u65 Z845 65),(R Z5010 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2053,Z5872,Z2053,Z2053⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7566 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4216 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25549 ok25549)
