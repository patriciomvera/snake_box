import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s35673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 8634103130781108699160) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 1053942375879884854) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098570) (lf 138001461477438) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 24740152582149) (lf 98959536521227) (lf 24740152582149) (lf 24740152582149)) (node (lf 128655344099490) (lf 9371900838335818137628) (lf 128655344099490) (lf 128655344099490)) (node (lf 1695943) (lf 9371972926716181774420) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 7674539163777948139528) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 100063074762763) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 981901273039798316) (lf 12416622745) (lf 12416622745)) (node (lf 1549304248956297240) (lf 1130488177992351752) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 17249067233) (lf 828753600833699860) (lf 17249067233) (lf 17249067233))) (node (node (lf 120409073868947) (lf 8486204919017992585240) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021381) (lf 9150503893848021368884) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709622460577) (lf 1130517865746268182) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195179) (lf 8781559994178788212768) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 954848888547016732) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314800843) (lf 8412724206189379584058) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444022773874507946) (lf 1130517868430622782) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302663) (lf 126450682658827) (lf 1302663) (lf 1302663)) (node (lf 3691405347) (lf 9150620974244193681436) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 8634103167064992415834) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 909828288926007304) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 1026937272333533268) (lf 10268893331) (lf 10268893331)) (node (lf 483373) (lf 1035951066443415596) (lf 483373) (lf 483373)) (node (lf 190221619118106) (lf 1103512759717183496) (lf 190221619118106) (lf 190221619118106)) (node (lf 3383707) (lf 8781370837496880168982) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 1143997876691894296) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 9371927873127721943092) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 1130531060154433562) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 8486313007608072929308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 8265096220299510841420) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324271) (lf 1130534361642156102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 918833285130780683) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 98963563118636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161192) (lf 8781316788803793485836) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945329673) (lf 1053965467167572064) (lf 48929945329673) (lf 48929945329673)) (node (lf 17114325175) (lf 1144042956669141036) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1130485979774369812) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 828750302701420570) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 9150404799263056248856) (lf 4228128799) (lf 4228128799)) (node (lf 15503843527) (lf 1053941276368257076) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 1103473179177041956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391821) (lf 936857586492899398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 1053925884748972056) (lf 1368199) (lf 1368199)) (node (lf 1908901) (lf 8633913981795782049820) (lf 1908901) (lf 1908901)) (node (lf 8707854107422429315212) (lf 1117004865827897420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713616) (lf 1130534363923857512) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 83418980732527781374738436) (lf 1116991672695062580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1008908577555300396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 9150639028225121796196) (lf 2023641) (lf 2023641)) (node (lf 2105565) (lf 8560009903114404757516) (lf 2105565) (lf 2105565))) (node (node (lf 7969822190145161560200) (lf 126451354222603) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4765294659) (lf 7822257255745224917044) (lf 4765294659) (lf 4765294659)) (node (lf 17114554575) (lf 1130534358286712852) (lf 17114554575) (lf 17114554575)) (node (lf 3277083) (lf 7674611234566125731872) (lf 3277083) (lf 3277083))) (node (node (lf 53328528744465) (lf 8634031073187070640152) (lf 53328528744465) (lf 53328528744465)) (node (lf 14027366537) (lf 8634031089679745056822) (lf 14027366537) (lf 14027366537)) (node (lf 66527500755045) (lf 1103496269055787046) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 8781623067663315697738) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 1035911484695953432) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 8043699252721969889338) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164155175485482) (lf 138002266783818) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81000834017446539126980612) (lf 112159246352428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3020251149) (lf 8486511165991677591580) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192781) (lf 9371981933915436531796) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 7010483398720960593928) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 981886979388424203) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 1053958868151468076) (lf 16711622809) (lf 16711622809)) (node (lf 1843417) (lf 1130494775062216712) (lf 1843417) (lf 1843417)) (node (lf 2105569) (lf 5903651740395191353366) (lf 2105569) (lf 2105569))) (node (node (lf 981886983818403986) (lf 810731499300421656) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11953940565911115702276) (lf 8412670159695316156468) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181475939) (lf 1130491477735243802) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 828753601907441700) (lf 3375405) (lf 3375405)))) (node (node (node (lf 873787397950718084) (lf 3375481) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 1035913683047645212) (lf 15369281699) (lf 15369281699)) (node (lf 1053955576194228418) (lf 8634103149472806371386) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 130307833233612) (lf 1130534361105285182) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1140957193) (lf 7516553223) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 1116978477548830748) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 8634112174264247173210) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 1071957875511640072) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 1053958868151468043) (lf 12282159251) (lf 12282159251)) (node (lf 368669) (lf 1144037459110920236) (lf 368669) (lf 368669)) (node (lf 14832853147) (lf 1130488178260787212) (lf 14832853147) (lf 14832853147)) (node (lf 3260681) (lf 828755799991205910) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 8043591147639215128600) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182341) (lf 1008905280094470196) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 1130494776672829472) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 1071957877524906022) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 98965106622475) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 9371756723147742019612) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485287) (lf 1130522267282505802) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013723795) (lf 1008905281637974068) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 918834384642424876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1531270608053633044) (lf 9150621011627589025888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854497302812360888) (lf 7010438364923710062604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573015638421454856) (lf 1144037459715145824) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1144019321196298398) (lf 6863008549512073887796) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843419) (lf 1130493676355878932) (lf 1843419) (lf 1843419)) (node (lf 3277077) (lf 8560009910810986151962) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 8633913979596758794264) (lf 10805829787) (lf 10805829787)) (node (lf 14027382981) (lf 1144013269855240244) (lf 14027382981) (lf 14027382981)) (node (lf 57731273252903) (lf 1130512369127571492) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 936859785516154954) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 1143997877296545816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908921) (lf 8265060165114212745244) (lf 1908921) (lf 1908921)) (node (lf 5436465223) (lf 981901274516242516) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 828743704423596040) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 1144013269854748683) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 102262098051116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 9372063007504822370404) (lf 1728711) (lf 1728711)) (node (lf 1153058959936815324) (lf 882806691430170636) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 50031738740763) (lf 1144040757645852683) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 8486340042399976734772) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465285836958) (lf 1103473178237517846) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3211553) (lf 909828290536620064) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884619280) (lf 8265123213309972791320) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15638143185) (lf 8486484158687564480566) (lf 15638143185) (lf 15638143185)) (node (lf 15638257893) (lf 1130531060959739942) (lf 15638257893) (lf 15638257893)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 9371999915328597213208) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 8486457139288823463994) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307900137643) (lf 138003206307928) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 13691363460) (lf 116553870049291) (lf 13691363460) (lf 13691363460)) (node (lf 4228243499) (lf 9371954881531346681884) (lf 4228243499) (lf 4228243499)) (node (lf 12396716473473078771728) (lf 1117009263874408532) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9224480056518695862450) (lf 7010501413119470108680) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 1035930175722176523) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1008926169741606956) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 1103486371437723656) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 7453178242589612261398) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 954846689523761176) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 9150539922645040398388) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181459491) (lf 138001058578458) (lf 7181459491) (lf 7181459491)) (node (lf 3473717) (lf 936849888569327652) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 1144000075715149852) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 8634112156672061128762) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 1103492972668338246) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 136347495268363) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 837768490630152236) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 1053962167089184858) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 5903624713299868942348) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768341) (lf 1008926172358901850) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216672815) (lf 1117018059967332396) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 1130496974353940492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 909828289865531414) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 8633886957998994522136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736546106338197510) (lf 8634103146174271488052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 1130507970812559392) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 882809992917844030) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 810731504870522904) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 8412535038512355262492) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323589) (lf 1026932872743518284) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663206) (lf 1103509466014089296) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1220629) (lf 1035926879402246196) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 1026920777309929516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406084) (lf 1117015860944175200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 5903651734897633214476) (lf 2056427) (lf 2056427))) (node (node (lf 88520954929289) (lf 125353386180708) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564833) (lf 8264961099116549947444) (lf 1564833) (lf 1564833)) (node (lf 1843407) (lf 138001058529300) (lf 1843407) (lf 1843407)) (node (lf 3227927) (lf 7969885237237047148570) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 8265060162915189489688) (lf 12819095707) (lf 12819095707)) (node (lf 14564335815) (lf 8412553067204515938358) (lf 14564335815) (lf 14564335815)) (node (lf 9076870068535266394310) (lf 1130534359360454692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375445) (lf 1071971072872398928) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268778629) (lf 810733703893778460) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 8634085149367948017748) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 828744803935240200) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 86321931657349) (lf 954863185621057590) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297269) (lf 981896874993221676) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108004269683425430) (lf 1144040757645934694) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 210015244697662) (lf 1044936278015803404) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 85232590957989897477251082) (lf 702645107706527768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161600707) (lf 9371783757939645825076) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769312) (lf 138001058545686) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227941) (lf 1071957877122252832) (lf 3227941) (lf 3227941))) (node (node (lf 123705863954589) (lf 9150566928849641881624) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044953874766020804) (lf 8412724203990356328502) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1908967) (lf 1130507971483648042) (lf 1908967) (lf 1908967)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 810733698323677212) (lf 55528357404707) (lf 55528357404707)) (node (lf 129206375243971) (lf 8486484160886587736122) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498250) (lf 1103490773108179006) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 385041) (lf 123151745122315) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 9150611967044938924060) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751244) (lf 8634085152666482901082) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007221) (lf 828755799051681800) (lf 2007221) (lf 2007221))) (node (node (lf 10256524826167014998022) (lf 1144016568389681163) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1126004372998078618) (lf 119854284357676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 1130517864806744072) (lf 15101272217) (lf 15101272217)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 1946378253) (lf 1035911484024389656) (lf 1946378253) (lf 1946378253)) (node (lf 15369609413) (lf 8486484157588052852788) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 1130512368456482842) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 828755801064947750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 7822230220953321111580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920104516) (lf 1053944574903140410) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574799) (lf 1130522267014070342) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 819754097288069172) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1008905279020367916) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1144034160576168026) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7010429357724455305228) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 1117012563415990362) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819325111) (lf 1117019159478976556) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1130514566540247052) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1071957876451164182) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489035404) (lf 7822239225953552613400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893165251) (lf 8634112153373526245428) (lf 13893165251) (lf 13893165251)) (node (lf 9003074085041039229124) (lf 1130517866417356832) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 1044939579503476798) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 319495) (lf 319495)) (node (lf 1908903) (lf 8043618171436002656284) (lf 1908903) (lf 1908903)) (node (lf 8707854109071898132676) (lf 1035940071998275660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983758) (lf 1103509466550960216) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801155093) (lf 1053941275965161483) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503480342) (lf 1144014369366392876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834291348) (lf 1035953266137808996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056429) (lf 7010483400919983849484) (lf 2056429) (lf 2056429))) (node (node (lf 7969714099905612644488) (lf 1144039658134208523) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105529) (lf 819754095744565300) (lf 2105529) (lf 2105529)) (node (lf 17114603679) (lf 1130512368053829652) (lf 17114603679) (lf 17114603679)) (node (lf 3490073) (lf 7010510433512864399392) (lf 3490073) (lf 3490073))) (node (node (lf 1564831) (lf 8043735262827291246616) (lf 1564831) (lf 1564831)) (node (lf 14564253833) (lf 9371783759039157452854) (lf 14564253833) (lf 14564253833)) (node (lf 9076870068535266164902) (lf 1130507971215212582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490133) (lf 8781695121958818873412) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 221195) (lf 221195)) (node (lf 129205167022243) (lf 8486457122796149047324) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 8486529211176512684116) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 6051225685288554807304) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235077) (lf 1035927978913873974) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416639129) (lf 1053954470104891436) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865689) (lf 1144050653250650224) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783935) (lf 7969669061156398088212) (lf 17114783935) (lf 17114783935))) (node (node (lf 102814874558611) (lf 7822122132363240767512) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 8412634130898297126964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101272273) (lf 1103490770423824406) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 8560145022098342395936) (lf 3227943) (lf 3227943))) (node (node (lf 123705863938201) (lf 1008889886931681304) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044953874766020744) (lf 9371972910223507357750) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 2040041) (lf 1130517867088445482) (lf 2040041) (lf 2040041)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3228009) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1026904285441196056) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 9150639002936354357302) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 134703329247300) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 42334217805837) (lf 100059182366731) (lf 42334217805837) (lf 42334217805837)) (node (lf 128655344099490) (lf 8265123215508996046876) (lf 128655344099490) (lf 128655344099490)) (node (lf 16040714439) (lf 8634112170965712289876) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 6051252706886319079432) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 1116992772206690358) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 1008922871206674476) (lf 16711622837) (lf 16711622837)) (node (lf 15101272277) (lf 1103469878763061256) (lf 15101272277) (lf 15101272277)) (node (lf 2105599) (lf 936849887495585812) (lf 2105599) (lf 2105599))) (node (node (lf 837756402579759250) (lf 702645112269930520) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11953868503918561476612) (lf 9371864822732938641460) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746396616225063072) (lf 1130522263792844822) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244331) (lf 8560226086891635212320) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 981870486713892892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314768067) (lf 8634085135074296856634) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726117) (lf 1130522266477199422) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 128649974349831) (lf 1695879) (lf 1695879)) (node (lf 3691405331) (lf 1053928082228723740) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 1026940569324912730) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 936849886690279432) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615985504407) (lf 1035944471588290644) (lf 100615985504407) (lf 100615985504407)) (node (lf 483357) (lf 1053965465221333036) (lf 483357) (lf 483357)) (node (lf 1558295504352788506) (lf 1130534357481406472) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178761) (lf 828752501456273430) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 6862999526919656341528) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 8412724202890844700724) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 1130534358689366042) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 936849888703545382) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 12282290339) (lf 8633886960198017777692) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301387) (lf 954875278705459276) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438291535) (lf 1103496271471706186) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013707411) (lf 954862086109429812) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 1116991671687872556) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 9371972933313251541088) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161176) (lf 5903633720499123699724) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 123154362925152) (lf 48930482233353) (lf 48930482233353)) (node (lf 17114325151) (lf 136347495825452) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 1130488178797658132) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 7822257240352062128152) (lf 2080595991) (lf 2080595991)) (node (lf 1892551) (lf 9150639001836842729524) (lf 1892551) (lf 1892551)) (node (lf 1892455) (lf 1130496975964553252) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 972886383511928902) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1630343) (lf 83571944325144) (lf 1630343) (lf 1630343)) (node (lf 15637880997) (lf 837755300114546716) (lf 15637880997) (lf 15637880997)) (node (lf 8707854109071898083468) (lf 9372062994310682837068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 202317723664464) (lf 5460866824533992112136) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 83418980840616371454885892) (lf 1116991671687872523) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 1026922976333217836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 9371999957110039068772) (lf 1777815) (lf 1777815)) (node (lf 2007277) (lf 8781370831999322030092) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 8043618184630142189620) (lf 5033730115) (lf 5033730115)) (node (lf 17114554527) (lf 1130488178931875862) (lf 17114554527) (lf 17114554527)) (node (lf 3293467) (lf 855785095008075808) (lf 3293467) (lf 3293467))) (node (node (lf 10625473221738958618640) (lf 954846691403137048) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638143173) (lf 9150539923744552026166) (lf 15638143173) (lf 15638143173)) (node (lf 66528037642343) (lf 1130517866820010022) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391835) (lf 8781695125257353756746) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 9150620972045170425880) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8633995063081749282874) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245291) (lf 134704134553680) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112710479093893) (lf 112155286667275) (lf 112710479093893) (lf 112710479093893)) (node (lf 3020201997) (lf 8634085118581622439964) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 1053958868554301524) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 7969714090555602108424) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 1026922978682372154) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 116555749425196) (lf 1531963) (lf 1531963)) (node (lf 2040025) (lf 1130496974085505032) (lf 2040025) (lf 2040025)) (node (lf 3162371) (lf 6125012669280108625942) (lf 3162371) (lf 3162371))) (node (node (lf 981886983952621714) (lf 819738698689380376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13758931139) (lf 8486457135990288580660) (lf 13758931139) (lf 13758931139)) (node (lf 6778806339) (lf 1130493676758532122) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 828755800930730020) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 1053928081825562652) (lf 125906229436579) (lf 125906229436579)) (node (lf 1053962173398221003) (lf 1026922977138868282) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 1130512371275055172) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 9060614188) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 1144000075715706908) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 1035947768579670106) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7674701293364533772296) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 116557293158484) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 1035953265466703916) (lf 1564735) (lf 1564735)) (node (lf 14698569931) (lf 1130491476795719692) (lf 14698569931) (lf 14698569931)) (node (lf 3293449) (lf 855785094336987158) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 8264952076524132401176) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670172895966150788) (lf 9150593965840568942644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339076) (lf 1130496975696117792) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162439) (lf 855785095679164458) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 126452897726475) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 6863008536317934354460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849485) (lf 1008918474234003532) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411994831) (lf 1130531063375659082) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12013756563) (lf 1008905279020367883) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 954863182198259756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1531272257522401300) (lf 9371981940512506298464) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9445854497302812229816) (lf 7305586270103599759372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88520954929301) (lf 1035953267681312868) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564857) (lf 7527091336166825705524) (lf 1564857) (lf 1564857)) (node (lf 15101288655) (lf 1130494775867523092) (lf 15101288655) (lf 15101288655)) (node (lf 3326229) (lf 828752501724708890) (lf 3326229) (lf 3326229))) (node (node (lf 10805829783) (lf 837753101091291160) (lf 10805829783) (lf 10805829783)) (node (lf 14564253893) (lf 9372062981116543303732) (lf 14564253893) (lf 14564253893)) (node (lf 61029808365607) (lf 1103509463061299236) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211601) (lf 972888582535184458) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188959098322862084) (lf 85770967023644) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1908873) (lf 8486421093999130017820) (lf 1908873) (lf 1908873)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7969660047360073564168) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 837769590141796359) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 1116994970222805036) (lf 12416639157) (lf 12416639157)) (node (lf 1728663) (lf 1053968764158951526) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 909828289194442764) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 1117021359509012586) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 8633913994989921583156) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 936849888300892192) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164750401552) (lf 8412697165899917639704) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564335753) (lf 8634058111277509328950) (lf 14564335753) (lf 14564335753)) (node (lf 15638257893) (lf 1103512761730449446) (lf 15638257893) (lf 15638257893)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1116976278525575192) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 954865383100809274) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411962027) (lf 134705745166440) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 13691486349) (lf 119855827861548) (lf 13691486349) (lf 13691486349)) (node (lf 7449468971) (lf 8486529180390187106332) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 1144030862041284692) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 7231862342004387381256) (lf 2040053) (lf 2040053))) (node (node (lf 30238247673875) (lf 1053944576446644282) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276699) (lf 1026940568519524396) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 1130507969201946632) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 6125039690877872898070) (lf 3252619) (lf 3252619))) (node (node (lf 2214830107) (lf 981868287690637336) (lf 2214830107) (lf 2214830107)) (node (lf 125907840311491) (lf 9371900851529957670964) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 972878685588357156) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 6715425576528734748700) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 1035930176393625658) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929839) (lf 1130514570432561222) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436088337) (lf 139646432804871) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 918833285130780716) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 9150639022727563657306) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 6051198665889813790732) (lf 2089207) (lf 2089207))) (node (node (lf 13745439023113) (lf 1035947770123173978) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672799) (lf 1144039658134208556) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 138001058463756) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084564) (lf 810731503327019032) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468229558381068294) (lf 1026919678603984948) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 1603338648727093284) (lf 1130511269347491872) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293511) (lf 891817192172601406) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 819738704125280280) (lf 1105927) (lf 1105927)) (node (lf 15637733541) (lf 819740901605031964) (lf 15637733541) (lf 15637733541)) (node (lf 114912724033677) (lf 9150611993433217990732) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877774) (lf 1130531063778312272) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 46732801122323) (lf 1035926877187244043) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 1053942375476805676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406036) (lf 1144037459111051360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 6125039685380314759180) (lf 2056411) (lf 2056411))) (node (node (lf 119307817394327) (lf 125351842578443) (lf 119307817394327) (lf 119307817394327)) (node (lf 2105535) (lf 8412535051706494795828) (lf 2105535) (lf 2105535)) (node (lf 2089185) (lf 1103486372243030036) (lf 2089185) (lf 2089185)) (node (lf 3277079) (lf 828752502127362080) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 8412634115505134338072) (lf 1302683) (lf 1302683)) (node (lf 15638077639) (lf 8486340043499488362550) (lf 15638077639) (lf 15638077639)) (node (lf 9076870068535266394278) (lf 1130496976098770982) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391829) (lf 1044953873154637912) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122437) (lf 810733698323546123) (lf 1122437) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 8043735265026314502172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 1008922872280514644) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 7674521149379438624776) (lf 2023669) (lf 2023669))) (node (node (lf 99516339658901) (lf 981884780365135883) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515703) (lf 1008918473160097836) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 9372063008604333998182) (lf 1777753) (lf 1777753)) (node (lf 210015244632126) (lf 7969885229540465754124) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 85232590957989897410068490) (lf 6641530511643681980440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235342531) (lf 7822338320538517733428) (lf 15235342531) (lf 15235342531)) (node (lf 193520556703776) (lf 1103486372377247766) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309861) (lf 7305766425083811184672) (lf 3309861) (lf 3309861))) (node (node (lf 10805829785) (lf 8412724187497681911832) (lf 10805829785) (lf 10805829785)) (node (lf 972891882010476680) (lf 8486529194683838267446) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16712016101) (lf 1130511270018580522) (lf 16712016101) (lf 16712016101)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 819740897712635932) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314784459) (lf 8634058113476532584506) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224444023324234498218) (lf 1130512370872401982) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647185) (lf 125353386082348) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 9371972895929856196636) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1008926170815397978) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 1035940071326973963) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1126004372998013082) (lf 1117012562409111596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1794139) (lf 1130522262853320712) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7453205264187376533526) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1053925882802307096) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931077) (lf 8634058110177997701172) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 1103492969715548186) (lf 15772475619) (lf 15772475619)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 8043591149838238384156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104460) (lf 9150639005135377612858) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324327) (lf 1103509465343000646) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 819754091852234763) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 1026919677798285356) (lf 3557187605) (lf 3557187605)) (node (lf 48933972369477) (lf 9372063002007264231514) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023607) (lf 7305577262904345001996) (lf 2023607) (lf 2023607))) (node (node (lf 48929945346057) (lf 1026943869403299936) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325087) (lf 1144040757645852716) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 1130517865075179532) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 7453340372176197894166) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 8264961083723387158552) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 1035926877858742324) (lf 1630403) (lf 1630403)) (node (lf 9003074085041039229092) (lf 1130522264463933472) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244363) (lf 909834889216999492) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 1026904286984699928) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 8264979100320919928860) (lf 12416508041) (lf 12416508041)) (node (lf 8117504253868195217548) (lf 9150621000632472748108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 1103512765085892696) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 98963563118599) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 918836583665713196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777875) (lf 9150621013826612281444) (lf 1777875) (lf 1777875)) (node (lf 2056413) (lf 7305631306099873546252) (lf 2056413) (lf 2056413))) (node (node (lf 7969822190145161576596) (lf 1053968765702455398) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2105505) (lf 9150404814656219037748) (lf 2105505) (lf 2105505)) (node (lf 1794255) (lf 1130514567077117972) (lf 1794255) (lf 1794255)) (node (lf 3162395) (lf 7674593220167616217120) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 8265096191712208519192) (lf 1318945) (lf 1318945)) (node (lf 15637995657) (lf 8486421108292781178934) (lf 15637995657) (lf 15637995657)) (node (lf 9076870067985174806694) (lf 1103490771497566246) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178841) (lf 8781560015069509140550) (lf 3178841) (lf 3178841)))) (node (node (node (lf 352267) (lf 1035913683047514123) (lf 352267) (lf 352267)) (node (lf 12483649698) (lf 8634031075386093895708) (lf 12483649698) (lf 12483649698)) (node (lf 13893198023) (lf 8634103163766457532500) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 6125012661583527231496) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 1053942377423388726) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515701) (lf 112157702848556) (lf 1515701) (lf 1515701)) (node (lf 66526963769369) (lf 1103463281693196296) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114718399) (lf 828747003763834900) (lf 17114718399) (lf 17114718399))) (node (node (lf 120407060603027) (lf 8043483061248158040088) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 8486421107193269551156) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 1130512368188047382) (lf 15101272225) (lf 15101272225)) (node (lf 3260711) (lf 8781505950983259668512) (lf 3260711) (lf 3260711))) (node (node (lf 15100813469) (lf 9150593950447406153752) (lf 15100813469) (lf 15100813469)) (node (lf 1044953874766004360) (lf 8634112154473037873206) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1925227) (lf 1130522265135022122) (lf 1925227) (lf 1925227)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 9150611964845915668504) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 9371999931821271629878) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 134703463465030) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 80999653353768227677749252) (lf 102258474057739) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 8486484144393913319452) (lf 3020251173) (lf 3020251173)) (node (lf 1958095) (lf 1035944470044786772) (lf 1958095) (lf 1958095)) (node (lf 2056419) (lf 6125039683181291503624) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 1144014369366392843) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515673) (lf 1026937269984591916) (lf 1515673) (lf 1515673)) (node (lf 1777877) (lf 1130491476527284232) (lf 1777877) (lf 1777877)) (node (lf 17249018081) (lf 972878684514615316) (lf 17249018081) (lf 17249018081))) (node (node (lf 981871590655615122) (lf 9150287705672744402968) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11953940561512599404548) (lf 8043735278220454035508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859683) (lf 1103509462121775126) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 8781587015776552484896) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1008892084880769052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478226456770) (lf 1008908578629353530) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726093) (lf 1103509464806129726) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 128651921014828) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 9150638988642703196188) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 9150612001129799385178) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 972878683709308936) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671562903) (lf 1035944469373550603) (lf 10671562903) (lf 10671562903)) (node (lf 434221) (lf 123152819290156) (lf 434221) (lf 434221)) (node (lf 1558295504352788506) (lf 1130484879725854732) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 7231862349700968775702) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682651) (lf 7527082313574408159256) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289221) (lf 8486511179185817124916) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 1130493677161185312) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 972878685722574886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 810733702350274588) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323595) (lf 9150539935839179931724) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438291503) (lf 1130517869235929162) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 954862082686615563) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319140) (lf 1144013269854748716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531272257522515988) (lf 8634112177562782056544) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307046488) (lf 6124994649384040972300) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10330573015638421454868) (lf 123152819290123) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911309471) (lf 139646433361964) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832738461) (lf 1103469879568367636) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 7453205266386399789082) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 8264979098121896673304) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 9371999930721760002100) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616135) (lf 134702523777060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 1044943977549987910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 83570400100363) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 9150422815860589019164) (lf 15637717129) (lf 15637717129)) (node (lf 1695823) (lf 8412697198885266473044) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 5534689829625983565832) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 1144013269854748679) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 1035930175722176556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564253847) (lf 1117018059967430756) (lf 14564253847) (lf 14564253847)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261))) (node (node (lf 50029725442067) (lf 1117019159478976523) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 8264979113515059462196) (lf 5033746499) (lf 5033746499)) (node (lf 2089167) (lf 1103469879702585366) (lf 2089167) (lf 2089167)) (node (lf 3522845) (lf 882806692772347936) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 9150539907251877609496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564237449) (lf 9371900852629469298742) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642341) (lf 1130522264866586662) (lf 66528037642341) (lf 66528037642341)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3506539) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 9371981900930087698456) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 918836586081779770) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900334283) (lf 138002669437008) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10470137988) (lf 116553870049287) (lf 10470137988) (lf 10470137988)) (node (lf 1351104630041640972) (lf 1008892085954936860) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396644407632502292496) (lf 9150639019429028773972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 6125057697579801018376) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 1026922976333217803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341787) (lf 1117009263874179116) (lf 4228341787) (lf 4228341787)) (node (lf 1777817) (lf 134702523547656) (lf 1777817) (lf 1777817)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 837753097467297816) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 8634031088580233429044) (lf 14295802051) (lf 14295802051)) (node (lf 6778806307) (lf 1130494776270176282) (lf 6778806307) (lf 6778806307)) (node (lf 3506477) (lf 855785095276511268) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 85769423519772) (lf 12148056197) (lf 12148056197)) (node (lf 1053962173398212802) (lf 9150611983537613340730) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856929895) (lf 1103509465208782916) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 7516553227) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 9372062967922403770396) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 9150621008329054142554) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 8781695088973470040072) (lf 2040055) (lf 2040055))) (node (node (lf 6715326495144419672198) (lf 116555749425163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148527) (lf 1053967664244621356) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698569883) (lf 1130493675819008012) (lf 14698569883) (lf 14698569883)) (node (lf 3326217) (lf 882806692101259286) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 8412526029114077249560) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 138001058627616) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211591) (lf 891813892698193962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 702645113813434392) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 7822239228152575868956) (lf 1368229) (lf 1368229)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773485263) (lf 1103512764146368586) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14161240211) (lf 1026919680147488820) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 981884780365135916) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 9150639026026098540640) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445854496202495295672) (lf 8559964867118130970636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84122774184073) (lf 1035953265466703883) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819308705) (lf 7822239241346715402292) (lf 12819308705) (lf 12819308705)) (node (lf 17114603739) (lf 1130496974890811412) (lf 17114603739) (lf 17114603739)) (node (lf 3162391) (lf 828753601236353050) (lf 3162391) (lf 3162391))) (node (node (lf 1319071) (lf 9150422813661565763608) (lf 1319071) (lf 1319071)) (node (lf 15637995717) (lf 7527109351664846848054) (lf 15637995717) (lf 15637995717)) (node (lf 61029808136231) (lf 1130531060825522212) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 1071967774337515594) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188963496369373188) (lf 85764859985931) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637880969) (lf 8633995046589074866204) (lf 15637880969) (lf 15637880969)) (node (lf 5302214727) (lf 8412724220483030745172) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 5903633718300100444168) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 837769590141796363) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 1144016568389681196) (lf 12416639157) (lf 12416639157)) (node (lf 2023623) (lf 9150639029324633423974) (lf 2023623) (lf 2023623)) (node (lf 210015244697710) (lf 936849886958714892) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 85231410240267290920763402) (lf 136348502524016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 837768494254080052) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1130496975025029142) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 972878685319921696) (lf 3277089) (lf 3277089))) (node (node (lf 88521357631641) (lf 8634058094784834912280) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638077577) (lf 981884781841825846) (lf 15638077577) (lf 15638077577)) (node (lf 16712016103) (lf 1130534359494672422) (lf 16712016103) (lf 16712016103)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1143997876692451352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 9371900854828492554298) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411765419) (lf 134706147819630) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112160656171140) (lf 119852807585803) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228243495) (lf 8634103132980131954716) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 9372062998708729348180) (lf 15101206735) (lf 15101206735)) (node (lf 2007269) (lf 828753600028393480) (lf 2007269) (lf 2007269))) (node (node (lf 30238650343447) (lf 1053944574500093963) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911211163) (lf 1035947767908483116) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368537) (lf 1130512367248523272) (lf 14564368537) (lf 14564368537)) (node (lf 3260675) (lf 828750302432985110) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1008889885857513496) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 8265123228703135580212) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 1130511268944838682) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 1044936279626416164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 6862999529118679597084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 9150620990736868098106) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 1103496271203270726) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 139647037456428) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 954862082686615596) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 9371999951612480929882) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 6124985642184786214924) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346069) (lf 1035947767908483083) (lf 48929945346069) (lf 48929945346069)) (node (lf 11732412989545260630046) (lf 1053968763756265516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853205) (lf 1130507969470382092) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 972878684648833046) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 9150395792063801491480) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468229558850871302) (lf 9150611980239078457396) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 128108474179749) (lf 1130512368859136032) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 936853188446388286) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 837753102634795032) (lf 73735) (lf 73735)) (node (lf 1515687) (lf 9371765730346996776988) (lf 1515687) (lf 1515687)) (node (lf 130306155323533) (lf 9371972922318135263308) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663182) (lf 1103512764549021776) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 29139004497941) (lf 1053941275965161479) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 100063074762796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9002984002601856041108) (lf 9372063005305799114848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 6272613637970259607564) (lf 2056379) (lf 2056379))) (node (node (lf 88520954912905) (lf 1117018060974129252) (lf 88520954912905) (lf 88520954912905)) (node (lf 17248542881) (lf 8486322028001467220020) (lf 17248542881) (lf 17248542881)) (node (lf 1843359) (lf 1130507970007253012) (lf 1843359) (lf 1843359)) (node (lf 3293463) (lf 7231862355198526914592) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 8486421091800106762264) (lf 12819095703) (lf 12819095703)) (node (lf 14027382921) (lf 8633913996089433210934) (lf 14027382921) (lf 14027382921)) (node (lf 8781695141208057757862) (lf 134702523793446) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424597) (lf 1071975470918910040) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253513) (lf 819740897712504843) (lf 1253513) (lf 1253513)) (node (lf 90068884532267570048622602) (lf 8265096193911231774748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 9150593983432754987092) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 7969669054559328321544) (lf 2056437) (lf 2056437))) (node (node (lf 117108525703317) (lf 1026920779659116598) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 1026932871938015276) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 1117021358502314090) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249067247) (lf 5903633724897170210836) (lf 17249067247) (lf 17249067247))) (node (node (lf 102815008792731) (lf 6715317487938654404632) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161633475) (lf 8043699249423435006004) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401054597152) (lf 1130507970141470742) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 7453340377673756033056) (lf 3162407) (lf 3162407))) (node (node (lf 15100813471) (lf 8486511163792654336024) (lf 15100813471) (lf 15100813471)) (node (lf 1044949476048404616) (lf 1026920778115612726) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16712016101) (lf 1130512369530224682) (lf 16712016101) (lf 16712016101)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 837755296490553372) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 981886980865081402) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444023324234301610) (lf 1103492972131467326) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 385055) (lf 125351036813323) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 8634112140179386712092) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 882806691161735176) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856606773254) (lf 1117004866834595916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126002723126591642) (lf 1144034160575987756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 190221619183690) (lf 1103509461182251016) (lf 190221619183690) (lf 190221619183690)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023))) (node (node (lf 2214830093) (lf 83570400264216) (lf 2214830093) (lf 2214830093)) (node (lf 15369674949) (lf 981883682330198068) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 1130514567479771162) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 8264952078723155656732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 9371999934020294885434) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 61030076833839) (lf 1130531063107223622) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 837768495797583924) (lf 5570224147) (lf 5570224147)) (node (lf 29140480991253) (lf 1035926877187244076) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 8486529217773582450784) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325179) (lf 128650377510956) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 7674701301061115166742) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 8412535036313332006936) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 9150620987438333214772) (lf 15503777987) (lf 15503777987)) (node (lf 9003056068993060733092) (lf 1103509462792863776) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 936856486981271620) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 1035911486239457304) (lf 1122439) (lf 1122439)) (node (lf 1515685) (lf 8412553052910864777244) (lf 1515685) (lf 1515685)) (node (lf 8707800064226900869260) (lf 1053954470507790412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138960) (lf 1130534362850115672) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801122309) (lf 98965107114036) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 954865381221548076) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352151) (lf 9371981942711529554020) (lf 14564352151) (lf 14564352151)) (node (lf 2105589) (lf 7453205258689818394636) (lf 2105589) (lf 2105589))) (node (node (lf 7969822186296669536392) (lf 1053968763756265483) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140750240546976) (lf 9371765743541136310324) (lf 140750240546976) (lf 140750240546976)) (node (lf 2089179) (lf 1103509461987557396) (lf 2089179) (lf 2089179)) (node (lf 3195163) (lf 8781397864592202580000) (lf 3195163) (lf 3195163))) (node (node (lf 53328528793625) (lf 8412670144302153367576) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564335813) (lf 8265096208204882935862) (lf 14564335813) (lf 14564335813)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841)) (node (lf 3227993) (lf 8781695123058330501190) (lf 3227993) (lf 3227993)))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 15704875170) (lf 954848890426392604) (lf 15704875170) (lf 15704875170)) (node (lf 1695947) (lf 1026937270790029396) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 828747002958528520) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626117) (lf 1053942375476805643) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 1117004865827602476) (lf 12416622745) (lf 12416622745)) (node (lf 1549291054346960920) (lf 1103464381204840456) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 9445881521099734106302) (lf 828750302298767380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120409073885339) (lf 8264843990133075312664) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021443) (lf 8633995059783214399540) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821457) (lf 1103492969447112726) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 7674737335355692335136) (lf 3309863) (lf 3309863))) (node (node (lf 15100813465) (lf 9371954879332323426328) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 1035927977370370102) (lf 1663051) (lf 1663051)) (node (lf 61030076801099) (lf 1130531061228175402) (lf 61030076801099) (lf 61030076801099)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 9371972893730832941080) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1144014369366868022) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 138001998348358) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 112155286667271) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8412724189696705167388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9150621005030519259220) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 828750301493461000) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 981886982408585274) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2039993) (lf 1035944469373550636) (lf 2039993) (lf 2039993)) (node (lf 14564368537) (lf 1103473177297993736) (lf 14564368537) (lf 14564368537)) (node (lf 2105593) (lf 8781623037976501747732) (lf 2105593) (lf 2105593))) (node (node (lf 981886983952629915) (lf 9371648634557661675544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11953940565910645915652) (lf 8265096207105371308084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040483) (lf 1130534358420930582) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 8781695102167609573408) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 1026906483658686492) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300482) (lf 8486529196882861523002) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676941) (lf 1130531062570352702) (lf 15906676941) (lf 15906676941))) (node (node (lf 13825720454) (lf 128649974349835) (lf 13825720454) (lf 13825720454)) (node (lf 12550840499) (lf 9371999917527620468764) (lf 12550840499) (lf 12550840499)) (node (lf 1745107) (lf 9371972930014716657754) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 1044936277747367944) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 1053958868151468039) (lf 12282175639) (lf 12282175639)) (node (lf 434205) (lf 1117015860944044076) (lf 434205) (lf 434205)) (node (lf 14832853195) (lf 1130485979237498892) (lf 14832853195) (lf 14832853195)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 7822230218754297856024) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 8634085131775761973300) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1103473178908606496) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 1044936279760633894) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 9150395794262824747036) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 981896876469731404) (lf 114912724082829) (lf 114912724082829)) (node (lf 110620845065368920025317422) (lf 1103500669518282826) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 981883680853491723) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 837769590141796396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12544182333624451366932) (lf 1035951067114553440) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9445854497302812360920) (lf 828744804203675660) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573011789929414664) (lf 1117015861950873696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866551) (lf 1144050653250650156) (lf 140200551866551) (lf 140200551866551)) (node (lf 8265136760400524181660) (lf 1130491477332590612) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227925) (lf 7674566195271317061658) (lf 3227925) (lf 3227925))) (node (node (lf 4228112407) (lf 8486340027006813945880) (lf 4228112407) (lf 4228112407)) (node (lf 15503843527) (lf 1116991671688364084) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 1130507971080994852) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 1071965575314260038) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9739988966106397196292) (lf 1116976279532273688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515657) (lf 9371783744745506291740) (lf 1515657) (lf 1515657)) (node (lf 5436465227) (lf 8634058127770183745620) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 5903624711100845686792) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 1144013270459334708) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1053944574500093996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667223) (lf 1144039658134306916) (lf 16577667223) (lf 16577667223)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 8412553066105004310580) (lf 13356277955) (lf 13356277955)) (node (lf 2089119) (lf 1130491477466808342) (lf 2089119) (lf 2089119)) (node (lf 3178785) (lf 891813892027105312) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164884652056) (lf 9371900836136794882072) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15637979273) (lf 8412697182392592056374) (lf 15637979273) (lf 15637979273)) (node (lf 1621361844068098148) (lf 1103509463195516966) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3473755)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 9150638986443679940632) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 8265096210403906191418) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900334251) (lf 134704671424600) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 112160656171140) (lf 116557292929068) (lf 112160656171140) (lf 112160656171140)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 12396716465226540220432) (lf 9371999948313946046548) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 1035930177937129530) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959775259) (lf 1144030862041055276) (lf 3959775259) (lf 3959775259)) (node (lf 16711884953) (lf 138001058430984) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 7010456384819777716246) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 918817891967926296) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369543875) (lf 954862084565925940) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 1130496975293464602) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 891813892295540772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 1116978477548273692) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 9371972912422530613306) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 1130534361507938372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214731785) (lf 136348502523948) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 819754091852234796) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 9371981937213971415130) (lf 1794259) (lf 1794259)) (node (lf 16712130743) (lf 5534689831825006821388) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1117009264881107028) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 125351842578476) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698504347) (lf 1130494775330652172) (lf 14698504347) (lf 14698504347)) (node (lf 3178765) (lf 891813891356016662) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 8486313005409049673752) (lf 121506840682637) (lf 121506840682637)) (node (lf 1468216364241534982) (lf 8486529193584326639668) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 13134550210374361710628) (lf 1103486373048336416) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3227975) (lf 8781695107665167712298) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 83571943768088) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 8264961085922410414108) (lf 12416508069) (lf 12416508069)) (node (lf 121510062301381) (lf 8486529206778466173004) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452495) (lf 1130534361910591562) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 1026919677798285323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1008906378532012076) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 9371999954911015813216) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 8781325796003048243212) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462613) (lf 1053967664244621323) (lf 101715094462613) (lf 101715094462613)) (node (lf 17248542905) (lf 8043600170231632674868) (lf 17248542905) (lf 17248542905)) (node (lf 15101288607) (lf 134702523645972) (lf 15101288607) (lf 15101288607)) (node (lf 3211543) (lf 828755800259641370) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 7822338305145354944536) (lf 10671579287) (lf 10671579287)) (node (lf 13356277897) (lf 8043618185729653817398) (lf 13356277897) (lf 13356277897)) (node (lf 131407143297191) (lf 1103512761596231716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 972891881070067792) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188963496839159814) (lf 810733698323546119) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1044936279761125512) (lf 918820093407363100) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 6051207670890045292552) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 918834388602028086) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 954875276826345516) (lf 101717107974297) (lf 101717107974297)) (node (lf 1630359) (lf 1117019159479058534) (lf 1630359) (lf 1630359)) (node (lf 1720444884563640382) (lf 972878683977744396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590831888008332066826) (lf 1144050653854679160) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 9150422829054728552500) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769360) (lf 134702523662358) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326241) (lf 1044936279357980704) (lf 3326241) (lf 3326241))) (node (node (lf 10805829789) (lf 981868289167409176) (lf 10805829789) (lf 10805829789)) (node (lf 15638143113) (lf 9371927874227233570870) (lf 15638143113) (lf 15638143113)) (node (lf 16712016103) (lf 138001058709546) (lf 16712016103) (lf 16712016103)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8412697184591615311930) (lf 120410282221763) (lf 120410282221763)) (node (lf 129207851638955) (lf 138004682702958) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 123154362794028) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 1026906484464451612) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 8412724223781565628506) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 7674593206973476683784) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 1116994971229945914) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1126004372998078634) (lf 1053962166686400556) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711950553) (lf 1130514566271811592) (lf 16711950553) (lf 16711950553)) (node (lf 3293443) (lf 7010483406417541988374) (lf 3293443) (lf 3293443))) (node (node (lf 1946378261) (lf 1026904284635430936) (lf 1946378261) (lf 1946378261)) (node (lf 14295867589) (lf 8412697181293080428596) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 1103490770692259866) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 8781695104366632828964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7527082315773431414812) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9371981919621785370682) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897103) (lf 1130517868967493702) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 139646432804875) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 981883680853491756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 1117012562409291866) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 828743704692031500) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 119855828041818) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732696719070832476190) (lf 126451354222636) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832853197) (lf 1130512367516958732) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 1044936278686892054) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 9371756720948718764056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 9371972909123995729972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497435301) (lf 1130514567882424352) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162443) (lf 972881985465417790) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 954846692946640920) (lf 188423) (lf 188423)) (node (lf 1368201) (lf 7822257242551085383708) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 8634112166567665778764) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017630414) (lf 1130534362313244752) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 46731190542357) (lf 1053941277911760948) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512780695877238806) (lf 1116992771199516716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002017000365523092) (lf 8634112179761805312100) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 828750301761896460) (lf 2105595) (lf 2105595))) (node (node (lf 6789122479188201341064) (lf 1144039658738401380) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515681) (lf 8633895980591412068404) (lf 1515681) (lf 1515681)) (node (lf 17114603727) (lf 1130511268542185492) (lf 17114603727) (lf 17114603727)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 9150503878454858579992) (lf 1302679) (lf 1302679)) (node (lf 15638143175) (lf 837769593765707830) (lf 15638143175) (lf 15638143175)) (node (lf 9076843046387410583718) (lf 138001058676774) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473749) (lf 1071984267011932264) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106507) (lf 954848891969896476) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 8412670146501176623132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712335) (lf 9371954912317672259668) (lf 1712335) (lf 1712335)) (node (lf 2007267) (lf 5903651732698609958920) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190661) (lf 1026920777309929483) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711622839) (lf 1035940071326973996) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 9372063010803357253738) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067199) (lf 828744804740546580) (lf 17249067199) (lf 17249067199))) (node (node (lf 120407194837147) (lf 6862891440528599253016) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235375299) (lf 8265060178308352278580) (lf 15235375299) (lf 15235375299)) (node (lf 15101305041) (lf 1130511268676403222) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 7674701306558673305632) (lf 3211559) (lf 3211559))) (node (node (lf 10805813401) (lf 8634085116382599184408) (lf 10805813401) (lf 10805813401)) (node (lf 1044953874094915720) (lf 9150611981338590085174) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908965) (lf 1130514568553513002) (lf 1908965) (lf 1908965)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 918820090991181852) (lf 55528357404677) (lf 55528357404677)) (node (lf 129206509461699) (lf 9371927876426256826426) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224435015574619766954) (lf 1130514569895690302) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81605370723245044590002182) (lf 126452897726508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 1035913683719208988) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 8486529214475047567450) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 1008922873824018516) (lf 100615582834835) (lf 100615582834835)) (node (lf 483381) (lf 1026943867054456876) (lf 483381) (lf 483381)) (node (lf 190221619183642) (lf 1130531058946473992) (lf 190221619183642) (lf 190221619183642)) (node (lf 3514795) (lf 7969714098252183502870) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 1116976278525018136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295801989) (lf 9150566944242804670516) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 1130517866014703642) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 8412526031313100505116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920055308) (lf 1116994970223247418) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826438324303) (lf 1103512763877933126) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10134659219) (lf 837768490630152203) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 1053941275965161516) (lf 3557072917) (lf 3557072917)) (node (lf 46734814781461) (lf 1026943867859796064) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264484952) (lf 8559955859918876213260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233365) (lf 1035951066443415563) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819292319) (lf 1117021358502264876) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 1103464382010146836) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 6125039693076896153626) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 8486322012608304431128) (lf 2214846487) (lf 2214846487)) (node (lf 1695943) (lf 9371981916323250487348) (lf 1695943) (lf 1695943)) (node (lf 9003074083391570215076) (lf 1130534359092019232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 972885284000301124) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 1035911484024225803) (lf 1237127) (lf 1237127)) (node (lf 1351817) (lf 8486340029205837201436) (lf 1351817) (lf 1351817)) (node (lf 8707854109071898132620) (lf 9150639015030982262860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713640) (lf 1103512766159634536) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 83417800140907063963435012) (lf 98963563118603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 981886979388424236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 1053967664647323748) (lf 1777863) (lf 1777863)) (node (lf 2105581) (lf 7674566187574735667212) (lf 2105581) (lf 2105581))) (node (node (lf 7969822190145161576584) (lf 126452897808486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1597507) (lf 7527109350565335220276) (lf 1597507) (lf 1597507)) (node (lf 1794207) (lf 1130531059751780372) (lf 1794207) (lf 1794207)) (node (lf 3244315) (lf 828755800662294560) (lf 3244315) (lf 3244315))) (node (node (lf 53328528777241) (lf 8486457120597125791768) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638077637) (lf 8412670160794827784246) (lf 15638077637) (lf 15638077637)) (node (lf 62129454243941) (lf 1130514568285077542) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277145) (lf 7969930299621600002122) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1155085) (lf 98965106622508) (lf 1155085) (lf 1155085)) (node (lf 15704998059) (lf 9150539909450900865052) (lf 15704998059) (lf 15704998059)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 7010456377123196321800) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 100064618741814) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 1144026463994478636) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248486494232) (lf 1130485978969063432) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 17249067257) (lf 7969714097152671875092) (lf 17249067257) (lf 17249067257))) (node (node (lf 120409073901723) (lf 8412417942723020161048) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 918833287546896436) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 1130514567211335702) (lf 15101206689) (lf 15101206689)) (node (lf 3326247) (lf 7674755349754201849888) (lf 3326247) (lf 3326247))) (node (node (lf 1008894837821505688) (lf 8486529178191163850776) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 50033081294923) (lf 9371981917422762115126) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p35673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c59e8b2d0bca2cfa6e6d09b1a021a2433e86cf0da20b8c5a08ad3065e3802680c6d10daa2b9a61dc5d30bae244e241865485b71a2433e86cf0da21b54190901312260b6c84d914703a2447c1728247187230c4328913e85b7244c1908d9106a2362436886d5060a099c16d8d011391244e19086750d121a1436c86d10daa244c6c8825d04d2362c2dd8c29043a316c5b54c23849a0b82489cc3b0da21b5448986d30db61b5c36c835d039230e40c390c9014e07ec611847708fa117c7068489181530ee33a86850db21b4436a825d04d216ec614830705f630ec5b58dcd187134066b181371a01452670f846f1c51451e36786d5228b07441a45143806601aa6e6c21d0bca37328a0c5e11ff9426e0e7909aa27f18d485e4d25826e04cc6a390c91a4944f62298090907b20fc41e90688e8b1d1441c8724a277363c2ff8d9ca273121432a5137890a15a216dc6cf0daa075416d8348a26b030485a4d43a26a350c692818f1a51350e0cd81911a8544d66a38d89032a34aa88fc6cf0daa447a899cdb7037e35fa88cd1191ac606f46b35131837636ac0de81bf1b1e426c6b650dda1ba016439e877b013e190c120512f8da61b446fb902b1be944b64138778a25704cc08b51298ed6449e4138726a24b17fc6ef5123826e078a890c6d30da211bc2388ddf20563772870c057013e438408e4e3d8b8e173471e511f85e60d2288ec0a50691446e36986d1205610ac69b84471c6d44660df81c31b11300636886cf180a300431a8bfaa22f377c2e68e328e6320e439851158da61b446c68d9d0b9a40ac6cc51139fda1fe2888c4ef1c6d429e33890a70ff1443e1878c1aa21b012404650dfa1be1de2885c05921d944260de8191013e021c883c737106e1cba882c04b0121440e020808ca20328a4520821d152543fe36a86d10d9e30dc3178c30a1fb010402181b6a1b718bc59b50a5a01a34aa3bac47321491c6e23784711c651c663da809f0e361d02386c7750efa1c3438c87230f66436a87dc477014d43e639d809e8e27027c39b873b0e1a1c4c39187af21b7436c03550f7813e0ec439d90f5904e1eba879c77d0fd61eca878c05900b63772877c201050543b6103823aa1d70d941d850a58da61b4485250e980460a0a873c0670006045a872c473014d438e4138750a1c31d4486fc8270e7543768118116a1b7001c1d850d98bfe35fa86bc07900f6363a86ac1ab2119434e41b874c9a9306340c7808d008e3522868c057006202bc09b90cf80ce433604f9093a1261c8a3b0c8110ec138be102807b08a6111c7178e4f007e0d8c00950cb8386045a864c1a3216d431e41b8774a18b20e43ae50c3906e1eaa860c75d217f20e439c50bd8696385a85dc76703c942e6053846503c6027c8498766a16f1b543698186a1131a2433e805f00c20b9484450b583a241fa859c0bf025942c63a988110ef542be08b8067215b1d3441b8722a1571da4854c8390e89429e41f8820a14b111c21550a38e321df2850c841100f20ec403509f8166078a84ec77d013e1c6439f509b8daa1b4c84a50998daa1b4413f5097840e08e284ac0c70315424e41b8736a1231b543679078a11f06340c781911ac234f4846c0470119422e720902b1c9d422636a86cf01420d2240dc8450cbe1c7638e881aa10f1a743778fef9fde1afa842c6db0d0e19d41ce84d0a107121c22c5081845e316a83fc6d50da6062a7f9c69d1fe541f634e907b89e61b0a83cc1d9069141de34b83970a82134283ac6930a2617b436350738646289a838c4c50fb21b0c38fc71f106541be82d87218e4220f2836c1df0ae141ae09382e4a0d31a74378506790561e3e41d878ea0cb1a6483247218e4220a43615065854a0b1a831c6af0d261c1c17b86caa0c31a74361505f841600a282ec7d50989416e35286f08f2b20fc3ca50598ade1f4c41d87eea0af1a5c25385070a8603d42695055878a0de2829c07507f14146356850b0e0e1a4c18386ca904b209433847d5905e1f523acc71f0eb1413e3e887e1907e1f82826c7e1107e20a2825c1fb0b05412628f86710fca20bc41250478daa0c6418d82b304f94116109827ca0871a1433b9002a0831274252838300261e8441b870aa07f189429b841b08b140f6376865d207720f441f8814a07315bc81bc82d105e1fc281ac6950b721b9c26850338dfe1b22818c31d205f082413e502d867a0c622bec36f0af940ae23d836f0859316e34c82fb058931660a58c53817e0412628cc5118a6177c2f28c5a98a731842f08c5898a3314c62885e3189d0c7636a831ca0531b3c38186e8a04f02940ff4001800e000c0008469075e0464812c7b1204720443a95021854e0b12106c0a30051082e105820d0d21407e23e842ca03b121405346cd8e0e1b3280dc02506d60db408682c30d2140660e5815103fd405e05f8106a02b145c36650138d9e1b4436a8c3ca0231234807c7ab106e1f222bec47b084d15de2be85770dd140261b49008a01b07342bf900b88ee15a2804c44108e6109a115c233045600a2803c6a109f61b0a802c6870cf2400e2a286e8a003083c13d4fff880a18127fec6c10b5a3fee41587fb90761fea7fcc53d0dd13fde20285229feb12540534ff38d823fc63778fef90523fb641f883c9fd703340c24fe98d421b0a7f3c4ab095a00a27f2c20f0495) (ReplayFast.packedGroup 6 0x1e1c86b9187037601548c18df3013e1cdc41b876702ca34b4693d1091b5505960e983370f0e435c8c381bb00aa460c6f9809f0e7220e43ae818d02ca349c6a18d33062235dc0b980b91aae3506025808c9a6736ac0c78d4c9a4f34b40c68d3303a60cdc3c390d7230e06ec02a91831be6027c39b88370f921c8c6fc8dab032234c48868047011e370c2178031091a077c0344165866e1e1c0e990d7230637cc8c381bb00aa027c39c88390f02059c39d88271a9245a40b2818d0ea2075c6938d411ace351c09981189a83063c8ba8d409a4f06ec6939175211a34aa693d08d1a4d45d602a8137023145a60c88dab1b4a081414382729a93093419b4d3383a60cdc3c390d7230e06ec02a91831be6027c39b88370ece34cc0e68dab2286442439b88370e460cdc3c38055031a44348ba8dc29a6707348c18d3322b634b618881d3066e1e1c86b9187037601548c18df3013e1ce441c875d0e6e20dc391824d00d6000c016803102da36946a48d2c9aef01546bb515b866e1e1c0e9915985b644ec6d1440f8bfe103a884c3370f0e06ec8845143866e1e1c6d581d31b1e06ec69881912213075c8918d6c9be70a448ac4d33a30e460c0e983370f0e435c0dd80a500aa1b4c368842b085a11043ba842f1a6637fc6f982991aef358c04f4d3386be006c0128d329ac71cdc41b872300aa450a699c1cd03a60cdc3c390d7230e06ec02a8291013e1cdc41b87a10e461cbc36d81b51a6636cc69580330706021c03484b91a8604bc0834d3383ae0a448c381d3066e1e1c86b80551a6635dc6938d6300664422699c1d3066e1e1c86b918703760154148809f0e6e20dc39181371a66456c6ca4d33862245a40c882551a65461e8c183ad066e1e1c0e981bb00aa11c4234871b1b4637fc85e8e570eea38a40e681d71a7a0c446df8d870322461609b9168a30702948c0c6cf22ff1b4432a517d869635c28bdd1270f9945e62ff827704ea0034194816c8b9f1b3c36885cea2ef0a44188800f002205cc20482768e2701543895155839a4552849c13721251c6e38d8e4108da393a8b9c1d71ae945b639b809ea2bf081c39f510fa056386a873d0e7052e0a646ec50e79bda0a54714509d813e1cdc41b872300d51cfe84e823a8e4f17fc88746599b0e1b4c342867d0da21b5413b8c310f02176c41c902b0e7235fc237809e866f1c9c0eb8d6b0e7e074c6b1807903b235d414a81cd1ace02bc0dd80a500aa1b4c36786d1066e08ec2e186591b0e17346bd902b1afe11bc04f873910721e0484c8d6d062217fc13b473f8da21b541008207050635b219bc1d70e4e07346b380af03a6358c03c8d6b03b235d414a81bb00aa1df43f5873f013e1de441387990f06029436786d1213235b41038311066e09dc31f86551b0d1c9e0dd80550e4e457c8b98295059e45b40e690e70ef242644138dab0f320cd28bac03100d5455636986d108de11c48aa516d83a645b28b9c72722e307340ec8db0a2df001c03548239076208c338516d839a36228afc727039a36a26e3c3571bad352e1a58dd68e4f07643934d2f80aa457a393c137015e074c0dd80550e4e34bc6c980bb227e424c3a6818d032220dc69a872300d244340188dc69a5f06ec3938d2f026e02bc14a90ae9a5f1c9c0e981371b1a376405d916f212634bc0c6818f211a352a19ac31106691c9e0e987271b1a37640c981d31b1a04dc0dd80550da21b548b6516f83a6363409b81bb00aa1b4436a819122db45a4188827f1ba545a605d807922c605b2393c137015e06ec02a82cf1c0245a40c681e30ed6209c3938069006209746e35169859e45a4015802d011a34d28b5d0cd00dd45a60e98d93017604dc05781bb00aa01a439188370e9a04628b3c0af22cb015403751638ebe209c3a88118a2c3125c2c1515f8062019a6e8cdff050237426ddc0551b75173e2e78658a2bb01548adc03300d1456614c8dfea2af43446e150ef9ba2093c70b50e78da21b5484b823921de36aa857c05521ce1fac3be8239001a001485750e780aa1cac3aa90e6a1bf437c11f51559b6e40ac6da50bf8026027c85f870e8f6b1ed46d1428184120a023dac3111bfd1d8e0e280790ec51e9641387a48f371e743da4763866a05b43cd87eb0ec5441e883809ea2a720e48a8c739013d4306188809f218205b2140c6d10daa0a026c1d12903c5346e6c18d1a98771a1433e86cf0da230ea8a7c31102d9453602a80a9010a01a48a5d1270e6544fe05d8116a23f01ec13947878da21b543c3509380aa02bc0df81e3022e3496871876a830f1b4c36a81870db641fc06081b900fe426c6928d41027a359a838c7cf0f3a1cd23c3c20f05051c5e3c380130fd61c5a6ddd09300d1360e6c18d67028633fa6c1c13b0272341268dcd831b7604dc68d5013893a13e4838471f8e3e1f626d0d0370ae1364634e86c09a0321043f1c83b0fc520b6417882c966b426c6c847d390761f4a16dc2db0d1219f436786d11a023684809909b228e074488f82e5048e2cf4328913f1669404e16d8d011b9b0d2c6c84da18d9e1b445a04d019b9a364c68086750d121a1433e86cf0db21b445a0832f15a60bcc59e82e1049a09641238da10b762cd42ef8b2c9b9b3404344867d0d9e1b4484d8dcd04aa0ba48098b41065e2b4a809cdcd04d2389c36886850cea097436c82690b76)) (q (ReplayFast.packedGroup 6 0x209c3ae87810ea205c472e909d1c6613bc6bf80bb09be046409d8e489cbb05c419b829100f2071402a809f0e76209c3a88401230237ee02a8e411bf6137c05d811902763972857d1111b0137ee72084ef1b0d35560e280791aa9100624084851c8105c619b829100f2071402a809f0e7220e43ae87811bf642748578079038a015404f873b104e1ebc39b88370e4643440b885c50801434602a916ea15f37ec1d68337052201e40e28055013e1ce441c87810eba42746ef911722bd42761888291038a01e48bc4dfb8d9e1b446fd8337052201e40e28055013e1cec41387af0e7220e43c0875d22ee394a6fdd1391c9d369623b84851cad0cde0e280790da61b4436a8da508fa10b4013833705061b4c368847d0d9e02642b4842b07fa44bc23484971bf10cde369847d0da210b401386d505061b4c23e86d1085a0d7c1fe8055225e394c3d788270e76027c19b8df29b4b02646ab8da50e3637460318e289b4b369414c81c500f2015404f873b104e1ebc3a88dd10f0e37dc84e8df509de35b405d84df023204ec6fd509d86ca394e02a83ae9ba3369484c8dd09c5f01546ee84ef1ad602ec26f811902763792714c481014d374614c8079038a015404f873b104e1ebc6fb8dd31b6637d42778d551ad936ce02a83650b9a0eda6d2cd57213237fa6bbc73b104e1de439b88370e4637fc3c38ded0656439c04c80550da21b546e882031a5e0a0c11c812f003e008c16682cf025a361a6acc2cf215d355e367848522fd355605d82cf21c1353610385cd0e7d352e2e28c309a93176c6a1c5cd186134e62e282591ca534ae12c85d09a5330241a88db89a4f386c1a58e069817352c6ec4c098da61b44239816582ca10b254ec5c91cc209a470b47418da218bc31a90ff02ce2a7238bd0bd1c51022601680888e2717343894403815e0d446db440184b2392a19bc47f230109de233805521d505c602a83b082d7027c39b88370f92123a0b2c021014d026636786d1014a074c0b280a9016202646948d9f0eea19548ad4099839a05940578099069636b204cc165015e02a469580b11b721dd46db83370f0e36ac8c18dbf0bfe1b4c36886d51b6202641888363183636cc2018453181502660b280af015234ac0588db90eea36dc19b87871b56460c6df85ff0132074c86b8db10622075c6b380bb02d609346d2416b80aa00c4102871704ed059619b81d3014a1b4c368816502d6366481585cf22b505ae0e6816b02ca074c19b878721ae06ec05280550da61b3c36886d503b2075c6a48d43080234e4815874102e21d7441c8739013e36548a48311183e306c6bb863f1b7d05c60b7817101760c446ba4741814a0cdc0b281d91a92074c3c390d7037601546aa8d27013d10066a181d703b205ac0b281d3066e1e1c86b81bb014a015436986cf0da21b540c68d4d0e82355c8158d95229202ec1888c1f183605cc31f875f1b7e34b4413819108ce10043888d3d1cae302471790ee9aaf39046da871b08d6064488d4741831a35346a180a5066e05940ec8d4903ae05ac0e9878721ae06ec02a86d30da2027c39b8739106e20e4391875d0f021ee43a08d572056427405d8173062236c470f81371ab2103a84ecd751afe45dc2074d4d9a86029419b816503b235240eb87871aaa35326a1c0a5066e173c6a18d38a1170d2c6f74d6380aa356600380688e83423c6df42758e82027a0b5c1cd02ca0cdc0dd80a50da61b440ec81d704ea35240b58d631a7240ac2e79149062236546bb8d589b2b361c2378d7e9aef01548c24d3983ae07640b281d3066e1e1c86b81bb00aa36d46bd8d39017604dc8b14d638f0e37d42e78d549a93352414882931c36173c7144d498f0e37c46fa85cf1be505ae13a81d703b205940e983370f0e435c0dd80a500aa1b4c368809f0e7220e43ae87811a7240ac2e78d2702d605b400680bb04ee43646c3416b84ea349c39d88270ea207640dd816b062235246d84d278e6e20dc3b383370f0e349a69ccd7b1bea386c05d914e84eb09d46a18d391ab345546df4d3982ca0634052818f0322423c235846f2236356c8468d389aab44bc2378dfe9a87059419b80a50b9e355a13ac1d703b20cdc3c38d4304ea37cc6aa427583b2075c6a18167031a05940e983370f0e435c0dd80550da61b4404f873910721d743c087b91a9a355c81581931b7e45c46db91770bfe103413a842f0106024c6954d57831a36d40c781911ab2423469b4d4d83a60cdc3c390d70376015404f8737106e1d9c6d58d6d228644348ab4d43831a05940e983370f0e435c0dd80a50b9e36d46bd8df51c3606441488d37221a43446e44d3380aa4272696c6d30da2422a0b2c1d3066e1e1c86b81bb00aa460c8c381651b46363c6968293013d05966a68d4302ca06ec02a8d3303b245c48c28d749a9b34cc0b291872306074c19b878721ae06ec02a8d4d1aae350c0b281d3066e1e1c86b81bb0e7220e43ae816f017645f46ba4d4d82ca461c8c181d3066e1e1c86b81bb00aa05ac6a68d57813e07646aacdf1052638a26a6c16503761cec413875103b245c46a4d17522e5350e0b2811103aa45ca699c1cd03b206340b28db1031e06446aa908d1a6905968c3918303a60cdc3c390d7037601546f9809f1a5a07340b24d2da306074c05286d30da2456c2168d6306d236520b2c1d3066e) (ReplayFast.packedGroup 6 0x6f46d64425890a05c485e834b1bae026436781710daa0d24166807900aa0a5c2e68173a1be027a0b8c06f01321b4c368817102e611948c09149084a443a0b9c17302e2388403780790132015469c8477037a46048738425013e386c39d84ef104e35d43a88e22884b1c5c6ec86d30d0a19f41d685cd0bb624cc05341e98e2e0d942e690f682e305cc03780990da61a2433e86cf0da207140f484650ad246042b58171084a40ac27784df05d236543899121059e2fbc31f8bea8e27019436986cf1cae39746fd44258da6119436780990ad21b4438d8d491c6d05c636984650d9e02642b486d1075a11c40b8871a83d307140b9807900aa1c4c8c090e7013e1cec41387af0ea210946058e2f02e61c4c0e2807900aa02648c090e7013e1cec41387af0ea210946058737106e1d9c39186d30d9e15a42b580651aaa42bc80685790f5613bc6b38d1b03d11eae6da8e3902860794697818d032237248868d36884b01542128dfa8e2701bc36986850cfa1b3c3688477090212146d28e491bc6176c2e68ca9195e18bc655440f8d9e1b442e1865082e7103c0b98dd900de01e404c80550da61b3c6968569230215ac87387171b661b4c342867d0d9e1b441d687130b9a176c3d58caf195220dc31787c9092134b603780790902121423e8e1b0e2e387c2e6836504ee43bc61ec7ad0f7320e43dc417382e6103e232846908d6119c8c08d2c82e702640b9918121ce103c03180a6881f1b4c3678099230201e40e28055013e1cec41387af0e261ce441c87b90e6e20dc3e487230ad215ac3688e41091a10bc207842b1c65103e037807921a2103c84c8df48e2701542124173838a01bc03c80550902121423e90e7013e1ce441c87b902e637746ef8ded06ca30f20b9c079038a015404f873910721ee439b88370e461214240847d00de05cc7198e2b21a2102a0b9c079038a015404f873b104e1ebc39c88390eba01bc389831102e6003c1d7471380f2071402a809f0e2635da877c40f213237c2845c04b011d38ae2178431086638ac8828d36987b103c84c8dd2884b0eb41d783b506be0d9472991171c9d01be04c806f084a02bc0588d3906a236e41a58477187910962128099061f0c3c84e4e23817645d2212c42501320c3c6934425a11618ac212806f0da61b4470d8e2320564522845c30f00de460438b4e23a1ce388a807c6d30d9e15a436d86890cfa1b5c36a83510692160c1a584e305c9388e212806f00f201546d9ce1b09de137c6ba8e23038604ec8b54d398da61b3c69c4d49892e10aa69cce21201a36c2212c30f01324274187806f00f2026402a91810e2e11c42128db318161ebc413873b013e06f469c8d491b6e34a46d84d498da61b3c80683511c4134e6037830f23021c5c2388079013210946d9805518161ebc413873b013e05a40de83fd1a9234e2605c471075a0154605835f06ca394c88b83b49ca71b4c368842c9b67439c693c34b187b42240534c0b88e2394a212c06f061e460438b84710da61b3c04c85690ad601e402a8c3d084a302c2e68db31bb20a4c1a8809f037a36a2605c055061e1b4c36780990ad215ac03783ad23021c5c61e842508e219f434285db00f2302c6934db3875a1b4c36886d5222e17342168dd3004e0a0a693c47121fe0ed48078490884b11c41d686d30da21cdc39d8837104e1f243d7848d075e0ed4217835f084a445a61ec06f075a0c3c8c0871708e219f434285db0da61b3c04c85690ad601e402a8365075e1eac3d78837104e1f2439d8491091a10143a68c0b82d2027c14b8c0a8e9b1b3c36886d5187a18d46d9430f80de1204693806f08fa422c187806f090a1c5c3a684810d9e1b4436a85ff187a43bc6188635187143be342867d21d717c42e8430f861e1d32845ce1f069638226d9c6d521fe30ca3a6c06f0e9a1e1c845474d80de121438b847d08ca01e402a874d213237c46e98351052e36cc8988718a14b01bc84c908ba11637c23a6d0991bed01be04c86d30d1219f436786d10daa0cac03780af015202c469c83110e9a392484e911b214a40346db8db51b5213bc8c082e91ace36fc870c2cf21b317fc5ea50a59c920cac344867d0da21b547229111215e378c17482cf23022f542ff8e569c9311dc2408e368e9b01bc05780a90162392469c83110132019436986cf0da20eb43a68569213a35243ba842b1b7211242bd83f2a13b0184053474d88fa1d32724c6d30d9e429469d4d49875a1b4c342867d0d9e1b4436a91810bb60cdc8068db71b7e36a42ff8d42866f391472b85ff066d34e636986cf0f02403484c8daa8f0342646fc474d80de02c404d805508ee12146d28e4506ca42646fc83110bfe0cdc2e788390f5a34e41d845cf8eba1e0484e4337875a1a1433e86d10daa35246f141718856125c72b406f813201bc23e81658da61b440b2406f866e071404c80550da61b3c0b884650ad215ac03790d91c6613bc26f8d7f1c9202ec09d81190e9a20dc3b390e10b9e393c2358e45201a07a46db50e19afe0a446ac8ddea1b305c403786d30d9e026423285690ad60714032846f08ce460438d8dfb1cae13bc26f8e5d8e9a403441b8dbf1a361d9c0f4406f8da61b3c04c84650ad215ac0e2805508da11a4722900d0af236dc724814300de44a40f44171866e0a440e2807900aa027c39c873b1072))) (q (q (ReplayFast.packedGroup 6 0x1b544758bcf17aa101c0b885ff081202ec6f682071aaa04743a987511022209c38a87850ebe004c139816d005602040c6808d1a79196603786590807100c68946598cfa355c34285db084a4564344818705d21b5418886591bbe35fc7279117059e2f4a32cc4251aae4564344867d030e0ba40b290d70e3211dc32c47198da619f436786870e6d196618884830cb21c6433e86850bb6371c38dc6d10daa0b3c6bd8d8702e2350a32cc31109061c6c87887190cb237b46f187491b5119668788207059e35ec6b38d811b0e05c42e680b30cb11c6633e86850bb61b4436a8bd517a617fc6f68e410b9209ac730448380de1b4436a8d0919fe438469144259aae45640c3816500de342c6f88dd31ada016405d82cf023a1d4c408877b04be370c1018238861b1a1433e86d51bea176c604830d17a5100e1338e0083d3120c05341878e3245640c3805f014d061e38c818703d20efc39386d30d9e40341ab826b1c1219f434285db0da2100c6ec8e210e2e389c71e85ff0cb633aa201c6d10daa0c4470b83378bfe0a063a68c3883d3061c38c846502ca435c277847721e207a46ef8e330806353472741e98e32435c0c3872709de43c423b846502ca0cdc6ec8e1b050207a219bc1110622109419b90ae884b0c4433e86850bb643c423286d10daa10942ff85cf186220e439c809f016636a42e68db4884b119402f86890cfa36fc059809f0e7220e43ae908f02da02d405c8d61029a109409647498166454c2e7472780de1a1433e86d10daa34246898d171a460c442ff84ef0bb6350c68a471980be4072212c26705c1100e72280b31b6d0a0671080b31b6109de0378d05016634620c3c06f1a16099c6f7416582ca0a441478dd882cb1e046f8409998761942037c6cf0daa02640b2818704ee0d2416e806f06a2446423e877480df0a040b2827701321b3c36a834905ba1e1c1a8877500de1eba200c8110e9101be0c3806f05b644c42ff9132830f0594201842504ee026436786d506920b7416687870da60d4414090b70316061c3ba818d016a11fc2008293217910960b28099015e02c4694440382ca01bc16d80990da61b3c36a82770f0e0d2416682dd084a1c642018727216e062c0c680b506a224cc20085ff217910960b2827701321b3c36a834905ba1e1c3d586d30daa109404c818b016a42dc0c681650d9e0d2416683510eea100414987af890a42f2212c6cf0da244e421247ab84ee0a040c3c6d30daa02640c580b5216e06340b291350d9e0d2416e82cd0f0e018402a83510eea061c200846500f642e404f8d47005e36ea1dbd09b076e451a393c0af02ca01bc1a88d88876f0d2c172428182ca01bc6e6427782ca01bc04c86890cfa1b3c36a834906962cd4172417184ee361a0b2c06f05b6026436986d10daa355c0b28d930e2e062c01281710bfe407c70f417182e2059604c8165213a059403780990da61b4436a8281076e40ac2168d99004a062a1dbcd5702ca02643ba86d10daa09fc21242819aae439c0b2806f0132015436986d10daa0a041fe842d004e00941af907f1b46363488a8471076e1ecc3f5877d050601bc02a90ed1b1d0a060b286d30d9e02642b483ad1aae439c33e86870502426c3934281875a1c6c03780551b4636346ce84250b9a0d9414083b71b161ecc10187eb0efa08ea3bac6d30daa1dd2212c06f22b110066b690931b5505960b2806f05b6026436986d10daa11dc6d2847d1b3e39140c585ff00460a0c6fc416582ca028c03782db01321004714847d084a17fc71941658cfa355c54e909b02ca028c36986d50132062c0118685075a34ac3d741658daa1b4436980990316008c14180c1016a426c03782db0d1219f4174847d02ca071c6c38d7f04ef17fc6b641659be602c4232806f05b601540b28c0900f6027c39d88270ea21eac02a85cd1b0e3584167912a82cb0eb433e86850bb602c423280550d9e05947278ddf04ee35fc6ad820700f60b3c09990dd17fd30266ff85cd1ba52a760378da305b6426423e913a8f5f1a2433e824b04aa0b8a3c0c2951ba51dd60c5801d014d1c660378099015e02a40588db91a7643246cf4713a1861c8a0b8c06f01321b4c36886d51b2605c46f8442580de026436986d10daa36640b88df484ef01bc04c86d30da21b546ce8df702e343a40c5416580aa01f438c827680df01bc0b880af0e2501be04c806f02e202c43d78165084a11dc84e4425a14a02640378171015202c43d781650da61b4436a87811a6a1c5c3ba8424920f376438b86d30d0a19f436885db1c36173465447818da602640b886d500de4294188890701621ebc0b280a70d9e1b543698c1f0da2306c342867d08ea39242ed8c190c762a746f641658da61b4436a8e211cae1e041888c1b0bfe391423e81648f5f1ebc499c47923011ebe0b880b100de026436986d51c421e041888907014e1ebc12a8e0c8f5f120c36986850cfa1b542078c190bae09a470647aba24a37b2187c6d30d9e1b4465c8cb10c7632aa0b8c099061e05c20b2c1651c891cde2b487278a1213c2212c7271c3d05c604c86890cfa1b3c36a817106920d2c172842508ca1cdc8c090bd08e2444460484ef0e351cde2328736884b10940b880991a4d1cde243900e884b10940b88099069642247148e068e270d2c1a88dac884b05c41a58351084a) (ReplayFast.packedGroup 6 0x37c1928084902715b40f248118eda42ea405c0eb044e00a2402c4c101c1200e1a786e88fff0d841d8445588aa02423fec1d50feb02fc09647f38b0e3ff23f5c6250dd11fa601180c9058e08d23efc3990c4e410c2dc47dd8fc214723ecd12700d11f3e09b80668f8f0db41b586908f8b012422b80908f8312d429847bd86aa1ba23dbc7550add1ed618f80de8f5f428c395806a85cf1aec17042df85be1a0c173423f847e1eae87983b08f53449c035473f80b21cfa3d1c4a320811e7e027901a8e1b016c386479d816212323ccc07722991e5e0df9174811301dc04447938daa40b23c5c693202901ae02a806a80db0154036406980aa01a20b6c07902d908e602c823882df01e40b743b380b60eca1d8c05b0761021603b8084881b01f420643af80b60eba1dac05b076908f602c823c847f016411f411980ae046208dc0570235045e02b8116881701f4205408780ee021a3c3c48908710cd634983348f0b20bc4124781905e1e5a3bec82f0ff91dee41d87c08ef320ec3c54711904e1c423bac82710051dce41387dc8ee3209c3b84747904e1d1a3b6c83722d91c2e41b870a8ecb20dc3db475d8f3e1e4a3adc79f0ec91d563fa87f28ea71fd43f447518fea1f623a7c7f50f8d1d3640e880a8e9320743e24741903a1ffa338c83f0ce11cf641f88048e771e7440947398f3a1f3a39bc79d0f511c9e3f587728e3720443ef471990221db2387c8390e1d1c5641c87a28ce3208433840138e2a004a388c71100251c3e38780128e171c2c0094067815e015403347178176015c8654403837a100a37ec6ab20e91b6e34990328d9b1a4c36645bb8d2a16ea164c6990591186e368861a8497018412546cb8d9e1bf218cc6d50631134e34b84d28c3f1b4430f45318da614c2096c05f025916e634a85b88b831a542e045bd8d2a16f22dfc6950b7d136634b84d889ab1a5c26a44d18d2e134226bc69709ad1876368861c8c431b4431046198da21862163c699058d0b2e34c82ca858b1a6416246c98d261b22363c6930d950c6e36a831a862f1b5418b408187fa0202342c699204119f60308fe480df01bc691467580de345a32cc06f1a3d173e38086e880cf360c033440f8396017c0a590b2880701e405c818f02d90ede2d08028866f017c0e5815102590cd628586ad0d8d0c3e0e2830d1a4a078a186c1c500b20b3c89f4281839a09de2bd81fe840315a42578530823b0a5402c81c5066a425c3bc88270f31020604086890cfa0edc08e90910101047684c8201010219f4344811d05ca0d4436d8685061a06d413b82db09de355c2ed90bd0da61b3c368830f05021b3c3688167154e1d0455142818da21b54140430f996a0c3c31a8ca8861b020433e868905ca075484483510cea010427790fb04be0b141864277810219f4344811d05ca075484483510db61b4c34286d9036a13bc6ab85db217a45642ff8dd31b5634c46fa81910b9a2a1487d840508be29aa139c79d0f79080608e824082d320dc3ad411d86960206037808104aa095c687409f804a0eaa04cc1d321f50206040909b00de1a2433e82e9013e100c33a86d72136072486486d30daa062c1ab867d048209ac364868504be1b642dd8201003a029c04c8c3b1c1205a4249811d1c2d05a636d86d908be04740b44201840235c2120c06f1a1d027e037840301021b5c139809e81331b3c368809884030b3c6eb409f82c60b6c84d806f0da21b546848d171a0a33fc14a81c1059e027c69185ff1a160a0c01181d320fd027e03e805900de1b4436a89331a3209dc233809f0e76209c3bc840f0482080410382831a1502060408257066d120e0e580a6866f01bc12a8d0e861b1b6c33e86d90d0e02448818459036601d41f28397021602fc278423b824a13c20c3c3c309e105ce02c823a82e31cf404f41658a12160a040c6d10daa02040b2918304fe45620b2c17102ca01bc68b82671c11059636a86d104fe05920b4ce571a7a39842198c5082cb0204344867d061a0ba424190e702d205941ea81650d0a19f436886d504d6174c0b98311066e1b6436d8ded1b0e0b3c0c341739bfe374c0b985c71bf9120e8c1808082e7073403c81bb1bf236ac6e98d6d08ce02cc02c82cf02e5109628c8582830f061c1e78458830f1b4c36886d517aa2f3c2028bcc82d305a40b8c06f080505a633e8081014a460434285db0d121b3c36881691bbe393c88b81d7030d05a604080a5230219f434486d10daa0c34174842504fe19f434285db0da21b540b2816904d605c46ee8dd31bd20c442ff8d4a884b19f434285db00de1b546918ded1b0e390413582cf1cc217245e990990f690c360eb808084e7099c1ae418785d235fc1678bfb17fe18bc5fe4171859e1c6c1888d6c82d31b4436a830d062243620b2c06f1a160c44241411d8d9e0474600863b0c5a301a08ec6d30da22fa45fd840517b5020684c86850cfa1b4436a80811aae45640e281c31c3e37646f887171aea13bc2ff85db1c36241c2e681691861020686b806f030e355c8ac84250cb2100c344867d05d2059436786d10daa0c440408ddf1afe393c02c820701760b3c5ec8bd50c7609043be87eb0eaa0472040c6890cfa0ba40b283110906020426f81711bda35ac6f285cf00ae02ec41c8dd70e9e0d5c08c81391b5105c616782671ae1020618886d30da2)) (q (ReplayFast.packedGroup 6 0x130a6b6c1f9129a1dec0cf807d00ee35b448d8d71124a36de1bf843c9ae31f8c6c1851109a535b60fc894d12c2179440387e30ff6067c305807900fa355c6b689251b06135c1bd85ab0b0a19ac2928935083618642a586569adb01f43f180791a56152449a45238fa6130a0fcc19f0c1625a403e807b03f220ac41487e3100e3fb46e1893f1ae236746b6891b12c2148c49a8d811b922572291c07900fa34ac2918925093636da6eec4a909ad35b60fc882b100e35b46cec60b12d201f403d86231b3a25826b6c1f910561f8c6e1893f1ae21dec34a819f00fa01dc21e837b1a5a01e403e86870da6135c6b64dc383f220ac3bd8dc31bb3246c6aa89609b8701f40fc882b0fc601e40cf8dc3124a34ac49a853710f7228419283290642234c43d8911054e05f416381b3069a0c626e9c17d036d372634e8595083636ee6dd86189b8701e403e8d830a4224d429a839d09ad36de1d184d69b4b1aec17141f98c1625a434e907b03f224fc0cf860b12d21a7436184f5124a36661ce885f894e13520fcc19f1b6e37246e189251b4a21ec6cc81f909f2217a6e1c39d09b107e60cf81f91b85373618281609b93182c83e89689b8f08bc1654da59b4a36dc6e3885f1236067c30589690d3a372426c892509f21b0a6e4c07d00ee0dec1ce843d124a1f0c27c80d70faa132a6e3c1fd033e370e1828dbf80ea05826dbcda51236182c4b486e71ae21f9c3a4874d1b6e182c4b4807d00ee01ec4b08d81087a25741bd8c089b7718ac3764db9894e134a6d2cd9909e6189c29e860b12d2125c1cc84591b4a36de2ee8d909b4b0fc42dc83bf077616542a4842c9b3f0e8c2df4d678d76049c171419f91420ca4192887b11a6067c49a80d1020203cc492885f09f236920cfc19f1b3e25820cfc19f127e14cc3698d671a5936d63848db38d321ba26d8c32b20d1367e30589690d3a01f403d8d9f0e9e36ac4ae862f1b0236b63a688450dd936ae03e80770c4a188c48d894d114210f4194832506fe21ec46981011249367e30589690d3a01f403d8833101a36044ae8623129a17943604d9d92ba360631786049aeb165430c4d4383f60d720cfc19f124a13d40688d931a86067c49284f50add077e3f7856e833f067c6c0887b03be35d26c0cd430c1625a434e80f510be358627d875ba0721b0a0cfcd4301a2182c4b4869d00f201dc3ad819f10f603d442f84fb0aea1fde81b86c28eb71d6c3fb85729a87350c4928d6109f6217c82b80fb1b0221ea6b0cd43124a182c4b4869d1b3a1afc41987551b3e21ec0808d609b3b182c4b4869d1b3a1b0a6cfd06d1aeb0c9c6ba4d9d90523fb4376865b12c1360e03c807d093612a46c14d43890e034403e807b09ea369449a8d431b3e1fba6a1c0d109ea369449a8d9d1a8634f26d4c07507f5369603c807d1a56368e24e905d0fc9350e6d18d429b3f1f4c40384c5099619ac1bd8da5123640fc6cf4da38a72076c27a860b12d21a740be81b5008e368c3614da5891225826d1c0d10c1625a434e884b00fa01ec41588290fa6201c7f684c50de2126c335832b0a620c6406182b30052108c6cfc60712b9367627a85709b33182c83089689b2b20ac361460b8e06182a6c9c7ef0fe21f4c41684c51b1f199c3614d8d81fe135a6c5c5990b2e00a26c4c4870add182e3058553127d361e03e807b0c09360e29189349b030c9c46941f183e2029a6bfc82d1fd135ee11782c49aef10ec32d86049aeb217c07d88d29ae301e403e85330a7635b649a8d2b124935ae6b58521126935ae29c8d3c9ab716542dd460b9ab6182c36786e91acf1a646b0c8d3064a22826adc9611a7a01e403e85430a7215144928935123634ac6aa87490fcd34ee15383168c1725843598d3b0c15355e312862712ba352c4a64d5580fa01dc69c460b80fa01ec305894d0c4622844ae86050c561b2c190833d1221182e6a5860b12b9353617d86848c17228419083251222234c153833d0d96182c18b4d4b80fa01ec6984d3b8d6601f403b880d0e9e34ec31288a10642244419e8d498d9612143294d47905a20226a1c9110642228269ec87b0652228269dc91b1a73122421d4d378fca34d641686c29a6316243034d2d8e121ba2695c49d0a4534a618a914488df01f4237876c9a4f14dc2984d258e621eb2691c3b11a3f1c4c0354d1b839a43ea397d0d30e5d34662cd86189a2f14fc0dc4d158e2601a2689c041011d343e23c86529a17155c2a680a7003a0612684c52d1fd524ce32d85c50c8d045e0e382cf022d1dc606081c90342060a1dbc623126508963a387710e22089407143738b460eda1b8c37306e21a42682c45119d533fe03d829121810c36167830d216208e2675c35b0dd132be1e189de99531f9428e435986b21ba261dc49d0a3930e615282c4986300b421b8c1f80d2306e8a580869833075c0964c0b8c4a187a604c5950b71120e02f8482980302a4016806897f71c0c3654be986a61ba25edc5410dd12f4e18881c502d92f3e19d80a6979b076487d4b3583b24072553c107021e030c1624aa38cae19542cd861e953b14142539076950b15b42464a6b86c20eba417c485105d24ce2ca861e844b0df411249078b36175a475d16522f6123241fc03300cd20ee2b68839a2ca20de89481e4905f1bec32b482782d205ba412c437010d2086391806a903b) (q (ReplayFast.packedGroup 6 0x2840fc91450ad145fe3139002a2fb09742dd5179838e35628bbc13d005e06fc0334837837e02bc41b517580f6081c387517381c21d1c3af5171886a021a8b7c06300c21adc2eb4837826e20dc034516d90621b12885c20304710a3e147910aa2d720f46c8487f90fe21ae193886aa2d3007400a86990d2e042a729c0a300c201740108e53010219d28b1c31f122d457e3388828a2b7164c2dd51598d1619fc27851578d32400a6acc2951ab14556193887c8bb31adc89745d58bb219fc2ea5153837e3cfa8a7c02d219d453679681371ec9452e34e86eca293106c30c514786ca102a3dac7b508054516359912ea28714d43744d23915e238410e89548db720cc0ed80118eaa15c2002c011000a348a354c6a90db544fe1c2913b8e2a1c9277ec05f00ba3bf285fc115022642fa89ac72321860eba692cd25010d44ce35782f720dd44c606c84caa253028c050806300be44a42b4512f80c6017c25384f08d8f0c1c363512b8e2a0e0a37fc6250ca51b1e28580a30142018c02f86c70dfe15a43569129895e13c2892cea5027239c277ecefd224a39a402f805d026239c2892c05f1dfa01747434efd9dfa04dc09e8ef69dfb3bf40998f14a24325343f6511b8f6e211a88cc53902fa06ca88bc5390dd14456031805f00ba3cbc74f9111826e3d9a887c06100be0a94172510980be01747998ea3026e3daa87fc06300c243de2c985d6a1e7018402f834105bd358e39487b11ac60eba386c70d02e543c610190ef852e05ca3d4c48d0f521f32876c7a50f7543a6325859b0ba1439e22490e186d2109a86fc0b9032a05ba86ec6b50d9514b6296818aa1b302348018090a1af12c41bb8690a1a3013c1d584cf07f1432e0da8d170182062a864c74d0fcd4306179835c937f26fc860897f01b229da860c0d501b627724dfc9ad147e035c5c449bd937e17844de50bd90561fec2d550bb8daa1ba285cc69f0d7d42de25390b38d761a42858c66d0581419e2c485aa8f230bbc83246698bca19a43a085ad0cca19b43609067058119a63c88831058219a436050a5a14a19ac3338dad9b5a1802857c6cf0da2194485e50a592d2147284dc69d0d7d12fe33584bf0b614266183906ea12f1b9c849c1b5212338840d9508f88361182820c593208142263a78800a0ff0aac07782c8a0fb18b42c78600a0f70e3c1d08028813f005c04f50759f323e842ff8fa890331df440c506f8e0e1b2282ec78f0581410e1ce83f6a08317a42dc503f81a2131281cc7070bf21b22819c1fd02b540b63a884c2a043151422f501b80ea17c428683c307ed20d641a86c2a02b18ac365500f8a2213427f5c6b7030d3f9629d85031b7139861978ff29cbb16242d64e578d1a0b22727c6a120253926202851c9c8b13dc720c49d098938f637381b4829f1b840a78e39881e0d7271bc8331fd138ce25785309c5f07dc1ae46c78d5a1b1a715c785108538a624480831dd9143e356850f0e0e1b1a108c21104261a42713c69104260c72711c05904061c2a07bc2fd01ee0b2a710c0470121387e35186ee9c3707340534e17841209ea41ec83d105138362c48ffc9c13127428f4e078bca38062d98dff9ff61b026fec5890b6137ee6a386029bf3197c6fbc71d106137d641587d3098937ce1b2846d1a2b34541d74df18c42189421342d988d2347c1da42d185a219a416c4def805a37b621980869bd301340854de5838602ec0b64805807a20126f1c6250c35377e05880688e8b1304034874501c13766065818a9b931c3c3924db7805e01a26d5c0510051367635c86909b1311c42e283b09adb0c5413d4d578c0634f61958271062d25a63a988470fce1d3431786010cca1bb20d6c35d035a1ba24b2c339055a0c5a31fc63f0dd92586197906e92bb10c42b7494d9fda1bb249fcb71064a2bb249acbcd0b0524960ed85709237161c2d649118eaa211a469c3070d99212e079884a914303ec425c2fd058d1e1e29d84d0821f03040c14109821e005c084460b8c5e1bba17fc3990b71067e69e82ff127e14fc0cf89650e0a234c42588a1064a362217fc2ff126a067c4b2860b12d201e403e807b0a421f9c3a4874d1aae24444a685f312c236044ae85950b720dec1cc87871235244617f893500fa01e429087e70e921d346ab8911124a01dc6b685451b6e246a6abcd571bb135b603e807905fe24d429087e70e9a067c4b286931a9625743688dc8922301f403c82ff126a14843f3874d0e92234c0cf89650d26150c4888d9d129a352c6b6895d0da236ac3744d9d833e25946ce839d0be6134434585b8922301f403b84d906f60e5c21e891a91a7067c285896485ff067c4b286930da614e417f8dc890f71d346c047c18952134217fc87b0a72067c4b2884b11420c9419088d312220bfc07580fd02fa0a9c342831d041240c430887c1005121ee29c887a9b931c1c3744dc3890a195a6c4c8d303f60bfc2c18bcd06b9360e2d5877d101135b60cf870712c935ae38e866283f314d425484d2833f067c415860b12d236440fc894d0bca25820cfc1f9129a201c0cf8d4b12b9067e3f1807900fa35ac4b087e30ef6067c03e8d6d127e36244928d8309ae0dec3c38397123536260fc894d0bca1f8c3bd860b12d21a7403c807d09ea34ac6aa86bf126a246c41987551ae20dec6c4903e9ae31f4c3fd85ab0cd6) (ReplayFast.packedGroup 6 0x4a4e55a83291471497e1388d30a14f497c40044bf86fe162415f84bf236212f485352918652290217bc6af05ee0b8251fc329147d45062c3869f22811a9e14e86a70ce14a3e34f8b54a51b13d45d2528b8d1a40c2944c5930d724982943c32517854a16107877ca507083c179877ca5032f2c31d8bbca4ff18ac300525d8d3e497293ecb09064a2e3293dc5d504ae0fd293cc325145d49de2c7863b0c0149d633c86e8a4e70c945845271864a2882937c325160949b65218325145549ae1928a26a4d341142eb5267855a0ce418c52658d721df2931c329157d023e024808ea173178485c5261848e175a92fc751099512fe361882b0ff61f4c25f84c2a4bb1784360525b86de11ec214525987e201141fc52578d9e1acc34852558d6e176a929c075020949467f384d109a60da40768028a49f26dc8038b5c885b10b42398462a06f15c481b86be9b1b18bc7f743a58a820e946c6524d85e60b7a865c1fb2195077e3f181dea497008c0c5524982c606d2923c29d058148fe010923ea3131a4c8c45245896200a2921c0d92025487e90f8bc683db07b4053524182ea06d291fc0a3085947a62c786a323d148f610982090b7548565c29215171948ee34f91c120f948e634e84f51a6e30ea91bc5e3246b485c8f6d1ed108548ce2598028a463178c85c522f87324102916c6bf098617741bd85b8a44f164c913522b8c6a178c8435229839e031c0c2466f8cde1312913c5eb0ba1478e2f291e2a44b17742e8522388fe1952910c82b0d81485690a8b92a43f2e7c8528bcaa43b20ac362521b89ea3fa290cc32b02c60c626d1cda31875485e35186350dd948568528b8ea427322c31a8c82a42318bc31d8c84a41f036c06c8986a41b00a415a920b89661a42827c49d1a56413c26152099ae220aa903c7e10fd9481606b9012a40713d426552018bca3ff28ffd0370d8947a68f48608a3fb18b464451fb907a1b0a304c58f0c7618228fcc62f0bca3fba8fbc2090b7d47d61cc85bea3e717ac2dd51f18c5e421a8f7c39b08c547b64168d90a3d70afc7fe51e98f0a20228f3c6351c3d47960e480a6a3c720ac6c84d479a8e42e28f0c82b0d7d477e6a38d80a3bb17c42ea51db818204324bbc31f12ed475e8eb91d9864e0c7c52d51d796ca0c8c51e51d5863e0c9c52b51d394720c8c5b051d18d3a1a845ae51cfa1363fa45ae51cd89ea13dc4da47a981621ea2865c53f2195436636a90d892c31a944b0480b845a202a67fc1c519fd20ee058883a8fd302fc3f450bd8bc242f26b1c0b11ac545d623b849885b302c416c493388e224ca685c1d31a150c3614a830c80b301648ba50a58c5e4292847c537211d42de34b90b6904b02b44124c31815a30c28e5c53b201d4676233919ca32f074c8cb51c783a646020fccfe503f143762ef891a9b8f0bec6e34089815202226bac70321b91e463118d748a5b074c296450f81e61e42184c3090a1d34260e98d08a08b184c8225099a13202428e1c42b085212a41b484d6a133006413e4d778b9a0012465c325114d2316244856e915b0c7c19288849093227431188a6901b130c15f84be8f87178c360478d8d061e4a3c5c32511391e2619288ac8efb0ab4170474f8bf20cd2354c5f911a5181e28284d08c0b0c1c354443d91be212436f807d00f61df446c874f033e10f43028d811a96181c31588e9119e161435885eb0ba21b2c24081d9014d10f63a7819f087a1df446c86df100e205c32f862b0c5e23a435886cb11020c8419e88be8e9f10f43be88d900fa18b48e1907c887b1df446c86df00fa01dc03d85dd0f86233c313888111821e241468321042e22fc21e819f20fa178c40688e30e9e0c1c6aa878b119510f631388c10dbe01f403b807b0b2616f41bd843d0f7e1cf43028d810c56471c474478980fa01dc03d87890f1a1cf43a78d768efb188c467877d0f8717742ef85e5033e4264471477d910201dc19488730c4a230431188cf0dce1b7c03e877d06fe23148e588cb03f614442c184870cc61f0c21d51cb8912355433187c38e9e207a3bec88100ee0ca443986251182188c46786e70dbe01f421e87c30e9e20b43be881f0b56198c3328587090e12240cf88cb0bde07ec471858309e61afa2f7c5ef21331aac84c51c98cca181a8e3c6b1238b0cf436550dd868243728e1c807102e197a5fdc6b317f547066a386c2a37f1a342eb51bd8b2a188c2dd4df19be2186a8ddc1371ab146e63318df70d8946de34782e48e1b0a9c18c4005800a1c328dac48503b21bec2b451b3809a0432613c5e50bc6309a8d8c37f1bf946be1938329158546b629d84d298af246c2d6858918ad1e660168798a35716cc8d4c8190cbd14b6066852ca34f15b424851a5808602fc0a68106a347287c513837f1441043e0e9810ea3431a443e3919f8b3e00a27f7c69d1fde1bb28cec3630862102a8cdc31d0691083e107827ca33300fc2d48384a32f11f42978568a32b18942d084190c31464e35b85d0a32307dc8c7c70306b9463621b8039015a11a41b08a6b0f5a43d438a87cd070613dc2464225807a089285ec69f0b0e42f4360515f8b0e17848af86c0a317216427a86c710cd43be2e690ee8dff028c37f51898e0a1ba28c3c5450371173e36785cea30b12742614523893a148a8c1c7210dd945f6134917ca30314bc0c241f98146))))) (q (q (q (ReplayFast.packedGroup 6 0x14347ef496989ea12745c18b7f0d3a18bc6c6914b0bc62104421884716f61f4c3f1882d0eaa164c262922d1c1215c406886e712bb058c97c4887a63a2dcc20292148c132e345be8bc5093a13d434e8bc1091215bc98487ef0fe22ee43e987e3105a164c2f484c5230a48b470480d106f61b9c0b185bd261606da2c8d31d16ee23245c38ba7080a12742c88703067a4c9c28e81750fce1d345d4907d174a1ac480e86ca8b234c745c3849d174e2ddc2028bad175216449a58609208e0cac9698ba5236a21ea304c69d0bba17a494a88290d8116465d3816312d24cda291c0d91c89102635b936081bb0bfc06e92ad064a22bc57e8409168e0cf45fd932702ea4072261c3c307f1102698d8b3e857709142eb40dda63a0bfc06e92a9064a2c0457884f505762b3435086c310661d542b7848916310aee98e8325160213d458b86d5055a47dc4b28b1d04e2083c34e82bb093619ac6ce8b150c76470430142bb8d3a13d43618325067220ac41487d3098a036415d89930ce20bd42c7877d0d722c5206ec2ff0b4e49cc30484f5064a148c8fb80dd08121f943f38d350e9a199434d86a115a61014381833d2651102624e8e49064a13d424e8ad30d42147469a86c30fe220ac3e9895d09850376192849d1592221c57c888b053a1a8469a86c30fca20ac28e87d31046102426184c50b22034c06e870b0f420e12291c32509ea12747fb93550a46101491c8ad90d4234d46544523864a13d46028b411a6a1b0c3f8882b26ba148a7fbc32509ea1274933896502c609c497d8b4115fe10147fb87e50fce34d43a691c8a6bf164c2de535d89ea257491c46098c120c9419e91f7159e1a849219359132921ee1e191928c13127495e832515e62ca4202887b159e0a743048b210b2617a47248753108e0f0c8c991e98c56452a304c49d0c1209c48f4487ba4ce25940b182711a561f9c43d8b24a6b71ae49b05273a63a4d6c9ae935f23ee49cc2028325067a2b2c93f882b200e4d644c8527f867a1f8c403851d17f619ac93f53618786175a9afd35d263a49cc20292d1214a0c94585535da63a0c94577535ba63a4d420efc1df0a394d661829190a6af1d243eb5355893a13d41928ac915fe2be414e86a10bfb48e469a86c3108620ac37685fd10454d4e0b680138ec2004a9a6c091036d4bee27a92faa64b1224317865ca5f71a7469b51f7855a1b549928d750aca13ac3298d9d8d2a164c6ce4dfb880a48e269bcd371c111bde11885c085ff189c1cc92fb05fe47dc977868d0dee0c5a216cdfb0d810bfe313842d26960bfa216c62702fa10b49a682ff8bee0bfa216c5450c4e006c04583a708594d461928b02a69f18bc7f942d3853a1a84169534d82f205d40be85990b2e08342b4534b8d1a16649734413882611629a4d32d062d4d1e00f80a697ff1a74350869f17fd4d1619289a0a687163c3168602a68315bc9038520a67f19542e8533580ba018c0519334a67b0ef42e8922306f14cee12e835ca6733fa45ac5337972a2ddc7fb8ba6a66b12641fa521f97862e7c5c08405243d4cce9968318a6634cb4014932f82f24b9a996c2b3056a00a2995c33d06b910b62168460a65340543005327867a411a826d04d0a394c9615683470d6a49dc1745045862e4114348511b8c5e122488d532386d210a2990c69d257a1b0c41483251fda2c9498fc62f22954c761ce9316a6371014852832516854c6634a86d5056616643485317894e150c3035315864a2c9a989c6b725e94c462c7863b1aae387a987c5130d514a6e333832b0c06147c138929aa237446c8a5530d894e181a985c04901214c2634e86350bc640f2983c6b9048e164c982c5eb0ba54c0e1928b18a51716e494585c0a60337e46c852ff8c6a178c32e52fd83b2411a917c627245d4bee34a862720054b8e13892e2a5070ce44b286bb25054be60ed81b2a5ef1ac48d052f58daa00a415991a0a50b259419c9284929b1a8c31a894ca5e70c9459e52f1864a2c5a602c69d0d423012977c5f70b7119a60688668a5db06840c252c5a58a498e9318a42a5cb1b5497252eb84ae1752948d29115794ba61948a48a4ef083c18b4d838b1249dc2f08d82a5cf09f418e52e5855a42da971c32b063536866d086c2a5c346bc52352df864a287a96ec599045216ea96dc37b1bf94b6635b8690a5af145426952d58fca210c2909219a43241a2969c63b24ee428470f52d1864a2c3a8fbd1f704f94b3e13e92cd86760c5a965c325159537fe6ff90669a8f49dc2f08d46a59349dc85092aea58f419c816d02d100149ae193926aa58b0c94961c32714554b0619392bf86522b128fbc59923ed4af61928b22a5772c5c1928b9aa5732f1495bc32516814a761928b3ea0071b548014609893a163c31d86a324ee182440488410f0a4a7437752958fc21cf494a52b5864a2892959c32514454ac65189297864a2922304c58f093a1f8c40388231a564a5c30452af8c761a8c37652ad864a2c6a955c29d1b2b208c6ca52a9864a2c42953c37f1ae12c4e1928b12a4cb091c9324d3d893a162434e8c3b0fca1f9c3a987850e9a211c14d8d311a7a41a2952c589213620ac3fd88070b5a0a1469852a3864a2d1a950c32516514a7e1928b1ca53b0cac14d8316a52f09c494b529b82c60c6a94cc0d7136d4a5e0b1829b06394a5693b8c3b1731) (ReplayFast.packedGroup 6 0x3447228ffb0fa122362ae938321922234993833d17f6058c9b9928326da2c8c55c8b11159e162424e86a120914db69c7936ca0930a74824538f8c564e149b55387a0e21232864c55d27061acc8288ccd164e32748649376a7071574446938309ea4e1c19e932725062fec0b1938d1c121f9441686c30d8a1a842f28ad4a71b18ac56686a116321b0c9c5c5e51bf14e2624e92aaa70f0cf4446938326e615749418bfb0aca0c94993817502c613d49c38e090fca20b436180a70d4222e29c3c62b17362e749c2c5e526fd4e0e446937320a20cf49c18ac30aba2c6c99381630aca38243f287d50a46267c1829384a70741449b9932702ea15949c153858e060d748c888671c354e0e192938191c2029a9bdc07507ed4d2e1928b9e9ff71f847044df5893a37d410b8ffaa2db1d048b6527fa54e20aa6fac4f5054e0b240688df50d8949a61e192690ba922362ae86b326f64dcc9938703067a058c365928327022b2c5848891111a2ad458086a10b122c2c2f286c11bfe3ff4415803f043649fc9a584050f454e063158325171e17945c6937f8cbe205c3fd88071cba0a149aa4ffb9ff61b129bdd051161a4dec9bec32517214dee2ae8c6b191a1acc864c2a70d324c9c381833d02c61b2c69d862b05fe09c424d93552192147a9bccb2726ef0c945d55375864a2e1a955c6a125554dce19e82a71a764c141048c5aa6e31afc7fdcffb1cb94d5e9ab843e8fbb1f743fc536f864a2e8a9b6c325174d4dae1928ba8a4ef0ab493b877ca6d32ca41928baca65f008c997534b8fc6147a2f6c53902fa105c9a5932c866b17b419a4b1396262e5a599cb33064a2eda96dd1131cb910ee852862f07fa1bcc21d86611082121c3fd92db08b54d9e9818b9ca6cb0dec1fe845aa6c70c9459b5361a6aa4284379535d89ee3f7a979d2f3178149269249044a537162431786f325361bb29acc1630a3d44868908570a6ab162430150db8c76436a713c6d51c4e4b9a9a5c0f1011606da9a0c44d03694ce61928b2ea66f2064331525f8b3a4cc28fac493014d413e69590c90c0107a603181e8a08b37ec7044fdf880a0dfc8c2904f0fae058c3a6925f063915ce27884810ad10d3e0d981b5008e042a17fc6d52089037606e817d069e0bfc2b9834f01ba4c7417f817d269614e434a86d50d5a0c24257855b0d2214c415a8fde869f47d406e82a702fa40c438686850d2a0d3a8fac0dd02fa0a9c818934b23e93fc67f886c2869f14e40be834f069a425c85d51f58c4e47d2994c1a7058d4c1619e930184fa34ea97dd01313f14be63f287e7105a1d3436086650c054b4e4199006a52b13a42eb528b903e15ba939c6b10d9548b60528498a1070ff4841522389620eec1bc52158d3e259a06ec5f301ba481e15390808be717cc3838334a3ef11f421551c9860635ea8e0c22f0b7946d66fb909aa23712c434850158c5e4c027ffcfff1c1134d634e84f51a6a1f944218e0920d23ffe0b1832b0e193fde1fe837b08b13f7e214801b02164d32724d059230937ee3f287d52309207e3aa881e9aaf4d345a8c04b036d21161d085bc8e4318d432f45738bea189c1cc928a8877205c40a88071fda1bb437986651aad0bfe06e817d264e03740be82ff087615cc5e38bab170212245e18bcb0c5e499c5ad8b4b0bb7211438e86608ae703740be93270ae64c7406e817d05fe10ec9a592670f6e13d42ed8b510e422e0c5ae8ca989121a843ad47218d3a1c8498f4b51a4ce2df46028ca88bb705f49a5853917921a743908bc120d24abc8a5832b0bb62eea3dbcb73171a2e4c5c7862f0d3a1224984903d171617743db457381ba05f498e82ff087614e45c3857309f226ac0fb8969836606d407880908ae703740be93270ae6210c416843b24ce3fa45a8457388762ea45d3931f175910ee17f80dd02fa14e4933932712d24c541928b3f15fa2d1c5a18ad709122d2c42088470ef61d542b981db036a12bc03f853107fa10ea5a5c62f0d4a1bb22edc31b063218ac107868f0d06176c92d853092d34c7406e817d264e499c17f934b12d20c945a584f515f237ec72486a10d8620a44198fed0eaa4c7c2b7848915fd3926564911b15b137ee57c934b15aa2d1435086c310523fb482d914b255e0cac3158b3706360c64107868326092be66028b3d15f232a6244875a96972c245878aef16161a743178489207a4c242ee87b7160d25a606e817d264e4d2c1928b2916462c9498f8843105a36442ee85e316421ede1e1855b0d6e4cfa2c8c47d08510a26138860281bb0bfc98e80dd05122dd45c28b95173e13d42c891f7169e3fa45ce8609906612243db459189ea2e845ce84890b222e642c985e9078644e48c94591a5fe37dc91842898c124c7406e8591172212745e182ff170210145618bab0e060cf428e87e7178e1d243a6848920fa10ec5de82890d6240547ff460981ba164417f921e8b230bfc06e931d0b2218248fb89691952127427a8b4b080a14743f287e3105a1fbc4629338969713d45a593270d4236760b18d3699530cf45b99327080a058c5c78489268213ec9ac89a692d32e345be849d09ea4c9c0b18bc1091215bc903851e910f164c43d460985fe037498e85910c12221c27a8969080a37ec5e4848924762efc1e186b71876164c2f485d723261f941078655244620b44b28479249e)) (q (ReplayFast.packedGroup 6 0x47c49b349278bca2e723c2c69d23f51dde0b9905108761ddc9418697094e1c2c3c289271252058c1928b3f15ae1624352892b04e20c5c19586f110821f8c2908405153a2bf2495cffb168524a618c831d1c4e0cac138869b0d6e1bc44208325100e2cfc59c863b26a9249e34b84a70e161e145e18b5b0d4a24a40b1892704e20c5c19586f110821f8c2908405153a2e02494cbc306320c74713832b04e21adc9409360924f2f0c5ad858919391e169518bca8eef41440b98cb709151c2e19e86b305fe2fea245d34b163505ce3388bf1087605240b9869d09ea34d416890a11096122c4f68beb200e20ac3e98c5b05f6085c16380d1098a32c433592008ce3040468046478a0a36e2319c22d044e18c47f3838d09ad18c6113822d0051122e27a82d11a6a1a7460190a1109613d42ee85e10bca316c17d8217058e034465d893717da27bc6558c471016401c1c5859d10561f4c262849b0d6e4cf21bec6b9048e0cce2ce83bd0bad0b4634e817d06320cac8fd4173829210ec65b884b214205cc6338927125227845f084fb200e20ac4148833105a1f8c7f6875525aa41a48a585710ade0cac198833308d602cc386915104ea058c3dc873b0a3e128c150c40d091210c485e864682e710ec0a4817305a213ec15042d1a142212c4dc8c5b042e39743fc8fed1696278a150c69d180505ce34c86d50bc2179462d8227045a24ac64291b12661052621d8bf10f0a285465b9283257213d40c68589196a32e41928ba111ca23a45ae91cf093a1a844158831105220cc963867126e21f4c403871d0f2a1d641be838105420a8c14284c50e1e1c2c9aa8bc90e4a1ddc3a186310c6618b4331848b00d605cc06f90bf22a205240e082d09973162465a85e5064a2f2265acb1d093a2fbe56292ab15b128565f88785087632dc850884b142a32d46028a1117cb4ca48094a15a14213d42c48a151bea2fbc35088091ff92856850884b09ea17945f2849d05f60b1c06884c50ea2301c9698a1497cb179465c478588762fc43c292d117251e16647884b2142279c5f284fb0d421e14601d3711013085c62d47858bca324a3a6c4590e830ff428e443ba0a2037421d8b310e820a9c824474181ba414421d8c7f166233045f88ce90e8232948248ce1109642845028bf71ffe1f4472280d1059240c40b18e090ea6211c5a58ce48e8310ec82880dd166234dc824443ba0a210ec593874126ed10ee3a0905108762fc46018b4715862cfc2c4874d055a2b5c6648b1b093a1e143f2880910864a6c5a14cc9a0a205f497e855b115e029a3a6d051167e2d1c65b8b1b093a33240b18e090fca1f9c3a987d50e9a211c2919311133e2ce43c28ad706720bd435c92768f0b0a7435287849993499c18c8ad706560a743528e2b20b532de0be92e702fa0c6419d855b268d300e21d874117e232dc156829b20a2300c192905117862d6c2c486a519922e7c24e87850fca2024421929b178d3326828817d25fa156c9c04cb788761d048288bf1199232dc9434ccd8656416a65bd0511806162465b832524ce058c4b28271173e38243f3874d0c0618bc5e34cb7a0a2300c192905116b62e7c65b81631c121d4c4238b4b178d32de2c48cb69993300c9438589064a05f49338b5b196f0c741388c9d9ff62f1a601c3251795283e1e183f08e8310ec8288bf10e82353466882a72062058c8288d37193a33342c48b27128e3354317904f26fe0ff420285dd0bbe0bec113822d189a332416393310a8a069c2ce83bd0716116c1bc84930d024cfa3a0c2a720a210ec5f8884b1a6e42843a08b4715ae267c9828b1a8e8310ec69b82a710962fc48288741196e32cc6018a0f260b3ffc3e8935c9fff3fb43f08fff20b532de8288bf1087634dc3a082a7109632dc6a6903102c638243f287530faa211c982935d9c8a4ca60688d00a60b27045a58a12996f41445f8843b1a6e1d041538d01054e353436a8cb712721a64317937f0bbe202c65691b18962167496c4cbb86fe429c8d84741854e33dc65d8c5b0e8240c26fed02f1a751d060ba8217054e212c50b935d18c625bc8fa87411a030bec163474182c615140d38d010fae1f443a087e11bfa4d9469550c983c205aa680c0d101e6391450b4be39c12340482d443ba0a22c349be905117e2325469b8c6b08762f8c850c33905d6393e35d9276887732342c48b0d1c9e10ec1958d3b04e232447fdc62f16964284301443b82c60a9c82d88410fc614842028c450a8a32443179361050a10ec17d93289c9f0a9c646870d063a0cac13893610c5e324269bc2a717e705f48188c5a97e303744468ffb17e62c7c636936f01ba0a9c993833d109605f469d89f3192e4c14104868505920bac0688e4f17e12fce7fd888d01ba4c9c0b1817d21922fcc941937315a21a8469b53739a6e1a8494ac32516a534de27a8d3716252fce27a833d0e061a641538d3b260a083c10482130d0a0b2417580d126e61d4441986c30d8a1a6c34f86a10bba1b2c17f929517e54dce262849b24ad432606e888d160a43249b6c3251711432606e888d264e05f46328163067a3fec34c82a71a764c1442582090426277434282eb17be401c41587e324ae126c28f4ffb911a414406e8b3118fe3fec824c32517693fee06e905119820a9c993833d1096058c0be8d3b140a329498282090592) (q (ReplayFast.packedGroup 6 0x3fc446c38d00511e0e65a8b0e8eef2e848fc8b9c8e7b12746ca47118bca2f222cfc73d0b3e10ec828832516361c445a38a9d26362bf2319c5430c66052239ec149054e41442cf843b0e222a7490f4711829210ec334c5430c6719ec06e86d50e061ba454e86288b3f10ec2a18149054e0acc347905102fa14c42ad816b01fe167c2a18325115e08822cfc54311c20886282925082d7150c26b81b70892470a0a4c14902d64af494182210d2e129c385859f0292150c0b5932f064a2b3c59486a10c6637fc1bd84d109e64c82319c897094e150c34b86d50bc22c8435b85050d2236e4268859d01fe4bd22cfc16b0292414498a42bb8d6e1a44150c59d233d08860b58149257a32dc2c4843b17e205ac0a492a10d3a4d44954849d064a4a0c567829d03bb2c9441191e282e7167c15d416b829208840b58671174d05ae11085430d2e05cc0b58149265e1b5415088c9196e2e5431984f3094e36e426880ff06f607745d28a9d1b0610145bb4633844232dc0a482a10d2e05ac0b9869d0dd64cbc253905725061b0c4158829100e3fb4988892717490a86338822182d605cc34e814904422e9c638884b13ee2fcc5f28c988443088415042d382fa0c62150c14902d62ae40b98b57175108860b5817302924cbc36a82211096128c17d82c5042e0a8472e87f91fda1cf498882d309f22d5c4fc44a3960613e44ca42a18d32178416984f923160a844fa42d38d32247c63782a1a36218c2110c16b02e61a740a4884b04420bec16282c7042e03449b885e525f631ca110c16b02e60b4434e814918b6085c9b885e5193505ce0b984f302d6052499786d504421a5c2a1827311922eb435984a71b72134407f837b234242f45d242738a8613cc0808db8844305cc0b5814917e231dc5d684f9109627f20b9c149265e08845d38941199e22342a18172844305241108697094e19c43858bac844316240b5814917e22eb462d821719a617944944173820218cc164416b829241445d5814920a210ec08082c90a86251c997863282931ddc0b5817309f613d40a483251336415c58441498eee05cc27a84fb09e605ac0a483250442415c58585e52029088699786d5109e264434b8543094e36e426880ff06f642f44cc81dd8d6e46820a4c77702e613ec279816b265e1b540a486970a860c946dc84a720ae03fc26889a1109e4bdc1bd90bd133105ce0b586690eee05cc110832503ba415c584849d13de426c2f28b3c83bb0c9445188a70d3a1bac4cd86c3105220cc41689ef1fda1d5496a84a320d21bb42b7857108d60a6405981dd04ea4a0c139840d085e2be2110c17302d6052434b84a70e164ada0b9c16b0cd21ddc0b991f9040f0c9434e82070936127458586c30d2e1b544158829105a201c7f692d511564c448348405166e0cac57d86b7062e0e94108925f0d21081e34e89ef0d8505ce0b586690eee05cc0a48697094e415c385832513424a0c34b84a70e1622dc459858915b22fbc80384a3094a20ac41487fb100e1e541038405153a2bfa103c58906161804698827105260c5c19582d3040e447c3c1912d0e220a3c11085e1123505ae3bb817302d613ec27a82a11362415c5c642a18cd20a843bb817302d613ec27a893709e64cbc203905717c32e3c5abc62f2709101e4d388510d2e150c2538db9153a134407f89a506f60e342028d83262626ba150c77702d613ec0b981490d2e129c82b870b136d05ae334877702e605ac20382a11362415c4c98b8d21361cee24e89ee85431a7446a88d9142a20a4419882d13de3fb43aa92d5094641a437685710ade119c14c81e103ba09d4139873b05412856803928316ad27be41588290fc63fb490c851e880f05cc0b58149080e2f124c9c5e5178105ae3bb817302d6264a4f6c9e11589264e4c989e1a3f22b024c9c17302922b14203c697094e1c2a0b5c16b20ae05ac3bb8173080e4a0c8fc8b5923f2129c34b86d51366401c4158829100e3fb4988906917760cac35b8317042209f2203d28302d61a5c334877702e6129c3858b5d249e1a844158831100e1c745e484a70a861a5c2c485e5270a18b44948dff177e0a141bd86b71a62198c26b8e2707fa101424381a708b62e0a0b5c6690eee05cc5f8814923f24a0c5ac89e103ee47e45c788df11b6264c69e8fdf080e27b4415882910661f8c7f687551c1241a42b8856f037a0cc4059816a93db15148e790b90bba2eec28683c300ea0fdc1fc837b08a649224f0d1f916b247e45c788df11b626cc69e8fdf200e101c415882910661f8c7f687551c1241a42b8856f037a0cc48644993971e3f7c5bf4937956a415c4c4492b8f0a0cac6ce83188cd332dc0b992bb250619a2494d16d0b5919a64948cb70cd21a5c253870b20ae1ddc997929f064a2b344c99007105620a44038fed2622249c58a4929a50605cc65b8b9b0cd21a5c253870b1742415c4d48777265e2d3c803882b1052201c7f693111732249e35b8e2702ea04b428285728cd332dc3bb81730292249c49484f309f613d44ec8b0103ee0874182807502c219a4634492982e632dc95d877702921a740b98927196e0c9436188291fda4c7c58c44bf8d8620ac3e9837f097e132a493ccb7170a13d465b8b9b0b12249c18b8271041e24a484d882b100e180c3178b9c925317742f08b990d6e49a2493c32b124e) (ReplayFast.packedGroup 6 0x34c0a481dd196e07845898697094e1c2c599869d0d8620a47f6931f040e2eca107d29515a1078633881dda50632dc5f8814901a603740ee8b3307022c4c34e892b043d077665b8bf10292034c06e81e10876083c63284f503b9083e4258d3513ba401c4148fed263e31f20eec0dd01a605245f88cb703c210ec4258c6503ba20ac41487d3100e3fb49888c9f0d6e128c0ba8569090a120482d832b1a76083c13e821324a9128e34c90311c4e0b2424d903e8877052435080dd01a62fc465b884b1902329c5f28a06874b13ec4cb832513590e0627a821fa6da2c120f0cbdf17ce34d45fc41dd97ce401c4f5416b80fe06e20a4c0dd01a641445989049054e19c421d40d382920a9c069816b257a2e9a0b5c0d302920ad4159868f03ba150c0f084f309a6134407f816b064a225c44641e182d6087c0f080d3064a2ca48fc8b2482d7087c0b581e0843f087c069932702ea15941928897014d087e0a482a701a62ae40f0833d271e2fea0f0d05101a60524153937883bb078421d8bf101a60524156829b043e16241928b03159e2c4459486a1093a077210fc1e1064a14e40a4868f02fa14c41fe8bf10d06087c27991290876162406982ad0d1a2b3c59484a30d4236b44a092c90bda36443158b2124b6489210fc43b01a6052415681e1043e16241928b03159e4e24588421f83c210ec5f880d302920ab4347817d0a7214c41fe8325159e2ca435089fc83c310ec5f8816b81a605241538ab9175a2d5c9b540d382920ad4159868f20a205ac069854303c213cc26984d101ea03fc10f84fb071a2184996421f92d622320f0c14902d6034c10f8381055a07841928a9d15f10e0610f816b20a24a7210fc0d302d6052415390511786415c4d88a1510661d545e0856f153a12245be41e1829219a4069c16b02920a9c21d80d309ea49f2069c149055a10ec0b58bf1180a063418581e1074a0c9458b8b41114e228c5848ad3093a4aac361858b0b1a20ac41487d30fc63fb48c284c51c1241a41c080d3043d0e960a4816b08762fc40f0868f02fa14e429882ad180a0a9c15a832516822294361882910663fb43aa90690ae20cac0ed831b069e06d42f6909883c30524156843b02d62fc460282a70536063418588d911aa2f145c681e1173612744c991cf105620a43e987e3104635c47f684c51c12162c2c6838120d202e410fc1c526a507860a482a702d62e3421d8bf1055a235c347817d0a7214c40f085ed13262df493f91ce83c30a9c15a89b1069e1b6c50a416b82920ab415a82b30d1a1a0c347859f02d6078410f8543124e18cc192860717d6162434e818d06164aac36191f9105620a441987e3100e3fb43aa8d4b0ec6129431f914b20d215c42b7864121b6070405988ab11524544862816d0a420ff420283a515f51d8e2a188930ec5181e2a18ad90d422d142f28dff06f6181a319c703067a4c9c365816302ea1594192938d080e076c2b887ef0fe21f8c4168d8f0a3d101e1ae865304d245bc053421f83c2167c0a482ad17e2087c27a8325161e2b2c58585e5066347b45a5421f97e207840b5859f0b12052415682a7064a1e0c10f8bec84432b3456592431315087e2c492ab23f22c6424e8b0a83c3052415a82b30d061a3c110893702920a9c156859f02d6088431982b505661a3414d868f043e2b1455791f903c1087e319822102d6167c0a482ad054e0ad4159868d05361a3c10f8bc916b2078634e90570b1206341858b9d080e20ac41488330fc6208c7f6875511ba26cc46f88db094a41a4957863f0ae20cc40e08bbb03c205c43b0816d0a420ff42028b7f074b0e94014839120a9101e82b84b9200e1414203421f8b1217945ab91cf11d22e844728b5d105620cc35088230eaa4dc46ff856f0432087c24487a28ec7141445946338c6608862cf8149054e2fc411084f5156a12fe5f08b9284432fc40b5859f02920ab4153829b13da162411084be8e2302e43b144bf8b122e845ae8b93093a1a84411882b0e22473a110c69d16ae1b0c34e882b10462e3c24e8b9c82d7167c0a482b30d061a3c0be85390a62156c25f816b01fe1edc11084f3225e4942110c17d0a7214c41fe855d064a2c6c29c88b504411ede347855b02fa14e4298816b01fe415c1fe855d054e0ad41598683126e1edc4a091f912d2401c428822092d30ab41538b588f6f14e44738220897f05f429c81490d1e14c41fe855b0abe15742cf82ad056a1a0c3db84bf09e613ec27a9129172a07dc2f68968972b04b44f384f1259232ba25fc17d0a721a3c29883fd055a0a9c15a8b95064a12fc5f6cad917d747e456a44bf82fa14e4347853107fa0a6c35086c312822c3c45a84bf0bda2bfa5cac34f03b60c942b887ef0fda201c7f68d3104e20c6c1959069116a029a58dc69d13fb250436147b782fa14e40a4868f0a620ff42ae859f055a0a9c3db8ac5156a2abc4a0921a8f6f14e42ae817d02921a3c298859f054e1a3434189fd09e613ec27a9129134e17b43db49fd82920ad415382ad0b3e05f429c855d0d1e14c41fe89fd0ab61a343418b1b16ae351c95285dd17760f0c99f4941905620a44038fed128234c258dc53902fa07dc0d980f1036a1a3c29882a711ce17b404849fd869e24943f787f10fda201c4168fed1a62493c4a0d2e320d124de2a1892789e644bc459c4d309a2)))) (q (q (ReplayFast.packedGroup 6 0x216490b89490aba24c424e9013104603442c38dc71275325e3638947128631dc49e85e30d3e1b0441587fb2102316c49d821721b931ee282912e98d71aec6354c778d6e1b1c4a3806300c2017c2f885d522de43fc3159159127613cc4a185e51bf21b12638cdf70d8131ae176910e98d308bc180826e98cf018402f868d0cfe0b92632c2a518b5311e74a85cd1d3d20860188e23104131166e4806a988317e489942e980c6018402f86b916821a341744c078d72443a43cc1f710f130161ce9040980711a46b14bef82622fba5f9c70326550e0629c838086fb17c41be4bf18c4e367a3ecc625211d1f0629a87c088bb04d43ec445b88ba1b9c22d47ab8b9a1eac8774bef837e249a3cbc1371ac6408c3cb800f000634525f6c3c30a1a0fe25f5c6bf1ad620c25f3c5b925ba41ea1a1c343014d2f9603a81270a1a05725f0cf051d4a04cc79a483d907a426a5efc12905c90b8e171824f05d1229643088a4823f047c1724a15a65a00a40728179096628525d8c597072a16e25bec53916f92e9e346867f05c52e6e8628724972b07ec68b4b8d893a13225bec5310ab6074c0534b418d72175a59fc1c903152c6e0dc81b5018237a258bc04f02152c26014817926652be62588378942b04840674a0f855a1e02455c6bb223508ce11988aa940337ec61d49fd89f631024f7c6b7241527b6925827a93d715a48cb89e183b20c624e1c6d310c212bc85949b180a216e2412c0391049264e15382c692d7073c063812c92d30d740e8c1d1031525061b480288fef1a743fb4937864a0c7c570492b86420c7c56248db91b63bfc73581371df1249e05b811891cb13d44e148db91b239d409e8f1e91b304c40998e8a86eb0dd4213431185220c42388c1a3034e0582188c3110e21235615282e6916b0a9485948b38d0643fc99648ab8456225c07582c691530d9c44b44db89b6138410548a58d76482a451c0eb0051225e15482ab0051218615788609127012c89e488d83ae057a26ec4e709ba1a42430c2b10051210e34e8ff090771a748c147b7828620ea3d1c6bb09660ac434847838a863f9c01480ed09a51e0635d906a8eef03cc16547638a7205dc298473d8f02210a385c0c3018a1a42338c0c1036919a606484f08c8347b48a5463f8a7e34b2303c0150042017403183ab07ed180606e853f029213cc38481fb22c117f624083f88bdb111437444bf87760fe20a4c6d501ba14fc0a486970e121ba431480dd0a221b5406e853f0d2e1c2437481fb0b06114425384d0894b3064278443b8d3a1a8460344078bc217945dd438182fa14c2139c459012105962c486008293167c0a480dd0e1207ec0b2853f0daa0e0493e843b180a4bcc2f286bf10561f4c3f184a50d1e19ec374862904e64aec24e84c501a2101a252d2f324fa32dc95d849d180a179435f89ef257110ee2a980dc880f07ec29f840684432ffc35f41498daa037429f8709029219ec37482ad054e0a6c347858903f6059431482730aa612fc1108783094a1a7439e42218bda0c9424e842f0b1210ec34e8d9482930e0465b858901ba1c240fd81650a7e05242cf84bf0bfa32d4252869d1fbe12744f092ab1592078411045fd996e167c25f80dd0bda17f43038b570c670c945ac4607864a2d722fecfdf0d420c94495843b8e1207ec29f843b170517b61928776897f162425f8b0b23f21e0a2cfc0dd0b1b1c240fd858b8672430225fc325097d0e0606e853f0daa1c246d983810c51129658c91f91639128e2848a0e892b18c4162416b81a205aa0b2c1650cf6037429f86d5070218a4696443b8a124582212c4c501a2101e9ac81b284e705f49a0853082cb037429f86d5070209cc0b28709167e18a46d9928682cb03741c082730a920594384853f0daa18a46d9848b1fbe2bf41928b8082cb0e0413980dd0a9214fc36a8c8d188a31ac20281650e12142424a86290856391c37443a5968608745e3438181ba0b4624b81658e1207ec29f816484e7037429f86d50c52462210fc17525f9083e03a851907f5081e3dc87ca82930374993833d02ea0c5c13e801f0291078624b842483bb177c316937e8293155c05340dd81a603740a48b1f03c2077406980dd02922c7c103827326dd081e0ee80d301ba052458f9051198231b427c89f310964dba0eec0d301ba052458f81e101a603740a48b1f26de19c406980dd02922c7c0ee81e1854e4dba0eec0d30292037458f936f01a6052406e8c6d03ba325c8288cc117e2330c34e884b17ca27ca0eec0dd01a641440a48cc117e2330c58f820726dd0526069905101ba052467081dd09ea13ec63d90571401077606e80d302922cb40ee81e1054e19c20f0c0dd20a2034c0a48ce117e2338c63d8b2d03c2037482880d3029233845f88ce3165a0774103c2a705a107866508d3503bb0c945d8414983ba1a0c34781e10a8605242798db909a244bc07f838d2659052606e81dd054e0524069820701a605240ee82a7055a03743468703067a4c9c5fd81750aca101c0ed8571041e35fc3f8420796661a7436188291fda4c7c99c8bb283c303740ee82a7053605240698bf11666081c1c08b13043e12740f0420781ba0774153814901a60e0406e80d302922fc40ee82a716661a74361817d10523fb4378832b208d078634e85fc83bb078406e81dd0292034c82b83a501ba) (ReplayFast.packedGroup 6 0x2bba364c30715fa2bec2f18af70bba0f0c2f28af50b26175c1238ac90d420bc4559829d0d9216f410b825107ee13cc28686c3131e20ac06c905c8d93090436c830715fa2bec2f18af70bba0f0c2f28af50b260bc455981730d2a22241d0838f20f612cc364424185e22acc1838afd15f6178c57b85dd0786179457a85930bae1a54444904117ce16ec1d0838f0966093c12882410d931a4445986ad863e2b6a355d14b0e7a0b5a183c3070bba0c0e356906e85e30bc457e87070bba0bc457e8bed15ea0c0c36486ab15ee177c57d4bed860608bc16286830d1a1b2436f85ba85e30bc4357caf70bc62bea178c2f115ea179457d44c7912e00a407382c6893701d45f642f185e22b2434c85dd111208bc2c985bd0b760dec36c83a1071e0e7444b8aef058a0b2418080d1131e13e47f4882b0fa6131c24d92d885e3332457e82f10d5e30e4832804d15f60a9444491c915ea177c57b837d048e18c43f482e499930a941768cd319922bda669c2ed054a222435c824705ca35ec1be82c5045a1fa43184cc98bc235ec57a4a8f81f6145426a4a8d820241923fbc7f70add0dde345853106ee1642545c47d084d2a0e541899509ea2642544cb0d164e13dc4cf4a8389f613e45814a698c6a178c7304a5b8cba20642d54289851229a452d82fb1975296e5128325147a1a141908a5a94d31b9c363821719a62a1c5418a890bde2a3c34e8a8d1c0e17941bd8ffd0b122a2c3128a2514d20c941bf8a3d14ea0bec11682270be23f9c04a84d11de213cc21b91b895072a3431a8d148e433f9c2684289999220c438e82890bde2a245418a87151a177c3904a83860e17d48378683210232ea144ca8f15062a1c6808cc910523fb434e8a5b1a2e1bbc195882b100e0a2466985f70b750a262c2868d0b2a0c5c1448a8a9a2f2a346698d309a032a0c5438d17151e34dc7f98d011a622a32680c22f1a0134de1858a83150e0cbc5278d2d23b228f2698c62f0c6a2a2c544859523e534b61178c6495072a3c66488291fda452c547869d1a2e2a345128325147a0bec66488291fda20ac3f187fb0c5618bc31a8a8b1512166c68c861b1a5a296c4c9868504f2013410b85ad0cd61bc41fe86c706561c340b180c10a4a00a42118a829a5b0c845124d17951e345c54385e51519345e5478a8d0bba178c54485930b76334e1178cbb99762892664ca2519922a346698d17151e364466a85e51512456c5434d178bde0c1c8378a890d0619fc62d85bb147a2a1c10e85df1f29334e2ee8d910bf22a3a664ca8d19a62a2410b8a250c6a33245438d158bbe46a486e4d01863e28f266ac5e31b21334e36385ef151e364483084f3151a17945439041073a0e3c114823114ea00a427c897d02420f0c35b8ccf896613c2664c22f19770c9451e4cb9a3ce444c86e4cb785d64192028c051128132d62238498996317342e38fc4995f1fec3e985b3057e1322653c3190cf6400c3129046993b07240c14c9b834e06125cdc02f0172063c057816f173601a264cc46914d5325e02e8bcc98ef11b41b283ae983f02e40de816e92cf10d460f494984fe09ec1098618818f031c8e34745805e1d124a3c36109820e0a4a1c6150ca924f631185f71ab524ee32488c29263165430d49238bf2181248fc0d1223124767d282cf1f6d23be1f1826e919b2144192884e8fbf1f7c99a4801812206e2008c0111001230e031806123b922f623882030f55226e1fe861890d70c9443548798a8603d496b40bd817a02dc262486991fe122447746db92da122448e40038d5a000c47086ad02b30c94457400380061acc35b86bb02b21b6c192889e8db7000c35d86b70d66056435980a3014214142b487c106f60e7485e83251135056636380a30142239c46881590a0e15a43e0837b073a42f446641599172214480388291fda485c46e40038d661aec356869b0d8e028c050805f00ba007400a84e10ad2000c45c88e11186239c27a815910a2042c46d81db1191056646184f50d361a0c02f805d003a0054464878503b60cac197815910d222f2001c0a30d66028427085690d6e1aec34d86830d8e017c02e801d002a21e436d800312ce23e4491885d09ea23243c281db06560cbc0ac890f10d30b4c08640038d36017c02e801d002a247c434815f0216215c49884f51e0a3a9479a80db000521a6359830510ae21a427a883b0c6a218a48fc69b00be017400e801503b624c40fb810d123e0572498c8c910ad247e0ed869b11920c1442b48c989ea368236dc6c710f2138434d805f00ba007400a812f09f6042c36186db11b521e605186b3014213842b486ad0d061b1c02f805d125e21e4464886701b213dc46d91631e0a0d3416981fe91931ab402f805d02b207dc8aa487980be017400e8015021a042c0fb8859860a057a001c0af037e078c3b5912721c601a400181188d8f1b1c4a38c77127a250c2f188590d6648d44a448598d8e251c43c84a7123e31dc49e869f1276232425789312486216402f805d003a0054182850d02be05740fb810c90f324ec46486c7128e250c63b893d0d3e018c02f805d09e213cc2829231123e20ac41487d31fda485c4a4855d1262127492184c510b2034406d830510f2055a49dcc970d06325c14d868f0d8e251c4a18c77127a178c34f86c110523fb4415806300be31ec48f84f10a1a)) (q (ReplayFast.packedGroup 6 0x34425e87e109ea1a542a982bf13e51f864a684f30d2a1a4c50288670cf2282c2c38a130b561fe47f6831f139a1f840e69217142e159405347e18fc21a4c6c1911902c6147c4f8497580da1c4e3898c76929b13cc34a86930d3247344ba8bb5175619e42a98bc7177a2f2c2c385ab129a1fe24bac69909e61a5427c8a4713590d364fb89db09e61a4c34b8699069a269c5c884fb170e154c33c8b93171e48d45c5434d869a15ac4fb86930d2e25d427d8325151125d64fb8697064a26421a6c4f31c8e0d3434b867918de276c34b869518da161c3498c750d3e47aa15fc2bf0d5d0d36279903f04db276c136834d02820bcc71a434d93ee1a5c34c8695137e13cc1a689a70982291a1a6c9f713b60c9c34b86990d2a26fc279869312f226144b984c1097a19e44c082bd8b0e1a7c360915f10560af43fd85ae84db27dc34c86970d2a26fc279869304da12f41a68a7501b626144ba86a1053a19e48af89808cf317c433c4a75869a130434b86990d2a26fc2798a468aa315440534a478d321a4c4da8a750be2291a53ac6990d2626d433c8a47a17a26ba1a6c6930d3213e406c80d7148d09b64fb86970d32276c33d8a7f14ea0c9c4d38b4d026a13ec09f8141170e38d4681826d1b0a36f41a6896b0aa60c646cb8e249a071a6434b8b4d0cf633f4681896b069a154c18c8d111b2f2e4c1978b6094eb29fc34b8979026a13ec09f814114ea365c71ace1304d634326cbc697149a19ec71a826d19fa340c4b5834d0aa60c646cb8d109c6b1a5c526867b1b0a36f44b5834d0aa60c647128d9795020cbc52b428985122a424fbc30501a213cc03a81611f6638d41a88fb709e603440ae81611c8e072c05389f7025e0fcc6cb839b071604841064d979c8e072c05384650d2a1a5c04f8e270ab611f40c28d0d005e01b46cb872293ef1b9434a86970dc60064013808d1f6e11f44fb83f29c6b0c1406884f300ea13bc0ae4e31a1861e82716c4691c3b404463b4e1988a6422a6cdc3c907a638b2692c0ad18ee10cc6924d97a186365c63b83af1c86393470e8d9b001602c414c81c51a65365e02a8e351c6238fc70c8d9701620a640e2846e924f071c4934fdf816245727dbce471a3527a624285d093b713cc2ee86950d261a644f486791f6e411c7ef89daa08f1a5434986971fe140fe81f855103e140fe72386e50dba160c2aa8ff49f6f1a5478f84f91f6e27fc805c5e31405277e63784fb13bd3f7e7ef8bb50bbe2f1a53fc6930d2e1a645c889e501aa29fa7ffc4f509f227d27fdca7f01b2291a7dbcf1f0bca17847db49f989ea13e44fc4ff198fe32442ef8c869fbf1a5434989db01b2284c2ef8a049f6f13e450446799c8e19dc33986790786174427881d720393ece18281f702c12f9617c8be49e3f1a5434b8f1f0bc6179463c4f1f8d2a1a5c787cc7d0bc23212782c4f514f93a2e1df847707f127a627989e91c8f19cc33c8e0780be018c27849e989e627a403a80d109de0c140ae49f788be0eaa4f4c0750bba19cc33c84f107f2049487d49db8d261a6450580d91779251e01e8946932b4b6c305458f9f4e3cdc1678fb8885b163c31685e308591bf606091c6866b1c2c01440d3866a034c4fb86490d621b1c38186cb1c0e0d0a069c9950bf6391c06989f2866b0cd44ca8e4713e61894069c6fd138a034c74546fd8642265219ac6df0dfa0cd44fd46fd9c8e27cc4fc85e50df91f766b891e08dfb1bf44fb859b1c551bf672389f313a21bf44ed855d0fba27a2735c3c3125138ae1e18649125317c48c946fd894e1b9c37189f91c8e27cc35886cf0d8e39ac37e89fb0bca0e341cf8e2b1356225c34892f70b0a03bc83f84d3042e13cc49446fd8dbe1bf277fc62b1ae93be62f8826e9cd71b9c26b89951df204047354ef9932a3a2e194897c9ceb011c04a4e6b864a26aa730c6491ae9391e4ca8325064226ac90389c49c570c944ca43a38a820e8c26848a5914a00a2713c4851c35388e99b85b29c0f121423e8d1893c3074c4f04dfb8d6219242e94df78bca2a4a6fac4a70d76049c2784dc98d2e1b4c8a147218a861c826d9c363081a43b41c24dad808202423eec49d0b120dfc2d584050fb936867f2853b0a06367e02784d09b3b189c2e04d958a86135a6c7c5df0c6a1a8c81e4d838dca06ca6bfcfb30b923e6a6bdc62325dd35de35b8173066600a26b1c4711aed356e0198363086a44fc6a6c0a900d509d60e080b304e9351e2a084d8920f195448386568f5711c410183610f5531c663886629a7b44940a181371e6934ee05d81189a6f02ec0b74d3188fa14bc8704d178a36345623e90e08f9f06fc3e74d01842209ea66dc1c11e1d334e1b2846d07613326239932298a72b0418f8ae88307074c0c14bed9f3e0b3c7d94af78e6e1cd2382c7050b052b260eb900a902702cc40949318086314a459c0430215222665e8c7909ea336a41ac3770a6216f41b485908fe7188c498475d8b2647ca39ec41b1a4d18e631c86ec8e0f14c423e8369179e4cca364c12702bd1abe34f87f287830c9c55943078baa0f040534241860e2bf412086b70d5d0bc619988610f0109061838afd05e22acc2ee888915f617942f18af515ee1a542c983c30bae05cc1238ac9053a1a8412086d90d920344385907b0b7a085c12882c107ee1d7427988348d93090437386c90c8e) (q (ReplayFast.packedGroup 6 0x296a8d4c54109a1469e27880bf0949468613c8214a0073d5c79381371d2917e63129002897717e42ee856b097613d48d0906b0be248d45834d67855a359a8d0c4bb09ea15ac4e091a105ea0d048c88d6714420ab41918adca34312ec27a8acb0ad627042ee91a723422ad28d3c6a10d8220c438e831f0cbe2b74315833d17f54686359888f05fa1ddc56e8323144207dc8cfc0f313ed1dde19e915c897717c42b589c10bba2ce425d862b0cbe20547f68777242e41aa3bbc6b3060a22bc8d044bb8eee2b0c2b584bb20d62fec19e8aeb863e2baa25dc77715862c3425d87770ad62704279919e89772ce431a86a30bba2b5c14e85f71662161c32f88170ff6208c25d85aa8eef15ac4e082fd0eed42fe31190bea34320bc8ae477784c21a143bb9151145d467e0938ac300ea21640fb8327145d466e14f882295ef00e41c18af7010d462627d90608ba73ac42e951839f123e341678f22966b2cd441785f1105e1bec8b7c48500c601848b6c6b7120d1e5e2348796a2c706fc0f25161827e20125cdc13d1735457e1cc8d9ca2bb1c0c1ae8e270d954546194832315d522a603188a8a29b00640118106a22703f407582a096972d2c8899066a2931c2485d4e2f85ea38ba5e9c2fd058908163d68725075e026c034401380f208140098bd2a27716a4036913b070d42ae09f8813215620123a2c0b90e89450e14a90c8a26b42642349134a27f06d402381b29a3f347c63b5133818a4912719c10f1c6544a60608184a23303040e48184830f14340c350ff8c4a4522876c02704f514b618a852ca1730c043bb50b389121972858c7fb0f1e42c42d64be78a1a4dea37bcbe725ba362c83d86f6969b42042fb8b4c9caf395c2de50a186fe16aa422c5930bd22112847cc65009a32da3c0c3391a8517461e1824723b9051636281450eb220ca1e2c59d078a1742177c2a505de1e02262c66709893ffe1e190f698470bac6114f159e2a035c06c8a449e2b29f406a8b8e94e73c0c53980d517093c0e06b80d914753bde5a18b2709122bf24efcfff13bd3b0623e8e1a9d7f3ccc78181331d4539a60e9818a97c32f847348ef7028239c2734c13b026a39a26a1c7091a850bde899825905ed296e2ef858714b53af65dc85e3178134f669e8f149b73141c6dc4ebb872e351a41ad1bd10693ae6195916a9d6f0c845b24eb58836302a759c62501b927b60e489ed132603049764eb18d1a19fc1704eaf800644a264dc0c11935398e37081b89ab3194432b847f0c3d1ebe0458b088e5710543128d188e4f112488242e98066426211ec5290309088e217840c800b001475f41e9840600c484c82230e4e1caa002d151000a44642e385c91d8207a475d4005800a017c0308eaf1d6a0ba411e90b911f108f6002908f1cc6018475a90a1059a08f4759825d1d6d08f611e80310f5d0ba675b80050696423c73180611d6a017c8508eaf0bba3af488c8eb905d2071c6ac90b31d6100168a8915d1d8244640538297211e398c23290ed000a43fa876d08f21d91ffe23487fea17f16542df4ebfa17e3afa876ce63214302bc758d0a11d613af600e911922be450c75d90ed1d6a3af489f914ca2bf4074760515da232407275ec01d22323af285cc2cf217145563949164a28712048a15151a1da3ad28a6d08f1ac6398a87fc4811d753af687f80a708ee3af289fd0ed227d450e00e9119014d44fe00e9119014e3ad414b84851d8144f6235829921f1449623885cd0761448e057814300d1447e13592eaa1ff02c487f5119a23243fa88dc5c30cad446688d80af2231446e8768eb50376075c0ec81cd1d5e3ae48dd8eb0a233073475850ffa11e398a3abc7570f360ed2876c2551d6d43260588d32a183119c1b1840ca17f09a475b50b99d6e0d2c75c50b3825e04dc0968eae9b57017405342398f8e36aa006c00d047142861ab8eb6a13302c4035508f84ce3ada844c2971ac533262208cc892f325e44be84f5130941fe162906520e301340834c6d89f213ec6364f159eda3a1c09d8f14a0df3fa45fc506b968e2ca427a8b0e9deb04ec0a081431de92a26057912293832a0c54449bd937a27024f3ce4313cd41a62a28458a0bb453474e504f86c23622808c469234d38fe027810c861b080c1864ddb9bb6171c2e48e3e9bb737ac2e28dda9e5741c42474e4d82fe1c32721d20f25322922309c68d0c26466a71ac41b0c3936fe25392d88aeb12242ba45cf8a7e173a6cbc39d2619349e1e192889a0714448d64c758d061a342e84c6f9ec604dc7954b4d8d1a16f253fc683237d29d60c881e4948f189c2dc4a1781d20484283815c8307009425a81831a4d27de2868dbe93e311fc32b46798cf22e424edc4150c31273633b8673078649824c0c5e1141125361a882e091731a5434c87f9880e2ebc2f18bb28fc31a5c34c88f110a6036445c467986fe2e0208dc0b7023508f6101823c897b121430c434d8ff616ca15ec43f211216ca136c17d24cd034e1a680d113b627dc13684c1097a253406c87e101a6036425e84c109e60af433c869d195e488233cc6950cf227fa15ec2bd0d2a48d450140d381a60d3406889db13ee09b426084bd129a03643f084f30d2a281c33c82bf1419034e1a680d113b627dc13684c1097a253406c87e109ea1fe42a980d313e91fe64fb834d13b609b4260894d01b2) (ReplayFast.packedGroup 6 0x181e729806300ba0fe41fb8607089e3412634ca8f00c2017400a801f060a08d41374a8f8a1a31a402f805d003a00541828859151e07dc821810c98d3018402e8c6892bf08bc4af9037240e257e2f085e512bd443e17e870903fa0d7281bc22f12a133ee34e9214909b213c194884c98cf189429e8db494e71a6c88788f890ef0ca443b490b83b640da47cc6a10d3e17c447c489f863e242a357c8ff11ea1abc47c4681864a42f444f41f998ce1a0207dc50701f607e2473c05f0a1a47fc0fb8a728d03394c030805f05d61a040f048dd97e6062a468c8e111ba239c91b88d083d704dc0988cfa83cf07ac04b81e6a1e707f428c88589e6b017c02e81f71e69377617590f292730a9c7e7492f925e46142ae8938921f14d46ee490b92164504487520b88d20eba788c07d00f23c42904d23712ad410e031805d0a2a410a903c5e3129548061cc8d4c8e031c0493950ada15a003207dc0fb000547fe02f805d23f714340af4f3581e6055a48ec91d1e690b4e15382d2a3f304046ca868f058d417602f805d20b947ce19789948d5f178c35751ed80c2017c2c751b78c5a19728a9c39d1a99451e13c831c96a3013c5a84a3fa4d628fc55d5135945a0c9c56051198a2a22824adc6bf10561fec9b8891b12b5228607d82fd11422a3e02e805f02b92286450868f05fa4464547512f9a02187a896cae306522972547cabf098e0e34547511985522282877c399148d0336066934c89b3150c26c50c18d2a1b5498c920c9fb71a5c38584cd01393f5655c84f5156922ae012801d196e202c6324757863e2b720d8c539036203740c544718eae04621dac47107691a1e35d84f122b21a1c34788a5915622927a1cce919ca33848528ca489ab03a426a4387898200f41c34f178da63c5a547cfe7151d3c5e34884b7896e3c5a0c3c187096248ca78bc4b500513c4e234846b08ce3f6a262c7d3098910b634f842c9e170c9c5d94f099e1206f40e18f129e13454c7854cdb99b6070c0df81c71e85336e66d81bd038a3c5a66dccdb1e11060632d8a031302284a067c181096e033a6b1c0a91ac52f6e34b8bda9f9f0cf418b433580ba010c19a4fc381ca06c278ac045075532c67eb8cb11f4d33e65988b43168e32e459c40db9e2a260c06d89b28c1b1a2c306853094cb0c8c1948adc945f45445328321145d33ce6798cf90bbe33a26facb391686177c5984cf7836206e429c81d0800f3f547c98fcf1f86001c7d24cf599ea33da61ecdf5187a31da853c34105d645726a0c37f214e428222fc45f1a82116284ac47f21c10e8e1d1868b17e1417e2d18214a08f01d4808c50d0d913fee27a8e409f7f192468c4e6586c244d2721c8610052168c85b4a91952213d454049e78272399206ace4313ce2a0406a8b929ecb009400d810c94e7005400e805d14e527664ec876a86eb15f41ba84f094e704340ae401386c2004a4ecd0e3001926a653989d901b626a24c2c4a70f0d035e4c28ffb01ae03545c8498593ca261406d89b49823304c2f18c1093fb13e44fe4291852a0a447cc42839eca3d9c7438f531ed60d8401f91348007000c89740f984220a0a074c0e901f200a201bc1bd006d3bbe2fc80dc830f1adc0c34b4d845e2d325cdc1bd173537ee05990109b7f1a5c6df49cd8be227320c1c41703052a260df8a888c03169c30041498b4e05226fac46d228d368621890c0957f145455f43c58d6e0f126ccc6fb227124c60a689309af7166c6fd4d4d8b2a35ea69dcf1f208d32d60168d4c983f141c6fa43338d6e0cca604c4731969250e23f894296fb063c60f4a758a0a36624f5c1ab1ce924ce0d0911891b3188c60448b5894e3682407c1cf21291fa623e89ea8e7f12bc5be4591802e1fa211ec13511b1078634c88b4822f14f40f0409d809a417a01bc0ab14e900360e18d3a8017438c896800d022d001e10190ef218e1c8c3bf879b0b9a11c43ff8fbf00163bbc1d8800706ca42647e58ea5089236b2005c00b040643bc86387230efe1e6c89685cd052e11c401b80ad21321cfc752809d04d63f4a005c00b1179027604b809d101e1f3432d8933091e0ec42fd842f08660d7c2c88fca8353074c06081a9047908fe14b823e8d031a048db51eb81fe03b415051e78a7a189c24b839908b11f761bf84f50fb9478e27d91ff20d947762b7851d090e0ff483451c98be2126a75ed2090d8937e63159306978b12243314bc385e645725e0c34322b92ee631a914a96d718ac3204abf81f20e7c26a49e98b2627a2124c2490429290e52191c893d327a499f4a43843e2f0c28bc5170d5124d6384853f126a350a37bc5f70ded087e10f85531789235e6fc86c0843f2afc46b8709043e0cac0ec87851fea0ca42798a43060f14fc825421f860e3af455f832116d61bac46b8329148644e410f4307860e2dac1908abe884b127421243079782190431a8bb922d60cac31588d724c6087e6a1825504d2087c1834ff38c6a3fca8afc5f722bd4766123924c8bb7176c37751cfa67e11e48c951c9957e0c841948b6b01ba290a67ad1c919de18ec67a51c98c5e18d46764cf799e633e43168cf698df31bc74d4f399ee23ce409b8ea8a29f01dc02a80a9229d470e173812c847f11c42e6823e8ac7070441e45618ac2158c05351bf96fa10842af80a6a37714e40be934ca35b195c30c4a5b8c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x974029809107562e540dc893d0361014e0ac811300a6016413b8e530a8a461c22b835882b3044c77e83970226014c02c800304ee394c010801505f632dc6e382cb1dfa0eac1308545230e213422b8be88227014c02c800304ee394c031806100be008400a835706a20d6c16f81131b8e0b2c16389930756085c1308a7f22ae181c31286ff09e62fec0a2c11d10d6257c5ff88f526e223ea08ec903122e2284197896e822709dc0fd86c700be0d44030835705be0d6c02980591ca6028c050806300ba044c2fb839904de12642db83f90dd213cc29c83971d7e21a42b4811584ee07ec36381db00b20dec00185710fde1fc43e9882d1fd224ba089c27703f60d441ab80590006394c030805d0042005400f83ab046a15141378ceb0be20f8c37f8bfb1d5d014e02c806100ba005400f86990d2a08d4029835704de0f8c7234053802a1a6400f8695046a0164001802107561b9433b86e304ee03ec030805d1b0606e43938053069635b477e826f0c3e219c427885b10a217c4300821d113d014e02c86e504ee06e4393869901f6018402f805d249a014c089811503d6233208acd451b5e0b3c3f04113802a1a6400f8695046a09dc0c6806100ba047202cc00304ee063407d8e5300c6018402e801d002a016417d826906ae0d2c179825d02160fd41fb848709e6044c99a85451b3a461c36d8455088e0d640298115059e04766d38d071b8200c43e7411580b20d5c1a5801501f6000c00e82fb02160174031826907ea044c99a8277230e111c2a28e5308aa0d64029818d1b5e354c8bb8d1080a7018c030805f00ba014c6be8d651a7e35e467e8d7300fa11b4057802f027a070486782951ad1044e02e806300b209a41fa801501f6000c00e82fb021609dc24b806b81222e5202cc06300c2017c02e801f02b20514357811d04c201647978f271ce23cdc79683610b9200cc0898115127609f4794828f0efe431c3cd87230762026c0354115a2de230a089c95f12c50166031805d02b20514357811d04c20fdc27983f5090e2d34051806100b23a9c74e8e9f1d2a17241b081130db608fc6ee8c070cae3aa2089c05d00c23a540318e9f04ee063400f82cf022604541d98e9b0f5a1ecc86290a3051e3a6413d8d6d061605b473e405980c601740ac81450d5e047413083f50d3209dc729806100be04cc02c90031f3e3e74780835106b607ec86a8033035a4cd477284450152347c7d040598d5e05645a6805d00c6051408e826107ea121c1fb84f3026e1eac36d81130d3209dc030805f003e0b3c2fc8d430b1e2fb46378fb1266a35fc1b0835b00663bbc1d9827b0f5a01647d545f982b20514357811d04c21a6413b8015003e0d441a9905d222a3dbc01983610b920ecc3d6879b00b21cb47af8cb504fa09ec6b68ed721b217e484b47ab84c2018402f924d1bba301c19583511142257c7b746db920623d447f85e52371047613b806100be017400f82cb0d0a3c8c7c48e8f04f604dc7c58f5306a206847c69183023a3d2a357c15901f6018c02e886710c621dc2ec86af0d4209841fa83f7090e13cc5f546af81f631ac429414582b2085c165801f0d0a09ec3d590d506a2076c62d86af0db61b1c030805d04de0fa434786830bb21a040688c6500c61f7c0a28bed10aa0b3c74a8fa310323e720a2c06100ba085c13785dd00be3ca40a28ec7050e22ba42ace9b1f623ed440cc0331cc91f7e001890311e229cc46447ab82b2085c030805d0bb2017c82e87df20061eac88a47df80c2017410b826f0be21ea402f8f388f53028c32b882f231d1b6e030805d042e09bc35783e902b2176400f868504f6316c34685f118ca09dc72980a30142018c010856b0a7e07ec6a18db520ba44241a4882f0a9a00fc6ec8df1212e48fc2178f130f521b6c44787ab1d511b6e031805d1d3d1abe0ac821718b61a3c3418e068d03018c02f84f309e1176634280fb109e0c8442a4159872e05642ec85f70be209842ee84f3002a03ec001801d021609dc030805f1dfa0d440fd82df0d8e1a0469188f912151a0602f8061002a03ec001801d02163bf41a882df23061abc48145d9802a03ec001801d021609dc030805d003e09bc11a83971dfa0d6c0fd87de872f03ec4664159802a03ec001801d0216018c02f805d07e60fdc5f084870bba17c42fb8863109e216c428885d0cc6087440c90dc800709dc2a1930d00060bec282839d06f645142ec88d102b21a044a892091295000e1cb839d04ee150c030805d002a007c36d8505046a09bc1ef80030e12412a36dc015012209dc2a180a300c6018402f805d020232dc16582c703722e541308a7f06a21b1c24c884d1d7e21a436d886b84c2018402f895f0b1d213607d886710ee47b4429427781f6213443582fb01f60284031805f00ba007400a8277020e141463d8d3d0d0607fc2bf82c504c20fe213bc0a100be01745f082771df921ae43f886b065221c2450c96d12aa25bc65c8962911f018402f805d200521f614b8d6290ef03ec43182fb00c201742ee85e504de08bc42d42fd86c20e0a07dc05f00ba43cc18280fb05fa223c47380fb1e6a21da17ec6c710fa0bf42ee84f51142238448591fe91c331ac47c48a181f6239a43ec8af11420bf413082691e6a1a148a8887c91430c9447042fd80be01742868a8f18d21a6417e88a102be) (ReplayFast.packedGroup 6 0x1a642f18cb71156319407e835906fa2cac35d84b10642309c36a80fb01b901c63ad85e300e223722e9c5dd048e23c42e8859b11f101c6038875b05da1e0c45782470d7205b417985dd063e30bc41d87850c560cac2e942f186822152038c75b05da178c46e81f705ea091c35c85dd024e0bc4078807102ad22be5b3832115751d6e19c85e305e605b447f8cdd0d3a359c4ff84fb1076196c3ad47838bba13d427d89dd0a860d1e47887f10c8d0bb64578347197e178c65e82ed0f0523fe19c82f324c90d1e1a388f5952e0ca459742ed85da23d21a3c8af11fe178c54982f3048e4994195834715361744507862b12fe13ec42148ff915e178c47f82ed11ea240e1948b2a91ff22bc2f1833905e649941938bae91eb1a141168699055a1b542ee86b9048e0b942c8806105420dc45a048af91ea2a5c2f18a93048e22bc2ee82f311e2174447ccd991d6123d647a88f911f70c8c61348f9864630aa47ac2f3048e1ae41be88f506460c9c5b348f5854a32dc47080bf05c923c6123935a91cf29741908a2691c3111463248dd975e0c7c61348d1863e30aa461c3c3183d22be46188af147e319465b86990da21ae42cd837d0e161112466c3271525230e6158323152d22be2f18c2706462a4a3c1ca87064e2e8a15dc2fb13260a9c62d8227045a1a6436a87a9114a0aec3c1859b01de039c44b48a58f524b62451c6e709a1228625882ba913f12748ee4897854e316c17d822d2062264c447c0c1020d21fe18287de90ef0dec281c503130921c629e85828fbf07ec3ef486b8c96029a41bc031106d21a632590e908f6346242ac6b505ea1eba429c85510a5219e358877690c71594053486190c2218c21984311dd1218e7dd84371dd521867768fc9086a3ef20dbc5570ab2029a00ec01d036d21760808cb690b736ac1374853867a0bec4298bf31c9a07fa17fcd09030a0ad417f48578ab209da42ac54d10a70cf4386893905f627b45f9400380063f6a428c0032039213e00191e48d0f000c343484d80062f0225bc003096d207e00188a489ab000c26a41878006061a40cc0032181202e0018e42813b000c04e40e9800603a23f8c00323d51f8600191be8fbf000c49a4561800615823d7c00322b91dde00187768f57000c76047a9800644ca150c00305410aee00182ba8f07000c88942f180060bc23bfc0030f5d1d4600190e48473000c11c4051800601422a8c0030aa11cfe0018d8a8e43000c81f47078006483237fc0030e411bde0018d768db7000c9a4434380060d0a363c0030e0d131e00184c68d5f000c713468180061bda332c0031611194e0018a1483db000c0f6463180061cfa303c003128117e600189c28467000c11945d980062f3a2dbc0030f0516c600188968a6f000c4304495800647d2222c0030c610ece001932c8763000c999439780064bd21c8c00320f50dde0018e1a83e3000c0f843738006346a1acc00310150a3e0018bcc8133000c04c4277800643ea115c0030455029e00180a6847f000c7fa4029800600a2100c0031fcd05b635a816c823b179408e41f98cd642820f5c37f0fba1994333902d0b5506c695391e082db000c1a08bc282b318ac9bf414580061ad4853411da54e4872067c2b50242033a089c113062a1cf208ac4850401044e312841b1d6a18742cd882e81f7028434840a38a6a0ddc050c00306e5018e07380618006125202fc5370fd5017600182270c62168478b40598a6e189485d4053903e42ca010c3412321007e0bc8fc2803b2cfc0dc4015872246a2008c9eb0356041408480c520ed001e00180fd1145000e828806300be0174010801d002a03ec001805900a6042c17d81130756001c1308011003e13cc69e83f910ae125c8c5401f828a230c0088007042e016400a80030042044c1d580fb003a014c08582fb04ee018402f801f02b2493499d8d430dbe1c0c08a80a105a609ec08e8cfb12be38d44ad40a1802a03ec001801d00a6042c17d8007002209dc6a1933b0e06028c050856882b30044003827700b20054001802102260eac2a280fb003a014c08582fb22d2394c0508be90f8a38f40ac816d0a9a23720b6c27700b20054001802102260eac2a28e5301f6014c8b48be90c4a0cac0a288c3000e085c00e810b114233ec4af895b107a255a0acc00700b20054001802102260eac13b85451ca603ec029916917d21f140088e3d06a6007408582fb01423bbc0c581f90aba0d220a2c011000e098400a800301f60074029810b05f6028c03180610f522cd499d870322d9045600a80fb00060074029810b05f6044c490895501a201641bd86c7240607e43a88e3711e900460038261042e09dc02c80150006008408983ab0a8a03ec029916906f6394c051806300c2017c0ed835103f633ac303924d0d8e1894279814517f61acc32985d70b0a004408a88f4802300442d84145800e098400180fb00a645a4089860709e6016400a8021075609dc2a28e5319d618941ad81fb1dde007408582fb00c2017c1a8924d042e028c32a88c30289001e13b8059002a000c01081130756151407d801d00a6042c17d91691ca6018c030805f00ba316c13785d90d1e1a0c2f883df07c61a0469e8ceb0dfe001a089c01501f6000c00e805302160bec030805d045e17dc137405380b2000c13b80a10042007400a811302b2)) (q (ReplayFast.packedGroup 6 0xc048cf4a938f52469a546c68f055612921e2c2c5059603f42d842c98bba1adc1e18173151a175412785dd078a31d400382c8951f001c2d882c6951b17741e28c75000e0b1a457c64d115d08ee35b83c304752a1e1538685205e0c5a539c3211469297619483231561294e50a8a32944f0c9c9384a1586522aba507c32512e128261928a1a93ff1adc7ff49f9930a278a319c63315a927b638486b1067a4c9c2a686cb05ff074c17f49e9964a0c84612495592aa270e4b18ac09333141c2538541002a03a46dc498396ba25fe1928ad892db2a1c1948b1e92bf0c84609495195aa0c845eb494195aa0ca4529493ba30a2e7215cd1350572257a48bc33b1bf9244e489832106460c7c50c491392262ac41938a1c92270ca41928a34914b2d241928ac68fe7036427c86c30cde20ac2d487d322611e0e597832118551e0618086990daa0a9c3428993044e08b407382a11149193618f832515c517460fd80dc880b152406e43938726291a028c16d00a10b8e3f983b70c9a109a10fc049009a06e202ec9df0bc6256a028c05d0bba0144171839d11b2135410f84050bc617421a2c39d0a7614441a244058bba0174028839d09aa2364171840489ab08bc49d43458bba228c1a284d085730ae4192913485c70ae41714345895612b44a542e380a201742ee86bb094e0e742828a751b2e228c81a91cb0dce150c34684d5122e0d1417145d193c62af4194832105e629043c08b68880b2b041948321148a167c5b6437d81b213e4337421f8bba1ae41239307122643da028c05d12a20144328878312da0df42e885e312fe260c27c8509128234b42a4821f177e2dec5cc862f080a47dc7f0498380ba25441be85d10bc634b45c5497f9a5a26ba2e8c05d06fa25b402889511a5a087c5dd8bc90a1225042a4895725910df64b6805d0f0625441be85e3064a26642a48b1516761a749218b0686fb25b43c183270ba225fc27984f906fa29f24bfc05d00a21e0c4b6832712a20c9459b85d10d3e0c7c2ee86c3105620a44038fed12fe324c6458c11055a4c424bfc69f0d8620a47f6882b100e1f4c06c91310cde0dec10b85bd0d1a2d1459e931115d117462e88982928317742a4894092db0174028895112fe08bc4e1896d0bc6278a4e1c05d12fe08bc028895112aa178c4c2497f80ba25444bf85e31386319402889e3957a0c841948b6901ba29024e1c05d12a225fc2f18051130b0c9418f832715ca0374514497f98ca0174028896f92aa25b6560895f01ba258e1908b6c92bf0ca4522495b93f231cc27d89e292af2dfc521840517392556192831f226a037457440518d761a542ee86d10b2a188c8de88d90f464b744a5805104720dac156912e92a31774693494b846208a401449418732125c8f388d920560fc2337c6c310561f4c3c7866f0581160e9af894107ba160a49cc0c5162d160e8ad86e70dbe4d7c8de89390b0525068ad86e70dbe4d7c8de8583079227a2451c5bd0b821a2c451493b8bba16f472b85970b320b4a49cc3cb13d124d628484c2868b4c34282853506891e8e34a86d10b2a1e8a490c5dd124124be6c9906c92430e4439f85b88a2b0e7428a84d4868b07642b9412382460d1416f4917817e0414026891689ab17745d885b90d16166426a49178bba17042dd83a90e7d242e1928bbe810725fc4e98083132d23e64f984f513b916de1c685b691bb14cc37448d1802e024245ccb3b064230da0bbc1ef0a7205dc84948b583de0d72455c9490c390b4e08182d28fe3150c34587f109a51d6e0f680f102ad174e6cf84d280e30764053405d80e2174c02e85090bca178417987df0eb501762e980710bca178466382f30f06282402e84fb1e3e32143ad8505094e1aec2f285e10a862a349868407071a0e7c18f85b71c2230cc108896480bb01c42f085e50ba601743adc371153d01762e980710bc2179466384f50f06282435d816d19e21a7445a840711720a94632908f11562cdc02e8cab1a6a1d6a02ecb3700ba05243ad48b5a4860c7c655826d18651e0e17985dd0a1a01d436481f3014e0efc1b990528ba70bcc2e9475b864230ca1b8c329166d008617a802080e301c43ad83710f062a5c46888b50a764c34323838d11f23c2a45accd90d3e2a5c63e8a03240a2372405c3bf20a51e0e03886bd06e21d6c66c853f0aa6339c0a28a030f0631f454e930d0c8e22d4628838d01da1524651880b0ca2337c80f863b080a0bcc7e6480b8da2202a3c1c4f90d3e1aec4858bb3054a32dc0758c6501a203f43c1490ba48623762a48ca28eb71d6c1b888dc91f303bc47048dd8bc6240a468c2f90a1201d40fe86c88d0f04a4343475b8bc601c41b88a930ba314241bec2f30fbd0dc603885530bba23c42e8859b22710bb61b883f685a703bc014411f8562047a0a2c2f50a321f7a038c07105da32fc2f18cbd0eb62e8c47f831f184101c6176807106fa32dc0808c7d028a339c42a8c2b067234d41698ca290ab0c8459747838d3e1a6436190131052328c7f6805d255e337a3adc5dd196e3194123833306b10df60388bb305da0df466c869f0eb6280c27d86bb05e61e0c63e8f1f0a86129c282930d1c220e7c1c685b7063e08444b28c2a8f070c7c9218c2b04da328a3adc07505f20bb40fb901086fb01c45d988ff11a10d1e2a185dd068d01c61768071054a) (q (ReplayFast.packedGroup 6 0xc945b6406b841e096c06d806b10fe01ac182820f04b6036c2ee89550bc607b44fc406b841e096c06d893500d6083c12d895501b501ae107825b01b624d42f1806b041e096c4fc406b841e096c06d82c9042a294c917825b00d602440fd853f0ce22e5210ac20f14a6096c06d869500a2177406e821526be410411486d906e200a415b88a086e31b9c107922f01b60dc406580c326990dc606d820f245e164c34a86b7019b1b9c36c86910e16033210ac20f04b6036c06e82c914a648bc2c985dd071e0dc4340810b0052252c373824504fe085453f83cf04de0d5c4004371841e096c06d922f0bba128c06580c31aae1b9c1b8915a8947083c2c986950bba128c8ad86d913dd128e251820e89ab135455a832116c113561928756894717741b8c24d13fd0b26107825b01b60144583425b8bba135452e825b0945083e107884b05921fcc10783710f0227b23f9c20f0bba0b243f9884b926a036a3f9c98105762b8a164c2c9126a083a3c0c50914050b262f185e50f02036c15d8854841f083c16487f300a203744a847f380a22502164c20f059201442f280dd17a20c8456842c980a21794528832915a1083e164820f0fe6212c4aa81f71535212e4f6837186520dc42f08b2e8fe7083c3f94781920627b2107c2c90f02083c425895581ba2552107c20f01b529be537832915f5272e53e832916151e0654982c9109617943c08855a25a0c84839420fa23217741074853960a0ca453b42c98592272c42985e106e22a7c42a80dd186521562f08321166d214e54789cb059221546158cd919be0d1463d900710523fb44158807054e4c4467380dd10aa214c61549cb85921fce3f98c27139603744f649cb8bc6179448147f38bc617941908b2a85932d341648b1b01b60144583895b02921a845e9831f18261fcc4e54bd38d421b0c4158a4316da2e3c2c4919b093a2e742ae896117912d361648a8f951e036a58dc2c91527036c2f28a8f81ba22ba3d7c06504dd0b2654782fb0d6e0b243d79138951f2a3c44b8a9315c72b8c531832114592b8e191832915d12a4e547889711cf179447385e506460ca45714a8f80a217741e186b70a0a05ce0b98a8e8f5f36643d74a8f951a0bec62d82c7045a2a4a4c0c2fb13022a3c6a18497077a0e2c6cc927a83db01d4286849b13fe0f0c4438479048a2f9c0f68bdd0721212e85c85dd10960c0454783bd049a29fa54bc4f5164922a6286830100ea36a482984bf1152131e263802300c129ce359884c90171434249880a90ff146443f495f92be2c2a52ec22f10ae2f4a50ecce70bc233c2501c2fb0fbd260629f82fb03f6350c5478025003618a40488db5216a06d249ac5090e120c1c2aa823e80d7042c03548578d1a0aa415583912381096e6e39081169a03f412d483b9636087c04844d5873a1352251cdc721022d348a682ab07210d164c08a0280c70c04031899284b70e3c2d8420f87860484107809f17cd083e2ee849b02420f0c07b82a12326061e23c849881ef08b407b40db8bba215c12d883b09461fe41a2818701b6178c9484187841e0e840c340db9076128c12d87f9068a04245218bbb171e26cc06d84f90a12154c5e486510c763c1a251c25b10ae128c60841878a3201d40c344a38b261a542ee89350a121adc1e189ff094605cc12883910eba12cc36c86698cd21a424f6ca970bc637da41dc83b064a0c9c15c85e3145120ee41d8c3704b520ee1928327063e096c42b85dd0572301c34a8a2b144228744f68a310c5e20ec24d8970907713e441d418783fa0c140c38bdd0219294e1188844939f1c240fe8116937729745398a1884b70ae42f189f904b6304460286e71b2d096e15c85e31376278c15c85e5139e26ec15c805118e6096c5298a33146e32a451e4a53865231cc12d89bb057201441208a5319522ae2639c2b9137617940288b8917462d4c5bc84f51951096e4dd82b910ae177412d8b8709f2126c4d549bb8572178c4fc8c731375273e9178a3e93770ae42f189f9064a0c9c15c85e510ae17744dd89cf04b628924e7c5dd190926ee02882b9064e0c9450d86a10d8620cc3aa8241118a289212dc4f301261af427a84fb13fe126c26189c112f2273c12d8e28937326ec27a84fb1371321624d88f898f732fc2f08cc698d3132c38f9006952f2a7c2f08a9690af215c24b8c6910ae31ce9178c10985f179415c4857985e215c8ba4c6f9faa0ca451c84f5147931b627a8327256931ae0288bf50bc22ff2634c2b90bc627e261bc345182130be60885dd0572178c6178c21252130be2ee8327064a28a4610cbd7110d304615c8c078bca28fa0c3c1fd1b99048635b83c30bba2f9c0b9838b073600a4090818697d72ea427a8b8e97c318bc66e4bdd82c202fc0af4bd788f219525e7c50510bd2f361e186f687f70fe41fd83bd075505fe5e6817f0a6108ee286823b179b1a3c4f04bc3a6de2c7a5e0c6a1251d26ee4dd84f917b924fe17d893e9763277c2f088f8897f143425f4b67991213e45064a5f94be28a41918ae494bf0ca41908a5e95232a44194906a9683320427a8cc2967f322427a8cca96134a345c548f998da23e2583c54320ae2b1a49fc10123f20b1c1cf838d0b6124ae495893e914b2294190831f155d2b1e35b83c30a0a129c8d38646951f0f141168227151d2aee1928a429537) (ReplayFast.packedGroup 6 0x2aa21b8c33b0e190d7e2ef85e515362a82154c831044228ba14dc0bd02ca111406082fb045e1644113822d05a6098412f80d10d320a6c35483f707f20dec1d58441089e124c228808117d21c3470b8aa314da45646f18c3f05510b5e8d58a9f0c9d0a6e270829a858b0d1463d8f0f18d231aa14dc0bd04c2093417d822f02ca111414d8227045a0b4c28584f30182097c16180d1042e1a6416287070e1a27842c2832b051e029c1fa855b06f60b5c67c833506522a8454c8cb915590cd61948aa885af0b5c4f683350bc6179466e8c79197a34d464f4335868a31ec4978f0e85af088441e882b0ff61f4c2d784cb19010b16130825f01a20aa41bd83f5090e28bc16b8221106235ac57142a9959a28bc5ff86c285371adc2ea8485120d059605e826104be08b40128107071a0594141c3bb07ed059605e822d004a141408340bd85f60b1434185650179051e6468ced14c2338205ec37106be24fc17d82c5017a1a6416586890d061a341548c65066a0a6c12b826b00e6019481c885705561a3c06886850776218c27983eb07ca0de41fe828310b607bc2af91f70a8a0f140a3806b19e60b547a185df195a42946764147828e05921e2c6df089a25a471e4147844220ac41887d30e3a187c0a3811103b2163a0a3c22110661d6441587d30cd6051c1e28d8d247622e21e2c99b064227221b8c35f05f60b1405e869905961a24341868d0552319419a829b0d0a01cc154827b05561a3434783bb10c6118c1f2837886bf0bec05e8073154d0b5e4f688fb15c50a6e1de8a7e820730d41908b3881fb48b43a840bd85f6319416582c505561a14154827b020624fc1e280fd06e230142ee824b0d0640e442b868d05361a3c0688a8d0776218c27983e30aca0de41af84630506029c0f780bc8507104420e91f6817b0ff405381bb0abe10ac2a286d903b20d7436f8165044220c438e882b0fa60a0c335861f0cbe198c8c18bed08d622f41d787b12046400c16b8119064202f44c846d98a8a0ff4088896b036a11340b28283844220a47f688310e3a20ac3e982830cd6197c16b832113424c7c4cd42d7939218b44e3416599ea3d0c16a865f102e1f4c0b28c8d1c8232ca16aca9316850a0e5ff8221105620c441488330fa61c743ca87590c3e0b54141814705ae02bc335865f0cc642242358f8f1f5a01ec425466b94be27a44af83211ff6307230fc96712a20c8432f8bd50cd62f62231c7811636107c20c86df0dce029c04881ef12d206d21b8c6830d1a17c41de8c7506e244e443581ef166a074c1ae86df0dc2187c0da84190121040e17d82c50d0640e40818173a04e0dda081c2fb020631946028685058a215c155849b078605cc36c84f307ea121c2318a2f11ce2b8a52fcb0b1b462c62426cad112e1118e51791b915c5040e17d82cb211a0b1442b85f102050b2683c835c8207177434282c5055209ec346868305963194553810305922a34231835d0aca07641a445658aca2132231c6df0dc21c0c58d846314bd2a3634183e907a62a3252fca5f187f07744e04c3797fe1b0252fc67115c621543278a2f023a07746c68afe83bb2b8c42a864f03ba297a553c2c5059631944318505154d30b63128b1a8ceb0c8461640818cea09340404bfd97fa28ba619ccf51fad309e5668220982311f48fb8c078abe029a602c2c504de0aa41254bfd97fe2e525e9c9ef114200a25e8c6d10b3636fa1a4cc650d0a0d22079c0f31f652e56327937110a92d3620e80a685a716c41694a7f84d6095c53f4b2b8832083a09dcfa502763c9a2e4cb2b0b8e17247e34b2b9f3e17147d44b1b9ab2186a582cafb0cae35642d0820c95f7028430d42879f123b941438f9895a30c8c4c64acd90561f4c2658670800b00bc0168004953f18b452f42d385a60b1a54dc32318692a5654c832318592a4e1908c3e951f0ca45a14a8595520c8c61f4a7da516198a53bcfed199929ce16282c7009a405a536c3c30d6e2a3427882c5058e12cc8384a65990632e464746d98db20b2a2d5c37f0b5529862ef8a5d8b0e350252bc73f0a6e42da0b2c7fb100e419c7fb816494a31a7c34e8b3e8fe31fc4972466b8c5e18ec5fe45ab8ff61f4c2d5866b099107e60fc8cae863b0c7496691289407252c3ae432f865e47c24ffc53b1b2d26064d384f51355259e5658e41159912962528a94928318b485948638d062a341dd85b08acf159c43147e181521f8249cc5f714b9215e2fb885680c70a9c03148f18be223c20f5c4f503d5017e369805e8e1702cc3854797815e1e5a443c5e9110d240e2f489fe860f1c2418344cd899a24e242fc6d118cd183629c8dd28b2f1b9c30643938b2e0e4a425c03122851c1e36a8706901301546224801806244ea3f9c2a520fd1f8601c896688bb00bc22e4781895e1f823abc0331a3d1d160a087448e431424390470b88d22a12119c23307891b660278aa68ce3299452b83211441193e327832906422982327cae7064628aa263c5eb26bd12b631385ba894b01ac53681b114f5128e02783aa89371adc1e184a70a0a12921b8c64f10990c062b28a72859308b402782ca856f0f0c12dc5f10d6e473c24d42158b0a1a3440485ac82e717c41e186b702e5083e18085b1098d018617d868f095a12ac0304201873e0e3416982011a0507b61e186b7094e469c42f40db8642)))) (q (q (ReplayFast.packedGroup 6 0x1a2c27385970ae5018603082fb0596001c4fb81f3013f03dc13082771151018603082c3000e03dc10780250da21a64450809f0c4a03dc10782611c2e22a424c847308f2118a04fc00701ee083c01280271c2e2c12030cc5b000e03dc10782fb00c21a0c34783bb0a1a13c483c8e3880c3316c341868f000e03dc10785a10da201d434c86df225e2cac1b783690846107c030406f84f62c6a030c6830a1a0dd456483f2800f0bec003806f059608b465b80bd058d001e17d806f000e14243ef4007800e03bc16182fb00de1c240308a7305be0cfc11f809f01d60d44438409f85f6001c03087f300de03bc1618a7305be0cfc11f80a7045e027c075810280c301bc077822700c104060a18f6e81d71424037400781de08bc11382fb00de1a640808d430a7e001c130825f02ca03ac16985d922920ee414d416585f607ec6a1822d0d321b4442f80eb0c7e02442ec8e3d083e0c5459a8462820303bc12f810082071204128410181de08bc037822700c20b0c080889710be08b408380c106e208fc04f8103063217640a3c48107e9040e13080ee820303bc037810104c21c2483c933b0afe17f41bb40618a760804030900e81df03bc0374101a0f20bec03787090af60d72077cc5b0d061a3c6328509234e0efc2aa80a681d741e46a140bd8a12218a037c2fb00de32dc4c9907905f602f4113822f045a01bc65b82c7132616c4155886301de1a0c34680eb020203ac32890390a0a13cc1dd824b035a051c03585c90205051e130865118660884418871d10561fec5ff83bb042e098412f8147003a151422291f70cbe2be41bd85b308a1051e1dd809107162be460483f482031a3413d84e116361b7c373933b269a07bc3c0818a81d70eec07540ef8d061a34080907920720eec077913900d624a420882d482031a0c3469079207213cc1dd821701de44e44948bfc81df0eec075827b16361b7c140933a81d717c412685d680df01bc05e82fb01d60ce412688d481d703bc075806f188202f4161822d044e1a6435d8565041a04040a385dd00a2238410a83bb0f8e08e464b83f0828f040405e8227045a01bc07780eb0aca083435d822f05861a642c7814702ca16941dd87c7051e09461f8826507e5059605e8227045a01bc2c782c302c9051e05e8227045a01bc07780eb0b1e0b0c34c80a1103d040627980bd044e08b403780ef01d61594106832b0d76040462082c301a208bc10b8699028e014467988e119f2085440f90d7014233d431886f310821fec3e9841d152508563688cf5215d051e27980bd044e08b403780ef01d61594106833f06561aec0808c4105860344117821705f6163c27182e504a609440b280a10b4a0eec1af814682cb1a6440f414782ca0c0c67a8cf905da051a0b2c50b0d7e20ac41888290ff61c747f68215089e05922c7c26104be1962106c3c311e2091c2f885d50b3a166c10686548acb01bc35d80bd0586308a285c69d0d3e22e2273c5a115f6083432b42eda6fe19d216fc24d05bd08e6113869911c208e417644e18832302a077c06f017a0b0c17d86bb01de29cc12682e481df03bc05e4493849a2532077c0ef045a089c130825f00520a0e282838d0505118e2d0862082cb1bc40b24147828e317a227c44f08a3114422dc62d17c1114661483211659113e32e908718aa1224661444d8ff601ac9b88c57254e2992222c06b13d2257c3c187dd26e2317220ec445083a4374502441d888a43746528cc11c8a31fa1acc495221a116a181cc6119ca33bc52e8c90858b272c53781b111e90596678891b19cd01be05e82c3044e08b412f826102ca0d6403780dd05a603ac05086d50d320eec3d4869109c20b12169c17506e10b1613b83f885370d7c314406f817a05941ac826104be0eec0d6806f07ee0fe41c59174835b157c5a6863080df13cc05e822d045e089c0b280eb1c2e09341ac826106661ea41dd82fb060624fc12f82c301a21a6414d841d014a44740c5835f012210ac99d81db058a1944035862919ea01bc0d642c58da2028423182d30d220de4315869b06f60b14679844d0206177c8908cc0889b448466842c5858a17942f18cdd224232f220ec4f306060ccc1dd865705a601ac16a8cf519e601bc20e836d07ea121c3308817102a1f4c7f69217088b32b47208c86883b138434842d38142107214dc4f3017a09340b2835904c20ccc11682270f520eec17d83031c2e03ac49f825f0586034411782170d32196414d80a5223a062c1af8091085606b431480a105a61a42215c6e106b606d2169c69b0cfe2c14231841d05a6425c1bc862b0442076c1bd842b19824484674442ba35633bc6488a5d18c10d7e1c5849507e90b4e418871d10561f4c3fd8463083a0de4315837b0cbe16cc2658c7c853702f413082fb06060934199825f045e085c34c80a70cae07bc1af829b0cb213cc1dd84e10d221f1c2c283f5090e0b4c11082d514fa27ea20ec4630c410d7e32c84f30776139c26e87c721ae16142d083f5090e0b4c1108cf51f0e3f647568fe31fba02bc3ab42d3905620c43fd871d0b5a198c3c1429b9d4e3dbc09b8f3682cb0a6c05e8165088a030417d822f0b22089c11682d3049a098412f830307860efc053837109be07340ec8d3d109a10744de891d17622a141af8a04883b3f4c194897888230d7c54a43c5951e) (ReplayFast.packedGroup 6 0xe861d0838f0cc913861928ad4889f03940d9441d897e1a840778007058e24f406e841d127a12fc07780dd0d42001c16386c1106220cc38e875509c2255418f8325126e2b7427a844e89c303bc06e8007058e0f0420889c309a242cc2f5859309af18ac43d441d92aa1b04418871d083a1346268831f064a24dc4c28ae712822b6a268ca43078210444a089e2897f24d40774445864a1112254d32717e60cf40bc830504d22c5c9af85bd0cfe3522252c32116c5124e0fd853f036605d42ab80a688a30c7c56f444f8d5a231449b444d871e194a222c31f15cd10761ce84c6882f24ec5c7441195660c845af43fb971e40545c943c5973a40545d043c19d6e2ae21decab7065228ea1acc327063e292a0eec327141103be00382b901de07740038359077a31b416a43bd86b203bc19383251436287c6548a2486b30774077800718de0d621b8c35f14790d66077893d000e0b1c1de91d10d7e20c41ac871d05120dc451b43bd927a001c34a89bb030b4c9c19e86b317f6157417f40ef800e0ae40ee893d000e0614279855301de0ee61bb84f905ab289c94940ef860a17dc0fe807513ee2f7416a80ef003204320c2c93d000e0b1c0c28553258a0c9c1928d8d1461061649e8007058e290c0c291d10d7e0d646c68a48830b15340c243a7861228da1bcca430c5618b436586b113c506164dd833d264e15640c28023002e009413e86da83bb0774279822e86ef0dd41938a0e86eb2624194897283bb001c15c834903ba24f40038335000e0b1c36288310e3a0d641448371a4da4c94958435990523fb4960832706b1077600382b903ba001c19a41dd927a077425485350bee0e742de8835121e1a342cc810f04fa3f3a0eec2c703ba1b121b7ccbb06bf0ca41938ab883bb20cc3aa8349127a001c2fb839d0b8216f4373868b0d1a135c0ee88c523ad0d6698f8a42869317dc1ce851111450cd6184831da5be28da184c32907810c0e092885885f70c9c56242ed8c4616548be8bf285cb106c10a90fe85c7074c05342df8d6e1c1a16bc3fd0c561e4216ac5e91842130a169c4f91421018e3848062836313e40d842cb950213e44c342c78bba46f403540fb8da203ea162c4ef07e50b0e20a80a6857b00f46d942bb89f6239207cc6cf01f10ade27c89c4855730946068c2b03d6304a154c73d0d161bd487f42a78d16186214dcaf103622c0212dc5dd11b201aa029c0530ae9094e289906284a312bc92b423f874e16fa11cc019011908be1ce85f7114501be121806e845b0b8c1b483b682bb02840ae8028844f0f9c2684221a36e420c91d4215890a46b2109c4fb198d083e35081b0841b098c1278d7a8403166c43d41dd863a084c97392cf225107562a780a6835b17c45e641998a82020200ec0910039061e0be8539096a108c29841038206484490941838da6445a0aed0ed09c1053e0c383f88207324c8fe8c8e81ef0de41dc83bd235903ce7878c9081df092c13740eb84f6302a073c0e719e502f62ef8a12813f277c50540818da21faa031c6d311b901866a185570685001e00382fb0601001e00382fb00c2443c28c807503fa057c0ea834904c203dc11f88a880c3001c030808100c6009c04f827d12c9027e00380811272018417d80f701ba018c34289932232085c36a80750d320c2415d850d0776027c2ee806b11520fdc67a8cf3090e1e7c543869b0656176c19a8cf8813f001c18482fb01020aec49c806101ba018c3428917004a0a9c818818501d6085c04f8cf5078a02f41958cf906522a949bf8a9881d7105c075409f800e0c2404082bb17fe446449c80630776143417d8685042e018406e8075013e2a4405e832b01de03cc4b684f510a503ce65c8995040103be08189cb06522a5a05ec00700c2020403180272601027e4c980d10d0a085c04f86bf06f620ac41883f3058a1c74243865d150e0cac226845b094a0ca45964081800e020417d8c65054a01d435d850d09261b22040c061000e03bc49c8075017a03cc88c86a90102085c517806b17fe2e545718bff00d6215433881dd0c9e13d48358ae123e62b3a040c00701ee083c1dd8075017a03cc0408183004e12dc03082fb0596316c34184f120f2053c6088e3281df001c07b820f00ea02f40798081030624e488c85f103310206003893900c2085407b820f042e446403a80bd01e61aa417d83bb044202040ae8ac9097e0fcc2ee837b145e2ffc1068b948103001c03080f7041e088425883bb1272085410b911900ea02f4079802503121aa40138699044e12fc5f3848706f60e2c1b686070a8e18a40d680810dd21a6c1ad8a2f00d62e5407782d710a9089e130821484430eec2ce825a842b001c03a806101ee083c05e8c5b0d1a1a0c34782fb0596446449c80f3035b03443548075056e0eec2788ac9097e0fcc2ee837b035a28bc106cae310aa19c40ee864f09ea41ac5a58ace8403331427a8c82835b0aa4613871d05aa33d432f419d897a029a0ccd17507f503be47a80ef02060af40cc819d1e91059625d8b2082073c1414440ef989613d462140eb87160d6204fc6bf10561fec3e985b30996214a030c00700c20a9c4f082fb013e1a12073ca1d0bc6179466e40bd8a1a001a030c00705f6018483280e718ca089c152850f0da203dc03a86990d761434364812703e6327413d820d103e)) (q (ReplayFast.packedGroup 6 0x28b20b2c69d064a290c522862f11ad017e003834d00be07b43128d9110523fb441587e31226144c15c8359064e0ca48a5822f0c5618d44c481650b3603bc6f1849d04f2266416a43599b2220a47f6882b0ff6169c8a5863506b216142cd91010b590d666c888291fda144c312882b0fc603bc24e8a9d05a903be8a580ef0a390d360f68d9110523fb441587fb0b4e0ae410685850b3616b490b81652201017e0f686250da2364429e870900be02045ed82d50a26244c33d873a86934acc1de431d86b20d2202fc05f0cee08365b590fe83db169c003820d03da0c9c18e420d874e07b6617820d064e07b41068289042e0d341949141158a0dc4489929110ce0c148f18376869b154c17d42c18aa647420f6c20d0512085c1938d91228220ac3fd85b306f60dfc16a81ed25210836160836f069a17940358289155627b4358820d063e1ddc531434d8512085c1b782c1072e077435086c1105642c41a680d106f62f3a1cbc289042e126c26383970955131e35086c11ffa20ac2c481f914f5126e1448217093612ac35086c1105607e416a44ab949a07ac527449b872e1a848a0849b0d8220ac0fc8a79098e475224dca8106fe38021cbc55314a90dbe1b785e514890dbe1608a4914661a84144821706de3834521436f8e060a2410b914114821ac432486cb067a244a160cc2f0512085c34e8d911ffa20ac33687fb0f1e16cc1bd837f06de0b040688bcf24e10dbe10b8d9110561fec2d9837f06f645045208a3903db141480d81ec866b1c940364309856612aa17fc37f09910b4e2cd88f0851300841448245000e0cd435882d3060a1592169c245066a1ac438180070a6a008418482d3067a1b2c32483b90c520bfc9934309848a0cd4003802106110d265a4832314650c26358870312260cf436582b90c921794314932706120bfe34b8dc905fd0cd61228007066a0c1448986b30eed0cd6003853506de0cd2169d1d709f60d24169436f86ee13ec1b74335800e008415080070a6a1b14418871d05720dbc5e28334819303244ad42a18bc217949b187f88513001c51f42458ab2151c12240c989e6129c7f5849b01922f42141c00705f50916122854f0b2e091614485410d2e001c29a824512260d7c1938325057213ec4b88a1f0912129c1828075157e285c9848a290be21adc80d8283072d091629a82890a821a5c003891306be0ae41d384fb06ee0c1403a84a7142e2afc5e288151fda2ee494885f10ae60a84122828305bd166627d8007131226cc5ab84892166290c97f862b135e16462cd8e6a8513151c29a85910b320c9c1448aab097e29c22ccc5910b2f001c95f8a488b2314d42c88327064a0a2484d88330eaa001c15c88c5143d164600383a70a6a426c4198755000e0ae4462835e8b1f0c9457945418a82156600385588a831504003853505aa13d41af45418a82001c193832505720b5408e8a1e8a8315042a3c5e50a8d150629a8541000e31ba2a0c0070a6a150416e4583975a2e4c0f58b828af726044fe84fb036115ce03a8ef88a83150416a411f823e04322a7c3250a9d15963bb89128ab3008451f4557864e27b22a7c3271461151e00382b8898f0cf42634541823a0e9a29dc877217914d62aa855086130ae416a8a3f023a3af418491a3064a28da1e0c93707810be617c90468957168c8d0400b859e002a0ccc697033100562558014857f178415f4301860a0c021a3c347160d0046023801080170a540054513877a0c941938a2285f70bec19292e885f70bec518422f845e2ae21afc35f05110b7616e8b7e8a1f2ae455981eb1569131e3248700897f182436244a9864e0c7c53343918a9607520fcc7fb03f10d261938976868318ac10041b1970e06c44d542dd975207ac5c742d392e60c8c4d1420f864a083a137c4fb049312243fb422fa3c62862107cb2915fe07ac58741f986fe07e20e8c9a115b22bfc58784f9041d05961948327157904a635d8129096615ca0a2c165166d03be315889a819b1c7c26591851e0626a44bd402181de24f416e80210b26131c422875d0d72051406e827f04920e3c34a8537019a0e420a2c6b90bd207ec2a9858280430b74010839d127a03bc00382c7069208bc2fb84f30b8216f436f84a9097d00862fb802105ba24f40778007058e1af40a2833906820cfc13f865103a212fc4ef895b13820b4c7d782851f2d074605384f10a9607420a2c0ef127a144c49e82dd01de0bcc6a1800700420b1c25f8a5113be256c16988d680430b7449e80ef000e0b1c0a282f5004207dc03a850709e609bc5ee8e2f0dbe1a0216ec0ef05ba143a289c6b50e063522169c1030c6a18b4169450f927a03bc00382f31c9e244a273c10d02c10b7619c84e684df0d441a585f700ea216416e826e848f091c48143a987520e5452b41d183a2142e46890ca8a0f03744aa892b1b1a11162228a42897f037425f44f183f614fc84944bf925646d425f43fb87f6290a273c00712250926157824889a3129c28386bb024e15ca25fc0dd09a22552254c67f06823522249c1f705ea1b2220ecbf30eee06943c640ef883a124c0778007097e12a2249c493073a42fa249c93d083a03bc2498007095303744524493883a03bc49e800709ce22940fd87090952124a273c93d083a001c163863309ce0c94521901516b9139e569901515b1) (q (ReplayFast.packedGroup 6 0x141a0a4c0a7092a104a0a2c86b028903ae08e805f01d605241a881ef0c4a0d6c0538277194e10540d19020829303ac08e86250da2017c2a281490cee2fa42d185a10efe199414d804f230d0a7e1f684588537168c2d0868d0c4a151418b877f0c2e1182107c41b07010526075805f023a15140a480a5067605d489f831907621a3c8ca84190cae0e2c82a41d18d7a06de4e0832502bb260427c84fb170d052602f811d022603ac08a8124828b18941618618824b18942b4913713b504563688545083643fc0be817f022903ae075805f03ee076c35e8113024a1b1441987550ae20f02075d07900be04740db86dd0c4a1b44089854501d61a2c33f85a30b3605146808dc30c3a465c0d9913f01ca05720a2c6bd0226166c5ff86c11056017c08e8545053e1a2c20d873d0ec605ec0e8808b014103ae08e811301d60c14107814909e6051403a888c841f43fc75a8dc32002385c2b940eb8d7a017c1078545083643fc07588510046074c1a7414582260474312805f014e125420a880b20d2472430c837b17fe18ac85e88d701b60512107c1250293017c2a286c510561f4c3f181490d8a20ac3f187d300be1514107832105350a7e092821980be0a7c10c8ac515822abc5588a6915790a7e3f187d302930c940a4429b956a109455b42198fc61f4c02f8321041f2d842128b62824b049419089c083f3129455b41d18a8a398c0da80c1162e1f640c541b78a8a0634040933b06ba09a413383051b7a372c7128d1d038200c403387cf027a36146ae896b017e0d3a0a4c31f15be109456e4113836e047402f811309e6125c183411380be044c0a481d1064a0c7c573834d15d9074602f811303f604742a291d114860fec35f882b0fa61f8c21283910789044e02f81fb0e1204742a28625200a07e4362882b0fa61f8c192820f03a20cac089916b161e109458e420f80be41e40e841f980be1c2408e8625200a07ec2a291d10d7e20ac3e987e303a20cac83c916b02262e4c2128ba083a31c242a2808103f6350c13481d12676372a0e8c7090a8a02046a1826704d234740fd8dbd0ad6063424b830709c620dc6c241b186f64c5a092c2bb056e303a08ec567050a04744c193690d421b04418871d03620c945a28bc515fd047675c805f023a415c142812513061a84360883110661c743aa936903620c945a28aff1342122427d856e83632e0c5e28bc8824b0474142812500be03742a184a7262e14142e9838d032f065c3324125824a0f0427d81b107823644418871d0b3210420d8c325063e2632092c3c1024a0c9418f8adb04922ba2092c3c10822229409289611561049612480da823b0a14092811d041e01d402f82850d3a364441588310e3a06c42798fb301a2074427a81f9064a08646388b0a83f30b745e28b7283a307441928b0303f22bca0e8cb870b562dda0d8c07500be07dc182812f031a14347e98f6d1d4a09842b1806700623e4a08ec1d10d3a36444198755053e047449281d1053e017c06e829b03610a7e34e86bd13820c942bd41b18362074214dc17d0a720a7a0d8c69d023a364441587d303620c9414d87f7043235c41bf8523131d0866585848915dd06c66c888291fda0b743fb914b091248dc315859116f504760d883250b1e2c0c08e8b24836306c45bb412580be086418281f706ba1b8403a850d13ee057c0788125012206d4053855b101d086614281d1050a0a8c35e821885470a1415141d183a20c942c142a385460f041558321063e143a155c5a70556122456d832516bd0a8e3fb83c0853f0c6415a834e850b24d402f422589e2142c0c5421993820c941908218841f083c2c1421996ca13d45b04199893a03ba0cbc2790db5064e350897f23a1017e003805e830b1924100405f985e017a0b2c5e10bca4d8c203405f800e064c34b81650bf6017c17d81851225064e0cb819902ca064c16a858903ba0c9c1928a2509ea4aac2ae849d1445064e0b28199043228543508193032e0cf438185fb0d8220c438e82b906f2197a10cc1990326065c19e870302ca16242fd8a3314321a847fe86c110560a14403860306f229120ccc5530332017c2a7419985aa07b402f82c10332065c2a683290a2648144e78988832f017c17d419382ca017c0cb8193063a0c9c2c491d7063e475425484f5255612742ae8a588327065c02f831d0d4208648eb91d306461b045b8882b0fc623240c98e090aba2d8a10cc165063a1a842c4805f146a292451c829f0d8220ac411849d0aba28ea0cbc19700be154c25441978aa6017c0cb41998aa629220cbca4906462dc20b2c165258a017c17d81ed0e0606620b2c05f03da05940cb82fb258a0c94312832705aa289427a86c510561f4c3f18561069212747fd851d057e0ff47df8a28832f059402f821914322b1455a8ab909ea1b1441587d30fc6158455b8ffb032e382210cc16518de017c0b28a4305f607b431286c5105620c43e987e30e3a0ca41b882b905aa21cc519886f1ae21a842b08a3b093a3fec28e83fd1f7e4a442c39141104608641518663044a1eec6d0416580be07b4489835906de0bec0b292c286df0c941acc91303da017c52182fb02cb1c2429e80810cf6342c3c9405f800e059402f90152269017e02f92c482cb0ca40b2434da02a2ba2117c325148640544e1416580be001c0b28a2b202a) (ReplayFast.packedGroup 6 0x3a347378e7902263a0a080c73f148d01be00384db046900fe217812f049a095c12c815f09e63a1c7518e8f1cfa3a747388ea7016600fc05d85a903c61dac3b487a5218a0e246d1816e803b019c06e40198ace0cbc179809904321aec003806702021e040a3806f014e0efc09280190252007401282d104b2095c6e1827708fa0fd41d586251155007608580a1003904a60038e1704f6400409482af03a20b841a8830e82530f94477401d963630b400e40198202049403780a700ce1e0400c801704f6062c17980670da2370c271847d1156188437186e70c4a0b045d3412580de029c1df81470f02026410c80670252062c09280731b8609dc23e83f311561b9c5a8412580de1e0403380990252029c003810b0142370c23e812511560076373801c80df0bcc19f824302561b7c03741478d761a5c2538505057e08441094101800e019c489409981320cfc053810100ce051c24288aa828f026419f800700ce189415d82251225040604c833f08fa029a037c2f300ce49345d391d900dd0266179870906ba07d42a84067888a259413c9267067209140ba80670c4a1254075877f2041019e15688ff02da0bcc222824524ce05e40ba8339034a0d7436f82c30dc2029c04c818d1b4a085412b8259049a3a9c7dc8f6f1f2a00c40e080670202138c7e940998132177413688d918a221840488041028d09b688281b9009e02840a741a5a4ce09140bc826d088a0bcc156816d11fe259419c81a5042a213c35d8da5089e17741df900d09c613ac92c80a101f61b8c0a7444fa01a1b4412c82571c2633ac30783bf09ba0fe2122c2c3000e0bdc22282f3055a05b447f9267067201444f08dc304ee029c240844f0a5211640498245049a097c1308fa71d4e3f5c7e2887d1de11166312845e889f48a46d2444582da499c2228709232d111617983390f560d7210ac6bb04290bde17b92e088871e442be922688771a54367870322fd10962c985eb095a008220dc06b202900160028068883317e4096441380b601f423690f8813b1f1c04e44078bbe0e12107c0dd04fd05fe10480070469059629c841b041e05fc3458164878b08741e243fb8e121a541b743c5800e2d6a1cfc3c30d6e469a1cdc06b0d810e5e27684e90415081e1c88207233903be41588290fc63fb4077439188ce10c43ce4379888617b211ec8db1dea0de411e813f1cd90de677a89e71ccd0dbe3138ff886b301e489e434d88f2195a1a4d15f0041089e1f78226868b41647204343983e0eec07442d18d760b42029c63500a50be636886230c7d08660b68218850b037417d421985f208640f9828509a10cbe6a6893d0f460e3c4a543238b2a2c6a18ec59521fd0c5e2b78911242d0c3e00c80230122042c67b42fd8c6a338a17bd1af24f10ac634782af0562174c269821302090b962ef881b1c3d0b7635d928485a30ac45ef42c3855a0ce417b42c186a2425c5f442bf81fe0e7c6ca42bb8a96029a045c39b01161f62121c33f1169084636882af0486082c108905e81ef189407b42b7978e177c5de42ab85562b0c1908b6e85570c94575421980ea001c10c8be505f214340f982850252029c71f83bf06e60fca154cc6306fe3252151ce891db23d647b9887d1ef50a86370835c8537189417242858ab6301a117ce3105f9086603a850d0925085619c877c842716dc37f419d8c4a10641c59068833345ec8b2417b8b3605ea0c2c59b0be205ee435887a82ef151404591ee82cb18940ce41618d1602840bd873c829f085430c4115829e083c3458114829f18942a286d1029e49d4107414f82fa0aa2090c007019103ae20c838b0b42488a064c28501d601ac2f085e50b4e053c09080c904260d12090c14f01d6017c0b281210a862b1a090c0eb0bca017c2ee806b024205940c2843b0d8620ac3e9859b04322dfc5c7837f082e21ec0bb886a829f03ac090806b0bba017c0fb830500ea06642798bdd02c203c405081650786053c43d4199824203ac2f2805f20ae07dc0358165033210ec361882b0fa608645bf8b8f17522b041bf80db082e247c90142198bca10ec361882b0fa61e3c3fd832504822b54585837f101a08ba0ccc305232208641a1412180be0b4409080eb0bca066454e895a833303ac2d3812100be159c15083470bca10ec36188291fda20ac3f1806b0b4e0a842cd862500be0a6c5c78ac117920c845b6811503322e7214dc5e508761b0c41587d30f1e13842f28325045e2c2c06c899c824303ac2d38121054108be2f29247064a16a42658b0a8433166c37c86fb090243aa0e8c625082a0524455419382f2113a0a4c625082a11e483440f7883203da08ec59b028903ae0758a9d023903ae2b380ea822702cc18740eb829203ac089805f01ba07dc0c981d112560a6c117834d065e22920c9c05f01ba11120a4c0eb0226017c06e844505360524195934f1255052608980eb0536052402f80dd088a063410c81d10be20c1403a8f6f1f723a9c0e087b7202a064c6384219822603ac10c429b92aa017a0a4c0eb02260a6c195814885372ffc36088291fda017c06e84451256182c4b7414981d6044c14d830506ba1b7c0a4821909e601d418142198a0e017a0a4c11300be03ac06e8bff0d8220ac3fd844520ce0dec08e8545014e052410c84f300ea12541df83f28537017c08980eb03a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0724129815a3cac04340899dca04a474a843705d21c94398882506520222094cee502520fbc1ed8fa5231a3e7a094cee5086e00e40568fa704be3e242d4813f1f52196c09487cd21ea1e943ba904f0712179c7cf84f907b23e9209fc1310d5e3d5a09cc46b0d5e3ea2098c1431d2a04fc79381391f4a0f941f58f9d1f4604c4772843705f104c609f8f2702623c040a18e9500860b9c17cc13f1e4e050c74a81391f4a0f947ce83eb1f460f647cf836107de3e9c12f8f8923321e848618c9885cf10bc048425381820414085818d034e12e477281e7886e2bda09fc1e71e0204fc113c4e31f49079e0a18e95025e010c05f8007116604142a181e71832094c2759317044e0e347d38051068e04ac08b8b350b91079e1e793168287076c032814303ce3e92170c00702110b0e219848c8583001c08542bb886e4e1c41242b787b23e7a136c19b04d90a8e499851b0a5e46747d04295a2ce3a52149c007021909ce2338fa084db07d47804245879e3e7a121cf4d1a623e82094c46b025108d61f38fa6844b0f8c7d2421983223d32108c3cf1d29083e0cd81e283eb06340c88f4d018246020f3c4e3200507462718f26834b357c6ae86e883170bcc7094179800e2e220abc05122d5051e08a80dc825714dc173411796720c9408b41258d2a0be208bc0071779035e4df812101ad044e02084550aed04062978a8a81cb133c58b406f935a26dc52d89b2807f0adc5da400b83ee0c14005847700ea029c0eb91fa8017002c01f81f7060a01d4743400b807e0c14037807500163a7a037c06f007e0c141b280e502020eb4089826b04ae097c2e48f951f4e22f47eb41139d5217142e68ea704b23a52080c30500de039401f812f031a334c3d887b30e32428c0f38101213e15b40df80751ce2138c75241019d463f4412b825f1f4643c47c840e581ca170c66987ad0f722cd4072846d06ca07dc8c8835d22721b842fd886b081a074c2179091085503966e1882f2321002e00581f7060a120405381d903a6075c1ae815f0eb61b7c370842b079609ca037c03f00160c1403a8ea0807f002c0fb8305025e063401f810122ca1ca438c806f03ce03947e4856d09c63f2a072c12f060a07dc08091650e521c640c6806f03ce078c0de87250e621c8c861803f18ee0c1427184ef1f8201940c68def0ada3bcc3888f5080df0c140fb800b1ed20494037885103ee0c147b8406f860a07dc092810100de37447b3406f825e459439190c303ee0c141b290891b123d5c12c8f6e807f0494032800b03ee0c140c6815701e201bc04d80af015202c401f8f7f1dbe069c04880a71e8e10bc24084851efa3e141b280e50f5a43143dc8de5081a0c2c2fd85ff04fe3d82072d1251b123d6c12c8f8280df07dc182806502ae0494005812f031a4594391872521861cc403780e5022e069c0538b35022612047b4812b1bde3daa095cedb06ca42246c48ed304b23b8208bc0e500de04bc8b287250e621c8c00581f7031a045c71e8b35028e062c0bc812a83173d1c6f78ed082f3044c0b4805503863794237830b052625247b08def1da9051e0fb83051ed1045e072806f025e459439190d303ee049400580a7166a119424081171e8a003478d4117860a01940fb815701e202441a9812f22ca1cb439c87230eca430c7b38f71085e0d94669840d0bf618b42ff848f1ec2045c10740e5825e45943948719060a06340f18a89037a3c3409791650e521c640c68a8900de1c943988723218607dc182806502ae049400581a7014e2cd42408f3101ca3b3c76583652112362476282591d990396016808708663cca037c12f22ca1ca438c87250e621c8c861830500ca07dc0ab8125001606340538481090a01bc66d81a701ca2a240e08ec91e7637bc79e40e5822603940e38f1b02573c746f78ec281cb01947ba8f7305460d946c482591ef101be182812503ee029c242848108ca04bc8b287290e321c9439887230eca430c032815700aa002c0c681e300de069c08980e51eea3dcc7bb8ed908de0d9466984330c7a1032089cf811dc600b46f68f8481cb015414c914f08de3b72037c12f22ca1ca438c818d03c60c1409281f706ba029c242848108ca1cb439c912700ca055c0788055001610ac072809100de10bc12c812b02263c4478e913d1e4104ae7bb8f7b1ef204a632d848e824b019400581f7060a04bc0c680a5037607640e981d723220d740af875b0dbe10ac0489069079604048b287290e32078c7b191650e521c640f187232186449c02a81131e363c4478e8f19227a334c88d8f2082274594394871903c61c8c0b490d3224e3d9c7b48f4108261c5c1968de481cb0394080c0af01623daa072d1650e52449c38c81e31ec60a548bc8f1b08263c62005c1f7060a11f405381d7001601948fd406f80de02bc0588f5a80df01548b28729224e1c640f18f591eb63cfc1ac8f5c807f02bc0588f1c801701d40c6830503ee0ff423e80a7037607640e981d71a860d74370913f085602443938c090366034401f812f00de039473881011cee39fc73d909f00161daa080c9d9213e3a241868e8481cb3a5c7558e73061a3a02037c1f7060a11f405381d702be06341fe81bb03b2074c6a1835d0dc244fc21580910e4e30240d980d101ca00fc36e86d7025e3a8c0c6811304c2040403741139d22) (ReplayFast.packedGroup 6 0xf9c0aa8fa7000e0144266839f00b906560418f5703c607840ca8f268233430c86983af001e04620f1cfa31eae02cc0b98f9d009e03940088e9503da089477281e3180208640af872d03ae1ce40fa8fa108ce0b0a112c0b3002239d410dc42f08923e8423388ea83db3a547d18f5702e63e740c6821903da3b9210cc0b3002200b460087250e521cc438c80871bde00dc217824283db063474a80e51f4a3e8c0d38f4d037a1eda0f1c0830022223c10c897c82e70dec0728fa3010600440b98f57039a078c79381ed02aa07fc0c681ab03423b947a688250e5e00320f6c08301ca0dec0b98f5703c63c9c7d180111d2a3f7c39190d30eca0a8c046417386f6039404181731e4e078e16281e1817e010c0a682c082e705cc74a819580ea06fc0728fa51f46020c0088007021222cc0c680c1102627647a6417382223e8c0728fa50ada02cc0ed8083002201947ef815f0e521c648b1818d05c1039628680e4827f12040384129a11a3b9207ac1a7211903967d18083002203947ab80b302523e7407a8e9507b2010c7cf800706c204244598253031a02fc7a68f091e4e27640f1412fa1ea326207fc0b30022458c15d876f1dca1ce4173848c81eb03d407f412b885e10dc73a8ee481eb00440948f9d00ca3d5c0c68c311dca069c7a681bd01e904a67ab80ff02523c9c003813e82530f9474a80b3002245540c68719151103fe04182e081cb3e8c07f8f9d07ca0f2c1f182811f463a540588011031a06ac0d08ee51e9a00b460087230e4a05a439880871bde10bc7d0836921a208cc072813f016a3c9c0e18d1702dd03fe04180ff1d2a0f641f78f9f1f4e001c1b08469021206340d58ee5007210dc412812902e61ccc3ff87a5080d03fe1408011031a06ac6188ee481eb004441f8e9481d3004422984411dca02247d040a38022300c3cb90231eae00344998f4c8107020c2828fa5025e3e8c25c80111baa129c54e80e91f3e03d443c80ff01da4c5c1f3838d1d2a300c811871b09fa15b47ab89eb039a06847728f4d011200347d08f271516028c20c40f5825e141404180e91f3e2a747d28fa30972004473a8ee501ea3e741c683e71d2a300c04490230e363e8427e856d1eae073408081ff1e9a052c0068f2681eb326401c8437045d03a654e8fa3097200441ed83cd1d2a3e743e0931700663f7c2be8e750e4a3e8443087150255020e2828fa5025e3e8c25c80111f4e020c07a8a9d0d9a39d47729053077603a40f0871b0e52300474a83cf02aa1f049868f570dce15b428a819483c300446ea8dd709fe0e5c14441959a2615f44308c4d189201440f64083825e141454e8195073a013c7d38fa51f4612e400886cd03c2020c7cf83f908d2001c0828931016a03047938f4d038602f42384083a1163b9400883cf1d2a3004394871b09fe014402f808283c31414366812f153a06541ce8fa71f4a3e8c008821b07f2130c0f082251f4210cc77289eb1eae15b44f989f50bc227ea112c57d0f02496a10dc0ed0a0a1b340978a9d032a0e341ce804f1f4e3e947d184b900220f3c37b8f9f03c2086c7d08a8b0aba157c0538fa7084211fc0358cf51f51086e0088c7708661ec4772871b13d613f42b68f5683c3274c4eb85e113a906567d28fa300223e743e083f10afa3e8421889d10ada3d5c0e6931703fd05ce1b087ad0e2a466412f8f88817b02f48058a04817b178405e41419c423b9209acfdf08620d8c8958724826327ac772412f953a45d2095c363070502360068f4c81131c4c600408186e63e8a009c57f1ead00460088fa302620dcc7ab4011810215ac00980111f3e11a404491031d2a02c4049808d085e012c2468f9d0f9a0d8487a83ae8103004c0988f57025e05ca009c08902623d5c0d58f0100263a540998141044e3c9a01dc47f1f41004e044804102623d5c0d58f0103463d3405c81af031a00447cf805b1baa375c675835106b6097c0488f9b1f12329c22b8081007609fc7ce80131f31038e02d83e704ca3e747c48361007a130464c87ad0e2a42a438783870436038a008c08902623d5c097812b07b2001c0088f011f4a04d409dc4ef1e4d04ae04481311eae04ac86a8f0082573a5409981411e4e13947d2408982623d5c0e6812b1e4e02247ce8ee502623d5c0ca813b1d2a0f9c7d383cf03c2084e1a88f9a83c33e7c02b80ad00ee071c3578fa90b9244f487a83b4832b04bc0988f5701123e740958f2707ca3a540998f0106a2133c0ca8d4305c106560988f5702563c9c09780891f3a0f9474a83511f36071c02b8ee503fe0634056807707963e7c23488510f563ea47d08299220e37ba095c1311eae072c0448f9d025e04ac3fa8f01032a13947d281410421065677281311eae04ac09c80ad1f3e016c0988f57039604bc3fa8f0112d63d340ca812d016a009400b802306a23e6c67f8f99076209ea095c1311eae0d441128ee501123e740f08213031a3c0401a82d102623d5c0e5812f23860abc174836709ca04ac7d2804502823a52174cfa71f3e34947d08607008a3a5416c85c908fe120a112c0891f3a078478083e71d2a050411242139e020b4416681311eae072c0978351042a3e6c8e18c9d055e3d340ca831104f63e620f0c0891f3a013c16881311eae04bc6eb8143004e0dac1b681e1027e31641098b168287013c1a8812a827f)) (q (ReplayFast.packedGroup 6 0x19600a809a809f00547d183e11d2a0da42208cc900023864772804f00223004391872921a61c6c03284b907560f7c8de80e904560432032c03b1f4a01742b5801109f900560168f9f00020044234801500ca1f343e49127013e3e840468ee518023a540f082e102aa3c9c7ab81bf023102362248e7480cb00b47cf801500ca00ec7d28469090e013c000805d0ad6004405d8e95016202342468ee5085e30041d5872907f21c6c2da82890a0102ee01680150153000407240658002001c7b240159f3e00ec234800100ba15ac0328369002a3e848458ee5015a10cc70e409fa1ea31da032c4b91f3e00ec7d2846900ba15ac00884fd0fb61dcc86187cd18ee3e842a4847d1516439c2178ee5015a1232016c211005a0f247d1402d80ca3b94016805d013a10bc2198fa108f607542be409d8022300439687390e521c64054800100ba15ac24684671f42471c7a6803702723d5a032c001002238647d183cf1d2a02c40cc808c805b000402e856b005a3b9473a8e1900ca3e8a046c0011c323e8c73a805d0ad602c4009406580220f3c74a80b1043500b605f8f2701823d3402e856b079e0f341e48e951f4e3e8c0168191013900ee02e851100021464170400180ba15ac008818d00023b9402381ab034e3d5c7a681bd00763e7404f8fa3016607943b591271fbe3a540328fa507b202347cf8f2708d203fa04fc05d092e00040a0403b80023b940d58f57034e3d340de818d00ba00ec04f80a387c23a5204fc56b002202bc0f2876b224e027c6978f88813f114c985403b80023b940d58f57034e3d340de818d00ba15ac0088fa3016607943b59127052a3e8c01d8f9f08d2000477281ab1eae069c7a681bd00ba15ac008818d016607943b5877307ca3e9407e8f2703c212e427e403b8422000477281ab1eae069c7a681bd00ba15ac008818d1f4602cc41c4013885e1124139848c800301740c6856b00263e740008e9500763d5c04f82191f45027e01d8f5700023a5402e80a9031a15ac0088c010e521c640f281c1051e3e6a01dc1fb00b900b60e1802d015200440858c01085e10cc391872d1f4205a439c8d370a36438484a84651f52196c248400180263e740c6805d0022028c7d1809f1eae06841f38f4d079e3e9c7cf8469017a3c9c0e180bb000211c469285c9007607c205ec1e1081e0e340a1409f81463e8c02e80131f3a027c1f2804f00fe14fc0c6856b0022375c0ed8705036a03040e983cf1f3e11a407e8f2703c205343fa83a907ce3e9c37b8051017a045a07ec1bf22c604643b340a380260f847ce409f815a026e1f08fa28027017404d80ad0156004c7d1409b831a01742b580651f4a027c793809b07d60f647d18f9f08d20aea04dc18d0ad6004474a8c311f4616047ab809b22c5027e032822681371dac8938c00811b14440f040839e9a01742b58011186230047d187290e3200dc009406580ba13cc3ef405d802237546eb808300ba028c7ce809f00ca063407e842f088e3b9401c810b1d2a0fb41ea81e11f4e3e7c7938361011a021c39990f521c636240068fa91e9a465c37a8378811b01740088065031a03f4217809f088e3b940518f9d0072042c74a83d51f3e020c0f08f27013602ac5358f570f620684811808c821730040548c1a81fb017407e809e80cb027c02e8065088e39d2032c08300ca3a54072c07505c1019602e80e507d2019404f84730106029c0e681d7000e216408440e59dca0044600872321a60394074c0bf0182023479340e581061ebc00391b2813f017404f8fa101463e7402e80111e4e03a41f483d307da3e947cf8e95006603940448c771dca1ec43cd8e7520461cb4217800d224630f47a68f570a36072464d40e99f42028c7ce8fa702163e940748047008601347728e951f1216a46ad410b80ba11dc1e88f9f08da028c7ce83eb1d2a00cc7d3836300da1c8c861876519a6170c2e48d0f0bf6088c24c40e99e4e3e840518f9d00ba004407483d51f3e31dc3d687b10e62408c0068f4d021606340d081a71eae3b9401c80ab22e1042e008805d07aa3e7c63b87b1204600347a680a31f3a042c21784351a263b92085cc3d0a36074c89440e989e63c9c7d080a31f3a017404180111d2a0fdc019847501ca01b439190d3001a3d34447884f02bd01b674a801100d903960518f9d006600440c687e11dca06ac0d38f571e9a42b489140a380ba00441f083c91d2a3e7c0518f2701ca3e840448c771dca1ec470c9023034e0232072ce951f3e03a407e40a380ba027e23b81d7014d01760418fa301ca3e940b98f9d009e01742b68f57013e02fc0a582c0813f3c9c7d180e51f4a01742b68f5702e63e74008810b1f3e027c1f38e950146300c28d9023001a3d342978fa1187a02242178130813f03947d2810b1f4605cc7ce805d0ada3d5c0e6808300223e9c1fc8155000e1aa42668feb013e21442e4410b9f4601740728fa50ada02760f18f5680bb05cc7ce8fa3010637546eb8195013a3c9c09c805c813b013c05f814b081e042c35d82a5187213ac04e405d832a05cc7ce804f1f46020c6ea8dd703c63e7c02e81c703863e6c7a680c1034224cc3b881a9238e476c28d86850f7a3e843e28c3d08663b920f1c1cd1ba101760728fa51f46004400081190e461f6c280805d1bbe3a5202ec19502e63e740728fa50106) (q (ReplayFast.packedGroup 6 0x3e9c12f815b07c2044c7c485c11f3a12642d48ebb09822772009c1c100023c04008820e801300647cd81c1006e3e940078fa100fa0004780829900123e740098ee5006a02ac01d80a300aa013a009c0191f360a640e080371f4a003c7d0807d00023c040098e9500aa00bc057804fa19a448a009c0091f3a00647cd8299006e3e941e78f9f00b6026c0e0800f1f4201f400880b30ada09d44088739031a004c845400980323e6c14c81c1006e3e940078fa100fa000478084c100723a5402780570012016c7938f9f00ba10c402fc3d51f4501760078fa106c60004780803d00220e0c3d087a70eca100420580e10a3606340c792291e99013e0078fa100fa00dc7d280191f36070414c80391d2a013c05980ab1f463b941358fa700ba1e84861904f00bd01760078fa106c6000478084c1007a0e1c1c185a9085e4c2c7c4404f801e3e8403e81c1053200e474a836300023c04260803d21f21e941c1842f086a36b4772403980aa02bc8668038809702e47a6401983b209dc01b8fa5001e3e840008f0100223e8c01d80b30ada3b9400c8e95005e00548918f9d0e5a012c39c80130121006601b8fa51f46003c7d080011e0204fc7cf804f1f3a10c400c805c809f00dc7d28fa3166a3ea409f8f9f001e3e841b2804f046901762188946809f196c6c490f50f9a37ea01dc0011e02066c002403789be3e7c0078fa100023c042718c7700ba3c9a015c65b10a23ea2007c0371dca1eac7ab80011e02066c002802b1f3a00f40078011007610bc1f5810b1d2900de01b8f9f09be003a01bc7ab1eae013c2238fa301660004780802b1f3a00f4008805b08d200dc7a68079017206f40c780650eda05c43a187610f690196032847d014e07647cd829905223ea430a823904f9019600087ab006e013c22581b2809f013c7d187ab1eae00ac7ce800f00023c0426f84e31f3e3c9c2348a6b00bb40945f7404f8076003a015c065001f00047808fa5001e3b9402784491f3a13046a3802b000e1352027c47d00023c0401b8f4d0172003c7728fa50022013c7ce8093012236b40c6801b1d2a20143a284270e86025c28d8826809f003c022d1051dc900ae01b800f1dca3e940008f01009e14ac293802b008a13047ce804b0d8d00ae02785270a5600dc0008f01005600f43638f9c808b0c2c0008f01006e3d340088044809f0c2c23e80371e9a003c7728fa500023c0400890e71f3a00f4260804580ba02e40c79173080500de23e82e280331e943e6870a801f000478087ab1eae066c002800f1e9a074c3a8400f8f563d5c0008f01033600147d2803703ae1d42002c04f04be00047808005016e3c9c05c8f4d039e02d4036807f009e0114007828700ea04b40d68215003209fa007c04f00023c04002800f00da3e8c0568035010a1ccc87a83cf24163e7a027ce9500023c0400280b71e4e02e47a681cf1f4602b401a8011014e01a439287311bde11f47d0400580023c0401a8011000a3a540278c00800b01b41e7806d0106000478080350022021c217800501c21d0c0b4836900023c040808d151e9a146c5be90df1eae071410940059f460014041806d06d2021c21784b907ce02347d38f15013a196c7d4847f0852097c8de409d9f463e7c23480ad00023c0401a801109221f343e587470e622072046cfa50ada0172043cfa31f3e00147d28083015a00047808035010e1cd439c870b00b9020e036801100023c0401a8fa31f4210cc0858e951a4a0912002c0831d2a3e8c05680011e0200d403f8011000a013e027879881070f94036cfa31f3a00446188e9500023c040368fa5056e2094097873280db20943998747015a1304402800f03cd01961e583e507ba3e7c74a8fa303a21e5c02ec7ab1ead013e39290a9064a037a01dc4730af2126201bc1bd00023c0405c8f27006e3a54057845d0e8a1d7c7ce816f0a36402201bc0011e4e3c0405c801107c23e74402874321a62fba019c0011e0200440eb81cd03a63c9c7ab8f4d031e458a016c08f051100567ef917b072100060168f9f027600547ce800100ba15ac008804f01823d3401d8e95006601947d1806d0e521c6424b857f1cea3d5c01b8ee480cb00ec74a804f01823d3400a8f9d002242b47ef403b809e017401d8015018a1e1c054405f87aa3e7a027c001009e3d3402f80651d2a010c003925280cb3d5c00a8f9d00763e94000805d0ad6004401c87290e3200dc094405f802a3e74000805d0afe3e8c095805f1d2a0274094405f808605540038104809f044400a803b000201740e991c71a12043c8948fa10f0e146c027805f02be010c149405f802a3e7402e856b0afe05547d182071d29013e0848107009a1a1201cc033224500b602e802d002a140a016c001025200e402e802d092e3e8a01cc001002239d4772804f1f4200e479391a5011900e60278fa108da000473a8ee5002a3e7421a803906c200ec7d2805d0ad600445358c3d0f5a1ec428d871520461c6c1708385001a14047a6805f018244a40918188809f000473a8ee5005a3e8c02e856b0022013c793857f1eae019437e8f4c80cb276401b404f805a3e8c00a8f9d000201748d28e950afe075c0638f5704da020a016c0151f3a000402e856b08d204ac056848d025e1f3200ac001002200b47cf80151f463864772804f1f420194046c0891d29) (ReplayFast.packedGroup 6 0xddc0248fee807f414421789b3136a005401f89ac809f17a446c404d936626ac24485a70dd6269c1bf806f0bde26ba00ac9b313120054090806b14861af402689b702b235d2026c9b5024201440268a43202a26ca026c9b5002b04844c480670029012e0338120809326944198755009226ac462931d02b901260228553136d01163158635110e26ba020c125202a290a01fc9a5007e48bc4d7869f00821afc418871d0732189c6a6898914860884194854512e5010691789af0d3e00fc360882b100e0e6454e815d23ce0ff483e8d4d148500fe2f185e5135e48bc4d6403d936216ea01dc5c9196100de1e28bf6805f1a5438180dd083a188c85d402b91b2037200cc9c3005600dc52186230daa000c0178695057200ec2e78beb003220ac3e9841706f6236485f87030dd2098c20e403b8daa0ae401580371486188c34a8bc90c7e00ac2ca8623005e2e740018b8f17d600d48304037806e17ec4b740378bf601ac017802b0d2a1b54384836f12ae154c5e4869d00062e3c5ce849d209a1b02017c02f0a922ea2017c037158200bc01d8bc90d3a00ac3118003171e008434a803d007e2ea43c288c901b60ae419581db0a72061c10f8196807f14cc8a480da807b000c2a48bea807700ac0178021007600f41db8209007e12dc1c082b8807f00bc0158021009a012430682b8807b00ac01780210462108c01585950d2a00ec1d98250807700ec29c8ae2807700ac3118695205100be01589c3005a29141948ac0805b189c36986950c7e051a015cbb3005e2eec92e8bb3005a2ea401d802f1776161c0018b8f10561fec8508b7f005613e44e789b280572ecc0168ba90076000c5c7802f1776161c41587fb21422dfc29e84970fc61f4c2a48b9d082e12741bd802b0c4a1d32015c003171e2ecc01d802f1776161c3fd90a116fe00ac15c402f807600b45d48bb30a12000c5c785f1005e26cc27c8fd305e60322017d01b0aa60dec5e4869d005e0b4c064403b97660144064402d805a00de2b5896e806b127407740038572000c98e8bb28007032402880031752415c4d984fb0d8a20ac3fd86bb20ae129c2a18697262e141432382bf06f60ac4076906701f6290a017ca4300d637fa001c02f006a164c54e80210a063f9435b83950b6a15240018d150da201ac4ab8e4a806b2ecc06480510a06154c1bd8bc90d3a37fc019c099148500be5dd89ff0a762eca016cbb30192019c4e1402b958218044b140198d8a3fa40288b58802b0c844d140138116058410640118ff200fa007cc471d510036581800726e9002638191c4800b008c3434001801e3e8400280131f3a0f247d18001085e10cc02240018022003474a80011e0200bc00280131f3a0f247d180b100d21cb439c800f1f42119c1e68fa700123d5c24781cd0055004e0008f01001a3a540178011066a000478080131f4a1304008800d1d2a003c7d08363000a00bc09a8fa307a63e9c4008f8900123d5c38a90a9070610bc21a8ee5011e06340d1804b1009004e26f8004801b00141e780131f4a00347d18005001e3e840008f0100223e7401e8363086213041c187a10f4e1d9438d8da10bf60f6c7d3806b09fd004e1ec8004801b0f54002c0091eae003c7d080011e0200447cf846d001a004c0c68005002a05441f08f9d07d63e9426c84c114d60fb43d68fa70d9a42a44f2880500a202d419b40159d2a0004780802f001e3e847cf801112e9001600980091eae06340028ee5034606bc7d1800d002237546eb801501623a540a890fd0d5e33ac1ad826b223e3ea4048874f1f4e189c0c04015801e3e847cf8c770f361cb400980091eae06340028ee5035e068c0008f01002236dc74a90fd05ce00247ab800d00220004780800f1f423e7c63b879b0e5a36dc74a8013031a001477290f50f9a068c7a680b91f46072c236807d091e00ac2718fa701c63e92009c00d1f3e00247ab800f1f4200047808011002a3e8c00990191d2a00bc0588df2802700547d18f9f001e3e842b5801322063b9405684331c59004e00a8fa3001e3e847cf846d00263a5200ac0091eae15fc0048f57001a072c0078fa11f3e0d940008f01002240640ff8e9502a600bc7d280891dca31dc1028e190f621c547ce871b128e1304217802d09fd004e0078fa100023c04008802f016200540348f9d0e5a1ce4246842f0866422c772400d80263c9c0078fa11f3e31dc0008f01001e3e841b2846d002237543d687b10f72408c206811b001a249c2fd82cd1e9a3e6c59a90750a5a34a418a86f901f1004e0048f57010210bc0078fa1086610c477291051f3900260078fa1001211b42338f9f1f46004c1e48f9c802700dc0078fa100123e940008f0100263a5401791230e4a1c5423284c106c60e0c1ff8b9b05c63d32009c00f1f4200242368f9f08ce017a004c0091f5200647cd80371f4a000478080351d2a00bc05791230e521c6442880130066074c772856d1e9a3e8c0c7874511263e7201ac0091f5200dc7d2800f1f420004780885104be074c7c48f4d0172063c01a826b07c23e9c7ce85a906c645841c387370e9500d60008f0100123ea400c8f9b006a21440e98f4d031e02e40eb8f27038200dc7d280111f4615b485580fd048a3e7201ac485006e3e940ed80011e0200446ea8dd7016602ac7d18ee5008209dc135845503ae)))) (q (q (ReplayFast.packedGroup 6 0x1f6016882080ef0174707406180c201da03dc06d03f101e65cb831f182d01de003936680d30364337406180ca0184491806500d201b4956833d0e06001c1a482292676144c1d08d4d0ba101b6192845080d301940038b1302da048495640619246001c5cf8061011a2e5a030c16d000e2e7c00380610876144a030c069000e2d3c35086c110621c741a48b75077a09745e28061005d01a6003806b0bca178c0348b97173248bc358844280d3001c03585e30c922e62032d29f000e2e8202ec0d31a9d01661a7810880930cec0ba81b3036a329c71040338c4a10540a48618800b0014734402d800e00cc036802d0092022c09086c10bc6067c00380590f1600b403680490d82178c0cf86c300ca01ac34a859b0da213cc34086b7078602a202cc06d00d6166c2ee843d119e4b7404b8695007a017c16f88be809301b4024807900fa01ec33386a10d3a1a7c0cf805900d2014400388c711d235d4730862b00ba290a034c00711750166036869f033e1a743508667009201e403e807b063e0164479890511da0cf45fd85250c56192403592f911f9016618f806d0d3e067c47f805900da014434e8667009201e403e807b1232242448a8d750c56017697c852480b301b434f819f0d3a019c7308918809301b40248121005a01644a989010d420174032c06d0c460e6a02ec06d0092016448086a10242254c34a802d00c6251480386c30d82219427a851512590166036802d00b201940cf405980da017402c8049024200b42ae84af0d6e01a421285eb0b2608c440c83930666093c03b8883065221d40c3840480ef01b403e80770d421b04035818708460254775406980da23dc4ac86a1053a364436185dd00d613cc2cd8feb04021024088862b046e1aaa02ec05900da01240908007005a233c2ae88e900ba067c21285eb045208c421e85930b721a541c782de80bb01b435e8cd50101016600388ad012e22fa024c007005a01b402880690aba23a4360869f033e23fc18f8918805b00b400380338f12237a016c03300da0484415880700fa01ec0168d812686361c0cf862b009222744ac83210e061ac48e2890c8093201c03d9343033e48bc0368021042e001c4038d870c5601ec9a1819f00fa360402488b711021c0c358831f0d960cf444240498ef201dc03d828c805b00b44538007157500b603c82db00da048441587e300fa017444e88490b2a0164003802100922204448831f064e34ac442886d005a225202cc82b0fc601e403e80590a42225202cc69510523fb4415877b00b2222c6aa8063113101662ca869500da0c7475a862b1c2e0164381914b116d0176192800700da048441587e30ef601e403e8077119e10f434a8329064221cc45f863f005e34e446081150a42231a019c06d1056201c02e8d4b016e004c1928007006502de415880700ba352c2d3806d00f201dc03d88a70096221418f8881211e0bac6328cb702fe3b9c07a8f4e80bb001c41580b70172017441580b70176019c46540bb863e0cbc48a40b9900e01b403d842d1b0e37e40cf40b7900e001c467831f121a019c4a780b71b0e3bfc4ac40b780da01f403d91df00d101b6828806c812f0c84440406d800e238c19288b0802702dc09083250026025c42e806d003a02e403488310e3a01441908411178a2db204bc0b9024201a441587fb064a0a2410b8007012e012c48940b9953a004a05bc0070242023419480b7003a4a5a05bc08d016b001c4954013800e0484009891301670bcc04240138026048400e8051064a01b426a81eb0821004e090801d00a21af4059832500d201b441588330642135427a87e31ae21d541bd808116ae290c3128013113e2d8a059c121003a023449540ad879e0f9466740ab9a9e354437440a9896619a2051c38b01ed027e0038018813b001c040405580aa03cc7f881210bc631e204dc5e5022d025e521806b1cb9024e0038b8a811f07cc181408d82da0482045c0510d8100fe003803e81130e8c0104005802e0012043c5fb0835021603382dc8107019c942408180322f1a037c64b0e5501a60288d9080cb1a7c3e1402f805e41445d5402f86e200bc0368ba2805f01a403286950c4600bc1e0870308760cf40c18021045a16d491e83a0805f01bc010806511b20f04131802e80df10ec032c37100da01945d1406d8242007402d406986e203741e040658bee1a545d683c106be1b5406e86230b2a454c6a6868125ba00f41c783a1056a0cac5d4865302ba48ac5e98ba480bf0e3c820405d865e290a02dc0070781015e4a5802080ab01447f8404d800e122a01bc03715ad0116022899e80932fc40104045864a001c00a403f802a0c944c64015802a01144d64015802a00fa022c03f008a10ec1ba4045807e01144d68015802a248c4da4045936601144da80490c0a00fa024c0450bea26d2022c0450aa600fa022c04902ba26944d584bf007e01ac2f185951c5626ba01fc03f008a26d400a89ad00934c741bb4045a61e00fe4db803f134a01144d68015136a145c0264045809213cc2fb804500ae234c4da806b024a0dd2022c9b7136601242798045135e1a8c31a805700aa0dda02bc4f3134e26ac35491cc80ab0c1c243903c808b26cc4db85ef136a011432040498be600fc4d989b5004201242f189af049a240a024c9b7136a1a7401f89b30d7e) (ReplayFast.packedGroup 6 0x1c824408989ee03641a2400b80160b7a03ec00b01f501ee005818280f3002c8d84077801627ba036c00b10050196005863e80c7002c374405f80161a4202ec51f12ba15c201ac0350045016606c84c50cdd0156500918507fa1f443c88fed23d100f6830906e8073008c01c855d237a188c2ca80550c36385c46c838f0c46165402a8619084200f41d989e1014d01562ca862313e2053a01cc02300161654311803d25ba1b4c01c8bd2809b002c03140398b2a188c46c803d21de0e3c34080070dc20ecc06580c31aae244a013c6350bb5008e82880070046009c03c804d0ace019402a812105e600e46a1832b02ad00e602680270046001c0368058804f01740118007009a009c0258b12804f008c003804d004e0ab401c405d8046013400388ff007304845894027804601342b3806500aa01ac06e85d11b221c2441588290b16201c7f68121193e4c446504023809a159c01c862300ee017c011802704f20174191405f800e017c026856700aa01dc5ce8039024a00bc03285f722a635341d08b85065613d4915884306822e6203bc00703f2017e036800b009a00e4311859500864c0c19280770bba178c96e8b1500be0b7a03bc039009a0154192812516224c0c2b380651b22454c9008b0115e213d43044039800e4d9c003804d00d6159c032805500f6037401c901525e1007e31181f724021a04048801e80c307bc9204059956e004c5cb4055800e144a01bc007176d00c62f18ff2805b177c04d400b805a018412a825900160164686824d1b8a00c42b38077213a1b9436e8055006e07bc02482c880ef170c33b86730dc60f1c4348e0523260b645eb8e0a80c3002c33b808880b3002c33b825704d6102201bc6e50d2a1b7434986970dc61a6408480c4805b2734005c02d04d609a413086970d3201640058dc51a1a00c401b8e0f00ee042439086950d2e23e40098a82806f0fa41f183d7006d002e02c802d04d6098437286e30a1a023c053800b04ee11f422f828880b31a4c016826104d209ac02c869900160bda02cc6930dca1b7437180451b8a3434018805901561a4c34b869902121c8433b86730cf61b8c15580b70eee1e043f4814e80b3034409980771ade13941f483e3006f38147058e651c0500b634a86930d3200b401b8011064a37d201bc02d0dca1a5436e86930d2e1b8c34c8e1306960d5c7128dbd05e6030412a8267060a00dc6f38d1d008a0b3c09e8d85034a02fc4b5805880ab143403a808f1d16029a016c02d018e015406980c7005a015434b85670d2a19dc3718cdd18f2336403088310e3a01f465e8035178a327c14d8c4e80fb00b434a8699175e1c8446640558d2a1a643fc80550e42155a02ac6e30cee025c30c83fd0d2a159c02881210d321a4c0738d3b0ff232f4193923913da1e0464f402d8cee159c06386e316361a5434980c9005a0144073867d012e18646ed847b00aa37ac00086450c8609741338dc11a0e00c403e80a9011a37840578751039a369a03ec1bb014d01562e3805500f9025e2b38dc280fb1a6434a87f91c2a395412e82671b9e348419281e880ab19dc34b85670dc62c6c028867d0d2a0d3430c8ddb0ea20f4472d855500a900b606486770ace031c3718b1b0d2a03544a18e5f01ae379c14b85cd1c7601f43a88d9b07a20f547db81bb1cb234746de802d0c6e190c673407d9ca2159c4a18e5f052e1a5434f8e130d8220a406d80df0182172c34a86970d32080c04b8635176631f43538267093e128468e80b100f9025e34a86970d322edc64082670d4e347424f84a1016200c404b40df97f218d45fa40db9ca20b3470980c104ce442c68e90c700621c8c84c40d784aa384a06ac5670cee1b8c0a780c68193178406940c78ace1a5403586511cbe032406980c70c7618b467340c980d6159c3288e5f0d2a03540648cd681ab01ac069c18b0241032622d8cd8818f0bf466f40c581ae02aa060cdcb04ba384a05ec32b02c62f8a021c231008502ee1599146804b009434040558d7a222402a85e309ea32fa05cc37b1a9902de15580dd05ed022e5ee84e6811317c42044083860a252c03a8bdc80c3001461b405793f200bc5dd8abd25220c845b4801d16aa015c00a84fb200e20cc3aa806103b615d49008b7a80c300745e08061005e051c4628b7a80af4a4455e832116d200745e089f903ee015c030cb990b2a188c1768bbf22a62e2c58480350d85015e29c8147030e064c02b405d92961092021c23f00410106142892a807300640208512800b0144045869f1b2200e42a980051676001c4854005800a00e42a980510d8a13cc6c8800712561fc417d4039800a01446c8816d0072010c05b859325ca016a021c03902da001402886c51b2213ec02188c31342004c5034043848e00e60b68005094e1a5c02886c509e6022c34f869b1b222cec665801309f633745068089210a29d41058342800b00e4178800500a21b14045869f1b221af459f906b048e004c5a04039800a014436286bd000e06da002c2f300a23644045869f0aa61b140218b670a9201841e184f30d36020c3ef80390596059c00384f30212035402e80051df5010e02886c509e6022c34d81fd05ea049c3ef90330d92010c12b82ef023d02de6618013165100e660a84f9007d00b60168038815300b48644097805a2022046c02d1a65)) (q (ReplayFast.packedGroup 6 0xbc00686a5009e10cc21a808100b2388c31585dd10f5013e033806b009e01a42ee805b010101a6033802b001a1a940348489010101762f4922f010200d4244805c809f0dec030803d009d01862cd854500c20512035c067160d01a62cd800d08721efc7f684d70dd901762cd806700561a9404084d700b1016e244842f0cc6205c3bd843906f6016c027c04f0005016e583803c80b3198481d86ec80af15740114055806a087401b400380060232028c003016d01160018044809b000c08b404b80060aa2021c0030555010600183a4807f000c17b403d800619e201cc0031ded00de0018afc806b000c5c0402b80062d6a012c003172100860018b0c803f000c5a1401980062c9a00ac003168d004e0018c94801b000c5e5400b80062b5a002cac3000700140058003001a454c4ff80dc801b000c002800722a6159c17d80252589000e0098007147e24d4002800b001a415c2b38005153a004c0038019003e2d4c0018b79002a1a842448d60803f001454e8019000e004c5998325165e265c1378af48033004c0038bc2801b163400e400b813e0014003931d122500160108005006a00641a48231000e0b5426a801f013900162b38035006e2c3c010800d003200141a48231042e002c00389910bee0c9c8c48a21105613543c7809d0056491c900838f01a20ecc8dd809b004500de192800a806b002c1928005007201ac01a84f50042159c00386bd20d600dc5914039803200d42fb84f5069208c411480210016159c00386bd11b20e3c192835f126e194c4e04035800a002c0108567000e0c7c01a806b0082025c01bc33112dd00d600286a100161b0c00c8349042e19bc0688069063e08c400386230b2a00dc01e8039007e0ddc8dd8034807320ac3e98325064e0d241188039060a17dc03a80311d4e02543cc8ef08073096c1bd9185004617743118349046208a4003803900f6244c0678920807b002c2b3800705f600c49a24037a4020062002c0210032002c2b38007000a01ac028825b06f60c9c19281dd114a2b2c56c8acf006e2b5402a82490046051c12040378032001416382310452096c028802109ea26e402d844d149d001601b8043000a002c18f8021000e025c01e88291fda4c7c4b7404380320cbc01b403d80320cbc2b38021000e010201bc00b259600641a482170042159c0058037064a2b64567808f1b2213d441580590cde262c0688030806f07740054021803200f41a48217024a00dc34e802100160df41a4800706ee0c14045403d806e0064005831f064a01ac01e80b315d24054573403d8e1201ac1a4803d03f63ae499d403d80d6001c0ee82b906624b1201bc00b0ace001c01b803d00860bec192859f15b1010e2b38019007a01ac010800b000e1a841a486c1042e20ac3c782fb064a491c06c887f134100f600385670032049417d40378ace02d2010c00b0ace4b4400c80070042049416a402180d63ae40108007006e350c16a403780320974212402180d600642b3865102060d242fb825d1fad0066005801324de006449a80190016008400c80370ace004c005864d064a037458f84f5007a364c41587d31c82008c0b28af5118a2cba01bc0190016004c06880d9064a265c018c0750a1a3eca010c013003a193200cc00b002649aa005c0070026006451f80210032001c16a89130daa00c4521862300160fec02682891a9a0dec1c7804b07720334830400b800e00640188a4305aa008401784f520c220c438e800712260ae43118595008617dc9008d4d25ba02141c7800b252100c600c8021004b001c04382b8804300642b38282803300dc00c8125003214fc0038567006e009449586d50ba20fec010887f107500660038567004a2e4c01b80190082001c01784f512560cbc5ae86a10d8620ac41987d30eaa00c401180b9230900c6003802f09ea04544628b82804b001c02b84d5006e001c02b801900ba0274311859500861b44012819707660cac018809300ee280a012c6230049027600380dd09a901760038019013a049401b4057806e015c0038019024a027202bc037000e006401780a9004613d483088291fda48dc98f805714864804529805c81531a7427a906110523fb431c88330eaa20ac3f187d300263fec61d9185118a4c7c15e405d800e00bc02e841101ba061c0be84f520c220a47f68db107610176003802f09ea092201bc567000e00640098179006e24d401784f520c220cc3aa805d118a2de202ec4f50a8a0174011906110523fb4003931f0f02290a02ec4f520c220cc3aa882b0fc61f4c02e409f800e004c457409d810e290a02ecffb093a034402e409b90523fb441692d505ae452a04cc62502ee06740cb409794864b1419280dd15cd022e28c81fd00ea08c44ff808a810b178c31a90b3074d012e0fe85190105004e0098121000e021402588ff18a5012e003808502420014415804b0026159c5a2880721b64d54138896518a5012e0098085000e2cf40258c52810b025c18f809902420bcc0098567010a2bb40438ae68133025c09080130096026418f82d315c902662b38013246e0c7c57640978242001c2b38013158a48dc55e808705a6290a009c1210ace004c19280970136001c04c8a430c5e18b45df88ff1255026e192809e812f0c9435e809d02424e2c002408f8d3a1a8456c408d9662) (q (ReplayFast.packedGroup 5 0x14d400c84870046159c00a80130056008406e8067001600e42a28099017a000200cc0190026008c2b3801501ba019c00586a50056008401680370a8a000400f81631c121d4c3f188470fde1bb490b856f0c56013425d8200805b008c2b38015002600ac0108019005a000c00f803b0066270201dce49062e0dec049403383ee0374011801f0b2a00ac00c84f3097646f42dc838f010500b600c8013005600841bf8e49003e00ac4e080dd0ace006400a8d8f0976013411d817a804700ac0098eb3006e037401c8623000600841bf86e7093a006472489c103ee424c0b18e090fca1f9c3ea874905fe05ac21f401381ba004c311800300560084759803706fe016401c805d00ce002c0288057004600541fe861108720c6c53b87be805703740159153000500ae54e8039003e00ac0268d8f0ace0052015c06b01b9009e0078001011a00ac014856701ba019c0078013093a0c9400f80150072002c04486a5008a0c140fb82a10656176c013808f0c56013442087e30e823462015c085001d00a62a28001001e159c043800f00f6003c046801300520372007c00701ba004c2b3800d004a003c0408545000200a60b181751c121d4c4239217023a0132009c05d00d1003e0038025093a00bc2b3800d010200d424480dd00ce00ac352800f062e23140ef804d0fda0ff42cd8fed1b75003e06e8007010200bc01a8489004a159c00684f3239a01d418281f717ba1a040018d8f009a17c42cd8007005e009427991cd1cd60f0c829864b0931002604585c3005a0024027804a8013022c32f8817102a1f4c7f68b8d0dde004a000c56724ce037405d86d500c211f400781b3227e424c037824b00c60c6403687a900020024329400180de000433f814e800301143fe87a900de0134052802900be184c1df8001007602b414f4029814200a403e836b0065018e2b38070801f1b54031847d01ba0d5418c868d0979000679c8001001e17348888f2e80c3159c06e8061227e06d4034807706760244075819680e31a3c00483b280d31b54032805901ba01c40348023090a0a9a038c05901ba016c05d8061227e01c4332406183de029a02dc05b00c2008a049d0410099023e82d8014811b0c94010408b80f60202043c325002902161928018807f001c01f407b864a007a03bc51b0ad1008e298802280d3108401140618846008a02ec17d0045016e25a802280b314e40114051895e008a013c6a3004d01260f78048809f18d417240098b42028a002c07f008601440178009001a013c01a800500ba000a027c0510086018401f40098c921ac40044005800a01442cd828b00fe010c033802b007e) (ReplayFast.packedGroup 4 0x41440038043007e000449a80dc8003000c31186d500ca001400a8000800b4c74001c53500062a7400c4003800a06c400083250a6a00142a18009000e0074001802f006a02042448567001a296c563804c800b001c004853500060044010800b001e004c01a8081004a1b9c00280d1269a058c822805c800b00bc24484cb14c21f5c0268749000a10fa008c007001214d406e8001002e076c0f78567030a01341928013005e00d4040800d0022014a00bc535001201cc00b8007008a007c00d823d09e60084004800b0a6a001c007802f006a020401286e709120d3c0dc805d00fe4d5c8c2401b8a6a002400b801f00e6006c00380450006000406880471bd2128c0108023043a0154020800f002600bc01284891c7a0d1402e40239eaa3a4c09b8f248043000400183250079007e00e896b212e009a004c00901e200c2004c53520ae00040048015864a003a004c01f096214d406e85a120ae00640fb801506020c1400380030daa1b7c373804906ba0244053909706560c5418981b9083e118c03c805f01a218ac026869b0011007e29a905700320374329819706760eac05383bf17ce098412c830880333acc014401580ba016402d80bb227e194a009c02f239a0092005c3250003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35673 : (runProg 6 (evenMask 217) (s35673,get4 s35673 0) p35673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h88 h96 h100 h107 h111
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,Z4890,Z811,Z811⟩,⟨Z1874,(R Z5503 u120 120),Z1874,Z1874⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z259,(R Z4191 u86 86),Z259,Z259⟩,⟨(R (R Z1074 u69 69) u86 86),Z5020,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5778,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2956 121),Z6774,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z485,(R Z4359 u120 120),Z485,Z485⟩,⟨(R u84 Z1434 84),(R Z5269 u86 86),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2267 u36 36) u43 43),Z5968,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u126 Z3293 126),(R Z7097 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z644,Z4746,Z644,Z644⟩,⟨Z1732,Z5371,Z1732,Z1732⟩,⟨Z2498,Z6216,Z2498,Z2498⟩,⟨Z3519,Z7478,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R Z4927 u86 86),Z884,Z884⟩,⟨Z1911,Z5566,Z1911,Z1911⟩,⟨Z2771,Z6584,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z327 71),(R Z4235 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),Z5049,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),Z5824,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),(R Z6842 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4566,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5293 u86 86),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6026,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3341,Z7201,Z3341,Z3341⟩⟩,⟨⟨Z679,(R Z4783 u86 86),Z679,Z679⟩,⟨(R u100 Z1754 100),Z5396,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2550 121),Z6288,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,(R Z7591 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z4947,Z943,Z943⟩,⟨Z1951,Z5710,Z1951,Z1951⟩,⟨Z2840,Z6652,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z418 65),Z4271,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5205 u86 86) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6900,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4658,Z561,Z561⟩,⟨(R u96 Z1586 96),(R Z5309 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2391 126),Z6104,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R Z7297 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),Z4811,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1797 100),(R Z5412 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2612,Z6350,Z2612,Z2612⟩,⟨Z3672,(R Z7749 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4975,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1975,(R Z5750 u120 120),Z1975,Z1975⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z6712,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z462,Z4306,Z462,Z462⟩,⟨Z1389,(R Z5228 u86 86),Z1389,Z1389⟩,⟨(R u111 (R u107 Z2221 107) 111),Z5858,(R u111 (R u107 Z2221 107) 111),(R u111 (R u107 Z2221 107) 111)⟩,⟨(R u126 Z3202 126),Z6944,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z598,(R Z4699 u120 120),Z598,Z598⟩,⟨(R u1 Z1663 1),Z5330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2441 111),Z6168,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3446,Z7429,Z3446,Z3446⟩⟩,⟨⟨Z776,Z4864,Z776,Z776⟩,⟨(R u100 Z1857 100),Z5469,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2668,Z6430,Z2668,Z2668⟩,⟨Z3733,Z7839,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4895 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z5534,Z1888,Z1888⟩,⟨(R Z2745 u61 61),(R Z6548 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z270,(R Z4210 u86 86),Z270,Z270⟩,⟨(R u30 Z1084 30),Z5037,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2044,Z5782,Z2044,Z2044⟩,⟨(R u121 Z2960 121),Z6784,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z489,Z4391,Z489,Z489⟩,⟨(R u96 Z1439 96),(R Z5273 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z5980,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7173,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R Z650 u69 69),(R Z4768 u86 86),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1738 u36 36),Z5376,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2512 57),Z6236,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R Z7491 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z894 84),(R Z4932 u86 86),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1920 u69 69),Z5573,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2821 u86 86) u120 120),Z6600,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4241 u86 86) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),(R Z5054 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z5828,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),(R Z6847 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4575,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5297 u86 86),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u111 Z2325 111),Z6040,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3355,(R Z7228 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z685,Z4791,Z685,Z685⟩,⟨Z1758,(R Z5400 u120 120),Z1758,Z1758⟩,⟨Z2576,Z6300,Z2576,Z2576⟩,⟨Z3641,(R Z7596 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3911,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z4951,Z958,Z958⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨Z2862,Z6660,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u94 94),(R Z5211 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5845,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3119,Z6908,Z3119,Z3119⟩⟩,⟨⟨(R Z571 u28 28),Z4670,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1605 u87 87),Z5313,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u111 (R u107 Z2428 107) 111),Z6116,(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,⟨Z3417,Z7305,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),Z4822,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1845 100),(R Z5416 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2623,Z6376,Z2623,Z2623⟩,⟨Z3689,(R Z7754 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4046,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5005,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u7 Z1984 7),(R Z5765 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),(R Z6738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,Z4311,Z470,Z470⟩,⟨Z1393,(R (R Z5232 u86 86) u120 120),Z1393,Z1393⟩,⟨(R u111 (R u107 Z2226 107) 111),Z5862,(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6993 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z615,Z4707,Z615,Z615⟩,⟨(R u65 Z1692 65),Z5335,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2451 111),Z6182,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3470,(R Z7447 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z783 u32 32),Z4876,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1861 100),Z5483,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u100 Z2695 100),Z6444,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4900,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,Z5546,Z1898,Z1898⟩,⟨Z2755,(R Z6556 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4215 u86 86),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1143 7),Z5041,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2055 u36 36),(R Z5786 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2964 121),Z6797,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,Z4403,Z493,Z493⟩,⟨Z1461,(R Z5285 u86 86),Z1461,Z1461⟩,⟨(R u100 Z2279 100),Z5994,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3321,Z7182,Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4774 u86 86),Z654,Z654⟩,⟨Z1743,Z5380,Z1743,Z1743⟩,⟨(R u57 Z2525 57),(R Z6256 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3568,(R Z7526 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R Z4936 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,Z5577,Z1925,Z1925⟩,⟨Z2828,Z6630,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),(R Z4247 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R Z5194 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5832 u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3055 121),Z6886,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z547,Z4622,Z547,Z547⟩,⟨Z1571,(R Z5301 u86 86),Z1571,Z1571⟩,⟨Z2346,Z6056,Z2346,Z2346⟩,⟨Z3373,(R Z7251 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z699 u94 94),Z4795,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1788 u36 36),Z5404,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6316,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,(R Z7733 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z4960,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1962,(R Z5740 u120 120),Z1962,Z1962⟩,⟨(R (R Z2873 u87 87) u120 120),Z6682,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨(R Z1362 u28 28),(R Z5216 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2183,(R Z5850 u120 120),Z2183,Z2183⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6917,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z577,(R Z4682 u120 120),Z577,Z577⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5320,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R u111 (R u107 Z2432 107) 111),(R Z6132 u28 28),(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,⟨Z3425,Z7379,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4852,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1849 100),Z5425,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2660,Z6400,Z2660,Z2660⟩,⟨Z3707,(R Z7762 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4058,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z5011,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5770,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6754 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z477,Z4330,Z477,Z477⟩,⟨Z1424,(R Z5260 u86 86),Z1424,Z1424⟩,⟨(R u107 Z2239 107),(R Z5867 u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6999 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z623,(R Z4734 u86 86),Z623,Z623⟩,⟨(R u65 Z1700 65),Z5339,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6196 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3491,(R Z7452 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z788,Z4881,Z788,Z788⟩,⟨(R u100 Z1865 100),Z5488,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6460,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,(R Z4921 u86 86),Z871,Z871⟩,⟨Z1903,Z5561,Z1903,Z1903⟩,⟨Z2766,Z6574,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z305 7),(R Z4227 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5045,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5819,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4419,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1496 u94 94),(R (R Z5289 u86 86) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2286 100),Z6012,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩,⟨⟨(R u30 Z660 30),(R Z4779 u86 86),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1750 100),Z5392,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),Z6268,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R Z7568 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z4942,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5581 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2833,Z6640,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z392 1),Z4254,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5201 u86 86),Z1288,Z1288⟩,⟨Z2136,(R Z5836 u120 120),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6892,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,Z4642,Z553,Z553⟩,⟨(R u96 Z1580 96),(R Z5305 u86 86),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u126 Z2384 126),Z6080,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,(R Z7256 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z704 u94 94),Z4803,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1792 100),Z5408,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2607,Z6332,Z2607,Z2607⟩,⟨Z3663,(R Z7739 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4971,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1971,(R Z5744 u120 120),Z1971,Z1971⟩,⟨(R Z2877 u87 87),Z6694,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z456,Z4299,Z456,Z456⟩,⟨(R Z1366 u28 28),(R Z5221 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2188,(R Z5854 u120 120),Z2188,Z2188⟩,⟨(R u126 Z3197 126),Z6937,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z594,Z4691,Z594,Z594⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5324 u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u111 Z2437 111),Z6144,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3437,Z7414,Z3437,Z3437⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4860,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1853 100),Z5430,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2664,Z6416,Z2664,Z2664⟩,⟨Z3713,Z7817,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,Z5016,Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z5774,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6765,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z481,Z4350,Z481,Z481⟩,⟨(R u84 Z1428 84),(R Z5264 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2258,(R Z5872 u120 120),Z2258,Z2258⟩,⟨(R u111 Z3256 111),Z7049,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z631,Z4741,Z631,Z631⟩,⟨Z1706,Z5367,Z1706,Z1706⟩,⟨(R u111 Z2485 111),Z6206,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3501,Z7459,Z3501,Z3501⟩⟩,⟨⟨Z797,(R Z4886 u120 120),Z797,Z797⟩,⟨(R u100 Z1869 100),Z5498,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6476,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4891 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z5504,Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z267,(R Z4195 u86 86),Z267,Z267⟩,⟨(R (R Z1075 u69 69) u87 87),Z5029,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u71 Z2022 71),Z5779,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6779,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,Z4362,Z486,Z486⟩,⟨(R u84 Z1435 84),(R Z5270 u86 86),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2269 107),Z5970,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7132 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4748 u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1734 u36 36),Z5372,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2506,Z6220,Z2506,Z2506⟩,⟨Z3521,Z7481,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z4929 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1914,Z5568,Z1914,Z1914⟩,⟨(R u126 Z2803 126),Z6588,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4237 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1251 57),(R Z5051 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),(R Z5825 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3029 57),(R Z6843 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z525,Z4570,Z525,Z525⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5294 u86 86),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6028,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3351,(R Z7205 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z680,Z4785,Z680,Z680⟩,⟨Z1755,Z5397,Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z6292,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7592 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),Z4948,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1952,(R Z5714 u120 120),Z1952,Z1952⟩,⟨Z2842,Z6654,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z421 65),Z4274,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R Z5206 u86 86),Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),Z5842,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6902,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4662 u120 120),Z564,Z564⟩,⟨(R u96 Z1589 96),(R (R Z5310 u86 86) u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u126 Z2393 126),Z6108,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4816,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5413,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2613,Z6356,Z2613,Z2613⟩,⟨Z3674,(R Z7750 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1011 84),(R Z4976 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1976,Z5752,Z1976,Z1976⟩,⟨(R (R (R Z2904 u24 24) u54 54) u64 64),Z6713,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R (R Z2904 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z465,Z4307,Z465,Z465⟩,⟨Z1390,(R Z5229 u86 86),Z1390,Z1390⟩,⟨(R u111 (R u107 Z2222 107) 111),Z5859,(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,⟨(R u126 Z3204 126),Z6945,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5332,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2443 111),Z6172,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3447,(R Z7444 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z779 u32 32),(R Z4865 u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1858 100),Z5471,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2671,Z6432,Z2671,Z2671⟩,⟨Z3735,Z7842,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4896,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5538,Z1893,Z1893⟩,⟨Z2749,(R Z6550 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z291,(R Z4211 u86 86),Z291,Z291⟩,⟨(R u30 Z1093 30),Z5038,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2050,(R Z5783 u120 120),Z2050,Z2050⟩,⟨(R u121 Z2961 121),Z6789,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z490,Z4398,Z490,Z490⟩,⟨Z1447,(R (R Z5274 u86 86) u120 120),Z1447,Z1447⟩,⟨(R u107 (R u100 Z2276 100) 107),Z5984,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3317,Z7175,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u69 69),(R Z4769 u86 86),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z1739 100),Z5377,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2515 57),Z6240,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z7502 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z899,(R Z4933 u86 86),Z899,Z899⟩,⟨(R Z1921 u69 69),(R Z5574 u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2825,Z6604,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4242 u86 86) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R Z5055 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z5829 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6851,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4578 u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,(R Z5298 u86 86),Z1553,Z1553⟩,⟨(R u111 Z2332 111),Z6044,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3357,(R Z7248 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z689,Z4792,Z689,Z689⟩,⟨Z1763,Z5401,Z1763,Z1763⟩,⟨(R (R Z2581 u54 54) u58 58),Z6304,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3642,(R Z7643 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),Z4952,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1959,(R Z5735 u120 120),Z1959,Z1959⟩,⟨Z2863,Z6668,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z430 65),Z4287,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1340 u94 94),(R Z5212 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5846,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3120,Z6910,Z3120,Z3120⟩⟩,⟨⟨Z573,Z4674,Z573,Z573⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5316,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u111 Z2429 111),Z6120,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3420,(R Z7310 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z736 71),(R Z4823 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1846 100),Z5417,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2626,Z6394,Z2626,Z2626⟩,⟨Z3690,(R Z7755 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4054 u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5007,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6744,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4313,Z472,Z472⟩,⟨(R u96 Z1421 96),(R Z5233 u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u111 (R u107 Z2228 107) 111),(R Z5863 u120 120),(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3211,(R Z6995 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4714,Z618,Z618⟩,⟨(R u65 Z1694 65),Z5336,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3471,(R Z7448 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z784 u32 32),Z4877,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1862 100),Z5484,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u84 Z2696 84),Z6446,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4901 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z5548 u120 120),Z1899,Z1899⟩,⟨Z2758,(R Z6562 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z4222 u86 86),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1145 7),Z5042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2057 100),(R Z5787 u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6798,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z496,Z4406,Z496,Z496⟩,⟨Z1485,(R Z5286 u86 86),Z1485,Z1485⟩,⟨(R u100 Z2282 100),Z5996,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3322,Z7189,Z3322,Z3322⟩⟩,⟨⟨(R u30 Z655 30),(R Z4776 u86 86),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1744,Z5381,Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7527 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z4937,Z910,Z910⟩,⟨Z1928,(R Z5578 u120 120),Z1928,Z1928⟩,⟨Z2829,Z6632,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z343 7),(R Z4249 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R Z5197 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5833,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6887,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z548,Z4630,Z548,Z548⟩,⟨Z1572,(R Z5302 u86 86),Z1572,Z1572⟩,⟨(R u126 Z2377 126),(R Z6064 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z701 u94 94),(R Z4796 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5405 u120 120),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6320,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3649,(R Z7734 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,⟨(R u84 Z1000 84),(R Z4963 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1963,Z5741,Z1963,Z1963⟩,⟨(R (R Z2874 u87 87) u120 120),Z6684,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z450,Z4295,Z450,Z450⟩,⟨(R Z1363 u28 28),(R Z5218 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2185,(R Z5851 u120 120),Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6933,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z579,(R Z4683 u120 120),Z579,Z579⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5321,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u111 (R u107 Z2433 107) 111),Z6134,(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,⟨Z3427,(R Z7401 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4853,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1850 100),Z5426,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2661,Z6404,Z2661,Z2661⟩,⟨Z3708,(R Z7764 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4059,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1044,Z5013,Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R Z5771 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6759,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z478,Z4339,Z478,Z478⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5261 u86 86),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7018,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4735,Z625,Z625⟩,⟨(R u65 Z1701 65),Z5363,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6198,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3495,Z7454,Z3495,Z3495⟩⟩,⟨⟨(R u96 Z790 96),Z4883,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1866 100),Z5494,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u100 Z2706 100),Z6464,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R Z4922 u86 86),Z873,Z873⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨Z2767,Z6576,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z306 7),(R Z4230 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,Z5046,Z1235,Z1235⟩,⟨Z2083,(R Z5820 u120 120),Z2083,Z2083⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z517 u43 43),Z4535,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1497 u94 94),(R Z5290 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨Z3328,Z7196,Z3328,Z3328⟩⟩,⟨⟨Z663,(R Z4780 u86 86),Z663,Z663⟩,⟨(R u100 Z1751 100),Z5393,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),Z6270,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4944,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5582,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2836,Z6646,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4255,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1294 30),(R Z5202 u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2138,Z5837,Z2138,Z2138⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6894,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z555,Z4650,Z555,Z555⟩,⟨(R u96 Z1582 96),(R Z5306 u86 86),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u126 Z2386 126),Z6084,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z7259,Z3385,Z3385⟩⟩,⟨⟨Z705,Z4806,Z705,Z705⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5409 u120 120),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2608,Z6336,Z2608,Z2608⟩,⟨Z3665,(R Z7742 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4026,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z4972,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨Z2884,Z6698,Z2884,Z2884⟩⟩,⟨⟨Z459,(R Z4301 u120 120),Z459,Z459⟩,⟨Z1373,(R Z5224 u86 86),Z1373,Z1373⟩,⟨(R u111 (R u107 Z2216 107) 111),Z5855,(R u111 (R u107 Z2216 107) 111),(R u111 (R u107 Z2216 107) 111)⟩,⟨(R u126 Z3198 126),Z6939,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z595,Z4694,Z595,Z595⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5325,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u111 (R u107 Z2438 107) 111),Z6148,(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,⟨Z3441,Z7418,Z3441,Z3441⟩⟩,⟨⟨Z758,Z4861,Z758,Z758⟩,⟨(R u100 Z1854 100),Z5459,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩,⟨Z3725,Z7822,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z5017,(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R u71 Z2016 71),Z5775,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6766,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z482,Z4354,Z482,Z482⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z5265 u86 86) u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2261,Z5958,Z2261,Z2261⟩,⟨(R u111 Z3257 111),(R Z7058 u28 28),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z632,Z4743,Z632,Z632⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨(R u111 Z2487 111),Z6208,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3503,Z7460,Z3503,Z3503⟩⟩,⟨⟨(R u96 Z800 96),Z4887,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1870 100),Z5499,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2719,Z6480,Z2719,Z2719⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4892,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,Z5505,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6542 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4199 u86 86),Z268,Z268⟩,⟨(R u30 Z1081 30),Z5031,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5780 u120 120),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2958 121),Z6780,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z487,Z4367,Z487,Z487⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5271 u86 86),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z5972,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R u126 Z3302 126),(R Z7133 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4749,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1735 u36 36),Z5374,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2507,Z6226,Z2507,Z2507⟩,⟨Z3522,Z7482,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z4930 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1918,(R Z5569 u120 120),Z1918,Z1918⟩,⟨(R u126 Z2806 126),Z6594,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4238 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),Z5052,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),Z5826,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3031 57),(R Z6844 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4571,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5295 u86 86) u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6032,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3352,Z7207,Z3352,Z3352⟩⟩,⟨⟨Z682,Z4788,Z682,Z682⟩,⟨Z1756,Z5398,Z1756,Z1756⟩,⟨Z2556,Z6296,Z2556,Z2556⟩,⟨Z3635,(R Z7593 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z4949 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1953,Z5715,Z1953,Z1953⟩,⟨Z2843,Z6656,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z422 65),Z4275,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1336 u94 94),(R Z5207 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5843,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6904,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4663 u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1591,(R (R Z5311 u86 86) u120 120),Z1591,Z1591⟩,⟨(R u126 Z2394 126),Z6110,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z7301,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4819,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),Z5414,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2619,(R Z6362 u28 28),Z2619,Z2619⟩,⟨Z3675,(R Z7752 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4039 u120 120),Z141,Z141⟩,⟨(R u84 Z1012 84),Z4977,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1977,Z5762,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6731,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,Z4309,Z467,Z467⟩,⟨Z1391,(R Z5230 u86 86),Z1391,Z1391⟩,⟨(R u107 Z2224 107),(R Z5860 u120 120),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z606,Z4703,Z606,Z606⟩,⟨(R u1 Z1672 1),Z5333,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 (R u107 Z2444 107) 111),Z6174,(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩,⟨Z3458,(R Z7445 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z780,Z4866,Z780,Z780⟩,⟨(R u100 Z1859 100),Z5472,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2677,Z6436,Z2677,Z2677⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4897,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5539 u120 120),Z1894,Z1894⟩,⟨Z2751,(R Z6552 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R Z4213 u86 86),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R (R Z1099 u24 24) u54 54),(R Z5039 u120 120),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R Z2052 u36 36),Z5784,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2962 121),Z6793,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z491,Z4399,Z491,Z491⟩,⟨(R u30 Z1450 30),(R Z5275 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z5990 u28 28),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3318,(R Z7178 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4770 u86 86),Z652,Z652⟩,⟨(R u100 Z1740 100),Z5378,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2516 57),Z6244,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3533,(R Z7522 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R (R Z4934 u86 86) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1923 u69 69),Z5575,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2826,Z6622,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4243 u86 86) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),Z5056,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z5830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6883,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z540,(R Z4579 u120 120),Z540,Z540⟩,⟨Z1564,(R Z5299 u86 86),Z1564,Z1564⟩,⟨(R u111 Z2334 111),Z6048,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3359,(R Z7249 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z691,Z4793,Z691,Z691⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6312 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3644,(R Z7645 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4956,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1960,Z5736,Z1960,Z1960⟩,⟨Z2865,Z6670,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z431 65),Z4290,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5214 u86 86),Z1341,Z1341⟩,⟨Z2171,Z5848,Z2171,Z2171⟩,⟨Z3123,Z6915,Z3123,Z3123⟩⟩,⟨⟨Z574,Z4675,Z574,Z574⟩,⟨(R u96 Z1638 96),Z5317,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2430 111),Z6124,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3422,(R Z7322 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4824,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1847 100),Z5420,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2632,Z6396,Z2632,Z2632⟩,⟨Z3691,(R Z7758 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4055 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),Z5008,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1990 7),Z5768,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6749,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4315,Z473,Z473⟩,⟨(R u84 Z1422 84),(R Z5234 u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u111 (R u107 Z2232 107) 111),Z5864,(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6996 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4722 u120 120),Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z5337 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6188,Z2472,Z2472⟩,⟨Z3472,(R Z7449 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z785,Z4879,Z785,Z785⟩,⟨(R u100 Z1863 100),(R Z5485 u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2700 100),Z6448,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z4902 u120 120),Z859,Z859⟩,⟨Z1900,Z5550,Z1900,Z1900⟩,⟨Z2761,(R Z6566 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z4223 u86 86),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u7 Z1146 7),Z5043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2061 100),Z5788,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z499,Z4407,Z499,Z499⟩,⟨Z1487,(R Z5287 u86 86),Z1487,Z1487⟩,⟨(R u100 Z2283 100),Z6004,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3323,(R Z7192 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4777 u86 86),Z657,Z657⟩,⟨Z1746,Z5390,Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z6264,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7529 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u86 86),Z4938,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1931,Z5579,Z1931,Z1931⟩,⟨Z2830,Z6634,Z2830,Z2830⟩⟩,⟨⟨Z387,(R Z4250 u86 86),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5198 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6888,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z550,Z4631,Z550,Z550⟩,⟨(R Z1574 u32 32),(R Z5303 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2380 126),Z6068,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7253 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z702 u94 94),Z4797,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5406,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2602,Z6324,Z2602,Z2602⟩,⟨Z3651,(R Z7736 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3994,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4965,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R (R Z2875 u87 87) u120 120),Z6686,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩⟩,⟨⟨Z452,Z4297,Z452,Z452⟩,⟨(R Z1364 u28 28),(R (R Z5219 u86 86) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2186,Z5852,Z2186,Z2186⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6934,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z583,Z4686,Z583,Z583⟩,⟨(R u96 Z1642 96),Z5322,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u111 (R u107 Z2434 107) 111),Z6136,(R u111 (R u107 Z2434 107) 111),(R u111 (R u107 Z2434 107) 111)⟩,⟨Z3428,Z7403,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4854,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1851 100),Z5427,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2662,(R Z6410 u28 28),Z2662,Z2662⟩,⟨Z3710,(R Z7765 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4063,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1047,Z5014,Z1047,Z1047⟩,⟨(R u71 Z2010 71),Z5772,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),Z6760,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z479,Z4346,Z479,Z479⟩,⟨(R u96 Z1426 96),(R Z5262 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2254,(R Z5869 u120 120),Z2254,Z2254⟩,⟨(R u111 Z3245 111),Z7038,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z628,Z4736,Z628,Z628⟩,⟨(R u65 Z1703 65),Z5365,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6200,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3498,Z7455,Z3498,Z3498⟩⟩,⟨⟨(R u96 Z794 96),Z4884,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1867 100),(R Z5496 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u84 Z2707 84),Z6468,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z4923 u86 86),Z882,Z882⟩,⟨Z1908,(R Z5563 u120 120),Z1908,Z1908⟩,⟨Z2769,Z6578,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z314 7),(R Z4231 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z5047,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),(R Z6840 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4546,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u94 94),(R Z5291 u86 86),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6022,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4781 u86 86) u120 120),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1752 100),(R Z5394 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z6272,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),Z4945,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5583,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2838,Z6648,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),Z4258,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1296,(R Z5203 u86 86),Z1296,Z1296⟩,⟨Z2140,Z5838,Z2140,Z2140⟩,⟨Z3071,Z6896,Z3071,Z3071⟩⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨(R u96 Z1583 96),(R (R Z5307 u86 86) u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z7260,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4807,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1794 100),Z5410,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2610,Z6342,Z2610,Z2610⟩,⟨Z3670,(R Z7743 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4030,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4973,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1973,(R Z5747 u120 120),Z1973,Z1973⟩,⟨(R (R Z2899 u54 54) u64 64),Z6700,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z460,(R Z4302 u120 120),Z460,Z460⟩,⟨Z1384,(R Z5225 u86 86),Z1384,Z1384⟩,⟨(R u107 Z2219 107),Z5856,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3200 126),Z6940,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z596,Z4695,Z596,Z596⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5326,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u111 (R u107 Z2439 107) 111),Z6162,(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩,⟨Z3443,Z7422,Z3443,Z3443⟩⟩,⟨⟨Z765,Z4862,Z765,Z765⟩,⟨(R u100 Z1855 100),Z5466,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2666,Z6424,Z2666,Z2666⟩,⟨Z3727,Z7832,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R Z5018 u120 120),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5776 u120 120),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2954 121),(R Z6769 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z483,Z4355,Z483,Z483⟩,⟨(R u96 Z1432 96),(R Z5266 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2264 u36 36) u43 43),Z5962,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3259,(R Z7072 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z635,Z4744,Z635,Z635⟩,⟨Z1720,Z5369,Z1720,Z1720⟩,⟨(R u111 Z2488 111),Z6210,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3505,Z7469,Z3505,Z3505⟩⟩,⟨⟨(R u96 Z803 96),Z4888,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,(R Z5500 u120 120),Z1871,Z1871⟩,⟨Z2731,Z6488,Z2731,Z2731⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4893,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5507 u120 120),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6544 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4209 u86 86),Z269,Z269⟩,⟨Z1082,Z5036,Z1082,Z1082⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R Z6783 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z488,Z4390,Z488,Z488⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5272 u86 86),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u107 Z2272 107),Z5978,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7169,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4750,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1736 u36 36),Z5375,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2509 57),Z6232,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7488,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z4931 u86 86),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1919 u69 69),Z5572,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2815 126),Z6596,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R Z4239 u86 86),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,⟨(R u121 Z1268 121),Z5053,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5827,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6846 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4573,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5296 u86 86),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u111 Z2323 111),Z6036,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z683,Z4789,Z683,Z683⟩,⟨Z1757,Z5399,Z1757,Z1757⟩,⟨Z2560,Z6298,Z2560,Z2560⟩,⟨Z3637,(R Z7595 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z4950,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,(R Z5729 u120 120),Z1954,Z1954⟩,⟨Z2848,Z6658,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),Z4283,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u94 94),(R Z5208 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2160 u58 58),(R Z5844 u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3118,(R Z6907 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R Z570 u28 28),Z4666,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1592,(R Z5312 u86 86),Z1592,Z1592⟩,⟨Z2396,Z6112,Z2396,Z2396⟩,⟨Z3415,Z7302,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z722 7),Z4821,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1808 107),(R Z5415 u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2620,Z6368,Z2620,Z2620⟩,⟨Z3677,(R Z7753 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4042,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4978,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u7 Z1981 7),Z5764,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6733,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z469,Z4310,Z469,Z469⟩,⟨Z1392,(R Z5231 u86 86),Z1392,Z1392⟩,⟨(R u107 Z2225 107),(R Z5861 u120 120),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z609,Z4706,Z609,Z609⟩,⟨(R u65 Z1689 65),Z5334,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u107 Z2446 107) 111),Z6176,(R u111 (R u107 Z2446 107) 111),(R u111 (R u107 Z2446 107) 111)⟩,⟨Z3469,(R Z7446 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z781 u32 32),Z4867,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u100 Z1860 100),Z5482,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6442,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4899,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5544,Z1897,Z1897⟩,⟨Z2752,(R Z6554 u28 28),Z2752,Z2752⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4214 u86 86),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2053 u36 36),Z5785,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z492,Z4402,Z492,Z492⟩,⟨(R u30 Z1455 30),(R Z5276 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u107 Z2278 107),(R Z5992 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3319,Z7179,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4773 u86 86),Z653,Z653⟩,⟨(R u100 Z1741 100),(R Z5379 u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2518 57),Z6248,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,(R Z7524 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R Z4935 u86 86),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,Z5576,Z1924,Z1924⟩,⟨Z2827,Z6628,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z339 7),(R Z4246 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5193 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5831,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3048 121),Z6884,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4582,Z546,Z546⟩,⟨Z1566,(R (R Z5300 u86 86) u120 120),Z1566,Z1566⟩,⟨(R u111 Z2336 111),Z6052,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3372,(R Z7250 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z693,Z4794,Z693,Z693⟩,⟨(R (R Z1787 u36 36) u43 43),Z5403,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2584 u58 58),Z6314,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3645,Z7687,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z998 84),Z4959,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1961,Z5738,Z1961,Z1961⟩,⟨Z2868,Z6672,Z2868,Z2868⟩⟩,⟨⟨Z436,Z4291,Z436,Z436⟩,⟨Z1358,(R Z5215 u86 86),Z1358,Z1358⟩,⟨Z2177,Z5849,Z2177,Z2177⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6916,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z575,Z4679,Z575,Z575⟩,⟨(R u96 Z1639 96),Z5319,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u111 Z2431 111),(R Z6130 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3424,(R Z7333 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4849,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1848 100),Z5423,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z6398,Z2658,Z2658⟩,⟨Z3696,(R Z7759 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4057,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1020 84),(R Z5009 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6750,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z4326,Z476,Z476⟩,⟨Z1423,(R Z5258 u86 86),Z1423,Z1423⟩,⟨(R u111 (R u107 Z2233 107) 111),(R Z5866 u120 120),(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6997 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4730,Z621,Z621⟩,⟨(R u65 Z1698 65),Z5338,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6194 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3475,(R Z7451 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u96 Z787 96),(R Z4880 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1864 100),Z5487,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u84 Z2701 84),(R Z6456 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z4903,Z864,Z864⟩,⟨Z1902,Z5560,Z1902,Z1902⟩,⟨Z2764,(R Z6568 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),(R Z4226 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5044 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2067 100),Z5817,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6813,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4414,Z514,Z514⟩,⟨(R Z1495 u94 94),(R Z5288 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2285 100),Z6008,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3325,Z7193,Z3325,Z3325⟩⟩,⟨⟨(R u30 Z658 30),(R Z4778 u86 86),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1749 100),Z5391,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),Z6266,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7566,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z4941,Z917,Z917⟩,⟨Z1937,Z5580,Z1937,Z1937⟩,⟨Z2831,Z6636,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z389 1),(R Z4251 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,(R Z5200 u86 86),Z1282,Z1282⟩,⟨(R u121 Z2128 121),(R Z5835 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z551,(R Z4638 u120 120),Z551,Z551⟩,⟨(R Z1577 u32 32),(R (R Z5304 u86 86) u120 120),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2382 126),Z6076,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7255 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),Z4798,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1791 u43 43),Z5407,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2605,Z6328,Z2605,Z2605⟩,⟨Z3661,(R Z7737 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4969,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1969,Z5743,Z1969,Z1969⟩,⟨(R (R Z2876 u87 87) u120 120),Z6688,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩⟩,⟨⟨Z453,Z4298,Z453,Z453⟩,⟨(R Z1365 u28 28),(R Z5220 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2187,Z5853,Z2187,Z2187⟩,⟨(R u126 Z3195 126),(R Z6936 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z593,Z4690,Z593,Z593⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5323,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u111 Z2435 111),Z6140,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4857,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1852 100),(R Z5428 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2663,(R Z6412 u28 28),Z2663,Z2663⟩,⟨Z3712,(R Z7768 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4082,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,Z5015,Z1049,Z1049⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5773,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2951 121),Z6764,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z480,Z4347,Z480,Z480⟩,⟨(R u96 Z1427 96),(R Z5263 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2255,Z5871,Z2255,Z2255⟩,⟨(R u111 Z3247 111),(R Z7043 u28 28),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z629,Z4737,Z629,Z629⟩,⟨(R u65 Z1704 65),Z5366,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2482 111),Z6204,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3500,Z7456,Z3500,Z3500⟩⟩,⟨⟨(R u96 Z796 96),Z4885,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1868 100),Z5497,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6472,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z4926 u86 86),Z883,Z883⟩,⟨Z1909,Z5565,Z1909,Z1909⟩,⟨Z2770,Z6580,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z317 7),(R Z4234 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5048 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z5823,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,Z4562,Z522,Z522⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5292 u86 86),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6024,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3337,Z7198,Z3337,Z3337⟩⟩,⟨⟨(R Z674 u46 46),(R Z4782 u86 86),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1753 100),Z5395,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),Z6276,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z4946,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5584 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2839,Z6650,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z415 65),Z4259,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1305 30),(R Z5204 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2145,(R Z5840 u120 120),Z2145,Z2145⟩,⟨(R (R Z3092 u58 58) u64 64),Z6899,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z559,Z4655,Z559,Z559⟩,⟨(R u96 Z1585 96),(R Z5308 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2390 126),Z6102,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7294,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4808,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5411,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2611,Z6348,Z2611,Z2611⟩,⟨Z3671,(R Z7744 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4031,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4974,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1974,Z5748,Z1974,Z1974⟩,⟨(R (R (R Z2900 u24 24) u54 54) u64 64),Z6710,(R (R (R Z2900 u24 24) u54 54) u64 64),(R (R (R Z2900 u24 24) u54 54) u64 64)⟩⟩,⟨⟨Z461,(R Z4303 u120 120),Z461,Z461⟩,⟨Z1388,(R Z5227 u86 86),Z1388,Z1388⟩,⟨(R u111 (R u107 Z2220 107) 111),(R Z5857 u120 120),(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,⟨(R u126 Z3201 126),Z6941,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z597,(R Z4698 u120 120),Z597,Z597⟩,⟨Z1659,Z5329,Z1659,Z1659⟩,⟨(R u111 (R u107 Z2440 107) 111),Z6164,(R u111 (R u107 Z2440 107) 111),(R u111 (R u107 Z2440 107) 111)⟩,⟨Z3445,(R Z7424 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z771,Z4863,Z771,Z771⟩,⟨(R u100 Z1856 100),Z5467,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2667,Z6428,Z2667,Z2667⟩,⟨Z3729,Z7833,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z247,(R Z4190 u86 86),Z247,Z247⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z5019,(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6770,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R Z4358 u120 120),Z484,Z484⟩,⟨(R u96 Z1433 96),(R Z5267 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2266 u36 36) u43 43),Z5964,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u126 Z3291 126),Z7078,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z641,Z4745,Z641,Z641⟩,⟨Z1729,(R Z5370 u120 120),Z1729,Z1729⟩,⟨(R u111 Z2489 111),Z6212,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3506,Z7474,Z3506,Z3506⟩⟩,⟨⟨(R Z806 u72 72),Z4889,(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1873,Z5502,Z1873,Z1873⟩,⟨Z2735,Z6492,Z2735,Z2735⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35673 ok35673)
