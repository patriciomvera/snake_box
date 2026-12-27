import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28654 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457381) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 128654404042796) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 6494001586253917896712) (lf 13758980291) (lf 13758980291)) (lf 13282196226605860044840)) (node (node (lf 80999653353768227677749252) (lf 810742500255236140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470540) (lf 9150611980239078457396) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 6272586620770541846548) (lf 1728595) (lf 1728595)) (lf 132507192058031)) (node (node (lf 10403094675) (lf 8412490002516081475612) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 139652204838996) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570708) (lf 1071965570347876388) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 17114800375)) (node (node (lf 87971467575444) (lf 8412526037910170271784) (lf 87971467575444) (lf 87971467575444)) (node (lf 9371810785588751483038) (lf 9150593984532266614870) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15772475619) (lf 3227941))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 8412553066105004310580) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 6124985642184786214924) (lf 130305886871749) (lf 130305886871749)) (lf 1117024664621449384)) (node (node (lf 385041) (lf 1053941278180196404) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 891794094777729044) (lf 119311307415701) (lf 119311307415701)) (lf 62129856913489)) (node (node (lf 117110136283283) (lf 8412580074508629049372) (lf 117110136283283) (lf 117110136283283)) (node (lf 135251876954262) (lf 128658296356966) (lf 135251876954262) (lf 135251876954262)) (lf 696349) (lf 136905708437720)) (node (node (lf 10805829783) (lf 112161460944936) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 9150666053121420951658) (lf 5570601027) (lf 5570601027)) (lf 9003074085041039229124) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 117659824472116) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 7231799293808627335180) (lf 7449731147) (lf 7449731147)) (lf 1071986469458493610)) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 131954281152576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 765694402843934742) (lf 122610110881991) (lf 122610110881991)) (lf 132506789224625)) (node (node (lf 270359) (lf 8486421093999130017820) (lf 270359) (lf 270359)) (node (lf 1414164371814629418) (lf 9371900864724097204300) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 140202833862863) (lf 140204243271902)) (node (node (lf 87046201075363972919820304) (lf 8486457129393218813992) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 7674476113383164837896) (lf 125908377182403) (lf 125908377182403)) (lf 128108608643239) (lf 3473729))) (node (node (node (lf 92918464454789) (lf 1080949681804935196) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 8265096207105371308084) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192781) (lf 972854491231846412) (lf 62128917192781) (lf 62128917192781)) (lf 69826572574827)) (node (node (lf 9731940489) (lf 1117009265149542484) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607913) (lf 116561923440716) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777753) (lf 891800691847495712) (lf 1777753) (lf 1777753)) (lf 2023603)) (node (node (lf 10671595675) (lf 9150593952646429409308) (lf 10671595675) (lf 10671595675)) (node (lf 11732696719070832476190) (lf 9150548947436481200212) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 123710025179297) (lf 3162383)) (node (node (lf 2886000675) (lf 7822230229749414133804) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 7674521149379438624776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9076843046387410583718) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 7822338316140471222316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461699) (lf 8781397851398063046664) (lf 129206509461699) (lf 129206509461699)) (lf 136905372803303)) (node (node (lf 112710479126669) (lf 11543085067) (lf 112710479126669) (lf 112710479126669)) (node (lf 129754184654988) (lf 9371981916323250487348) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295916739) (lf 8781343814799604269076) (lf 14295916739) (lf 14295916739)) (lf 131407411994831)) (node (node (lf 12013723795) (lf 98966515908636) (lf 12013723795) (lf 12013723795)) (node (lf 16376045746) (lf 128657222615126) (lf 16376045746) (lf 16376045746)) (node (lf 14967005339) (lf 8560081975002093977638) (lf 14967005339) (lf 14967005339)) (lf 17114783975)) (node (node (lf 1302559) (lf 9371756729744811786280) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 9150612004428334268512) (lf 35738356162593) (lf 35738356162593)) (lf 15772442787) (lf 3227943))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 105565196386356) (lf 2751782921) (lf 2751782921)) (node (lf 1062963875027697860) (lf 7231790286609372577804) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1630363545429098570)) (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 9371864826031473524794) (lf 11745452199) (lf 11745452199)) (node (lf 1098995421161226388) (lf 7674611227969055965204) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1657386792662138960)) (node (node (lf 810733704834072708) (lf 116558702215196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532533) (lf 131957099724906) (lf 532533) (lf 532533)) (lf 53332690001951) (lf 1999084)) (node (node (lf 12819095707) (lf 126455112319016) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (lf 1099008067021611204) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289417) (lf 128654940913716) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027448523) (lf 6125012663782550487052) (lf 14027448523) (lf 14027448523)) (lf 15906726117)) (node (node (lf 1695903) (lf 15033524320) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 8412634137495366893632) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415255) (lf 6494019608349008805910) (lf 135804250415255) (lf 135804250415255)) (lf 1085498367650955440)) (node (node (lf 729111) (lf 9371864809538799108124) (lf 729111) (lf 729111)) (node (lf 105015911276699) (lf 8486511192379956658252) (lf 105015911276699) (lf 105015911276699)) (lf 14967038111) (lf 3227907)) (node (node (lf 106113677893777) (lf 8412724196293774934056) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 666607514057605128) (lf 125908377182341) (lf 125908377182341)) (lf 135805324288199) (lf 3227973))) (node (node (node (lf 92368171745412) (lf 810740300963545128) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913991695816810634) (lf 9150539922645040398388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 123709085573325) (lf 7969786150348663422988) (lf 123709085573325) (lf 123709085573325)) (lf 61030076833871)) (node (node (lf 10805715081) (lf 6346436651858344083484) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320616) (lf 126457528238156) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510288983) (lf 936839987327189028) (lf 6510288983) (lf 6510288983)) (lf 1108019663920054450)) (node (node (lf 12550627475) (lf 6641602578033813061672) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 8855446078252865290324) (lf 140200686117051) (lf 140200686117051)) (lf 123709958062240) (lf 3293455)) (node (node (lf 12013887651) (lf 8486313016404165951532) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 6125039683181291503624) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129454243941) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3342697) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 8265096202707324796972) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (lf 132506789388457)) (node (node (lf 112711552835717) (lf 864790093830291508) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 112162668904506) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 7231844334202947633172) (lf 14430134419) (lf 14430134419)) (lf 140203773452495)) (node (node (lf 7748434236364146507923) (lf 8412526031313100505116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 128657893703776) (lf 12013854871) (lf 12013854871)) (node (lf 14899888282) (lf 8781695107665167712298) (lf 14899888282) (lf 14899888282)) (lf 2023655)) (node (node (lf 6375612447) (lf 105564391079976) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 9372063005305799114848) (lf 106115624206496) (lf 106115624206496)) (lf 1603338648727339076) (lf 3162411))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 8265006135112823734324) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027648652) (lf 7969660049559096819724) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 130307900334283)) (node (node (lf 1187979) (lf 12886007872) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 9150593969139103825978) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 7674755343157132083220) (lf 52232775720983) (lf 52232775720983)) (lf 132507192107241)) (node (node (lf 954862087519248516) (lf 126454307012636) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 991285) (lf 139654083887216) (lf 991285) (lf 991285)) (lf 105785658228184424395685918) (lf 1720444884563640382)) (node (node (lf 14966841503) (lf 139649252048936) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 5460866824533992112136) (lf 15235342531) (lf 15235342531)) (lf 57731273252903) (lf 3522869))) (node (node (node (lf 188423) (lf 1105931) (lf 188423) (lf 188423)) (node (lf 127554691580040) (lf 7822338320538517733428) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893198023) (lf 720652908609404940) (lf 13893198023) (lf 13893198023)) (lf 16175177933)) (node (node (lf 3288473613) (lf 15704612970) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 9150539929242110165056) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 8781695096670051434518) (lf 122609976533143) (lf 122609976533143)) (lf 811059)) (node (node (lf 270345) (lf 8634031075386093895708) (lf 270345) (lf 270345)) (node (lf 104466155389082) (lf 9371954907919625748556) (lf 104466155389082) (lf 104466155389082)) (lf 140202699579551) (lf 3350935)) (node (node (lf 864779649745649808) (lf 8855464068462118993960) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276495052932) (lf 7453151213295266594824) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 127008828350631) (lf 3260743))) (node (node (node (lf 221195) (lf 11274616843) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 9371909858729212428340) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556881) (lf 5903633724897170210836) (lf 123709085556881) (lf 123709085556881)) (lf 110621361578709332299202606)) (node (node (lf 14027071633) (lf 7527028272577902870556) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827363070096) (lf 139651667968076) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8120901717) (lf 909820588183601188) (lf 8120901717) (lf 8120901717)) (lf 2007221)) (node (node (lf 18143888236557) (lf 8412490009113151242280) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 8634112170965712289876) (lf 140200686117039) (lf 140200686117039)) (lf 1859683) (lf 3293463)) (node (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 765686706262540296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454243881) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 5534689831825006821388) (lf 42336231399437) (lf 42336231399437)) (lf 9150666052579048063144)) (node (node (lf 7527046280383705464964) (lf 963869285632622644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 5704818709) (lf 765693303332306964) (lf 5704818709) (lf 5704818709)) (lf 9372026984762365821102)) (node (node (lf 5704687637) (lf 9371756723147742019612) (lf 5704687637) (lf 5704687637)) (node (lf 16577257623) (lf 126459138850916) (lf 16577257623) (lf 16577257623)) (node (lf 794709) (lf 8781695132953935151192) (lf 794709) (lf 794709)) (lf 1693419988264484952)) (node (node (lf 4228112407) (lf 8412580081105698816040) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 9372063007504822370404) (lf 12953452704) (lf 12953452704)) (lf 130307766132963) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9150449850652492824628) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 675616912335618060) (lf 6376005711) (lf 6376005711)) (lf 131407411765419)) (node (node (lf 1695889) (lf 1080969471201902599) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 123158187999296) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 720658406167543830) (lf 52232641372183) (lf 52232641372183)) (lf 132507192074417)) (node (node (lf 14429708439) (lf 139648446742556) (lf 14429708439) (lf 14429708439)) (node (lf 991273) (lf 8486457149184428113996) (lf 991273) (lf 991273)) (lf 17114603743) (lf 140204310388959)) (node (node (lf 53328528777233) (lf 8855355982071061905448) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 6272523563778688778248) (lf 55531042086981) (lf 55531042086981)) (lf 108203214782563847118798918) (lf 3244351))) (node (node (node (lf 1237127) (lf 918820095219302428) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 8855355988668131672116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 7453205258689818394636) (lf 16040714439) (lf 16040714439)) (lf 15906480301)) (node (node (lf 5435957257) (lf 17046757502) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 9150593972437638709312) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571222) (lf 7231844337501482516506) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007251)) (node (node (lf 1269787) (lf 8412724189696705167388) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 9150666036628746534988) (lf 69823350956091) (lf 69823350956091)) (lf 53332690018385) (lf 3227913)) (node (node (lf 1008911880453062800) (lf 9150666016837537234984) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027664488512300269574) (lf 8781316786604770230280) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 135805189808295) (lf 3195211))) (node (node (node (lf 1269899) (lf 1053934681110429736) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 9150593965840568942644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1008921229322190992) (lf 7969669061156398088212) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192090831)) (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (node (lf 136904298930391) (lf 909823886718533668) (lf 136904298930391) (lf 136904298930391)) (lf 8121147479)) (node (node (lf 88521223397517) (lf 98967321215016) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325179) (lf 8855491114249139077204) (lf 17114325179) (lf 17114325179)) (lf 15504023779) (lf 3277083)) (node (node (lf 55528894275589) (lf 117659287601196) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094859710474) (lf 936823494652755976) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 66527500738601) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 131952938975276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 7674593206973476683784) (lf 129206375243971) (lf 129206375243971)) (lf 132506789404901)) (node (node (lf 81000834017446539126980612) (lf 864785690750451719) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129754184655018) (lf 9371972909123995729972) (lf 129754184655018) (lf 129754184655018)) (node (lf 5839167571) (lf 7231817312605183361044) (lf 5839167571) (lf 5839167571)) (lf 140203907735759)) (node (node (lf 12013707411) (lf 9150359765465805717532) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 123159664394326) (lf 12550824083) (lf 12550824083)) (node (lf 136354006221012) (lf 1071971067906097188) (lf 136354006221012) (lf 136354006221012)) (lf 16712130791)) (node (node (lf 87971467575436) (lf 8486313014205142695976) (lf 87971467575436) (lf 87971467575436)) (node (lf 1581121) (lf 8486529212276024311894) (lf 1581121) (lf 1581121)) (lf 15504007363) (lf 3309861))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 8486340042399976734772) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323589) (lf 6272559594774731063308) (lf 130306155323589) (lf 130306155323589)) (lf 1925227)) (node (node (lf 647185) (lf 1080962875944468532) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8412634134196832010298) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070630109380) (lf 936830091722522644) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 62129856913457)) (node (node (lf 117108525670533) (lf 8855301932278463594524) (lf 117108525670533) (lf 117108525670533)) (node (lf 135252682260630) (lf 131956831289446) (lf 135252682260630) (lf 135252682260630)) (lf 630813) (lf 1121531563521933528)) (node (node (lf 12819112095) (lf 116559507521576) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 9372063010803357253738) (lf 5033746499) (lf 5033746499)) (lf 1099008067021611234) (lf 3260721))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 123157382692916) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 7453160222693544607756) (lf 6375989319) (lf 6375989319)) (lf 1062978719843958954)) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491159056) (lf 136352327729216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881943) (lf 792716001010810902) (lf 122610110881943) (lf 122610110881943)) (lf 1085498367919587536)) (node (node (lf 5972959255) (lf 8633995046589074866204) (lf 5972959255) (lf 5972959255)) (node (lf 1414164371814629402) (lf 8855401037858544992332) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 140202833862815) (lf 140204243271870)) (node (node (lf 106113677910173) (lf 8634031081983163662376) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377247941) (lf 5534689829625983565832) (lf 125908377247941) (lf 125908377247941)) (lf 135805726957799) (lf 3547567))) (node (node (node (lf 756683911430455428) (lf 1116978478823964700) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167022243) (lf 8412670159695316156468) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396644407632502292496) (lf 1044912086343516172) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856929871)) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 10805715085) (lf 10805715085)) (node (lf 132503030800529) (lf 117661435084876) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348821) (lf 936836688792289312) (lf 53332287348821) (lf 53332287348821)) (lf 1859795)) (node (node (lf 10537361555) (lf 9371954881531346681884) (lf 10537361555) (lf 10537361555)) (node (lf 12953575611) (lf 8412724220483030745172) (lf 12953575611) (lf 12953575611)) (lf 123710025113761) (lf 3211535)) (node (node (lf 11476983971) (lf 7896017206044386557996) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 7969669054559328321544) (lf 127007486173379) (lf 127007486173379)) (lf 9076870068535266164902) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 11342766243) (lf 8265060173910305767468) (lf 11342766243) (lf 11342766243)) (node (lf 15772278987) (lf 6494019600652427411464) (lf 15772278987) (lf 15772278987)) (lf 132506789404841)) (node (node (lf 112711552868493) (lf 11543863340) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 720657306655916052) (lf 14295916691) (lf 14295916691)) (lf 131407411994799)) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 134152566751380) (lf 136353804124246) (lf 134152566751380) (lf 134152566751380)) (node (lf 14966939803) (lf 7969786166841337839658) (lf 14966939803) (lf 14966939803)) (lf 17114783959)) (node (node (lf 2214846491) (lf 7822257249148155150376) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 9150621011627589025888) (lf 4362477601) (lf 4362477601)) (lf 8634112179769926238370) (lf 3260711))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 7527136372163099492404) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 7305577262904345001996) (lf 936861435992506508) (lf 936861435992506508)) (lf 1630363545429098538)) (node (node (lf 647199) (lf 12483387450) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 8486466146488078221370) (lf 12819226795) (lf 12819226795)) (node (lf 1098997070629994644) (lf 7969759133148945661972) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1657386792662138928)) (node (node (lf 954848892909928580) (lf 117658213859356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705077) (lf 136355146301546) (lf 8120705077) (lf 8120705077)) (lf 69825498701855) (lf 2089087)) (node (node (lf 14966579355) (lf 128654135607336) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1103500665894404116) (lf 15235326147) (lf 15235326147)) (lf 1892455) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 96768366002312) (lf 131953475846196) (lf 96768366002312) (lf 96768366002312)) (node (lf 14027448519) (lf 6272586616372495335436) (lf 14027448519) (lf 14027448519)) (lf 15906726093)) (node (node (lf 1695919) (lf 15301959780) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 8855355995265201438784) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631495) (lf 7453367393773962166294) (lf 122609976631495) (lf 122609976631495)) (lf 1085497268139327664)) (node (node (lf 270357) (lf 8265096193911231774748) (lf 270357) (lf 270357)) (node (lf 105015911211163) (lf 8634085144969901506636) (lf 105015911211163) (lf 105015911211163)) (lf 17114587343) (lf 3252619)) (node (node (lf 123705863938193) (lf 8486511172588747358248) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 6272559592575707807752) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 128108608413863) (lf 3162439))) (node (node (node (lf 92368641532038) (lf 810740301231980584) (lf 92368641532038) (lf 92368641532038)) (node (lf 8633913990596238000266) (lf 9371900851529957670964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595533) (lf 8560081960708442816524) (lf 132505178595533) (lf 132505178595533)) (lf 69826438324303)) (node (node (lf 11879456905) (lf 6641584557038233780252) (lf 11879456905) (lf 11879456905)) (node (lf 8855234388183685070992) (lf 128656551526476) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901719) (lf 999890383049900068) (lf 8120901719) (lf 8120901719)) (lf 2040053)) (node (node (lf 6862900449933387776138) (lf 94569274638376) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (lf 123709957996704) (lf 3326223)) (node (node (lf 15235113123) (lf 8855247897879028072492) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 7231844327605877866504) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 66527500755045) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8412724198492798189612) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 7674755336560062316552) (lf 44535388921925) (lf 44535388921925)) (lf 136904835899561)) (node (node (lf 112711552966797) (lf 12080701492) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 7453205263087864905748) (lf 1728707) (lf 1728707)) (lf 9372026984762366017742)) (node (node (lf 1220629) (lf 8486313007608072929308) (lf 1220629) (lf 1220629)) (node (lf 12819161239) (lf 131956428636256) (lf 12819161239) (lf 12819161239)) (node (lf 14899822746) (lf 8781695110963702595632) (lf 14899822746) (lf 14899822746)) (lf 2023639)) (node (node (lf 2080595991) (lf 7527136365566029725736) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 8855473108646722584676) (lf 12953567408) (lf 12953567408)) (lf 1603338648727339044) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 8412580087702768582708) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 8191020978444014092300) (lf 1695823) (lf 1695823)) (lf 130307900137643)) (node (node (lf 1187975) (lf 12885426187) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 112163071557696) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 7969930269934786052116) (lf 48934106488855) (lf 48934106488855)) (lf 132507192107217)) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (node (lf 532521) (lf 139654620758136) (lf 532521) (lf 532521)) (lf 12913288357382309134366) (lf 1720444884563509310)) (node (node (lf 1318945) (lf 7822338313941447966760) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 5682227753418909384712) (lf 15235375299) (lf 15235375299)) (lf 56631493189671) (lf 3359035))) (node (node (node (lf 319495) (lf 810733704162213916) (lf 319495) (lf 319495)) (node (lf 127555161366664) (lf 8265060178308352278580) (lf 127555161366664) (lf 127555161366664)) (node (lf 14966972619) (lf 6125039685380314759180) (lf 14966972619) (lf 14966972619)) (lf 16175177901)) (node (node (lf 5435957261) (lf 16107266160) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766697) (lf 8412679173491640680512) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653068439) (lf 720660605190799386) (lf 135804653068439) (lf 135804653068439)) (lf 1666396739890462770)) (node (node (lf 5972959241) (lf 8855392004271011168284) (lf 5972959241) (lf 5972959241)) (node (lf 102816283967642) (lf 8855464088253328293964) (lf 102816283967642) (lf 102816283967642)) (lf 9371954918370892693662) (lf 3482023)) (node (node (lf 1008894837821505680) (lf 9150611973642008690728) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 7674512142180183867400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383) (lf 3293511))) (node (node (node (lf 352267) (lf 11275427880) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8412724202890844700724) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579089) (lf 675621310382129172) (lf 132505178579089) (lf 132505178579089)) (lf 110621361574202983892762670)) (node (node (lf 14027202705) (lf 7822176177757792567324) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 972870983906312228) (lf 8120967257) (lf 8120967257)) (lf 2023543)) (node (node (lf 15944730714125) (lf 8855211866882985787432) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 8855473099850629562452) (lf 140200686117023) (lf 140200686117023)) (lf 6913040483) (lf 3162395)) (node (node (lf 55528357437477) (lf 8486367059599694495788) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 792708304429416456) (lf 1663051) (lf 1663051)) (lf 66527500754985) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 7527109350565335220276) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 5682263784414951669772) (lf 44535388872717) (lf 44535388872717)) (lf 1080992019110461608)) (node (node (lf 7527046286980976582794) (lf 1008905281637974068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 792714901499183124) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 9372026984762097385646)) (node (node (lf 46732801187861) (lf 102265050841116) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465551376534) (lf 131956697071716) (lf 104465551376534) (lf 104465551376534)) (lf 794701) (lf 136905775456473)) (node (node (lf 6375596055) (lf 8486367057400671240232) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 9150639029324633423974) (lf 1597507) (lf 1597507)) (lf 128108474425541) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 9371810779537410097204) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 6124994649384040972300) (lf 7449747535) (lf 7449747535)) (lf 129207851638955)) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151126) (lf 7231844335302459260950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507057856721)) (node (node (lf 963857191810515078) (lf 7822338307344378200092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 8634031101774372962380) (lf 1531963) (lf 1531963)) (lf 15101321375) (lf 140204310388927)) (node (node (lf 53330676293661) (lf 9371864816135868874792) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 6493884492663606050824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 108203214782563847118798886) (lf 3277119))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 9150503893848021368884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 7969714092754625363980) (lf 16040845519) (lf 16040845519)) (lf 8855504637150434525356)) (node (node (lf 3288604689) (lf 954875280517398604) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 8855464081656258527296) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076770979996205891734) (lf 7969714100451206758426) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007219)) (node (node (lf 10404098780955983101962) (lf 8486511165991677591580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732417495893935505438) (lf 9372026965513663807564) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 53332689952801) (lf 3293449)) (node (node (lf 1335331) (lf 9372026945722454507560) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 5903633718300100444168) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870068535266394310) (lf 3244363))) (node (node (node (lf 1400971) (lf 1080956277062172679) (lf 1400971) (lf 1400971)) (node (lf 1351104630041640972) (lf 9371954894725486215220) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080978823360118928) (lf 8781325800401094754324) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192090799)) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 128657088397396) (lf 1532083) (lf 1532083)) (node (lf 136904298930389) (lf 972874282441244708) (lf 136904298930389) (lf 136904298930389)) (lf 8523800679)) (node (node (lf 86322065875085) (lf 7527082322370501181480) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551866527) (lf 9371999948313946046548) (lf 140200551866527) (lf 140200551866527)) (lf 15772459235) (lf 3326235)) (node (node (lf 88253503491431971867082756) (lf 123156845821996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175328513094792527882) (lf 999873890375467016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 66528037642281) (lf 3375461))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 10847144904496058220550) (lf 136350985551916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15772262603) (lf 8191102041038283653128) (lf 15772262603) (lf 15772262603)) (lf 136904835916005)) (node (node (lf 112709673787525) (lf 11543085063) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 8634112153373526245428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 7453178241490100633620) (lf 14430150867) (lf 14430150867)) (lf 140203907735727)) (node (node (lf 14161191059) (lf 6862999529118679597084) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 125358687682646) (lf 3557187621) (lf 3557187621)) (node (lf 136354476007638) (lf 1044953867785797668) (lf 136354476007638) (lf 136354476007638)) (lf 16712130775)) (node (node (lf 86321998758028) (lf 8855247895680004816936) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592305) (lf 9150621006130030886998) (lf 4362592305) (lf 4362592305)) (lf 15504007331) (lf 3162407))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 8855274923874838855732) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 6493920523659648335884) (lf 114912724033677) (lf 114912724033677)) (lf 61030076604459)) (node (node (lf 385035) (lf 1116991672963498036) (lf 385035) (lf 385035)) (node (lf 12819243183) (lf 8486421110491804434490) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070630109332) (lf 7969741118750436147220) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 9150449837458353291292) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989973884518550) (lf 136354877866086) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1826911) (lf 136905574121688)) (node (node (lf 14966595743) (lf 123156577386536) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 9372063014101892137072) (lf 13356277955) (lf 13356277955)) (lf 1099005867797004484) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 7674521151578461880332) (lf 7449731143) (lf 7449731143)) (lf 1071985919098699946)) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645356941328) (lf 139650862661696) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 135804250415303) (lf 882787994900398102) (lf 135804250415303) (lf 135804250415303)) (lf 1085498367919587504)) (node (node (lf 188425) (lf 8855355975473992138780) (lf 188425) (lf 188425)) (node (lf 1414162721943142426) (lf 9150548943038434689100) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14967038159) (lf 140204243140798)) (node (node (lf 123705863954589) (lf 8265105207707556298792) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289221) (lf 5682263782215928414216) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777095) (lf 3178821))) (node (node (node (lf 79174032212100) (lf 1144000076588236828) (lf 79174032212100) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 8486457135990288580660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226540220432) (lf 7969759128750899150860) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 69826572574823)) (node (node (lf 11879456909) (lf 1117015862219309152) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 123158993305676) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882133) (lf 8781695102167609573408) (lf 66526426882133) (lf 66526426882133)) (lf 1859763)) (node (node (lf 12550643867) (lf 9150611967044938924060) (lf 12550643867) (lf 12550643867)) (node (lf 106115691405487) (lf 8486511196778003169364) (lf 106115691405487) (lf 106115691405487)) (lf 123709622460577) (lf 3244303)) (node (node (lf 12013854883) (lf 8264952087519248678956) (lf 12013854883) (lf 12013854883)) (node (lf 127008023044291) (lf 5903651732698609958920) (lf 127008023044291) (lf 127008023044291)) (lf 9076870067985174806694) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 11745435815) (lf 8855355984270085161004) (lf 11745435815) (lf 11745435815)) (node (lf 15772246211) (lf 7674611221371986198536) (lf 15772246211) (lf 15772246211)) (lf 136904835915945)) (node (node (lf 95118293049477) (lf 1116987274916986924) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 9372062981116543303732) (lf 3288719403) (lf 3288719403)) (node (lf 1761491) (lf 6125039689778361270292) (lf 1761491) (lf 1761491)) (lf 140203773485263)) (node (node (lf 12013756563) (lf 7822230220953321111580) (lf 12013756563) (lf 12013756563)) (node (lf 12819259559) (lf 125359358771296) (lf 12819259559) (lf 12819259559)) (node (lf 14161633435) (lf 8560081977201117233194) (lf 14161633435) (lf 14161633435)) (lf 2089207)) (node (node (lf 2214846487) (lf 8633913988392851816488) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 9150639026026098540640) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1876069) (lf 3309863))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 7822284277342989189172) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697804) (lf 7453151215494289850380) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1630361895557480490)) (node (node (lf 647215) (lf 1053944576715079738) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 8855401027962940342330) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 7969786154746709934100) (lf 1761367) (lf 1761367)) (lf 1657386792661942320)) (node (node (lf 954862087519248530) (lf 123155772080156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 434217) (lf 139653681234026) (lf 434217) (lf 434217)) (lf 12913153249393488019486) (lf 69826438225983)) (node (node (lf 12819095703) (lf 131952670539816) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1103509461987557396) (lf 13624729795) (lf 13624729795)) (lf 61029942616135) (lf 3424565))) (node (node (node (lf 882786900221427845) (lf 3441023) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 127555161366694) (lf 136351522422836) (lf 127555161366694) (lf 127555161366694)) (node (lf 14966989007) (lf 7231817308207136849932) (lf 14966989007) (lf 14966989007)) (lf 15906726061)) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783081) (lf 9150503900445091135552) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 7674728322658879438870) (lf 118211661586583) (lf 118211661586583)) (lf 974947)) (node (node (lf 172041) (lf 8412670146501176623132) (lf 172041) (lf 172041)) (node (lf 104466155454634) (lf 8855446073854818779212) (lf 104466155454634) (lf 104466155454634)) (lf 17114587295) (lf 3293443)) (node (node (lf 123708011454621) (lf 8486529186987256873000) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 6493920521460625080328) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143526599) (lf 3211591))) (node (node (node (lf 92368641532036) (lf 837761898996252712) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 8265105214304626065460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 8560262104693537964044) (lf 132506252353743) (lf 132506252353743)) (lf 110620845065368920025317422)) (node (node (lf 14026940553) (lf 7084306414808068325404) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 131955086458956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769429) (lf 1044926379994693668) (lf 66526963769429) (lf 66526963769429)) (lf 2007269)) (node (node (lf 1286173) (lf 7822194198753371848744) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9371954912317672259668) (lf 12953575583) (lf 12953575583)) (lf 1013431976446263456) (lf 3227927)) (node (node (lf 1017911383730471075) (lf 9371756731943835041836) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1035945575395639430) (lf 7969714090555602108424) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 57731273498665) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 9150593961442522431532) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 8781587002582412951560) (lf 44535388921869) (lf 44535388921869)) (lf 136905372803241)) (node (node (lf 6346382602072256233604) (lf 12080734260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 123157785346106) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 7969714097152671875092) (lf 1728659) (lf 1728659)) (lf 9372026984762366017710)) (node (node (lf 3557007381) (lf 8855247889082935050268) (lf 3557007381) (lf 3557007381)) (node (lf 16577454247) (lf 136354475212896) (lf 16577454247) (lf 16577454247)) (node (lf 14094516378) (lf 8560262142076933308496) (lf 14094516378) (lf 14094516378)) (lf 2039929)) (node (node (lf 4228112411) (lf 7822284270745919422504) (lf 4228112411) (lf 4228112411)) (node (lf 12953567392) (lf 9150621013826612281444) (lf 12953567392) (lf 12953567392)) (lf 1603336999258325028) (lf 3244331))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 2751766537) (lf 8486367063997741006900) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 8559955859918876213260) (lf 5436465227) (lf 5436465227)) (lf 131407411962059)) (node (node (lf 1302673) (lf 12886040640) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 8560262109091584475156) (lf 52232641470535) (lf 52232641470535)) (lf 132507192107185)) (node (node (lf 10256777031044682629126) (lf 131951865233436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8120705065) (lf 8265096220299510841420) (lf 8120705065) (lf 8120705065)) (lf 15101321431) (lf 1720444884026638398)) (node (node (lf 4362346525) (lf 8265060171711282511912) (lf 4362346525) (lf 4362346525)) (node (lf 8338874188302428700867) (lf 5903588682303826657288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231) (lf 3391803))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8412634130898297126964) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 6272613637970259607564) (lf 16040714443) (lf 16040714443)) (lf 15906676941)) (node (node (lf 2214731785) (lf 16644104312) (lf 2214731785) (lf 2214731785)) (node (lf 97318390276241) (lf 8412724209487914467392) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571270) (lf 6125039693076896153626) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023669)) (node (node (lf 729121) (lf 9150539909450900865052) (lf 729121) (lf 729121)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3178761)) (node (node (lf 1008911880453079196) (lf 9371972902526925963304) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276964839556) (lf 7969660047360073564168) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 135805726941351) (lf 3342663))) (node (node (node (lf 614411) (lf 954855489039663144) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 8486511179185817124916) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 6272568606372032331796) (lf 132506252353681) (lf 132506252353681)) (lf 132507192090855)) (node (node (lf 7674638256168252833928) (lf 8264898035527627112476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509781) (lf 1044928579017981988) (lf 123709622509781) (lf 123709622509781)) (lf 8523817079)) (node (node (lf 18143888187405) (lf 6862999535715749363752) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 9150621005030519259220) (lf 12819325103) (lf 12819325103)) (lf 7181475939) (lf 3195163)) (node (node (lf 55528894308389) (lf 112161729380396) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175202411205714526218) (lf 882780298319003656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 66528037642341) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 7822257255745224917044) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 5903624713299868942348) (lf 114912724082885) (lf 114912724082885)) (lf 1117020816129425576)) (node (node (lf 7527046286980775231620) (lf 1026919680415924276) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 855765297221894164) (lf 119311307530437) (lf 119311307530437)) (lf 9372022478413690945710)) (node (node (lf 99516339626131) (lf 9150422815860589019164) (lf 99516339626131) (lf 99516339626131)) (node (lf 135252682358950) (lf 136354743648356) (lf 135252682358950) (lf 135252682358950)) (lf 794653) (lf 1121531563521933528)) (node (node (lf 6375858207) (lf 8855301938875533361192) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 9150666050922397696102) (lf 4765294659) (lf 4765294659)) (lf 130307497681093) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 7046832169) (lf 112162266251316) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 6272568601973985820684) (lf 5302214727) (lf 5302214727)) (lf 1071986469458690250)) (node (node (lf 1433739) (lf 13691347020) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 7969714098252183502870) (lf 119311441748167) (lf 119311441748167)) (lf 132507057856689)) (node (node (lf 188437) (lf 8265060165114212745244) (lf 188437) (lf 188437)) (node (lf 34638576115755) (lf 8855392030659290234956) (lf 34638576115755) (lf 34638576115755)) (lf 123710025162959) (lf 140204310257855)) (node (node (lf 4362346513) (lf 8265096200508301541416) (lf 4362346513) (lf 4362346513)) (node (lf 117111747289283) (lf 7231754255613330292744) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777123) (lf 3309887))) (node (node (node (lf 1630343) (lf 1008892087766876188) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 9371864822732938641460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8781650092566125297862) (lf 882782497342259212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1957999)) (node (node (lf 5436088337) (lf 1080976068271767559) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 9150611986836148224064) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061472918) (lf 747685501624156192) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023651)) (node (node (lf 10404224882845061103626) (lf 8634085118581622439964) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251527134608856825886) (lf 9372062994310682837068) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 53332287299617) (lf 3326217)) (node (node (lf 2617548835) (lf 98967589650476) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504384708614) (lf 675614713312362504) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9076870068535266394278) (lf 3260747))) (node (node (node (lf 1663115) (lf 1080956277062172683) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 8486529193584326639668) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670224) (lf 693635708891643924) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 140203907735783)) (node (node (lf 5570256915) (lf 7527046286976412385308) (lf 5570256915) (lf 5570256915)) (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 1117015867454570708) (lf 1044931877552914468) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 8523800663)) (node (node (lf 88521223348365) (lf 7822230227550390878248) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325167) (lf 9372026969911710318676) (lf 17114325167) (lf 17114325167)) (lf 15369789635) (lf 3178785)) (node (node (lf 88255274378863047984037892) (lf 125355869110316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 1044909887320260616) (lf 13893214411) (lf 13893214411)) (lf 13282160193960349040680) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 10847144907794660253702) (lf 139649520484396) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893198019) (lf 8560036922513145774088) (lf 13893198019) (lf 13893198019)) (lf 128108608659625)) (node (node (lf 95118293082253) (lf 11543830572) (lf 95118293082253) (lf 95118293082253)) (node (lf 129753983303820) (lf 8855473082258443518004) (lf 129753983303820) (lf 129753983303820)) (node (lf 1745107) (lf 7969687075554907602964) (lf 1745107) (lf 1745107)) (lf 140203773485287)) (node (node (lf 10403111059) (lf 7084360458003596869660) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 126458199326806) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007636) (lf 1071984262045827108) (lf 136354476007636) (lf 136354476007636)) (lf 2040055)) (node (node (lf 87971467526284) (lf 9150395800859894513704) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362592289) (lf 9371981935014948159574) (lf 4362592289) (lf 4362592289)) (lf 15772442819) (lf 3211559))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 9371783757939645825076) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 7010429357724455305228) (lf 130305886822541) (lf 130305886822541)) (lf 58830516477995)) (node (node (lf 385031) (lf 1144013270727770164) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 8633995063081749282874) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 6494019607249497178132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129454063665)) (node (node (lf 117110136283269) (lf 112160655638556) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362510377) (lf 139653412798566) (lf 4362510377) (lf 4362510377)) (lf 69825498701911) (lf 2007277)) (node (node (lf 10671579287) (lf 125355600674856) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1103509461182251016) (lf 13624713411) (lf 13624713411)) (lf 1099008066820260036) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 126455917625396) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 693631310845132812) (lf 7449862223) (lf 7449862223)) (lf 16175177963)) (node (node (lf 1433759) (lf 15033171979) (lf 1433759) (lf 1433759)) (node (lf 97318524526761) (lf 7896125303430559924288) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 6272640665065582018582) (lf 119311441649815) (lf 119311441649815)) (lf 1085498367919390896)) (node (node (lf 5972877321) (lf 9150503880653881835548) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276715) (lf 8412724216084984234060) (lf 105015911276715) (lf 105015911276715)) (lf 17114587351) (lf 3187075)) (node (node (lf 123708011454623) (lf 8412679160297501147176) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 5903624711100845686792) (lf 125907840311429) (lf 125907840311429)) (lf 131407277777063) (lf 3195205))) (node (node (node (lf 756683911430455428) (lf 774711504212951080) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8633859947400709554314) (lf 8855392017465150701620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078771728) (lf 8560054939110678544396) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 69826438324327)) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 7084346957107568115856) (lf 125358016593996) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5973401685) (lf 792724797103849508) (lf 5973401685) (lf 5973401685)) (lf 1728691)) (node (node (lf 12550660251) (lf 9150638988642703196188) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 8634085149367948017748) (lf 106115691405471) (lf 106115691405471)) (lf 123709958062288) (lf 3260687)) (node (node (lf 15235080355) (lf 8412526040109193527340) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 720650709586149384) (lf 127008023109831) (lf 127008023109831)) (lf 1908841) (lf 3293521)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 9150503889449974857772) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634004080183119200394) (lf 7453367386077380771848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905372803301)) (node (node (lf 112710479093893) (lf 837768496066019380) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 6272613642368306118676) (lf 14430134467) (lf 14430134467)) (lf 140203773485231)) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (node (lf 12819259543) (lf 126458870415456) (lf 12819259543) (lf 12819259543)) (node (lf 14899888330) (lf 8560262121186212380714) (lf 14899888330) (lf 14899888330)) (lf 16577781975)) (node (node (lf 4228128799) (lf 9371783751342576058408) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 9150666047623862812768) (lf 106115691323553) (lf 106115691323553)) (lf 57731139018789) (lf 3326247))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 7896071253637961613364) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 7674512144379207122956) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 131407546245323)) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8412724206189379584058) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 7674728321559367811092) (lf 52232775721031) (lf 52232775721031)) (lf 1657386792259289136)) (node (node (lf 954862087049461892) (lf 125354795368476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120606761) (lf 136355548954736) (lf 8120606761) (lf 8120606761)) (lf 12913288357932668928030) (lf 1720444884563640414)) (node (node (lf 14966579351) (lf 136350717116456) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 134704670638116) (lf 14161600707) (lf 14161600707)) (lf 61029942616103) (lf 3473717))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 1044931881915957384) (lf 139650057355316) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040730831) (lf 7969687071156861091852) (lf 16040730831) (lf 16040730831)) (lf 16175177957)) (node (node (lf 1187857) (lf 15435874315) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 8412670166292385923136) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068487) (lf 7674755344256643710998) (lf 135804653068487) (lf 135804653068487)) (lf 974899)) (node (node (lf 729109) (lf 8486457122796149047324) (lf 729109) (lf 729109)) (node (lf 104466155454618) (lf 9150593979034708475980) (lf 104466155454618) (lf 104466155454618)) (lf 140202699579599) (lf 3318163)) (node (node (lf 123708011454609) (lf 8634103139577201721384) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878448541828) (lf 7231790284410349322248) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 131407143526567) (lf 3227975))) (node (node (node (lf 106507) (lf 864783496760524840) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8412679166894570913844) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 8781695091172493295628) (lf 132506252353741) (lf 132506252353741)) (lf 110621361578709332567638062)) (node (node (lf 11879587985) (lf 92369446043676) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827497287824) (lf 136353133035596) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510288981) (lf 882798990016725028) (lf 6510288981) (lf 6510288981)) (lf 2007253)) (node (node (lf 18143888236565) (lf 8264916056523206393896) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341567) (lf 9150611997831264501844) (lf 17114341567) (lf 17114341567)) (lf 123709555343520) (lf 3277079)) (node (node (lf 55528894275619) (lf 102266124582956) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575865442438) (lf 747672307484622856) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 66528037642343) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 9150611975841031946284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167996997) (lf 8781695088973470040072) (lf 5167996997) (lf 5167996997)) (lf 1117024664621465828)) (node (node (lf 7526974222789667537028) (lf 954862086377865268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 8781370836397368541204) (lf 1744981) (lf 1744981)) (lf 8855513644349823500462)) (node (node (lf 5704491029) (lf 9150395794262824747036) (lf 5704491029) (lf 5704491029)) (node (lf 16577454231) (lf 139653010145376) (lf 16577454231) (lf 16577454231)) (node (lf 122059885199514) (lf 8781695128555888640080) (lf 122059885199514) (lf 122059885199514)) (lf 8121032793)) (node (node (lf 6375596059) (lf 8265006128515753967656) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 9150666049822886068324) (lf 106115624206496) (lf 106115624206496)) (lf 1603338648727093284) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 8855301945472603127860) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 8781316788803793485836) (lf 5436465223) (lf 5436465223)) (lf 131407411962027)) (node (node (lf 1433745) (lf 1008911876090232839) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 117660629778496) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907527) (lf 8781623037976501747732) (lf 65427317907527) (lf 65427317907527)) (lf 132507192074449)) (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (node (lf 991297) (lf 8412670172889455689804) (lf 991297) (lf 991297)) (lf 15101321423) (lf 14093884494345342271550)) (node (node (lf 6509830173) (lf 8412634124301227360296) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 630578717038575624) (lf 1613893) (lf 1613893)) (lf 65427854647335) (lf 3473723))) (node (node (node (lf 1122439) (lf 10470121500) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 8486421107193269551156) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 7231844329804901122060) (lf 14966972615) (lf 14966972615)) (lf 15906676909)) (node (node (lf 3288473609) (lf 16644137080) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833321) (lf 8855446067257749012544) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191327264458147414166) (lf 6272613645666841002010) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007267)) (node (node (lf 729097) (lf 9371900838335818137628) (lf 729097) (lf 729097)) (node (lf 35738356244511) (lf 9150621000632472748108) (lf 35738356244511) (lf 35738356244511)) (lf 6510338129) (lf 3211529)) (node (node (lf 1008911880453079184) (lf 8855473075661373751336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 8559955857719852957704) (lf 1630279) (lf 1630279)) (lf 131407143297191) (lf 3162443))) (node (node (node (lf 1155211) (lf 1026913083346157608) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 8855446060660679245876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670284) (lf 7674521155976508391444) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 140203907735787)) (node (node (lf 1204243) (lf 8412471988117571960860) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 125358553464916) (lf 1482931) (lf 1482931)) (node (lf 136903762043093) (lf 882802288551657508) (lf 136903762043093) (lf 136903762043093)) (lf 8121147495)) (node (node (lf 88521223397525) (lf 7084360464600666636328) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325087) (lf 9371981933915436531796) (lf 12819325087) (lf 12819325087)) (lf 7181492323) (lf 3244315)) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 891787497707962376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454227497) (lf 3342687)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 8264979113515059462196) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323595) (lf 666609713080860684) (lf 130306155323595) (lf 130306155323595)) (lf 1117024664621465768)) (node (node (lf 253969) (lf 1035926879670681652) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 882786895388770324) (lf 119311307530389) (lf 119311307530389)) (lf 1974385)) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (node (lf 135252682358934) (lf 139653278580836) (lf 135252682358934) (lf 135252682358934)) (lf 696397) (lf 136905708437736)) (node (node (lf 10805829787) (lf 9150449844055423057960) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 9372063008604333998182) (lf 5033730115) (lf 5033730115)) (lf 130307766132933) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 116560312827956) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 6493929530858903093260) (lf 6375989323) (lf 6375989323)) (lf 1071986469458690218)) (node (node (lf 1695883) (lf 14228185172) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491191848) (lf 128655746220096) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 119311441748119) (lf 747680004066017302) (lf 119311441748119) (lf 119311441748119)) (lf 132507057660081)) (node (node (lf 2214780937) (lf 8412634117704157593628) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 9150539935839179931724) (lf 34638576050203) (lf 34638576050203)) (lf 140202833862871) (lf 140203773386943)) (node (node (lf 6510092321) (lf 8412670153098246389800) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311491) (lf 7453115184498247565320) (lf 125907840311491) (lf 125907840311491)) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 1053928084040663068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204361732267) (lf 7896161325630509187124) (lf 129204361732267) (lf 129204361732267)) (node (lf 1712209) (lf 909804095509135372) (lf 1712209) (lf 1712209)) (lf 62129856929895)) (node (node (lf 5436219409) (lf 1008922874092453972) (lf 5436219409) (lf 5436219409)) (node (lf 106114751733905) (lf 9372062987713613070400) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076798001593970114710) (lf 882793492458536992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023635)) (node (node (lf 102815008792731) (lf 8855446047466539712540) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732696719620923834398) (lf 8265105231896812109908) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 123710025179345) (lf 3195149)) (node (node (lf 2885984291) (lf 7527082324569524437036) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 7231799291609604079624) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8781695141208057757862) (lf 3342667))) (node (node (node (lf 1155085) (lf 1116985075893731368) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 8855464075059188760628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898653840) (lf 6125012668180596998164) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507192058063)) (node (node (lf 10134659219) (lf 7822194192156302082076) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 136353669906516) (lf 1466515) (lf 1466515)) (node (lf 123159866687700) (lf 936857579513495588) (lf 123159866687700) (lf 123159866687700)) (lf 7986798679)) (node (node (lf 720662262378037388) (lf 8264952085320225423400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114325151) (lf 8855446079352376918102) (lf 17114325151) (lf 17114325151)) (lf 15369789603) (lf 3195173)) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 1071931485487136776) (lf 129206509478091) (lf 129206509478091)) (lf 13282196222757368004648) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p28654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e41986d28e9b20bc36940138e9a004a3a4c749002538f619f8195052e0d6a709c0531c2538ee070804100c51c8638287209ad301ec6b44d6b80f635aa6a4c6eb1a9134b602e8d2c9a6b03b469a4d4381e2350a04ec0770139026603b80988b471bb42d1440f80fa103a10bc05b042d09b603d826c84cb01ec132426780f6099a134c07b04d1349e03d8d2684d701ec13544a58dde12921f5c05d07d501ae02b806a812f01dc04b409580ee025204dc077013504ee02c813a8b431bb42d045a98dda16a22d2c6ed0b49169e37685a689571bbc25544a78dde129a251c6ef094512a637784a886171bc4185471f8dd61c7a391c6eb0e4505ae03c816a87db01741f643ef80ba0fba1f4c05d07d11c76381871c9aa71bc46a94d4f875a353a71cc0451a8d324e0be8c929c6f0acc6eb47918f22096a71ac6550e5138ce2c380329c63192c3944e2f8af6190a649c0e300ee025c690809498b331640b8816f1859316662c817319251e7e14880db07120af23c9c79f0f2538b6010802f07d538ae2b2847c9c5306942b081d287e301741f84df18aa6367e24685148f7b1fd43de47898536014c0ca8df10f12367a1b0c29b032a0cfc6cf83610f131e2441a87b88fbf1efc3ef477390821dca713c24301de016c0354e25834203326d9cdb304b934a603d8d289c4701146974767855a1a72104c053041102be3b380ae9c4303cc22580cc9c3f03cc70ec44d0199019e124806680db0114124806c80cb033400b80649c371a942324e198f961d523a7c04f00ea1d3c6ff48099062202270bc4670a36119270ac3a31bf11e363c680ae9c270a546cf4e1181e63832707c7cd0fb3210c3ec4e0d80f60a840664e0b84521d8602780af0ec221043aa805f000a211216ec2dd0199382607781d28a671cb42994aa989ea0f32553c0e51c0d2a965538aa90cce2a92703c05b05460332702c19500e203ec6de4e038cbe2cb2700c5550a6137fe21a804f07460f6a6fec04f07b51d963b280ae9bf71f842324dab9b5602ba3b2c7650eb2017a3b5c76b015d37e631283fa9a7b156c69e474b809e1d2a6fbc51d0a5d37d63b080ae9be702bc3b088411b471e741c582c2908b368c1014831908a20c43694df1867e0d6a6f7c389058537b62ad84668f1b1e341034deb8e5a0d7a3ddc81f0f751e5e3fa87969bd3131c2f24de780b206bc261813a8f9320d43e447d58f7e1f523b1c763015d34f605784671a7a1d826f2c2a50701096603982588f6b21143da483b907a20ea3b4c769015d378e42282f50f6a0d0a6adc2f506851e463c88d5b05793786106831c9bbf07341cb4ddd8dfa149c3994ddb8dfa1cca6cdc04101c21fc26c7c0e31b35211e42488471b1d37664b6852111d1375e22780cc9bab010c0344db3815e36cc3c94dd390821e426e8c1e10b6a08226e7c8350f111d6641a87589b7b01440578dbd02691ece42487b29b9b03c42b281d69b971e4c3cf82c08ebf210c3af4dc59b3a0b026ddcd1d0ff536b63698dad0ff536e642187928f1b36ec3c44785839a0e623a8c0531b891d3e3ea80af0ea21daa3a3c7850f1a1d1c3a787550fa636e23e7c765015d1d2e05787610eca1d1c3a587550f9e36e66dc805e9b9320d43e74dc78f1a1fd43e94dc583c2080a6e1c3a309720f826e0c0431a8d020604082bd0ebe1e7e421879e9b7f01f422480cc8edb20d43b64dbd8eda36ee41a87648f4b1d3c3d24db9800e0f6a6cdc07702fa366a3bcc81f0ef136be6d787849b6f0e2c15e4db590821e12031c05700c51dd642187748f9721043e54db390861d8a6d8c38f070136ae6d587688edf1dbc40f878a9b5f21043aa4dad909220ba6d0c07b1b4136ae1008da98e9e1e326d3c1cd0ad536964258815908a20526d1c78d015e1d3c3b44da1855609a26cfc1e104013676057879d10821d826cdc047012901a602b80689057213c35587538ea620aa6ccc6f50e62347e68f87189a6701146994d978cfa1d0a390c6ef09ee1c826cac1e503ce1ba26c9c6ef0e51364604484309b1f1bd439947ab908a1eaa6c6c6f105ee0c2a6c5c1b10702032c2a94d898e0e361a38ec6eb0e39361e37587209b0b11cc3634d838e021d0a6c0c6eb0c121c0c38f471d8c121c726bfc0ef05cd35f60e6856e8fdf21243f74d7b869e0d4418082669af335cc37447ad907a1eb26bbc2e505a203326bac6b10e5135ce016802f0b1535c604481cb030535be0e48089030535b636b87289ad70aac1324d698552099a6b3c64b080a10a26b2c72f0d5211fe4238849104911de23b80b908fd358e00c802f0799358626884cb02210c2637883089abf0b046aec7851ab721043ce4d59817203240e94d578fa2355640f876e8b930fac2dfc5bf0b921ba26a9c2f90611354605f80c50065135e38784d700ba11441f54d4f80ba11441f44d4d80ae03c40324d4b88b603326a4c7030e45351e07487f180ae01920ecc8410fe107560ec80b503a91c9637587249a8b1bac38087209a87158c6a0c44d08f934fe3e58d3d90821f8269dc2a70d35137626e86df09ad34e62258d3780ba0e941f54d35889611f2699c05701da019a698c05708960faa697c05701da0192696c44b07d134ae36c87289a530ab41344d2783c60992692c8390ffb21143fe4d238db2348632c87289a3f20dc68ec849108d346e244848b0065) (ReplayFast.packedGroup 6 0x1f403c8d9e9f0f01dc7c2c0790305316e0b98c5a9f070aa40f182169f0307a40f586e89eff1ba40f583529efb01cc14687689ef711041d185b507c13de62da83de9eef01d421f87f89eeb0a6c0ce87ce83f7087c0ee81fa9ee715642984f718df61cc27b7c0ef1edb068c0664f6b88421ca27b4c0ef034a03327b3c45907dd3d96360844b08f53d8e2fa8b229ec317bc2f58b1a908f211c41b4f5380b23d4a7afc48d1df13d762ba85949eb710542098c289eb31aac7abc753107d3d56618814718313d4e02e84dc9ea303c40718c2e9c3310dc70c83de9e9f18941d54f4d8c4a19ba7a5c07b0556033207cc0f901f6306a7a4c5830e221ba27a3c0b9016e1cfc34c4f4585b2196404582848f270a3415e879304b13d0e14681df04e2096a7a0c4450b5a0f6a79fc0cb01723cf610b8f3b8036018a79cc6a505853cde2608f3588ae0fba790c4511e413cce1a58d6a85e309fc072809885d30bc405b82e89e630d8c17d834c9e5f024c0c34f2d873239bc2b74f2b8ae6164a403c5bb100e1fea770c7071dc13ca62468510826304040b5412d826200640964f278cc21cc2792c537081d3c8e32387289e430eb41f54f1f8cae1ca21eac48709450f2e1e5801d07a93c763828d869e37121c2524f19880a3aa278bc48709513c561e184a89e2709342bd82b10d393c4638984de9e1f1c4c18f4f0d85c21b12253c485094d3c2e3278edc9e1312142524f0782ca3c1620285149e070f0c2d34f018de21ca277fc57b0c793bf60e683949df710142874ef982ca144277bc57f00653bd617083989de70aac1c04ef18f8e1f8a777c6ed1c693bb609184a89dd715fc2be803285bb121c28742cb85960b72774c1c50ad53b9e3428683019a071423a856a83971a1406641c5839607140664ee58e1a1d12771c2db07313b86307871e9dbf098431f4edd8dda1ca276dc26106993b6616d86c69daf04946c64ed59076205a769c2d307253b462ba862c9d9f19343944ecd80a61f4c6e48da90f9e002c1014ecb80ee038c0664ec99ade033403b8182901320242dd4ec78092025a3afc75f0f993b161d18ec387b6386670c805e9d8306940788e1c9d7f0a441c4835a9d7b00e406b823f00bd3aee2c0863c8083010404b4eb98a8a3ade246850e9d6b069c083816a9d6719642174e05817202dc70285810d313ac635085ad0cd93abe38587429d5b0b9c17686b904a13aae1528e6505d501b6075806c9d53123429a850e81a704040cf817702d5020e069803d0836020a753c7170c0138be3248e2e821f05ac087850e875709c40ef83aa9d4b0bac065847a9d4701c4029829b032a36aa719c4ad0a61174e2c48e328b9b17342e986e89d43134409d4def852a37ba74fc70d0e810ec61d883af0dd13a763ea83d89b6701cc14b833f1b653a6e6d782029d33112c1f54e97890a128a6f7c1e1067e37bc12e4e958d061d02749c45907d5395672a82049d230bdc1844e8f8d7a1ca2746c059035a0332745c56303ad3a26385853f0e893a1e3ae87e908cd3a1632586429d07005c0314e818af6168273fc6770c8139f614a81e100e6014c6d54e7b854e1ae41754e798432018a712c0591c4939de35f87289ceb003c0ae4e7387020bec1a94e718ca60a1a1b3c367019939be15281b11c3d352e0d88d4a820704ac0988103061139b634d86990b02190a735c0eb0fe139a61ce83d89ccf12b409d4e658ca21ca271bc1ad00b238da731c5ab07d5398609d802f07d1397e06883d09cbb080c00883da9c97116c7254e5b874a0fa272cc317061e1ba272bc28f0b5e1a8c3364d4b8566352a727c4571c9d39566e383de9ca716042f04e518c8e190a727c4d107dd393622b83e89c971cfc7024e4985ea0d02723c69f0c3539161e886550859390e26883e88d771aec3944e4180620f3a71fc7f90ed61d543ea805f000e0f62710c6eb0e51357e14785af0d46357c1014e15897204d26fdc7f91bf53816159869a9bfb0e941f84df98eb2017a6facdb5040137be64987949bdb0e741ed4dd18e161d026e5c2b31b87116406643ab851a372c12d408180e609c40ef808081a30eac1d486e880df1c2c29f87408077034401d827700dd324e6e78e129093011c649432382761c4c18e431b86361b841914845840e1e466e383da81030a343c8406f80de0202421c05310891e36029878c8b9301742e4484180861fc23a7c43d0e9d1d1e02a874689af135c26c436180a60d8241ec4391bd920d61488dee906701d46fc482f80ea3852299c4470a6520b614d8e04904701546e84821887e370a033c05d00cd207e02e8e20903710dc6fe405f809e017a100c0530401020e037808284b701cc12d415b80e2056a0aec07102b90f7602a83dc87b701541ed43f780ea0fda1ecc05507b10f8602a83e087bf01541ef420580a60812101c0530405081e0298206826b014409a43f580ea0fd21fcc07507f10976039825c87f701d41fd480b907a202a3ffc83d0ffd1d2641a87488f0320d43c047f9908237d23ebc84110351f0e42087d68f631f0c3d8479b8f861e6a3f6c7f90fd920664168818901b20b44064801905a20023a6c8490e99204e4248812900f212440347bf8f7e208a408c7bf10211fde3df87f68fd31efc3f447f58fea2082407c7f5101d1e0e3fa87828fe7207c3f947c790861f1a3bfc8430efd)) (q (ReplayFast.packedGroup 6 0x138e27684e316153fbe06c8fee9b6706546d948078bd2201a800c29120013f7e1488fde9e73037c79c4f7580a63dd27b9c4391ee5386606c8e189b6f036c6db4eb1888a3ac26afc2271abd423e07688408e9f03643a7508d832e05724c3c337130d3ef63778fbc83f700dc0fd4f79888a3de27b1c5eb1ec53d960798f649edf0a947b7483d81ba20f241ac0db106920be21e882e8a67067429948238532208a410c0551041414621a9050a117068409d50898bd23caa033c0eb00cd3bfe3248efea08317048204d278552349a843c60b07d542162078487074e12a2841c5b51ff942060b28512a0ff059428886e706a541f622d82ad019909ee0fb827aa0f7059482c50798c0a1c7a83bc2fb063941d63068fa2a0e7179c38f507186de3f822f6c5ed03e63caa837c7f9001a0f62836c6e50bc141ae2bd86490b4541a6373832085f30be41a75067873a0f723cfc2710f3d419622a82ad0c721a5a7fec8c51ff93f6e0ee821d0401380e0f08fda89ab1c2c246854709a9336e2a38f2898b70ee47ae4c4f989e316c66d4bc38dfe1be437e8b9e829f053c5e14b27a0c6380c59350638cca198459045f18be217bc2fd89a88be326bc2f88b24a0c30cdc1988a28a0bf1c4c2688320a0bb2c742fd89a6a0b70ee44d04f618bd217d45924b19963a3d8458c4e9b8b2e3a6c35540e183ba0a6c100404181c2010282cc4870a21415e0d58130a0ab1ba406890538b0a00ca68fc6f51a3e1cba828c39f08260fd2827c5c51d2535a60f18d68a09b0a6c3c6504b81d201aa824c03f0b1e0eea74fce9f0701411e3258587080618f2480d047209223e40fa8900a09307c40f98910a08f23a447b81f711d54116173865305dd410e077869585ce40ac17746938d26032c34a48078ae63cac3328806a0831b7436b86e3048a36541518216a07f1dfc3c34c79809202525eacbd5028a31e281ec4e709d240ee2758b6aa07301143f8503781d6400a814c06b00d202e480bc01d07d13fce2da8ff28d63031406186b10d3110860ee9028804b031401280150842405c1e7503584b21e5c7be4c4f82ea05bc62750338a0e1414818c48509511df632a861683b31df40ec852ca05f0774100502d83c2210a3a8c2950ea140ae3298728a053086c7ff50278e021c8a80ec021002a1bc4377812e9783304c20c8bc09ff305947fc500b8c42187c2bc85a69e2b030c05986bd0c42195c17545e38ae616422efc5e30dba177a5f2c18d18312f1e2428f14978b101431e4bb58cb2024c2184bb397662f1c5d8817117892ece5d98bb502e62f925d9c17502de2eca804c1f70b2d3b0e3288647081d1c6e38d90251161231600880051d85230e380871e8e371c6c80548a980b2015c80e471b80b2362480a871b00b60c8417986e706360d8c1aa9009018a030427b8553118a230c45488d91bba212c3da834302b21442812c7072021408606280c100ba01648108552a047074c64a5021891a136a5edc14917b54076638901d0296407e0a08bc2a03b0164638805720372f6c09e8bc698e305440a6814518e14066104876f0269405e324840ea02b1c1c38f501382ca0602808c05b00b20bdc19048b191620ca4449500f8af21782806c05b201a08ec11a8ce6a01b016c02b8c01045e2fba805c8bf0a32231243ac51910e9402602d805906de0c6a803c1dd200b1f4c6d48204a00709240354ebf831e3afa800c38504460b0a7ffc28f10853ff63a382029ff709b47fcc2fb069d3fde263813a9feb07747f9c29d04053fc6251812e9fdf118c6fccdf90fc93fb63e487da9fd735441f54fe98b0219127f3c0c90172075a7f2c6890b02176a7f1c2a903c609f46b4864705d53f8638687429fbf0e1411e82c281f7064c07d81349fbb01440cd87689fb70a541044fd980960f3a7ebc19902693f561fe8eb89f2b3e54336498786660ca44c34fd38de234827e5c1cf1f953f4622a86350766103a0e2c1c50ad611c40664fcf891a1b3636786cd0a22143c0ac83f306861edc3144fcd8a723eda7e5c4710ad53f267e48115023225327e4c911022e298a7e3c0590276009c0664fc580b6085c01480cc9f8719f47e0c7090e813efe37b87189f7b12147ddc7130dd13ee62ba85909f6f1c341b787449f6b12342878f2109bd3ece0d18f4a9f631bd438c4faf8306060402380989f5b10142174fab8e2613527d4c58d0c353e9e1c98fa5856a1aaa74dc7ff1051391674d805e9b2f01f403b802b002e391421548e18a322382666c7091b2d311603e80790a2531066668c4508263102666c415083233327d1c7030e3d3e8617583989f3f13fc6c34f1d89f23c727cecd1d0e613e6603e807b1c5e01dc01580170c963e6273fc6471cfd3e6e32186450c8e1a6a7c9c6511f253e661e8842e8f5f20043d7428580ee01ec16d82849f2301dc03c8f909f2f13d47844f958fea1da244ecc8b02e2307a43bc89d03e207dc43b489d90d607cc44e4f9380fa01dc237842c991f15d42c94c5580fa01e429c8512989701ec6258c5502e205cc6474c55989601dc03d8c2302de31527c8c1cd03053e3603e80791f193e3e7c78117022a225a7c7c8530232216a7c6c4870a29335e2de86e8850b194c1424c8184ae0d1431587b790321eda625c07700f601e46258cd702ea3202762c43d1d8939fe03e807b1cfd3e2e23e842c9f13) (ReplayFast.packedGroup 6 0xd3c1ba8377231e1cf40b291551ae2008c06683fd0a6e42026d6cdad21110dee1bd815f069d3b9e773874088e311c423480cca3931464567473d85f61cf28e3c6a71b89471638786e920a7160c82951b7877a12a24c4c33913113e760f98f9c9eff04cc18d4b6d8a32278239ecb6d0dde1cf4242871302ca3dfa39ecb6d02ca0d3c377848720f646dc39e8f7ea3870f9c2f24b6da33e354c0b282fb16d9425684a8a72a38319f47e186c51cde1b0a867d0cf237140d614690349f3b17e4692c7191a4a323a7aec3b915d91d367ce8824893315d4241874d0ff61ea47ae8499060d46fe0478186a37b146453551bb8652298a84fd09f237315d43154f7f9efe45528dbc1651df214546bd8f8aa36b03a40c34f9f8e023e7a8d9c54b07fa144a5b6cb6d22a9370e02e8dc2a3630ca452251a3803600b48d151af8172154a3e0c7530f8146b624786e8a3570fcc1db8428a353149c5bc4099813206160248184a34f203c2ff51a5879a16928d1c12f013140f615d86aa96db006c016903c96a32db428f8b50a343147c5a64a518a32146c5284b4f94c2147c5294b3f967e2d3a8cfc16516692cfe28c851b167d2d3e5b5851f169d42fe229840e9eaf1aa47ab90bea33b20fc40685baa33715e42d246038c9e180a0c0c64f0b5102660c0818501c602628ccc01b00620f328cbc045049d4656570851b15e93d7e2a38f5ea32715fc2d344ef89de2c528bcc2b904f140f60979178a07741845268329158535ee05d8d7a9f17114c2a94b5f80ee01f405880bf1f150d4603c801f06a1138e5af84e309e640f45b04b5f96be464c58a4b5fa0762d7a8c9c4e5160546461f485dea31f01e40149154a31b03c46c8518b82760c6a8c4c4611479461e229845521ed46162bb865f0c5529b627984eb14d945e68bc834f034606028c1ca4b0bf625e28c0c50509450d461a7835100f60c028bfc07900f60d42181c4eb16050c061808303006545f603c8077030945ee2bf81eca2cb05948b251798302061407181d6a2ef10bc073847ca2eb0a841335173876a00ca8b8c3690e8945be1d3840e872f07241cb516d8e2208442bc86070bb941de1b190768d5319942f786a8a2d717842ee916988b20fa26bdc0c7036235ea87cc2fb21f135263068d48a2cb0bec1bc834e92bb257428c851d12a125765b3852112b9250e4a19164a2cf0d8c1ca49438a3a146c4a151659696148c4ae5163859e092a8b0d1610a361474493516195ca148c496515f8a3a24628aec1f703ea25ba8adc6d1060d43e687c834ca2b31c442c286e8946b0cdc51a47ff8dc61b7c3ff515782f612a28aac353069e0aac13351539a4a1c628a8c2fb1f791ffe10985e48f5b1bbc73245958f5a1ffc18391410b29453e2918aeea29b148c4844fd9890e3f628a5c6110b5145262bf85a2a28f193c6c95145865224928a1c33714653f662518f1b074e3f628a0c3b7022612a24b0ca790a3a245a4a3d141128e146c4b051418a4614745a7493fa282146c28e893ea2832d1c2918958a0ab1c4482a513fa27e2d442918962a27f146c28e8948a27b205c40585baa27744ec5298523121d44ee28d851d12153dc6170824c9b4b199c8748da51ee144e637582fb0e0e1ba276cc6531db13b5687485eb1da944de8748da5225d44d63288e20a267179c4615131866e28ea897c6670df61cba4a5c3630422252a896c0e3012944ae25c8c32a253148c50451278a3e251a892c51f1285448e40787d2a2430bec79883630e0e35a418e48fd8a4223f288fc5270e5d4476383831c9def16a42d183c71ded446e1b1911985c20e4a88bc51d14c1445628e8b6ca2271844365511185f6443e3888320a21b12347d5510b86522442884c51912c1441e28c890ea20b3cc41b190f8a2070b84363510188de15aa87fcd77073143ae38390eaa1fb11bc2b350fb88de1b0a87ccd6920ed43de3808740a1eb185446150f38a462cda878c52314a143be28f893ea0e71ffc8398592a1db0cac49050eb8c2a1c7a874c5770cce18a259ac2fb06c60d3a4a5c71120ed24f61e685a6927724f459a893b0a36252a59ac51d0a462cd249ec51f0a32148449e50e792aa148c59f4c9785ae0a0a644cc89192e05c461b46038af2180c2d150ab889242aa872c3630725438e224840e9dcb0de47724b0989ca2c22870c2fb1e91437e1d68451081d428e0b290a2a1bb006c1e850db889211f2381c7030bc9436638785e4a1af1b1c16b861ca1ab11242b350d38bea292a868c32915b93bb61e28eeca19f205c3ff8fb8a19b034c2b450cb805e007409750c986522b7a863c48f006543164098824a187117c3544b1783d6168a276c4ed162d43062768b10a17f17bc7df50bd8cca17bc6cc50bb8bea1aaa85cc6130b5142de16982889f4718147d14b798df619943974b7196e22de285ac0f305dd2dc63328b70964719843338b2296e719843338b72950f19843338a86a167124437450b1892204dc78850af81be37ea856c46b2157115436350a988fa2ed2853c2d905112dde32f8b76a14b205c31650639f621c6437c8a709653418c59444bb826612ea851cd2b0a2142863308d98a13f20644278730a13b0f1c2d3509b88de140c2b350998cca3dc284bc19f019942561958ad49dab3b547df509385b60e4a0ddc1e3055209b208dc11b03763252848c7010e89))) (q (q (ReplayFast.packedGroup 6 0x275a2f9c5f30bf217ec5c945f18be22cba473c8e7111a07dc45248d18c4a2342965c2b30d312f8e0a0815102aa2f8a964cf8104c94b1e0d4834b021d4b1627d8d88a587171c10b52c19f0235aa95fc0b5019211ea8b7c44922dd4af61f9850ea57705ac959c01925654ae601780190c9619241e7501f835605aa0a5c14b036631c480f52b786260e426cec2931b3a3ce23c9c1df04e21e4a040cc25183e020461152b58ca2192c7a352b3805e0f3a6f7cc27183630846f78c22a5630a3416152af81da01aa956c64d1c414aae07592a985460bba905c10724154a9e021812ea54b11441d683f0a54716bc7fa878f102217f2803c5b1200e0f6a950cecd07b64a7e006801110854a4694885150a22169494ec3a7217d49e63279278a4ef15e493b4673888e19ca94dcd9b04954a663298282a52f14e428850d58a6e43542874a0fa52a283c748833113bd119621a8464a52b179c80a52938b060f942f052918dc6144428a83b3217d4a3e3258e209f4f19947958dbb0ffa0d544138fa6a51b03a40e9528b85c2182c927c21104993c9e9278f26a5130dac1c9528784220c6a942c5810bb94a0e68d84a2a50342ac33c863ca4ff0db41c8527d86aa07fc18e527b9af6493e1aa924ea4f30b8430886c4a4ef181c2d15275881a143a939c65d1db13c4e17086030c221b2c36285a3089e3c4a6ddd0991b764222938c6132029495e40c92569d6f151c75b526f833e05aa70dc0df1c3536c60d18db08ecb013c3b2526d80f601dc1408866a4d7104c8245269886e12cc7344e1d81da015c0d88e1ca4cf01ec15480cca4cb10f41d183d883d709a413281eb0c7938560cd8e14a4c703b42af91e0a4c3035c02f525f888a07743c8525b91260cc492d525d8c461a5a92dc71b11a94966389901091c71b9436e832091371c6c47183311d22226a92bd1b904aa0a0a92ac65305b61b12929c097051149463248e20a49f0ad41c94edf8c9a3b7a7fdc2ad1f023fea403c6fb100d3ce61498f3899f3191c67c509d8cb2427285cc65721713c0e32a8f029f5b192c7d6524d8cae4522925c0ff2115401e11b90069d5b0a9c756524985221da43d28fdea48f371c10347918b6a1e447f9524585b20b2406652438e021d041599090a48314e487b523f81e60e628e0d1c119991a0e0788dd6871b0aec1c641cb8d06072a91ec4552477043c289523986e21d0c3a28395072648de1538f6886e30dcc1b880cca18314e42b54b09961214d48608afa908f211c7d8523585120a1c164826ca4670cc419c897ca14f021c8535231816e02e434c522f818e032434c520da41a0baa916c07900fa1452915c13709b647e426c52298e22084409b8320946b0cc451a51e3a3aa478a739c07900fa02ec6f88c44878f193c1e3914a86a301e403d80bb017a39cc1a852278af2489245dc8bb06522292912c711042245aa911c1cd1de948866348514a43f16a42d1857d0799487627988c8a4371b9436e831ea3971bd48e545d58baa1ba290cc1cd030d485e28785151d7206ac0665209a32a146428f8ae4a35b1c442f0513183920e6258bcb1704d942ce025812e99e33e248f88032927b15fc49e4b87891e0ed24cfc7132359261e5e18b8692ef267c4c38976823b061c0c1811d19e118fe33d863e84f3095c13c4d0b8a6a3ca267dc3c1091212a267cc6750c7d33ce38790b299e301e4019435380f201ec1a94c5f98be33e41398cf0927b193c49e4b51a2622d42634c07d241131960d8834e98c331846858c6904ea33ea630cc6104e209dc6324c6198c209cc67952158a322652909d1d51f7548462268552a41f149479451d382c6474a8c8c2a104d13eee2468fba86130c248c842e781960b9a906c2a1054e18fa905c1a702750b9e05c82e697ab2f540a6813d17c548261d3803293130cc44c4493d803600c449e520785b60a22902c2ab04d9480e312825aa4030c8418e81ad0275472e5e191caa3ff0abc10b497786620ce44bb51fd9f1614528fdc2b30d3947e622b83eaa3ef0bdc7dd432386460c6a8face991d261b228f8c49502c647c48f9d0bf0a2947c62878511081e058c6a851ef82c214428f6c71123aa1ba2181c4f3060547ae19091e982161ba28f1c7132165475617e91e28187016c06191d4899313248f3c4bf0dd1479605b80b90d39478e17f8032a3c3113423c51df8562085a8eec4f109e62bd28d1c4870a2a05ec78d44ef89de2bfa898c5190a362d02580c71309220bfc3744adf9a3600cc08f84a489db2ccc2768b00951b1b9c18e4a3b947644c45464a3b95be0cc451d5131865644c2068c04b079a04bc17b80d0933f468c4c3832d133d476e0b08514a3b31c1c8ebc2ff0639475602c80c107020c6a8e9c4950a212e1e37b8b8686cf11f4218436586ca0d9a8e8cef92102473e249840e9acb19846b251cd95fe139c5854b0996122bea6b8c41f0e510c2638785dc82bf0bec184815f1ae141ee0b285149e4b196c6c94d718e7a121c0b28f2482bf1cf40b2907b069e45541a98d7102be14dc0118f4aa3971bec5c24f25a2aa00c479251a3930e28e2792d07b1e4a1452864c3f30c592a368648a8c8c5315d43144f598bf217d44d64d7b8cc23d647d8430985f60c2224cc1f709310dd61948a6886130dd40b291550612468a0afc15f1af5463e281856886ef14946d3437582ca) (ReplayFast.packedGroup 6 0x30cc26684ad00ba2ea46c68c4f15d203341f58d4909de15540378a3b0e5a309c1878c4a95d330a41f3844b085610645744c4b80ba312a627c1a1098e30c42688c33099a12b402e8ba908a23c840668d4909de15540378a3b0e5a309c1878c4b9ede17241264a3b8a6228ec0ce836b184d30fe2da839d088a0f825f6c4ad09a2421c619847d088e1cb40ce8e008b87170c66b4087810e061a566c2e30d9603b412944efa3ba13ba52dca5b06620ca45664a5b94560cdc52d44cf898a12f437444cb8996133c6ca4bdb97b62fb40a28cbc97b7055c5ed4c39987209d41388c3e987330e41398cc2980f47547874bcf979e23fc08c88f8979f045408b89e0979705440a28cba88332f2c6588419185d2f2e20d84131859283e148876491bf03646fc846491b710dc2ae846691a700741f548a3833e069428847e38826119431287e30fb20fda232c41308c9228636a86db0641227e022806291333e0c143489785ae0b6c37586f112ed223e14c8f4c8ceb19d49424881910233b41208bee910308d411b8c0690db046408b891890bb146428e88f2821b04340b5485b93ee148447d414b98e2052c80d48538c8e3882362c647204e39fc33b86c521ee1b0c2af871a89cb14842918b3882ff0cac435411d912e139444c401fa52a01dc03c85e7023a21b442d885d25f2223c46988a31142007c2f7817f113e214c2bc8c4b25a6095c44048d3823a234a447c11d111e234e00f8d8c911f217497c885b10da047494a80bf017a01dc03c888f11423e3400f90131f1e214c5078c4b066e18944488c8922fe0da434c485d90b64a5446585f511a5216e08e885a82e3313c0b8485b80ee01e47c6801f02fe216642c85210a46147446d8f9311bd216642d851f0a3221647c9885c941f01f403b807918b23212436c33125290f4e32b90b686a701dc03d8e7086a30cdc1988890823b01f4013801700f23e3408e812b0a2a1b9c18580bb016204740e8807900fa074c28a80271a1604ec1a88f9b0dce1b7c50743519f1a04747c780bb0162074403c807d03a6145437383530dbe1b6428985631c52009c685813b18aa005c095802b0e520d447c986470c9e0f4c4368a0f871e0c7a436c0bf017a02c403e8077002e01ec2f386c90d3a493c0318bcb179e21b4507823918be222a5e5c0bb004e04ec03d8cab18ea051c5e543518162047405d81d300f201f428980271a1604ec28a86d90dbe1b9c3948f8d0dc6158c62a83211b2e4a542f3835125f2302c108906c86a3196c01580172349047605e80bb023a0734015801718aa0d441c0807900fa145437386df004e3e2409d831ea0db3d64465411d80f201f428a86e70dbe02ec0138f89027602c40eb8e7306de0c7a00fcf8d003e01dc0158027002e00a4095811d025d3fa605f802b07d139ce05f8e72941f01f403b842b141e22f2669c27504e6326a646c07d00f63fa2645c211049d227644e8c7c98a3314466981731915314e1b7839297a305cc6294bbb8dce48b25dccbb917a22edc1388bba97a309cc13a8bf2979f01f403b807b17962f445e68bb1191a2f3a7cdc07700f60a02657c6e120d9283e03b8f5b141d32a660f858f1851283e03e8077085601ec6518ca9185e283c6574e8381623a0a605c0bf017a01f403d8f9a97e312841e848799b920f6a2f0c2110bc21b9418e486d90f249b412b886c97732ee45f8827718154a5694a88d69def195477b45a18caa168297fc6531c41454e0178493203f145480f850ea213454c7dc4955a212255297ec51d0a32253297dc3fd0a6e143a97cc07b00fa38ba97bc6ed1e3d37462a38dd0a5eb14dc2b5490b9216147c4864b6b8a3a2daa979c2110c2d4bc622c8e24974f05340358ba6a5df012421652ed83ba087c102515d92fe29cc0f989e49427457450981f113914bae0f989e0a5d307342b452e7a0ee3ad23e2c7cb0f8910962128ec68c7f1b5c393863e8a9f153c74a4e6f92aa046448b4d9d81be3672192c71106490d1617a825706891b1632386770d8639bc36242d585aa0a22972c0870511495e15a9256a5c7179418686e8a5c313046a752df86fe04ea96ec6ef063a0c840d691eb1f7a04ea96dc36f1da54b6624384a520af145482b850ea5af3e041334e418036390296ac68720e14b4e32b85a2a5a30f0c25151e3a3c600ca91bc36f1f6e41c41ca83931a07116c91b4d018d0e43da632c4052101154638585510e892a160d58c64944727a45118257150933fe6818d01087633fa681c437088a340a958c0d7047e1a9c95841c18ab60702737d0f71cde360a7f6c39f07ee3fb41dd52cf84fa0ba2966cf9709ea4ade02584a2a107116c9654cf98b0233e2624c101020a14425c2c07b055a1a0a5bac17502de3122273cb8509ce2dd2729c40107692a3636f8a8c9a1316c49504cd984de0cec13248458b620a6c4224c91888a420a646c41904e627d2507c2750832283a643c6930d2e116c3a24c83855a09b21f7c44b07dd31fe63f823d046e08ac6734c7f98fe08741178d0898ff33f41118cec98af0dc43a24c4d8ace03c42b44b93972605cc0b78c56972731340ba8cd88bf717ec61049d78d32394c34d49cd84864ada0b8cc31190e05c464a4791990605c464845fb98fe05c464645f398523084615844503ba0e743c845f18be217cc2fd89d10bde27322fdc5eb0bea)) (q (ReplayFast.packedGroup 6 0x309406f8231006e017c3ae87e90eb61e943aa87cb0866406c2d5902d186e116c22a8c33185a01d493284ad0972306490583131836309c0ca8a0ea05b309411880df052632143528f83058209c4611501b8866037c6ff8c2d08aa30dc35285298a52119a803cba9003600c40f381e5200e078c05c80e901da03ac612828103c6308c1388c31185e30742ae803117520fa41f584cb0b9615b461a823312dd401e26783e90172018a79ecd2f186e03a415885c7048e3cf2697cef11a5e3092778c249209534be0749039185234bc60f8c3f1842091c0354c3f843630fc2da87d31b523fd2753d037184934be07484ad1d4e30646979039073a30a2697c0e9034204ec00c8d2f00c630bc62c824918493a8e1d1843d24ca0f6c3928c370b6a3084123904a8e4b12b43928ea7183206847514ea7895a12cc25c8c31186638e42b08f1709fd3a8e074813b24163f1c00c8c1b054e0acc15682b11a5e018c6128c2718463084617821901be07847514725895a032422d8c330972306409d80191a8d17f61ce8437003e1374273858f184a037c35387250b62308415885fd07b232c422a8c2d08ca3bc49354cb181d2015c71280cd1832069489545fd8b1e00fc1ce87cd0f8e49ac61687d50eba1f4c4078e55176213742738455184a1a9c65885fc9cab036402f4cb18b5a30dc2d88c210562016c3ea875d1b92007c21b805501be3af46588bb101d203340c481a30f9e2c161488c268e4b406c1ed44e789ba38e4614839d0bce03a421b8c1f195208dc8038c210486018c6c6801b23be16ac8cd83db13021f4c19891a689bb38e4614839d186e1a842738c1e81f303a402b80f918520e748168c25183e137461b86a109cf08dc81344dd9952307c614839d07ae13842f3801f086e0a9c6818c33095e0f643e687c724d64124616841108aa3f4471285a509ba2c1207cc01f01d2011472a800d00220e8c61684e701f2115439285b118420ac4712814918311c960748057086e0f7c25684b3095e306461981a100d2482c7e38d031a96086460d82b1184a309c0ca8c2101be3ffa273c04509c2179c21b83d7186e31c42d68c250e2e3a9c1ef84ad096630640d0806902761c94121810b094a177c2734ea78d4216b407487d3101e39e47534e559caa30dc2d68f410d421f4c4078ea720db08dc60f4e5581d210dc07c83db07b216c425684b3095e308460c8c330562068422d8fc681f3007c0748057086e1f443e98dc91aaa36a43f28e5501f23094836908681f303a402b82a71a0603347128c33033e306407c8e149cab37243f280e9086e116c61984af0ab2421c6128063183e08641218c210b62077472a508781be1a9c233502d98e230dc35380df205a116c22a8c33185a12bc2328d3f24c940b66388c370d4e007c074805701be10dc81687d31b9236a43f2846720db156461981a5019a0a2c15682b1184630840f085b1044e080a816c39d01d210dc9348e6907b6306425685b103423f1c1588c2098eb38e46144c5998b231d45d84cb18b5601d4616807318462ea463885b1186e308431c9065205635a2294c445103637fc1ef8c5f185a14a46588c32a04f16b46548f412037448c2fe5013873e227c6144fdf80e21e327a6c073205939fe10d8c1e9ce3037c14e82251921391620e916e9bf7036c0c88dfa9c0310746144087810e308c3a8878f0f7e19b4312850b1859021e22b81b100ae2ea41558f4b069603a42848c1d031a306475a8317010e4b226fdc6a30b5e089c147884300e601c40058c231836357c101834b055609bc3c782690f7e188c3364843851e014c42187691b8a076c0f087f504de308c3368f331ad6188c1a391549bf3114402e8f4b184607846af8d9784e2307a676c00100163912661c5ab034a115c02e85d70b8a308461a828f044e007c6618ec1019a30bc0748bb11a9233b46164d4980ea10d43b04ced88ae069402e85c5186a007c66180cd01d22ec46a784d119af051460c4cc38b8a30d42eb8c21044e16ac15982ad0d02309c61187511b9e1e846a18c2f0d4e3f7a65ec18b0a16306a65dcba90e5132c62858c1b032a064c655cc270626306262fc00d05261a9406f843700aa1dac6fd87e918bd31c611e85ad0d4a037c21b8cab07b637246384cab8d4a037c21b8cab18e31f946384cab80221a9414980df19560b0413785ad086e373c1018c21183e09c46118d690c463ac43eb87e118e132ae2d682930d4a037c21b87a10f3a1e9c6e487d70fd23d041ef8eb10ce2386c233839b0746149c3118411185a42fc6194c898fa61d6c7a0800700bd32166128c7581be08643528437183e00dc02f875d0fd231c670d8c5f8a36119a62cc219048e3084627d25f183d312e161838b18392ba610e8c1e8b93307c10d8e128a630a7c21d83e907d612b426884c70b5630cc618872d033a19c47b987f310390c2661b80ed1a5a112c69884ad09a2131c2d58c331862111c1848c27053e1cb40ce8671103a1fcc298855508fa1c7478484ee861334b4266844b17520c2418785c8861330dc0d680ed089601647a58c23053234b42688c33088e34c42d58c35003e033415782a518420c2461281e10b02089c101878f0f7e19b43128c2d21be107451dcc1f19524a8a253c01f0d421a8c6178c25054a207a037c0e900d61fc400b801d0342131c61884a709a2) (ReplayFast.packedGroup 6 0x30bc6128c1f19523fd43c787d5102201bc61890290aca30cc69a844718560e74819406f8e2e17fa032c60d185601940378c268c1b03a43068c21048e4a143b6c01d00c51836074860d186e413c361c01d0fe1183630681ff0d863dfc60c46c381d2307c82582190c1a309c0708dcf0f42092461283851e7230bc225878b0fe6068473087f1003a2fb2037cf3d184201bc82540659a5e30dc26e8c212096092460f8c2500ca113c10d8c2e89bb03a43b680630eda0abc0d180e900ae08641238c1f186a007c36180cd185613742278c2f0bfb17f463a44dd89ba3534617476d855e068c02b8017008a307c614876d0432090c1238c25186a1b0c615839d0bfa30bc3b8c683186e1a8c813476d80360abc10b876d186a172c2e38c2b1a5e30da3b6c2af0036085c0228c1f0bce32a411b919b134d1b0e02b80e90346007c15780cd089630bc22c8c370d42114461685e70d861b2471c842b1eb62bb2361c05701d2068c00f82af019a116422585e7071e090c82286c32555183677880648267015c2928133175240dc61a801f0c1a309c0d182a51ede0e3c6e69043185e090c2738c2b08b2444474f460d81d604cc1aa860d00d51c967908c2c8a5b0fac1d28c288013002407dc145176100261c28291056a066407490291c721fc40358c331852307c00b801d00121ee4296835f01921cb41f58c370b8a175c126400984321db46e787c9001203842568c211a9e34b41238c2d185e30d41cf926a801301740cc805101f63f5c60d8141028a0024001800f183a2ec48148e39033e03a4619806b183e086439287b90f7a1e046e780e11842091c1218c35184a32a414881fd04e2308c933843308961da406f8c2e8e4b05145d88141183a03a403587f1003a067c03c819902660d542968c250c1b090c18d452d80ba0ad4148838506be1cb461b84591d26413c066820f04990afe22c80e900ae01ec7d982ad184e0334712829b033e306460d82bf0ee213b66d49122857f03ec2568d47003a45a2037cc1f043203846e787a10f161fcc6aa8249184a0e1414d8d2f186e01bc611807b055a0afc064819f034232c49808c1a857f0ab403d80e900ae2e14617821b019901be6978c3701d2307c13882bf057a1a7c04f80a301be1c94617844f08fa350c2aa852d186501960748057034601bc6158d2f186e0acc032406f80ae03a47d98c23183e412c1248c25052a077410c81a304021e1c6dc8f430f161fcc7008c370c4a30b403e8f211a9e033430684ed1c72353c24684ad1e4216ac1d68c3703fe01bc8188c190ede306c2858c3309ae066c28385550a593bc67788c21048e172c79f4ef188a2112c02b80e90346380461b8f7d1de230927bec29d183e07746168c2f044638e461482010f0e1f648284e018566413c22c802b0199372e00f85b10b5e30ac6e58c369b7b380423d4b09867e0572298cc370d4a10ec06f85ab0516032c2568531183201440cc820918420aa46118f7d0fea19b433886250e5a30b45848c32841306640288f950f9e36f46e7800f04113e56004800b203114c61f285309ae301cc210c421183d2c261f2825509da30dc25685ab00e60a2c05b84d10a6a142c60c8c1b00a2064c8578c251612478485f8c2f0c461a9406f8f94961316ac2858c1b215e3094039828b175210445848d71185d42be14582a3184207843b74b098326014438e476f84121dbc07d471d8d4a42ba276cc37019602dc21d8445088e30bc6158c33098230c42768cf90a6a11f2276c4c11e1214d42a38d410e3a13b43358b091655051e60c8c31016e051c98ac7f117614c4e02293119eaa2ec2986c18d26194c3e09f8c18a3d304248f4530d9832063c985c313184d4c260ef8295043e080a6d7cdaf00bd4c1e0758bb101de4c1609f8c1ca6070c4c66b530181f63062961c4d1186534f621c8d3ca54718e428a52958c4609b2942c5cb1e7e0faa936c05701d60332934c1411831498e03982970f9d020631180809c230a3c14a8c251c22308a92fc3ad1a59469e11d8241184a410461a51a582ae4692819c3db1e8216ac2d88c371842090c79d91dea05338e46148561205230ac0749033185e015c6a3806b002e006410c8c1f1bce17f461a8d2f048e30dc6a5831aa067498c6a09135206540a679b84c1205241d4282516f831206340c58c191836130c083813a98b303741d18055086a01d402b9037184a3a8c62c87db0fca1f3c0c78191031a062c6138c331832306c083916f11b646966f38c30a2df01e421a869f0d4a30dc6a58f470c460fea8aac313184143de0d7813a98b310d41d18dc907b616ac06e805500ea3a8c62c8c330322156c3fc80af0fc21fcc41e90f70d3e1a9405b80b9186e44ae34d872b0a5d31667518dcf18b2063c0c68c2718320c4c61091239fb6307a62ccc1f1d46015403a843501ba1fe43ce82b5074637241ed85ab1b9e06cc62c838b045e36744c882c3186e448c1c84c599d4608641238c59184230dc1c580e108420b0c61385ab22471a7c7254ea385160a3414782931846308461b81e3048e4b0a10dc21b03ba0a3c21b805501be02e422d8455186630b403a8ea3183a06442ad87f90fc243de21b846320723d6a751c4371d461f4c6d482009d470e8c751904987b616c461a4a0f984a037c118803700be1d546da8a0f1842406e147902e941f)))) (q (q (q (ReplayFast.packedGroup 6 0x32406385ab2255019601f8c2100a6036c617800f1832068460e80dd086e069c60d8071031206b4613829b0f9e373c01f8c21016a01ac60f821901c1003e007806481bf037c5d8400f81b630bc21b803f1842003c0cf81a503462ec460d8c33184e036425c882c81b700fc61080db186a08ac66c80db186a1f1c5d8803f184202d460f81dd1a62081266cc7c71762002460e8cd924d134c63618d3099b300fc61081ad184e0a6c0d38c1b0f8e2ec460f81dd0f161eec3c3877f01b630d40048c1d031202d40638e230fe20e1c3c48ca9003600d41ad8c2319b207f2698c5ab0b6234c461540db8f8e2ec40048c1d007e30845d48d55184a0a3c06d8d4c9aab02d406382490d820bac69092be9a9b1f1c5d88c1f0012307401f8c21028230640d681a7035e35346138c1b1866373c0388f751a93110c6a48c2a9a9b00fc7ed8c209a93111c21f8d35986e30b41d6904e916f0a6c45b8c269a5f3e0413648dd84da0cec0ae48b7834606b49878c1c807f00fc60e877180120684184ccd7176100fe46e8189036605445d882470486050461a8c2518320e2c06d81ad034e06bc6138391183630cc038803f185e10e42ad86a7249215ac45b403f91ba05445d881411832090c6128247186a1dc405a8e230fe2007401f8c370d4604cc1848c2a807f23740a88bb1048e30d47118ca91852055461881411832069c60d8071035e30cc12181b3035a0e446138c2501b60e2c60f81890192031c6978c2b00aa110c01f92490b9e2aec34f906b0d2d34be2eb84c707dd035e06d80d7196330740048bb08edf0a4c3b74bed8a0a30c246ec8dd17d931d62e5821697db1f1c5d84b85806e307a51dc0c9016a405c03147718ee2086446ec0b500d5211611e8c24902306843e4c15518391f1e0a88c1d0342335a3dcc445088e1104615878198664b846164773888e091c1218c35184a0a4c35180db07163f743d282c28ee313745d8476f8d460b0a3b6ce5b18511c5e02e801f019a3d2c14582af054a308c6108c2503c2372c10180d70f1e1efc72b86251bf230b2295c29d045a10cc22b844b08a219c46198c2f185a03646a4852b08cd163e0318bb08047078c61184ad006200a40118299186e163c6a58c33097230ac2eb85ff88b20fc22c7c28d260e3092185c01f0b1e309c2f3830b0bfb4c0c5d8430b8616139a2c7c291053e309461b80f3089e381a273c0df18310c2e1218d3301e60a8c61a83111e76085c60f8ca90616466c11b8981202a0cc44e944dd846a307a259c0ef1c4912be21b80371caa1d743f480d9095e30dc3508e16895f10dc01b8e550eaa1f2c22a845b185a30cc1d19265097212b460c80c9006e39543aa87c30ee604ec90580f70626306c613819507eb056c29183f4857f086412382450b8e2ec46128c1f006e0afc61584371caa1d546e987c3141e12ba258c151183912be61282b10d2e188c7a18c2320ca30b41d183fa857f00dc2e3845f08b234dc15f8c290c4639543aa8dd30f863d0c6119065185a106421a839f07ed0afe15884590d2d04ce614839d204d03e61218247184a31c461a40e98036085a06fc00900cb050460e403f876e002460e838706aa30d42d282370b1e269c55d82430721002671c800f209608340048c2b01be019461a8c1f0bfa30bc1218c25003e015c614839d007e30640d08770807f003c8258c1f185200fc0048c2b073a019461a8ca900ae037c2fe8c2f003e08347608c3308861374613819d048630941c2829101d2052425c8c3107b215943e687d10f8e1eec1dd835f08221cb423c844f186d037e032906d1869002600780091c4e3092004c0e900ca30d400f800f0012037c71c84dd184e04cc07c904a826730d461b86a305220ad4614843308ae112c2288c33185e1b24616842b0832067403a88dd0e3903e600781a100ca30d400f80e900ae083406640df85624bc2004cc190012412a037c76d1a61002600784dd184e090c6128009029230c2007c065186a3084825821900de03e46188e39205230cc0078c2b057e351c611801d006a307c65481e11d2645a42d584c70ea230643c3877f03fa09c40998c24801f03e46189029186638e4614806f209608646108065186a007c07480570b620e7422183db0fa637246d487e50ea2308c156800f18320684712868308aa30bc61684e7184a037c3538464801f3084825821900ca30d42d880f9186238e4614839d205230cc22183db0fa636a43e88d55040a003c70a40f980de412c10c8c2100ca30d400f80e900ae38e461480f9185e113c2ff8c2b073a12bc6118fb3055a309c7608c3308862112257cc2100ca30d42ff8c2b0b6201bc07c8c2f1c7230a48258219003e03a402b84b1018e0acc61384b30ea230643c787d520ce12b4257920b1866306c74583830f1112ce709878f0faa12cc83344b19842078414a8255089e1a0c7608e25096103e6037904b043230840328c35003e03a402b80f91856116415f8c23052a078438b80cd1c4a0694258c1a3033e30646198c27183637bc258876f06c2188c2d5872b0d391c5e037904b043230840328c3505660a9c6138c2501be1a9c800860d9aba384a2ffc06f08b2412c0328c35003e03a40a48c191c4a0a9c126406f9c7230dc0378065186a30848258219147501be6148065186a30842d7904b043203a434f86a10d46) (ReplayFast.packedGroup 6 0x30ac02a80f90422029c2c08c37015a06ec2228c23067e0c043b487bd1c7a0e0c1c28387184a410c60e43018376308c00c8021004e003c06780d9019a018c6178449176230b48d38625131903e6083810b0042009c00780f9019e03640668299985e1124226851681f300b410b8219052a30ac02a810718360c4c61381950212042c5d483190dd201c405280f9186e0a6461784370ed21ef41808385184a090c60f8bb1006e1d92180c195014a00b471e835b18460cec31b8c828533041c60d8313184e0a54615802d042e03e461b8021004e003c341844f183a0334076829782a22ec207cc21900aa065403880a50042009c016800f088a1da405787bd0f4a1de43f980f9185e0a5c0668f5101e630746128db7070e3afc1378e3d067609946114297985e11140ca80f7089a30cc3968df702b503e6222821901f22ec464282450e9616b461a4295820e04240858ba906321ba409b802f0ba24a941f884570a2d03ee2e885d90dd102a61fd833b252902960548c37014a2ea417f80fb092a029a07dc0a9186e0294145802d042e03ec6128291052903ee0078243048a307c5d88c3519620c2c61740a981520294145802d0cba0a7c14c8293184e308c6128297062630641808217048603ea180cebb0422191c32692cf06c6099214bc0a90532308c31d829f184e02945d482ff062a12543744295984e0c4c102cc1909ce03ea054c0a5015230dc14c8c23052630946b4827d197504d614a8134815303dc054845908b611546158c33185a081460c84b91c2a0a566ab9264840b02945d4810702160c641898c271ff63362056c2ff020e0c4c1a740a9814a0a2c013802d001e02a41368c23051a0a5c6128c2724da17f2054c0270516008400780cd014a00bc00c802d17520c0424a80a70d2e085c34e82e306f22c1461240a78b9e1752052c28b005e00640108027005a003c610829d05360a3c14a8c37184e309461184cf185e02947b780cd24da30745d880a7060202a413382cb183e3d1c34c8697006e087c619873b0ab612542d580ad01422ea437485cd18563b147f78c2d08223f42054cc21052a308c14d8c27014e0d2c14e8c37092a4a8a053cc21051e30940078027051602949368bb10536309c0108f6f183a033414a8c23053a30dc0168ba904da35ac16c8ef305fe132c085930e814b308414a8c23051e309414d8c27053a30dc145802d175202a40528db104da0bfc60e863723d60c5c93440a5853a30dc22a8c2d08b230ac1d1845b186600842678c2f052a308c1478c250536309c05680a7014a03dc19d834b183642343bb877b1b921f7c8288c29183e07743a48037176201b482440a9853a30dc22a8c2d08b230ac1d1845b186600842678c2f052a308c14d8c27015a02a405380a5051603dc016872b0d1a09b419d834b183e306c0ee908d0eee1dec3a487f7006e14bc5d8855b0409133e14e8c37001e113c70844cb8e7618dc37441e59b662ea42658c3303ca079c2678c3103c600c41f58c371846114461686450c4a37be2ac8ea9162136ce01883ec8a5716bc14e822d04061e3c3f487bf0a551ffe17e87ff22b10146028805322aa30626aac43b088a11046178c2b185a01f440f4d4d854e072c06682ef08b63eda658c219001e091461a801f196234f67038d3181de12c266cc297184532c622c84af185528ee112926080cf116400782a724da005c00f80671869236e00f8c348be703646108c2b03ba3fcc3c787e9001230742f988db0d4a1a84612806d186922de079900290230a9c6eb425b81b20a6412d819d0336065c0c88c271832306c60e82a50f2a01e42598811043232446108245186a12bc60f48119752410a12dc0d9088a015414c80730ff21d5412d4795871e12c23b8c18908a630b4361cdff0faa1d7406c825b983e00dc36142498532480a0c4c0d9001e16ac0c48bb10492308415182451f063f1410b82eb183e308c22d845303b609bc01b8c37185a0a64312825b0f2a1d64361c23500bd09260c48bb10b5610dc06c8055001e16d461b845b054e1a5c7258623184e088470680cd184601e40f08db31835088602c8cd68313003c0048249183a3a0c62c8c2d08a6381c9368c21054e16d461b414380e609c46e240db801e0a2c149926d184900fe1108c1e801f036c617803f086a30b421c8c33001e30ac0a192e11861050e06d8c2f007e10e461981af18320694032c143183900fe3b88c1d007e309c0d69268807f036c61780d900ca22dc5d8800f1856032405a803f1832062426386c307d106264088c30807f00fc61080db185e036465881890536003c61582090f1a12b410c8a3a9963036c61780d9001e30ac01f8c21019201d403880a5185a306c1d681a7035230646138209095a0fa245bc771183a22dc0388c1b034e4c3a45bc03f184222dc06d8c2f01b2019401f8c210312382a416c4c71831036606c80dd196108160048c1c80cb16ac0328bb1001e30ac06480b50d860faa032c5ab001e30ac01f8c210312032403283eb1e420e946168c2900ea00e4114876480cb00fc45b8c20801f00fc610800f183206b4613829b01b630bc0d08c1d01ba01945d884370f8e16d41028c368f8f08a47fe420581b630bc0078c190342307406e8437034e306c0388189007e308402981ad184e0a6c0d78c330ab634f434f80af0fe6)) (q (ReplayFast.packedGroup 6 0x306407c80de82bb16d473f815b9d9a4a7c1f0410b892a0442084c44b185d03ee34f86a51c9630da07cc06d19ad0196004806481ef089451d80a7800a0802052c22d19da1e32051d305176101c607d83ea80db01b40388c37054e30941588c2104460ab46118e1300da01c461b810718360acc61382ad18460cfc05180f7014a1e1a038c06d00e2309415082a318463084053878701f216ac70140f9814e1e1c0368071184a0a8c61082a1184603e44118c2a81f301b40658e2c814f041c60d806d00e230941528c270542308c19f80a301ee02963ba815c80e301b4065810b021200bc5d480a7184201c461580fb026e0fc2038c0f7020e306c03680a718420abc61382a918460cfc05180d700e202940ad8bb1009e111407c415b820e306c03680a718420abc61382a918460cfc05b80191cf2309c0048c1d0712035c3c98c1e814f01b405b8019014e0864112858e814f028c03680cb020e306c03880a5005e029c619844702b630ac73180d71e9a308c155904d184d056e06b85b5084102b63b087650b5602a601c852c814f00bc053843b088a30bc18b8c2a814f014c06b80a300da041c60d8071014a1da46d480a7184e028c0838c1b00e201b4065802f1c8630ac2da904c814f0aac2e48c22814701b406580b7020e306c0858109014a00bc0108027013e02ac0cb818b032a30cc60e8c271a9600247b782af186e2ec46128c21044a028c6488c2a8147003c5d4871709a230d42df83f080db041c60d802f00da056c61580a3032e390c61940a3804e0084007806d019a06e460e8f51015a30dc2598c250d4a10ec05480cf0146309c0538c21020e306c0388299108506e60568c37052a06e218bc4d11a590a660ad8c2b00da00bc73141b9820e306c0c5806d02b630ac0178e63014e30840838c1b00e202940138021001e01b406680cf01521e320adc0ad186e02a40138021001e01b406680cf014e30840838c1b014a16d4222815b183a062c7ef415b819e00246488bb0815b02a40138021001e01b406680a3184e029c6108107021604240178ba9015a0c646168299062e06e43748637184604dc70987870fb2056a18bc0a3062e309a14ccba90212042c0518c27015a0c6461685ab0b9a0a6461543198c6a0c5c37440ad815a01b40518c27021604240178ba923f61a642d585cd18560a646168ec30e510a6605480270042003c03680cd019e029c61081071836029421e8fdf031630740048ffd176102b60518c27020e042c056415b8c4616041fd85ff074630aa054c027001e01b40538c211cfe309493680a8815b1cfc288406d814e3084574806c815308a45d8406d820e042c0368c2b08ae114428b406d815a30bc0538c21015201b4611843300a6041c60d8071014a03dc0ad8c3708b611546198c2d032e0e8c057876b0ef21f7c1fa415b83c210cc0838c1b014a00647f985b50f1e3d343ea819702b630cc1d18453185902b6054806d184610cc05c80a3184e029c610810718360294013844b1c6e11346158c37186616d40cb8f4c8153041c08580d9053101b621980a71842041c60d80a500da065c0c58c33183a116c22b8009186e30ac5d885b50f8d01b621980b90146309c0538c2100a6041c60d8071014a006405787690f9e1dac3bc8da90fea37243ef80a9186e02b42288449185630bc2da815b00220e747f98c29043239fc61283190c463ac43368c350d3e01b4177879517610c6607b802d11b9056e05c881b262902b60838c1b00e2029421980a71842014c05787790ed61f7c0548c370f9e372405c80f7003200b461680ad04da0cec8468c3308ae11346158c2f0b6a37fc98a40ad985a10cc03880a500a61dac3ef86231dfe10cc017801907f60fe41cf8411079e30a2054c43301ee00b422c845b08aa30ac6198c2d211a0e8c05440a382b61de4051810718360d540858109005a0c640568c228633065407b8b088603003c113822d184a49b45d840ada54602b20dcc1b91866110c6158f290bfd06e60078ba9037230ac21b8c2f060210f46164301863211cc23a90bf1fa219dc37484d30aa506e626885fe82b7028c0ad8107183606540538c2100a601c40858109014a00bc5d480af060230cc0dc8437086a30ac61684d10b9a4a920dcc02f0212042c05181071836065403880a5014e3084029815b015e009c010800f086603341808c330f461e2c1aa802d175230bc7a88e1f01da30746128bb107120894161869f037230ac21e8c2d063216ac3a88c230c7202b218cc6970d3618d439c86e883732ea40dc43019752110c61581b98b9a3a4a0adc021004e003c06780d9019a113c61740a3820e306c0ca8355014e308408480a501ee0084013802d001e30dc18080cf01b20334617844b089a11246158c33185a16d439680a3103a1f74339882f0c4602b461140a381b230bc2268c3301461de43f9815b0a5e05b42aa81b91ab23072180cc370602029c6108053020e306c03880a5032a0c642768768863304240838447088a11046198c2b185a358495243018e2230dc0838c1b032a0d540538c2100a601c40858109014a03dc0168ba90dd216040568c23067e0a5407cc0f9015d0a560848107005e111c21d8445186630bc6158d611a5903e63bc815c815b0d3c13640a7820e306c038810b021202945d4831906261ba46138195052a) (ReplayFast.packedGroup 6 0x30d461085af0cba01d44678c2d08a2177a107c065184a090c6108219048e30d40048c1d05160a9c15282a1186e309c61185af031e3d343dc815480cb091c61a84e7186e1a8c00f805700ca30bc076800f096e112c066828b01ae0ad410c8009183a307c2b28c2124ce0abc107839118460a041c5855d00e609c41d588831b8a19a44f94565848e30d4351828b01ae002460e85af03ba080c6af8dcf04e21e8461188350556309a273c247186a007c02b8065185e03b400784b70896033415a82b1049912de0328c2f01da035c10c8247186a007c0048c1d00ae003c61584b709ce30dc22780cd05620ab41598c211846309c03981e10712063c7ff843d088630b4619850b0f12306a273cc2b00ca30bc10c8247186a1a8c7118132896f03b41238c35003e015c00785b10b5a308461b82b11bad01960048c1d24d2002460e80651842091c61a86a70432134c1898c27106a12dc3d38c2b0fd210dc8434065848e30d4353821900123074036800f051e019460c84d3067a30ac21a87a70fd220f47508c32886b035c0048c4a867b0a3c21b85b1210e1f946e48dcf1cb9019614780d70432091c61a8009183a06340328c2b086e3422032c009183a06341478053048e30d435380d704320cf40328c311be610d421c8780867b01d46168009183a06341478d4f1e4212b42d58f94848f139c2f3852d095a0cf46178081183e30dc2b28c31098e40dc9578e23185630941238c29187e30822b2c0090f9115760048c1d032230cc8b78154867b14b40048c1d067a064461984d11856316465e8c2c867b0cf4753453388aa0a9c936452d80da003c09d433d80120cf461584b7983a01b4007813b098e05560aa8c30867b002460e8c59185a0cf461483a7008a01f421b805509a63a8c02b80d900da003c5d484b7001a317c3fc8c370fc2118c208813b1fa2484a269c009183a01b42ad855d0a5912de0048c1d18b230b4036833d185201141d3843700aa3a8c00784b71b92399c1ec44b781b201b400787e50f9e118c4638155082204ec5548c30867b10dc02a8ea30012307406c806d001e0e7409d8c1f095a0f643e98dc91b521f3c1c5822f1fb622cc43889cd1841086e21b8dec83c7002460e843708aa116c6168c3318b2156c8438c3483b730ac6108c1f03ba076c61b8e711fe62ec46e780090f4230741c58f3883b70ad410d8a0f1761050e61b8455185a116c61983a300ea076c02a80d9086607fc0f18c1f18460a3413884cb02861da43e790350d4e1e5c6e48f4307b20f6c31384b7096a12e44048c19067a4c2a11ccc250d4e117c2f380d708b2114461b86c9185a08e40f18c1f184608cc7a7423988a230b403a84571866116461b86a70866035c03682170432132c11c8bb1001230743b9838b183236744e688b88997066c0ce8caa8473013c03a829308661c743b28f5b006a0e946a841e587e230cc21c80d9183e00dc265845908a230dc61681e5186a08e4350805f11be1d7461487e9074a119c2ac8c3107da131c66b41e5848a079463a44cb9a62003c26543f1801e115c1f882a31a62132e29784cb11b50fc679b8457184a134c1f884d11ea9134e06c803107360e941d68c29185a10d426982191f06477c6118c370d4a1f8a269c3a5185200e41d68c2d08ae036402f88df0d4a30dc15884d28a5f003c69e452d9862379c6194517851e1d646e780f689db0e9406b908708ce30d4352904f186d03ee6148039044a03ec46f872489a71d743f487550f8610d469b8c291eb600e446f839f1c360fdc34f925d186d133e69c8c28896315ec2d34479806e0a4c06b8c9100be30843aa805b1ba6003c1498f431922308c9338c20852f0ac42e38fc4810312c461a845f01023d4407682971839020661286b7089e003c04084d309da033403d8c23099e30842e3869b0d2e351423c44ed80ae016498844cf844630c470984cf071630740048308899f088c14780d7099d134e06b828b05660ab41588c27184630841c282231c26133e6e787a11b2e0af2184c1571761020635b844f08fa11ec61280d7001e157c2b28c33183a35240c8838b01023084029822309a616ac18484cf05660ab46138c231926498a267c697099e0332184c05700b20c22040cc2501ae003c02d82b10b8e3f14933869704320202269c0d7001e35c40a88c23176201ec1568057019912c661a86b7089e03cc45b8bb108fa055c61885650961133e97c8f9909f6185a265c2451f8911e697c861688431b041228313216a0fd661383831bd50c66036800f1ccd08b65d880d5183a035c61280d9185e033c036800f01960a9c15182a1186e308461185af045a1d443c787d5063230ac7a08f7907460e742568c2d185204ec20e8f550aca11e218ccbb101ae30941518c21045a0a9c61b85af0542308c3a8878b0fe60a946138cd7062f01b4007813b095a13442998c3284cf179c13382508533003c06780d9185e007c06b8c25102230dc40f80cd185611247a083a31859099e00f80d7184a036461780a1019e003c02d82a30486381c4088e1f103e2ec42248c37186630ac06a8c2d0e5a16b460e83a31e821f4c3fa86730c4618940ab8c231862078c13382d31b990a56152838f1afd06e609d8c18832b03cc40840f980da00a400b802b00fa007c6168c35087a30ac2e28fea81bf077460f406d80da))) (q (q (ReplayFast.packedGroup 6 0x30dc1238c35003e015c00784370d4e021c15880cd08aa078c61687e5074621e2004c247186a03ac612823d00de30841238c3501d630940768c2f0d4e019c6158437001230740068c1909a6421c3f387a5106a4c2a006c06f1842091c61a80eb184a03b461786a700ce30ac21b80cf00a616ac02a8009183a015c036818d0142421c3f287e70fc237243d283db04360f7c41a800d074630a461387f9185a01140118c688143014c01f8c3700de30842e780ed185e03ac61280cf017216ac0338c2b048e30d40048c1d001e2ea42aa855b186602841488c270e7e0c347dd85528143063421b805501421f2c3fc800d07b502863538da280df019c6158247186a03b4617843701d6309406780b9016e014c2d5801f00123074180828f01420cf2029c0671856091c61a801f001230740378c210b62014c05b80b9019e03ac0768301184a30bc19e828f086e02862698be52541014e0338c2b048e30d40378c210b6200fc61b801f0012307402b800f00a6021c6128195054e14cc61780cd185a10dc22d83a318660f6c69f883c810f3084033803f186e091c61a801f00ae003c1138087019a113c0ed8c2e810f091c61a822700ce30ac2d8803f186e002460e82ad0566308c61387511aba20d2029c0671856091c61a806f184216c401f8c3700a6007c0048c1d00ae003c0328c250d4e089c617844f019a0acc61383890722266a032c067185600fc61b8053048e30d400f8009183a015c0078195054e14cc61780cd185a036421b845b074630cc1ed855b1b921f94032846280df00fc61b8053001230747c191df261a308c00d8c1f00c601cc0338c2b00aa091c61a80cf01d603b46128c2f051a09c41198437238d019e01f8c3700a601bc0438c1f00ce308480391de80cf091c61a803f186e019c6128c1f046602843f28dcf203502860438247186a00fc61b8067184a01bc0768c2f0d4e035c22c80a107d5036e9618c18810f091c61a803f186e019c61285ab0bae30841478227010e1e846e780df040502861d283ad185211946164087807e30dc0338c25048e30d42eb8c21044e0a3c03780ed185e1a9c21a406f807e30dc0338c2508b2091c61a801f0012307402b800f019a0a2c15882ad056630846118c27044e078403785ab0406373c3d0879f183d01be0048c1d007e30dc1598c27055a308c0338c25048e30d41588c21044e014c0378c2f0d4e183441a403f983e091c61a803f0b5a30ac2d78c210b56014c04380b7200e085a043c247186a014c01f85ab0b5a30ac2d780871841027e13882c0810f018c79f88d280df03b4037403f807e014661780531a66091c61a8c1f195208dc4d3919b135100fe01f8c2b048e30d46388c2501d61a84029889f183e08dc099403f80a6091c61a80510172112c2288c2f185a00fc44f842b1eb6466c6548ae6807f01441238c35010e014c01f8f3f1841021e0048c1d08ae30cc2258c2f0ab6014c043856b1395021e2288c2d089630bc05c8053048e30d444f8ca908563d6c8cd89b680cb227c7ad4051848e30d4028884500a2091c61a801f001e03ac703803f184101461238c35003e003c0328c2100a230940758e0680a301946108009183a021c6198051184e063c1c480a1185e10ec04f40a180a64aba04fc247186a1a8c15a865d00a630bc364887d10f63672028c247186a1a8c15a865d00a6007c0048c1d055e387461786c9261a014421d809e810f091c61a86a3056a007c06d865d00a6002460e8057001e111c0c88087184e0abc06680ed00a230bc364809f90fa0e2c6ce4087888e1cb441a86710fae1e72032c247186a002460e80651866021c61380a1184a1a8c04f8834814301946198087184e1cb40048c1d0322111c1238c35003e036c02b800f01d6383461187511e9a1e2c3c780d90fe61efc61786710ce61a7c312847d185a1554719925e810f111c1238c35003e002460e800f1bf63094152926c80cb091c61a801f01b6002460e800f00ca02ac0c7818b184e306c253808680cb091c61a801f01b6019461286a3086a027e3d08dcf1fea307a032c247186a007c06d8057001e03ac706926d18460a9461387510f0e1f640758053013e02841b0806481431d443c38db903c2002460e835904ba19ac0de8f4c813f014c3c480659836142c6168441202620ca029c247186a007c0048c1d00ae003c10c8065184a03ac1218c1f1842014c050809f01b230bc0ca8c370b5e3fd43c587bb0372112c40f82a5059e11f4613838706be1cb4619855f02a906e610c8065184a307c1218c21001e091c61a801f00ae014c06c8c2f032a30dc2d78ff50f161eec04f80a101d6002460e806d037238349368c23054a309c1c3878906b6306c19d818702d506e6615821900ca309460f82431842003c1238c35003e015c02980d9185e065461b85af1fea1e3c3ea806d089211346168c331ef6208425681b880a701946128c1f048630840ee80eb0432091c61a801f00ae003c107926d0866014c14e829b186e309c03385331b9630ac61683a3200a0f6a029c247186a007c0078065184a083c93684330486308410c8009183a014c61b806708b630ac61985b103224a82029c247186a007c0078065184a083c9368433048630840298c1f0432002460e85af1fea373c1d587cf032230cc226916f08ae30bc2f98c308757) (ReplayFast.packedGroup 6 0xe8c1ce8dbd18590286690847a807f00fc011800d010230dc02a8c350012003c02d824505463f147038e0d191a3cc403c807d1846306c6168625115a0cfc6138313071e052a01fc023186a0034360803f18420914954403f9856008c61a8055001a1b0401f8c2d00ce30a41ce8081186e2ba46274067883a11ea01fcc2b004600340408c37088a30d4360805107460f6c3e68c4f1b72086417782e9054209bc61181e10491003602a8c2b00a2008c61a80091762003c61780d9014230b40548c2300f638347038c21001a019c01f400d80b230640048bb1001a1d3c14d8c27071e22a2006c18d03320032054c255014230b46158c2f00aa008c61a800f015230841229041052e381c32288d1186d02a60288009176237fc3e98da904521d42050c0a1185d00fe028800917620a841778219007e307a050c055001e01f47038c21185600245d880a1186e0a9c11080cc80cf1ae40338c36814300245d88067853a08a40048bb101b2324202ac009176213740288c2b00122ec40338c2f00aa11546168dff0faa1d74037cb851ca901562198c2b00122ec40288067185e03643a388c5004601545d48c371fe630840378c2d08a630cc12d8c231fc61ca2037cc2b00122ec40338c2f004630d45d483f308ba3a3c3b840678046014402a84330196031405f8c3500122ec400780810d82387c2248c3705d630cc6168b850d82019c6108c1f1fea40fc0374067874600245d8806707c21f443dd8cd709961084189829f184d019e25c806680df09bc7fa81dd0f0e07f46dc858d0c420924710827d1845015606580c5017e30d40048bb1001e08641228c1f184200dc02a8c371fea1e3c6da87d50eaa39546178e1f089230cc61688211ef6019e18c8c1880ab00245d88081185e036401f4051804630d40048bb100a230840378219183e00dc0548c2b0b6a16dc2d98055186e020435c8ead185e09bc21b818900ce395461987550eae1f2c6da87c30efe07ec18280d508aa30b41d19265096a1b4c40c8e13014103562da8c37054e16ac5d48ecf0d2d02a60118c350b5602a461786c108963d9469c83ef08fa3c842178f1d0ef902a60048bb100de307c01b82190b5602a4219845108b230b461b80af18520e9475c83ec815f117c20c88df073e395432f87550f860fda054c009176201bc60f803700a2308410c85ab001e39543aa8db501c2309c152805280ab008c0288c2100de0b3402a8c2f00122ec460f8037043239543aa8db501c20544006c00d184d02868dc83fa810f3fdc60c406f80a230842d58023186a01bc0438c370b6a30ac79080a1185e1b047b28d391d660ba2050c06f175202841508694814b15647438e54814303640118c3500de021c61b8051184216d461585ab1e4230b42208075053a00245d88c2303c218940508c29074a34dc1f691f901960b9c619904504de19041248def0f2e30c47ee882c8143189422f8441007210641cf8fed0fc6163472340878d720a9c177406f80a230842d58023186a01bc34f86b90d820b4416d8c37185e0a742da8c2b01b2003c6aa838300122ec402780531e42115c6168c3300ea1e54613872d033a02bc3b587bb0f7e0d74337888f0676188c8c88c2280df014461085ab004630d40378e7b05d630dc06582a5054216d46118c2b1a6e30a430f861b07d63c846c18e2f073630b40438c2f1eca195421740878882036459387e280df008c0288c2105920154617826f0b5630d40048bb10c36163460f8067843e077401b8e5503fa1e0c3ad405380ba014c06640558b56003c0408c370b6a30ac225881f00a700ac1f540518b56008c61a824505463e0c0288c2f0d820bac14386570c3501462d58023186a09147c18c23001e014461b82a31f8a015461580091762410412d8c330312114c7288c2d0c4a00245d88c1f048a08d44d54051848a0a8c7e280bf00b61ae473d8d4d11321934349402380122ec4007801f004616ac83680511842016c2978c1f00aa30ac2d68c37032a014a02ac2a300122ec40f2810880a3008c00f800f0b5e16c461b8c2b054e370a011c023119a008c02e805b00b2179c657910e807f4bb401b8dae804700245d88241004630dc00f85e700122ec4007805100aa30842ef829d007e38340668c23045a0a943a88c270f161fcc18b8c191eaa06643dc80a480ab01440118c37003e003c703843300ce30ac02a8c2f089211341858c2d186600245d883a31e821f443dd807505462ea410884cb0e96035466b8c1d06260fd4821405581b2015460f4067886601b422b83e307ce30cc033803504263542033c00917620a8c00f800f103e30bc35080d91caa1d6c3ae880f0fd2180423387150aaa15645f64051803e00245d8800f00a2308429782a3183e019c02a8c2b103e0794617406780122ec4036800f1752335c09d815706261c4c6188c27097e099c032cd95042d01560048bb1006e3b14616844900a712bc6174051804630dc00f80091762003c14e803f1c1a0334611822d0ea236d43aa8051185611147fe405180122ec4054805e807f0a7400f80091762003c0658433007e3ff4615881f185e1a8406f852a807f491c14c4023803e00245d8800f032a0a9c61780cd08aa30b422c86c3185500361c78c1c8013014c2d58009001a0194612400d80a616ac028800900a616ac0338c2b007e)) (q (ReplayFast.packedGroup 6 0xa3c06b80091762013c01f80371856114461680750ed61efc3fb8225004630bc22c8c370d4a371413784571866032c02f8c2317523dcc3378c310c4612f426292d680df00340018c21051e035c0048bb1009e00dc6158451185a115c6198f770f3a008c6178459186e1a94800405f807e00340018c2100122ec411280d71cf9015601c8e54804700fc01b8c2b00ba00340018c21051e00245d8822501ae013c007844b0046020400f80cd055a308c03980550f9e3d343ac85ab1d7a133a02ac023006e30ac02e844b001e020400f80cd05660152011c0371856112c02e8009176200340018c21044a003c03780551e96308c0118c930fb5008e01b8c2b0896021c2d583eb0736008c6168c37001e017403780551e96308c312805f186a00fc5d483f708221aec23d4087804630b461b80371856112c007805d00de01547a58c230c4a000c610803f001a0a3c0048bb1044a1d443c3878f0fb21efc336869f08f610441fc406f801a000c610828f01ae008c616807500122ec401f80371856112c11280ac80cf00fc006800318420a3c0048bb1044a035c3c6405f804630b403a8c37006e30ac225803f001a000c610828f00122ec411280d7001e16bc38b878d00ab309c225800f033206740c78c191866307472784d11a86158c6668552804700dc6158f210b56008c61380371856353c01f800d01ae000c610828f095a082460c84c700a730c40048308804700dc615844b00ba00245d8800d00063084112800f1e96308c79085ab00461d446148db500721d5451d403f80122ec401f8f55007e30642198037185601740048bb1001e1ee461b8053186610e421f8c2f185a36fc790813f0d0238ac60e40538f7230dc01f8c19015600dc615800d01ae002426080a319863d9a01fc037185601740048bb1001a000c610822500da003c5d4813b099a13446198439088e10fc6178c37185a020407c83ad1b7e0ab46118e131b6a1d5451d8ebd006a30a48ea90551a7100de036800f006e02ac01f4037806e30bc0048bb1001a035c0018c21051e08940288ffc807f0814733803e80a316d4028403f840a0164029843d007e30b2029c037185e00340018c21051e00245d8822501ae056c0ae80518b62020461b403f806e30bc0078dbf006e30bc006800318420a3c0048bb1044a035c6488c3701020ab42d88c230ea21e3c6da87d50eaa0f740038a3a806f0f5c006800318420a3c0048bb1044a035c0078e7103b610dc61b8ffd0b5616c461a8037184601ec15680cd00b2306401f8851009e1f3c3b28dcf014d00fe0cc8051184d00de0018c2100122ec40068225051e10dc06b8ffd0b6230d42d58e71186e0f5c0ed8037184e0acc01f805118323a3403c807d183630b40cb83a318661cfc8fd85170c461f6c1fd40519752066c6198d751c9500fe0018c2103c201cc21b800917620034147822501ae013c6d54037800630840f08073086e00245d8800d051e089406b804f1b5610dc0048bb1001a000c610828f044a01b40078199183208043c78db50eaa28ec003813b095a3a72001c003056230dc00682af184e0aa4611828b01ae00245d88c1f00e6013c01b823104e2077c02f87550eb6374c3d28f4304b2014415e83570cc61fe2011c06719f23912001c05b001a00245d8800f000630bc6df8c2d007e30ac11d8022807f000c617805b001e112c066802b003e30d42e58e988047000c617805b001e008c619844d24ce0334611801f010230dc312801f010230dc226800d00122ec423c8c1e804710f403a8003185e016c00680d700122ec40118081186e0a4c2658b850ec9008e00680d700122ec4007801f019a113c61b85ad0d4632243d2880f0ede0cdc300400380b6003406b82b500122ec4027800f004630d400f823f0d4e0334219803f047230ac6388c3708b611546198c2d099601d40018c19062649246134003897204d493280030faa1d7472a403f80122ec461a800d0d4e08fc22f82b5007e30ac2eb86c9042226b201fc5ab086600245d8800d0d4e08fc06b800f18e230dc22d84550d1230cc6168dff0fa637243d287e5210e20f42aa8c1d03ae0e0c95882c5184609bc6b44023801a00245d88023185600fc2d585c7186e014c11d800900de2ec2029c6a5086e00245d880d70eaa1d743e587e90a5100fe0118c2b001a0ad40048bb1001e307c01b82311caa1d6c3d2902d007e085c0a18fc4807f008c615800d056a307c0048bb1046200dc72a875b0f4a40b461b80d7057e1a7c028803f18450146146809e807f016c00682b500122ec40078a0f24cd008e00680d700122ec4036800f0b960fc460f8c33006e08c421c8023186e1a9405280548047172c007845900a500360048bb1184a008c61a800d007e30bc0288c210546172c0f2405180122ec41148c1f007e30bc612800d00ba01440048bb1001e021c3aa8db526123fd46118c3708b23832043c009176200dc72a4055828a021c618403f984a003c0118c35001a112c02a803f1841015612282a30b963f1201fc023186a00342258081186e003c02e8e0d18463d9420880511976107c2118c2d18521104312839f07ee1f6c6e78e02801b01440118c35175230ac02a800d01021b0461b803f184211ec05080a9018a0bac10c8c4e818b104422282a1184632ec20f8c2d0c4a0fdc70783da8153) (ReplayFast.packedGroup 6 0x179c15a836306aa07840f141e583ee055a0f1c35503c6209c7d241e38f6a0d0c55041e190561cd20eec4e1202a07740f0813313b23d644e841e18212276468f89da83bb077408486ab104e20943da8d1d0e6a0d0c4c741dd826641747ac89ae83b706c439f8183033a061c0dc819700f2116c29a871303b643fc7258e051f760c3c1868caf252601d4909804300e5076e6ba871303621cfc0c1819d030e040429a850b0a1206e40cb807908b619742928e4b210638142e285c323ee0bcc18782fd09b606f42f38113254e42cc7d6847701ea0b7c922872906aa076c0ee81df95160cb44ed41dd8c921cd442587ab1626146c52c8a0d16a607dc18341db86aa2d4439a847f1f4906f609184a122e506e60d8873f033a061c1aa845b0cba06e42f381bd03ba154c38981db204107760c3901d033a1cfc0c381b9037a179c059835508b619743948d750d62192c23d856f03b7138446c8d9911a906f6059873f0dd638840cd86b120ea193473d83988373017402d873f0566116c80e819b0732065438889d6833b0acc0d8873f030605941c0419b8e7e116c7258f2323f506668298e0500861acc35a80f4832f3e146a541958d6a1ca20c9c487080a415c254418f86e215440e5418d8e121504348874083170e541c98d030e8506266088415181d05ce6208cca82bb012c86583d080ff01fc61c8cc104ee33220adc3b107d1055e5fa8cdf027e33120a7c14f134d05560258e5e82a709dc1398cee829f416c4d1414981c6026a0a3c6612371050e12b9184820b041486341358c561edc1a040978ca6364a023c0e3008e025a099c22b110104264408229043a2ff2083c53b23dd03ee3258bc481f300c4132826b055a411a07bc609238103b677585a481bf0d8c59a8107063d036e24284892449036632982db0d95035e1e284a881ab196414440c586de3a22057c2bb071a1f0435540ad805e00740944007800e31ac631827118cd02ae0558c77029a2f82055c13d028a2f4a054cd590aa5029e36f86e7063d029687485772279028e90585050e0e0c7a050ce910251027e04a86172232187204ac6eb0e0e40546c4911d063e0e4c82091e7241502066a989dd06520cc4196808113e228144b58707202a0bec18e8087848a0e4a040c32906c627c203ac4c108ae014a039cbe317b501c624386f51e3612a427083b7221101be17a81f7068a095c13d8173060d01b624292d080ab0bec02a40678cae169a02fd06b2521015677c907b150a3e2a029c1b10aa5014632682610c85013e019858904c600fe2028e84807325542908b6a806f00cc68d91b68047192c32c873c8023039c04a400f8dca1b7418e400d8cae49da005cbd50292055c0a7400985663db2003c0071a1a09d467e400784ee09cc67a400596323d8c7b08b2e8007192c75d4001840a000c0048bb11a6214b40008c2b09a230cc2638c3100122ec461280051842000c06785170fca001c61784390ab2118c23384ed210e3d6c3528d351869001e29680011856131c61880091762000c078815318390006612800518420a3c0048bb1044a14b425680010eaa1f2c6da800700a2080c00883dc800f14b425680010eaa1f2c612800518420a3c0048bb1044a36d4617843707b200441004001984a0014610852d095a000461984c300a5000614780091762089400184430002064460e8f511caa03dc0038e9d0f1d000600180cf00122ec4027815b00a200046174005984a14b42568003019e00245d8804f00da0c4c613829104760014615800b0eaa46940a88c33183a110c2658f51000338fc0008e54801700146158009176230940368313184e0a4429684ad0006033c02787cb02ae30c46f38c330886132c8374005862214b4389800301722ea426683b100e1000e036800f006e30ac005800308ae30cc0cd8c190276002c01b8c2b0006115c619819b18320f9c02f40038072008c617803f006e30ac02e800d0006308414780091762089400780550eaa36d47098201040e308c00285ab00f64a946fe80cd185a30a415680af186d015601c8023185e00dc6158009176200340018c21044a01543b64039806e30ac0048bb10072131c0ab8c30807300245d8800d000630841128023185e003c01b8c2b00ba00e46138f4b1846019c2d587511b6a1d5402a8c29001630640c9819b183630cc03c84c1019a4c4c0a340678072309c0058023185e00dc6158009176200340018c2100be30640cd8c331a6e03ea02fc023185e00fc01b8c2b0006308400680d700122ec426384d1186230cc2ac8f210a2e30b43f2846309da3d6a01cc00b006e30ac0cc819d01b5002e0118c2f007e00340018c21051e00245d8822501ae017c614803900aa1d943aa800b1be9017e02f8c2300f6008c617803f006e30ac02e800d0006308414780091762035c027800f074a019c3e78075185a11447a580cd184e0ab403785311a9d01be01b8c2b00ea30b42288d3680cf017c611807b004630bc01b8c2b00ba0034007806707d63d2c06683e9184e0ab429840679b9e00dc6158451185a01d403783ed0b56019a037c0091762013c00680d7007e000c610828f006e30ac2288c2d00ea1d8c3ba822508ae30cc7bb879d004630bc22c8c370d4a0b0c1c1805f1846003c0378c2700e61cac779833b0696080473a8c1a80e712b400680031842))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ed206ac09301a9017602e805b00b2099c78840c3916240443868d53018510d602b900d043a088e1118bf288672f2c5ef814117d5109607d86e31df5108e2b985e90b210616025818480df1fec40287b30f361ec4037419986d245fc0cc43098c7a190c15692c885570aac18444219cb23c421ddc37f0aa1063e0c783711d5d0e76509915c82df05bc44e417580f2425a0b7cc5102ea05bc62342798f3609e210dc21b1eb2417458d421b965e41742fb89ae807b106c01e839d04361f141dd441f90be21843308864883b346c2544419933e478a20ac6e908231254249803282e731040b98c430836333a176c0ef071e0bb20d2c56f034a159a1fdc7450ad2089c2b3405180a2115476f43f98c9a12c21fbc4750d8d0fd62828fd887e329fc1948ada87030e044a2851d1699020e174875f01050fbe03d907c869306a41a4810c87c317ac37b910887bf148c28f892887bb123426c43dba1ce148489343d98b0e103432243d78dc618c428a43b199a600021d6c33113d90eae29b8512874703cc23e4203895a0c0c2748b148403080c10043a186062c2a1cfc42d18f210a2001c4050005056e0ad85e487374b443718f0283db16240f6438da3aa00cc2c48fbc83030b5c0c0830701ce0a221c5c86d12ae045453541118dca1b8c09b8110822f39bc08b811514d10e261948a78870f2ac428e891c86cf02441e283668703146c291895e86c3434c526435fa22a255a1a8c705091a342c29a84f906a10d760868d7902d50cee19d8917066e241a19dc33122890c6619d831886b70d6c4ce832d146d0d6e199832913090d5e246854719b61c2c1a8ceb509b10d2e2e08320868b4acc80f4341862e3ed219ecd0b0a6a49bc2b5433b86660ca44c0431994660cb44cc431789863ad4794431186160cc48a1430b95ba0ca454043098dc21b6c3738d2e844f03c4113425b9c62096a06fc2ff01bd0c1e3279112860b1bf488f43018802454a179c64f1e250bbe3239280853b00b414e42e9886e39a2173c73f21050b3e03b8aa6858b0b6c94c42c3854a36c2070c21d01c10b0639591ca852f1c5414b42bf8ca6481a023c17d008d0aee3248e80855f1c2c2a742a9890a4b32073c0e7084903466b180d08547123490b429f85fe47aa14ec01923e10a6e37891f685330d4445d42978dea261a149c1dd23990a4617e915885171944856427d874a0ebc254427b81c63b1a139c2a31ed109c6094812d00960f52133c6df20d1098e091811f20a5097686f82dc84b7348439e425985be44c2124c5471f6d091e2a58e948487120425d80a681530694054424189860c6a11fc21303d908f67968efc8473116c34c42378cb2364a119c73108fe1ab2118c6591c4108b605683ce84570dfc2384227889e00220cfc19f20b1089624480ad236d088638885e0841f195c169828284131b9c17d82fd02d64882102c3cb25de0f420efc5930f5e077a101c203173a199c5d042038cc219945cd4201973e2e9432f8ba283fb485c20580cd03f715248f741f98e1a0c7496f832083df1bac382848d0dd10796329860320d61d9c64b41e38c224b4a0f0c6430c7a0ab434d41dd89d613c457941b98942057207ec04b17e101fe03f8c391879027e2438f8d0dde3e5c27a85351a163aa496681011ea60e9c26b8eb51f560bec82a8f2080273a444ee8113002603f450390150bce07744f881b9140643ac307860912d627f44ff81f51e5620143d881df13de0bec1b1809f1669077e17a83068373362438389dd037213dc27d84a1093e27ec89c89ef05ea077c28e88fa83bf27e444588870246077c1aa836b06da3774425851b0f6a27d41a181591ade416428a84530199077e4458887072a0e4c925831f0636146c17e91d5048a0a8c4fa8c751ca506e60dc812c812b0bec1b18095166906e64fb85e71116221c0dc8efd039a0d541b5836d07320ad428f89f5251e11c45008da70cc214940f041b9837227da0eece910652277207ece9113ba1c1c44588870652062c4f8401383ba3a444ee81df00260ca44f840819a8a379c848401394061b942b890150bce020419689ef12d641d44ff8013010e4472009c2f513fa2214444835506de281c37d8665213236ec425884d109e07e40f787fd0f6a20c440587530b2239241a183a10b761aac14680fd002636a481741df9d22277480a8613065a25aa0eed0eb12d63a4419689dc83b70c7c19082af00c906f632785a2837314644fd41b18cca07820c5cfb706de062a0cec18b0e8906661b4818b22e1065e32484b08267151c2468efa821307dc3fe87ab22b6164a029c133021100c622d81b1030601e40ce81b921fe014c39381b9032e060c0ce80310a1648fc21640319c96014c37686d70daa1b6c37586ef0e4e06e40cb819d05661cfc0c1807908b60f2c018850b1cda05941cc81b105be49148058d2720be46b2018ce4b00f21cfc0d882b308b6142c0b28e6d07320b7c922900b1a4e3ccc018916a81d73d7457e40538372065c0d8873f030606740c3810102b201e41aa845b0cba14941b185090a16076c029819b0e521c4495a81990dd20bcc187830d05fa0bdc87f839921060ad416f80eb01e64914324856f03ba17140de81e3022605740ef81fb130a25cc4e8814f03c907ee0fd832d13d507ee52581f1060e1ea468e87b30e6e0d0c37e8aac83c7) (ReplayFast.packedGroup 6 0xdc46ef43578a3e2aca1a0c70b06820d5a258c5210a3e249a23cc0150e1a1d141bf8ee6838b005462a8539091a1c2c0e24373802a315429c86d90daa07160838ee6831b1bc479140c18cee1c34060410f865606340e2810f15ee08c44fb8afd0e024a3c57d857504ae3a4451f81f720e61e6440b9179230a12c20c5c51d125104d6325840522ee359a087c015038a063408781350e021464464818a826b31541b941338a421464496410f831a07140878135118604cc210c519160504ce375848d0a8e04cc7ea8dd12486424434b85c50b7a108209ac18d021e12b47cf41258ae61bfc6d6410f826a0acc0c68701038a049456088c30a7213e492192410dd6043c0d9c329149504d60c688c3038a04d42f381b31fa605542908441865224220d9c0af02ab148448f40af802a1c0429c874506aa490432e924318aa02bc42d4135865606340e281b31186179c3808539024a13e492092430dd6043c375853924821974380874506aa348409a924302a904d64f88135145215cc220422b83ee077a0aac01506aa315419480af13b9043e29c91d3002a14e43a28c5506fe363417b847102aa07e486085c7021d04d64f88a29157a0bd46808abf0aea095c09a41b3802a1c0429c874506aa490432e924318aa1bac58d8abb1a4227f446185e7015f02bc0d9822b218107169048fcd038a0a6e55a8e91095d071628f8ab31d220ca451e418d8536063457f81c508d3146458a41c595fe07142908936838b005429c88d7038906360c68afd08f23edc23444798a7211e2234c18d08d111e628c8b1288d30cdc56042b38a4224d20c6c18d056611a4460844688d31464222c8c9088d0ace0c682b30a320eae19b8ab885670cdc55a418d9f9a0eac2fa829b0656063455a846905661112234c5390de61bdc37c80c10e8a2be4579865d06aa1a1c24686cd15f5111638c883f0ea61c34060865d207a27dc7e98478831b0634159c4e10e1a04920c6c32b05360eac2908445002a315429c86f30dee1be406087450cba0d54159837f08e211a40c686871dd224cc7e7892a88d300544988b071faa3ba2222c5210bea1c6441f875318aa14e4234844508ff0cdc48f4469802a315438680c10a721d14159837f08e243042fa871910721ff408783b72212178c4988b210d1a3ba2087cd670d2e0ff48d9842b02f2043a14dd2091f9a110c55a920915fe0a6c23c44438886482222ec51f15d9110e221829b0a3e117455944438a3e2bba14dc70d01820494281848d1d523f4414d43ab95ee0eac1f0c51916190eae00a83ab15ee232c29c8521125e071638680c1024a1d1428182b306fe3f540e243ab95ee147c573432b87560cac221913515210eae1958a9311560f8428f8a91099e0dce00a87010a72490c8488fcb06e6315c23891870756369c08743e1952e2a741958a93098a133c00a8a8f0dd622ac29c92412486424432e83550a42246c69089ef06fe11c48608ee90366063405785e915310cae54b832b153e2a4c2218a91099e005438682470ca214e423783e1018244043a283b70d0a0dfc765843087c314e406081251f8619dc2708a9907c22a6a195c32b098a2a4c26788ab0a7211a4290891a88d300547e58da71dfa11a41b8432b953e2a3c1958a8f153a2a7c23f8a93098a132c267c5191529132e00a870d115614e406087451fa61974159835506fe27bc057847103664302262ca930a3e2a4225ec6511e0228fc8758327134512ee5218327134912e68d88aba896f2bfc3288f01066228fa25acd21112e0352195c32b143112c64d1907515f112be1948a3e894f09e464744a1802a062a23fca970bea2a7223cc32b147d119e32c8093050d11963a992570d55118e2f681f3056e09e613c880488bb0cac51e4447802a48da222c0150e123f040c687450cba0acc8618ee88887147c549444183ee04640ef443f877a0f140274205840a359a21dc45b1be10fee202803f258e144a1d0c015082249d40194169a102428c319907e809f00541e78f0502d2013a101c32b1485062638084fb024904ae00a85d2824b005429c8c5507f60302061c203074102ce1de84a280bb0e3c821405b93a60cc44c0405981fe04ea02bd1e90275014e2c0864d0c8a349c381402583122ef200ac025204a009438380251b0e014c01284fb0029014e38d8024804317a47d34015802a0084097925b018622fc45481cd00b9009602980c3004a015c46a8059071e22a409283311125016602d80590635015e02980c300b6016402b80b30a0e028403940b3804a030c0e6805900ae008400a88a900e604bc92c8502804b02cc92c8024816700540108129025500960128059002a0084748812900ae140c0054025890e3a4402c8015004204a4454805700161bbc39480b31c5212a4012850e886b0cc4524412b80a6030c02d8059014222a2060c5390e8102861c7831a80bb148442a405380a6016c02b80c100ba030c01080150f0a028202ec05300b6015c02e80c191aa3634125833110d1017602e80c3018202cc92d812503a60e6202ec05300b6015c02e812b1136092c43a412b8186008400a87850255017602e805900ae141c005405d80b2015c454800b0ac201742814053886a086402d805700a63c5421d443d846a08a4675443b8e52016c02c88a0886b10d4114900c8873195c6c944378a6a)) (q (ReplayFast.packedGroup 6 0xde629a83dc828f095c0a3423d85a64a6c85b41df8cc211920d4c1cd1f2208f497441218d121a2c06640a38d123f942288eba8047008c0ef80a281833e0413540a38046028c060870106f2121c0d482e50dde362417b901509ee363430481210276076a172c2e514520cb44c84379814643d406042e586520ccc4bc41a98a9a42440d49058832b0b946c240c18182028c838836f00461bbc0ca8392859703c416542b78a3a24da099c5051e3503061bc80c1072e0de4060851d07550306099837902da008c05186ef0e1a030424392970a723f0c15b874488371a147f04379a076008c76b847f126d077e7c68446815f04540ef40a3814602bc1bc441385be0b34066437986f23f3428e844486f3215c22341f9990e1d0a051c0a31a8a04cc1bc80af123e028c01181f908250de60518d450046028c0578337126e07e41cb42f9963a13cc58641f9890e3c6c94b85392199049e6248270814702bc01181270146247c0fc84fb082507e65618d5320c1028e09380af004607e427b84fb05f2147419480a314850be6194890901470bec1bc80a305f107e609381339aa640ea093c0af00460c2427d841b00460c2427d84f7004602bc099851d11920ca41998a43134a0bdc09391608267215c49683290666146c48488ef124e0bdc093c3011b1a049c090813303f1106e48f84138a3a2ae21cbc51d16290dee19b8b1c8563015c18d424f816e0ac43f8824e86133a4481d41b3828a04f45eb417382561912012c173028a00945e0841308362efa0c4c5430e89056e1cb8978815f1c340118f8d09424594057412589d62b8a057c0af02b61c0401186ef06f606240d98a8f116a2b045148ab905ea10744f881f7065a1c844c88ab720ea2af484481250ff6120440981430a362afc1848ab2883b06cc0c48ab900461bbc690851b156506ce05781b306521072184ceed061110760578189148612c44ee88950046056c20e87010dde146c51e8333118625e42f39075148e121c77683091492095c32f9185218a40f2184cf05080a192c0b1812b061112c60c480af00461bbc6908329069910761948a188313056c0c48022872f07dc4b5437b815e12e21b4cfd905b90d36521851b1479096e1288e6b0499062e128824d008a39aa0adc0af2075036e37180da8267082c01940fd8dc61b9c0ad40e9a5e6094a057ced7004704cc05780e901fa2bd48ca8023031504ce07e80e9015e1074099802386d2096c01186f10db61b541a6837b22e21d0c1f781c9072e03cc0448d9102ba061a0ccc70d0331043e1988a44815f02bc087449581ca026a20ec0fd2411005600a841c87df00541f74175802a05d223cc0152471105600a8414882300542084199802a066220cc01508310e3600a838c84e700541394263802a098a104c015041107f600a81fc844f0054113423d802a08f20cec015033903b600a80ec820b00540824471802a3ba2234c01520a5118e00a91c4888700546df4009802a002201bc015006d110600a8c06884300548f643e1802a3baa1efc01525050dce00a9244839700540e54371802a33c2151c01505450d9600a8c6886bb00549094357802a0d921a8c01515bd0d0600a8470865700548ea42cb802a43fa159c0151ded09e600a8fb2848f00547a541c5802a0b2a0c7c0151d95063600a8ec882d30054760415f802a35da066c015019900ce00a803282ab005468d40af815e05540c640af8a4205a407480af031a1104375902b1e46057a0c6d03b02d302bc07486f11cca12c4378902b031a057a057c0af021f2ad407e8af5031603a426586eb031d02be057810f02ab03a40aa86eb01ee0d5a057c169026605a4159810f02d21bac0e28d21226602ba0e2c4b102d3043c37580e902d2063e12d920882d3043c074818f0a7205a20c7c6eb01ee14e4840918723a104d6905831e821f04d409980e9021e14fc7724135821e3d7c074410f81fa04cc07e842101fa48241f084e301d2008c28c8b151626059437c85f52366043c0af8b11012644240c183b7231a42a2087c1351e0a061424983d081fb03a429c8ee481ef3484718815e81d303dc07e81c5125203a41a8818e81d3071407b892901fa043c12380e9031d091e49480c1031d071607b810f098a03dc08780fd038a04cc074c0150e02091c37585390e8a490c7e182b7252e09e424984950ca211bc880908b034643ac765843104ce03a41e842b7835205ac24a835c84f314e494b91cf0a25071607b810f018204ca07bc10f01fa03dc13c8ab5038a12f490440f7821e03f407b827986e209247cf40f78656043c07e81c507c2146497f8ab913f60d0458880f721ea269207bc0151192118c13c8b0f15ca194407b427983e60adc13c8c5a86831b140c686150975071629c8c5508f103f607e810f096e0dca0c7c51d15e903f60e28fcd026600540e2810f06e619446958729245a1b5412383410a8e3adc0c78fc308023c8423981c90112364426a80fd030d0d061b9810f038a194439484b51e023f3427184fd07c214644fd8a4303ee2eba0e2c10f06e6071409985391f8643f41a08502838b0dcc08786511e02071423485190407080c55c41c58a72071484d4373821e110c57083df06e62ad4265c33715fd13162a38fc30681110e258810f08860dce9048371802a14e462a8da706e61ca435f847508da) (ReplayFast.packedGroup 6 0x110c05f81728c7310341da4637843a301231ac0ef24190ab615682648097012c1e840d9850a0362319c8e90a3a25ba318c9670a3a2e32063c0b7018e074a315c7290682196a2dac23b046a08a4673403d97ee2ffc5db8bef17f22fd42da803c8c4f10ac49d4601964e1802312c4ff1b11188e60a8c130c4a303230ac0f31d49183e32a8d928c1b032c05c8d591f4118065918b3085cf0b9c97145ff96522cb22fec3e106563ef22fdc3c902463c5a2b6d12911fd027e7cb83971d52342c29a809f1c8a15b22fcc9190a4229aa2fac7fd102a3ee48d586288be7121c2eb83a70a2917be17d8301065517b67a4846908410a8606a8467054234ba2a5d0e90a9644ba2f5c163006517a60118a4e870b0e1435541c18382147c28c8b4a8bc301ec03b8286838b0d4c0e292e50199177e28f8b5a8bbb147c50545d993c214644f245d7890e47cc82c45a9a01616a2035c06b1b3637548da45d58246047c1f041c19676146c5b341bf836a06fa0c0c61103010656328819481bb03740e042b3868e0aca176c2a505d9174e32b914a853b00bc14e43bf80462c7a1a3c57d077d0aae1a382aa8ba312248db420985fe0822052c667014907f624681fc838306440e041bf837e243a229c60723350b5632c808b05a904c627c840f019204c422945cf9b360a222e6c0c90a2d11e634884788b93140c2b745c3a4f642822dfc661104e212c79386aa82fb05f4140456d82ee15b20b0c0b502c113b627689bd0a3626ca2deca750a3229922dbca570a3e29922d6cb7f0a362d0a272c4e50a3214844ad44e596ca14744a744d38b5a139426945b39216148487845678ace44944a845678a42148c59d45658aca159a0b3c1670b66144c3738a848b67059c28a45b18036494a2d7c5fb16ea2f4466a4547a3922b52296c5470b5d12c6258852d168d16be879894c8b5b13944a745a394a22d3a2d0c5a112ae147c4a445a18a42148c5a045478a4243ba2a1c5470a42150a231d2fd08c62d8a2a8c55110ba26f20c0c6530301163e49c852315e1062e0c5919a8aff2abc28d8aa28acf2cf429189528acb148428f89448aa3148428c88f48a93148428c89628a73148447b44bb8512366c12944918a422442247ca310a3628aa22ec3c106a10076748801c88370834126401d803a123c83043bf877e16821ddc579201e0e948b5437b8976445c48642af8dca076a0b4c3bb055e05a456680cc81db047c09180ec849f1244113416986fa106a06dc3c10a710076198845d0a920dec0b485e71d22036c12792270782007206dca4b0bde291a00ec5e705761bb400f87110af208448b680db244a403c918922f052200741f180cd002a0a9c2a845558dda3eec2bf83708aa32104645445d82d2179c83583310aa215541bd8afd06f6117477781688abb104428745518aa215241bd81690dda179c3888579042245b4807922f08b24b2c158455182d215241bd824f066215542a8455986aa3bf22aac5ef1d22291a2a8c37b06623a44525454f85a61e12262cea921be1312225c44b1692147c5b2454d8a9a2da428d8b3c8a9b14648d0424f8e26179c108916d201e0f9c93b86490d320a9c8cd9197049d152e29292bc8a933a441bd83312305151e4d9852311e5150e28f88f08a83031c05a82ea8a7f02dc7634419877e106229cc5790792055219bc331066d14ce0e3853b0ad514a610680cc89fb0ce426d44dd8dda15ec5804337866e28b2235c36d09f9089e389922a81b3495406c822721250dfe239846b01990dee7858168835b0cac26b41898e1a0dfc0c44169835a05a455d871506f506b62f58169035a0cdc55e44d38a3e2502225c5190a362ce21b0cd73160105a61b0816906c6112a0cdd20b063505a61b081ad003e179c0b4852906d60db426e82e124463bd40e780cd08da134c364819b247914be1988a8882d30d840d6801f0bce05a4294836f06d61374170852f1b1a3bd406982270d96191c34e845b08aa144a297c1ad0a5e043a298c33113050b2e053806482d30d8426e852906da0dac2f382e10d920b2c00f8f0d073205a43288715049a0c4c18a92090a62141478d8dc104a514c624284de8a5f17ac1988a4688a7416422984f88a5b147c5b1452b8276029a0b0c1c302c23eba0fdc48d03f514a61b0844b87260b8426e41eb83d61902165c01f08960b2c06645179e2e4aec82c44fd83860e5227cc48720ad06b60d684dd9d221372276c5190a3e26d2274c0b5235d139e024818689bb016c2fc84db866225e202dc7150672016a26bc6ef090e1ba226aca5d0a3629ea0aac6ef02aa1082269c7270d95133e3718263094904d617d8135069d0c7632890fa85ef4adc25241ad86c2179c1088f7106c20c7483082110bce0bdc0d6867d1f86417c2ef431d86c20c742679061035b084438885e70359133e2f382e1249d0c7610887110bce19f47e185dd0bbe160c72641ad85ee354c18e8321035a379412644bb8a42441a1b0c33109761c54748836089973edc22d9070898b14d488644bd85be0e4225dc3311d22291225bc5370a1e4bec6d384070816438a085c163021512d628c89be8963146c28c8b36894343b4488448f803e111a23fc29f24011066195841888cb0cac3744463a5fa14844ac4445891e118a20ec1cf05be0e621eecb110a362baa1d5ca430a3a24221cbc4f51d2d))) (q (q (ReplayFast.packedGroup 6 0x1ac474880490dfe066c7858693003a1bb41e487f103c2121c39480fd0b3e3ad42c78331036629245438cd081df1ac474880490dfe066c21b8007072a0db403382df00921bb41e490390e5208242cf859d04a20c5426b40678d623a4402486ff03363c2c00387150cbe19b430a8067071e03bc0e38e07001e0c6c2d38eb50be5019e748801d0ad614941ca8355108e262202fc553081e0b72024c0070d621c5402f865705a60b6c16480490c3e0a1c44c92d3162e1b7483b405f9276019c38a8f0b034e06b40e3800701de0e3c3588f0b1d22017c0339191092a007413582cd05ce09d4122832284eb04b46878d0518da32d413a8bce86472a3419e90d51f8d0b9e90d831b048a169202fc05f127506860d0831a837b0dbc3869071054e321c17086b923be003c0de405f9e1606b46b1806724de071c003838f0dda1ca42cf833d0a56017a0d6c0071e16019c37687150cde069e19e850281fb145494e851080cf001c35882fb06c63cc459a91751ad200b418d81a70645001e35886ed000e15e4388832501fa195c141828900ce3e6c04682e7078206b2173c71123320f341d483a521c206ec64185e481fb1ac41928007088a1e1439e86030af21bb438a853f072603f41cc836b06da08fc0e48f8d019a0f7c282848507ce3964173453f800e11147c684cc87bf3c6c09183de899b0f241e087110af206b2222c007064a3a443c2827b06bb1b5427643258dda3c7c1928e910d62001c076835d086f078478b435d800e0c9435880ed0af21bb407e823f1f1a036a192c00704d609ee303924e84d70ce42a1423f85fa08fa0f4c44500661b9c1f284de81fb1c446d08d6904d609a469480c103d2032c3ff8325099a03f2076c71105f60d8c7988b351ad24b9c192400798a6001a04dc20b22f5001e07686b1000e1c5421b87850dda0e4c12c836b0e523e3404d829d090e17ec8c0840707c20d7204dc3c9013503b638a8007086e3c2c30f86b10f0a007476e8f8d01da187c34983c1079216741958fbd0a0a17fc68c40ed8b4e1b8c07684a8800f1ac438a80070cae0a24020828321ca06ec125853f0cae0a0c849827b0cce48120edc2fd042d001e7488007066244ea003c437000e3a4435886ff0336078478b83c90dda1074394809b8fe2167c12940078e0210dc38a90e50c3e1ac4748801d0dda07847c6848700be33ec78b8eb501360f24195839303b6368418a800718fe0cc44b44701a28e10da113c4851e120bdc11346ff9f2e0aa424284f5044f02b41138128886f1ac47858437003a0e4c1aa836f0a9a07048508b508093187c2d48049243d1a7e1b1920483370bec1b18f311ad2066a29fc61f0b52493429f44378f0a1ac474887151dba193c32b812d21ca0e4c1cc836f1b420524349833d0a061a7a19ec713067a04dc21b437d8dba1b941b7837d03f11a7e6308bcf196e1a7c2d046f385f63eea370c1af20b11b665278d5b154114be7d88fbf0a5d1b5619785a28da729ac5338a5f23522982366c1c324fd13ae275892a8d9713c491946c587220c6c0e3926f1a1604ea13dc28904f60e6231ac36322ce18d41c9433d9a160cf495f816a8d8725fc360c51912f91afe4bd851b12fd11762fd845c8d77147453a46b7a312290a0f0c0ad0261043608686848173101407d81e10172113c1cf46b18c923b7229fd2350a7e09b22d3c5a50b4e193c30f44c997f22fec2ad8be6816b1324190409d86821ac40c7856e8137027404d801901691ad628d851914111ace27984eb13891ac61a0842c8823240c28e8a1482f7104420085150a1e476c0bd86ada42210b2355cb550a362e22353c6fd0df62e0a31cc7f122c5136631c803287ef1c3418f90f70e890d3e5c98791000102d605a816a820b00cc08280ff09b1072e0c481ca85c70b8c1fb419b83360d3a31cc4110c7103e609580f900651a966dd927d100d0df6386837d1bc1096e30b825a8d471c4c29a8d0b1d6a3ed22a4c571036d0d7e2a4835e8d43192c6c943f7a3ca0fda0dac1b512491a7e26986650ac91096292865d0849041e08380cc8b9b2d1428f8b60868b17341a241d189c23a5c06141a5834a07442b7442fa1b610ba2e6d29d0b9a42121ebc07907ae302a249c1650926103428a468796ae146c5c542ad855a2dcc5b845878b0e03e607c8686817302dc05c869a8d2b2d442258da503810ab65be8b7716f506de3258e85055a18f20dac1b7036a2b62348cbb9028a01fa1f5c3eb1d263c8406581ea8c8b0e4c1ca82cd038e0332228c4510c891a36296856509a636ec2d0468788063a12342d1fd0a211a0e2058eb8880f07ec20382a28703250c1c089471af644fa340c28105121934697467d80fa01dc01288bc8983130479442ab8c9a0aaa33bcd7b0b4119c63258b5f02550e8e33683a2847308e433846738ce608d41148ce88ce72fe410e8c028ce31c3c23485e48cdf15bc2b480f31cee1136226847a84bb130412e466d819602e4175421f843e2eca222ccf3088a00ca173c70f05ce137a335c08908f919a65978aef08c22c521d7c3af0a1d199e3279192843f05bc10f85ae82e74afc0b9462f8c5e179206cc0d91dc5101e20380cc8cc7186c80a465f816202f417542ab87320e4c02382ab0501180606383908bff18042ff46438c9a42da31dccbf198e09d461d444388f614ca0b9c47b089e) (ReplayFast.packedGroup 6 0x117410144458a36296a1c5c38b08a60e2c22280930cb242dc2228e91040608dc22ec519066d11161c5844508a7153c0bf44459d22111422642ef8dae0bba227d1d30276099c287444d8662168a222c0970716111416987150a0a163430b871104223c6c08f9201055608f2224c33120c5111638a8e9114b6146c101443f947a147c51f438b8b1a05fc1538659087e0e2a221c2110e220e4494391d7211510fe108823c88771c442c0815525ba1b9c17b438b8cb24b6c748801d0e2a185c142909306aa0dac1b6837f2206197404b812d0526140c6cc838b08732eac39441bb83760b12214c33106f503865338a6501c229aa213d22d25f60332212c02d05fa082c900404b87a2012c8df410181263cbc08081828813192c216863d1d0a02241f74205880a192c10244078926161a0b2cf070dc605920f2d1d303c90fa6049864b216d0ba6059835081c33ec441f8753101a20e43fe86f50ae63cac2f186a9217a19942dd85b901c2371c17441eb8c96032c1ff81eb0c960ffc227842887cf07ec7ea841287bf350c77d43cd87d234b422b8da68753109c8ab4101820242ca1d0c6511ad90e5e0fa8a4882cf19b469d4165880a03ec632816502ce10ea1c0c487020d0d5e20e92fb06ae19121bec9150a42299a028c40502ce192c7cc872900a2107436b80b9024203ea1a2c9050a42287219eced50d76244a19ac525226d0c9628e88ea81af36642128846809f17442438f1701ae013a18ec46f21ae0c72191c487087e359a028c6591f321ca436d86d700a10c5624384050326407c1db802d0a921642130c5e315110276237853302be19442028f190cf219ec281809c82bf11bc2998f930ca20654363839f07fa057a028c2611db601447a2835680130a1476c90931dc619e40e7800880df01bc647430f8c160362178c4f50a6a049a173c52306750b6e2c084208563294c19789b4855f073c25e42a79d220cc48a68a3c854b446c351429786de1c347db828720e21a3c106837d05610a1e108928723ae43da074c0451e2d01061698ed3083a0d8c02080e90495010616980410fe2190c140801b240909d616f82cd08860332139c56d0a3e23f2128c7f12072010c78b424f843a053a116c4a505ee08b425142418056101a04fc4f5013d08fe017824e8413161411f40b3891202ca02ec2a500b9079662283a080a7014c75d41c18c220792052c6fb014901568b28054824f049c78d41079f2212dc08340e39dc6424c6ac80e304f106f624381e1068a10da00ac58102aa00bc75d836508120054066804724fd06ce3778ece835b3e0c30c8c7e821b3eec246810c834f3a440039060833b0d942ae41998a6e102c16e418b8676148c52d417f9d224182098c131066a05fa098c891065e21ba092d2f9032e137407e410d861e137a076ca6d065e1aca04dc4871e2e034c342405f8dc6175425440498dc60aba003c00709c2017c02487151e16026c07691dc813735f40d392e880934bdc00384e10d620124077809a81fb0f241e085fc81374b6478d83d5074e04c202fc05f0136001c27087150f0a03b690e830303a23c241e483c1023e17f204dc05f000e1384748809b243a0c0c2428227099a128a04dce91000e017c04d84eb0a46049206dc1c724fd026e7cb82a9072e1bfc09480270999019e243810d09ad017e003871500921e1427740499276001c35884e10e2a131414940078d62001c024836f0e1a41c404d805f1e1610e4033405f8d62001c024836f0e1a41c404d82a70e2a017c32b82db05b216a46439199033248d403b847881370a9c17080fd190d017e3588049000e1c341b7805f00cf197c0ce405f8c0624f40de4049a5ee1c5402480db00ce001c358873d2322017c16f82cd053a3e3424385fb01da14148c083c108ba0cac04d40ed8bf63e3420385fc80bf3c2c336865f0bf6058402f83c10b520bc4785865f0cda058402f84870782460414e85fb07c2128c12e8b870b4e1c4467d873d0dda03b4069850b072a396426f40ed83063ca41c782730481017e2fd832b0aaa017a06dc04900ce001c7c880db05be0b3477e836d090e12dc06640db8dda3c7c02480071e161854748801d1312369c2928559108d019e97b8f0b000e1ac406d871100ce181c108845303160eea06dc0491e161ac400382b51d22007403382df059a036c7c88efd06da03340d9815901da14f46d38449054503b677e8355039a459c78582970e3220e441f87b50ea603b40d641b3839a3eba0d6c5371b4e117c35785df16f903b64238d990a4a0ab46d3851f08be2a943578d5b14b1019e78586b1000e0ad400e806701b715340e08d7b16a1019e003871500923c2c30a81cd0ade369c29a850280934bdc003804900ce03f4301865f088d019e03380490af2001c35880ed232208fc3018e9101fa03b432f80db086d069e079844c80cf1ac40248603000e0ad400e806683171c44303821122da0b3480783e70d3103f630382110315019e2b386770ac9012600386b10e2a0124033865705a60b6c16c82c90b52187c76383c925a6493414386dd04da01ec06f83e080cf001c3588f0b00ce0dbc3869071054e07e2033c6b11e16001c15a801d0e2a019c1c040ef85f60d8c87c819b0dba3ef2033c049000e3a4437f806701de0e3c0e380fd05ce492c09d848b095103f6003806705be)) (q (ReplayFast.packedGroup 6 0x77a130c01d1f6220e440a848702122924038905707e60cf476886292516095c3308a2483a3000c19881d082671a840774003813205fc004801d0006041409987ad04c20cc452485c313d509863d68fb11072121c0848a490b86121c0848a4a8267163419885e8800705fc04c8009003a04cc7d888371a3a098419889e313ca0c146ee865d06aa44644f591a90b8627a40018a4884c31bd42438eed0dde007438a858d0a0a460417483b704160a440718f2304b504ce004801d089220e41d687fd090e007408484871dda1bbc00e87150a0a460417483b70522098204cc2a7003a097c7d888371a3a20e440a87b50ffa1bd4004817f02c2467c2438283021204cc142809902ea038c524854b028e095c768841714ae4a2c52c4175823e048c341838d082610346cf8177073102660b0801d00e23c5c52483b701321a0c2c8815908261b441a18355072207240ba8e39041a092a141c33113ca146c4ef413384be00240bf919f003a058437a87150266048c1414285943e146c50d4283890e1c542c6850523020f3c1b483b71c82154c07180cb08b609ae13283d884bf0cc426a4011880a359c7d681b70036004212ac633065e077e47c851d13c907468af8a7a838b03cc066846d05d506b638982a91f2e04a417f81370642084437f417d8e2a0cec4bb85230a42296c19b84f505523e5c37f80b302520cac914404f890e163418a8efb1e0a013c191920b0abe158c847807282cb1c442c08425036d04263fe810922824022082c4851dda3c142038163071903b68de8a7a81c71c6441c87fd2212402452440d98b1a0edc8848591149215c4203840502ca43740db40a38c1619d200aca87149100267488009003a418406c801501c604d4076878503523e4477e84e1088e0d541b6898906e6170c85e8435038a193438880a281db038c15880ed0cb209aa076c0e3056248cc004906101b204d400e85e1088e2624076843509e2170a076c0e320c203b416c82b1025a002400e8ecf174e2eb2076c0e30562418400a83990726071c0e7836b04d6348c21340e3a0c20054169878503a24184169800909750056830801505a603b4071865906b9038e2f09061002a0b4c07686cb01c6002406c8135056a05f4388801d088e26241ae8d7b1f62024c21a883f01461d4c1b986af0386117c080843081db038c004906101b20054169813502fa364c32684351f1a1bbc00e844713121bd42e185bf09c203b43fe84cf1e1212147dc8b0102460edc7f840e383a210a42f086ef0012418406c801505a604d416c817d0e22007422389890dea038c24282a7052206b421a85c303be1984270884f0e5e3c2405982f70a4a04120d6c7110b02028c1b381ac81c7002483080d9002a0b4c09a82b502fa1c4400e80ed1f6235ec41f84350ea6160485d865d1d76353c2ed401581c60a1400a80d506b9005614290611f36111c4c4800901b204d40be8711003a1bbc00a864d07260e6421a836306d6170c27080ed1e1212144248680802b038c377828520c23e6c22389890012036409a86cd02fa007415f848505060a2406a90a704aa02341488015086a1a7c33090cf07220edc02384a8802b097c0908014857f0a148308f9b088e262400480d9026a038c366817d0e22007438a858d01da3ec441f81df086a028c2a9848705ba3bec1fa428582fa002492740e38852038c0e8c659054d038e830817d1f361bbc0718485054e0a0c1448091052206b42c0858308d21a7c14241ad890a1bbc58084790841038e004906102fa06b47cd844713121bd406c81350e22007407680e30e3220fc0ef84350b0206ee2438067114649fa0d6cc8b07260e641b6928c82fb002483080d9003a05f415a82d3026a071437b81ad0d961c6441f8753217619743329071131106b6830817d05a607142b9800901b204d416482b5003a1c540d689890cca42ec41388290ffa20ec2c8852f076e07420d6c70d1b2641c41b7864d190d05f615f90610012036400e8f9b01aa111c0dd8135038a262437b835d0cca06b43268393073210d41aa90a1213e1384076825502fa3c220d6c00920c203640dd87150b1a0a0c0d684da8377418400481bb04a6173c32683930d3e366c14042bf88520ac611b82a6850b04dc22041c5867214c20ddc20b049906960fe824106e1002600486f120560692098c0cd06e64a22004c0090e2a25dc0e2858d037606940988ee32126071c0e7836b019a11b433f8ed8838b3a440d28009003a1c54098897721260dbc1b5836d06aa262404b92330d96147c6cc865d1db20dfc28c82b083771c5430e4131850a04c20d2c0090e2a1634310413586720cc44c240e386c604d2004c0e3038a194c3058353034a107488d8ee32126071c1b580cd08da00240dd823c834b0b5c3298e91003a1c542c68a350ae61bdc15f846f063a197416a828901aa06946cd84e104961c640ff919c857f3a4438a865314b6147c6c98336838b038c38a858d0c2e08440bf848905a61e1438a858d0081038e0bf82d30716071416282bf01aa038a0e2c17f0716424c1b6836b0ca6446c16982a7047a071439482ef03750e2e0bf8e910e2a163430b821107161134244c65904790e2e1c5817f0b1a1c5430b86ef090a114a23cc1290ba1117619888a688a7252c10882d3047a092c32683931b360a4490282808407) (ReplayFast.packedGroup 6 0x277450c8359026900de01b810882171c1c37586e30dce11fa084c243053500de18480ef1d22089c2c68e9121d61c1c2128037090e1c7c2f381d102160ca45628abf156e198437e8527060a3594425845f021217d432c89f082173a4452481b90215077690586e1002106e638384251d221c7c2f381d1148206be330830510961ff41d58fb9076e05ea085ce91149d00de24381f90a3614740ef81dd02ee3bb40bd81b9077a00dc195816323a6042c0d7801082f73c5c2438eed023e00cc200817b05ba14548ed83a9242210aa11ccf21021903be07780238b1a008a0efcacb065229620eec9150652248a095cf170246047c09584d881df0c2407780fb9e3a3a44390823903d103be184870721d61bac748842503be091c6c3871f20ea179c0ee825504be03ec28f852101de108c1db81cb04c22422077c0ef145103ee28f832901f638c456340fb82320ca427084830a4203ec1db81cb123e09866b38fad0abe023c0f2425f949e0ca456240fb81f6108a12aca4b06522b020eec4970dd616340ee85210b6e244c95680f7080a161c0db82050dc6157c77d424783be090e74882398a32089e55c8329148507e653b832915ad077e18487071d22077c6c384fb03d1077e0ef829a83d312bc55a41df861243ac3838e910b1a06b40e841cb839628f20eec329157907461a681cb0a360ca455c41cb86522aca0d6c487007e3bec78286e509d2482c6a0831f0646362a0d5ca8d02ff475c18d920b21ee14420bbc0b306a20f1409184aa82eb0e2456c410586ea2b4207fc2ff01fe04120b2c01905ee1b9c900414791ca3e34470406f83ee01ba077c7fb0ffa347441380ee81f703ec40141358e9a40f2099c0f9006607a41f2823881af08c449d4021889615345a880d70041028e3888211014504767d681eb0cd6359a07dc7ed093503be33283852131035e2d181f70d6a177450840b98ca20dfc066828b073d029e3498477000a185c10086691a2d02662ba81f7090e415c1c383f305ea095c2ca90a4807f3bec07d803f1e0a13a40d583ee809f1c4437784871b26196c2c086e905f6407c6a7862e8023121c34240099722146c5ae40038b1a1c54004800300f6005c0138077016202f404c80a700223a444bb8877025e013c7c882a71f1e3e4c0008c9905d6334a027c0110006005c013804e814f0ce44334099800602f438a8e91053202647c882a71f2600447cc80a70e1a03141b78fb7050e07e2053c0110132000c748807d1d52027622e871505323e4403c8b35017601f4013801d0276145491d80a70a4a0d544238331023902660018e91004e005c008804f825e45f421440119f1a000e748804f00221b2c027801102fe000c27081dd00a306a438985351a1612341bc8569189a435475a8e25041a41da008c01d00a205fc0018fcd13123ec441c87fd0dea013c00480ed0b1a0a9c91987150a42240469285970b2610d41db8571013a192c31a801080a30264027800302fe002400e8fcd00a2123419885f90b66038c7d88f1906ae20e45248345102a035a028c17f00063f3404c804f00120cc42d980b9223601440cd40b981c600747e69063107220542d985f9068a02e406b8a4881c723e429089e081af16cc12b814723720df432e815e81733f3400e8715013a035c325840502ca0d5405c921b0dc6482c7824099809e05fc001871500e31e140d48efd04b20b341b680cd096e1234281404f800605fc02784e1001206a407186ef07aa4b647b582a6809f0024038817f000603b415383310672026400e8fcd05e204cc4c4906312ea20e43fe8815009e04d2076c01d0f0a3bf4223835506d60db44c481c506ee211a038c17f00060cc400480e101c601c44ee40e38dde03bc71882a680e305fc00186ef01da002419880e1035a038c00e86ef01da06b48318839102a1ff40d6801d054e013c524807109f20fcc76a8ed10c52095c511866125162892071c01d0662418c41c88150ffa000c0bf800914e20eb448c86f90a462974099804f144e2924071857504ae0edc3168f1707e613e209aca490aea01c412b90c909f103b6062907106de132c0c482af03960a5c06640e18f0a036612c82cd0701000e748817f088e000c8ee800308520cc45218009003a0cc400180ed0dea05fc19c86c31f6220dc3f78d1d0b46146409a84ad091a07ec7ea83e701b203b47d888371a3a20e440a85a30b7a03842a583a12232292412c8247007d036600e8fb110721ff437a82112516092c53380d91b36170c7d68a48826b14640768a5f0a4e37741aa911904861b4c2de871104224a1c14391d723de04ea001c17f088e000c27e409986620ce44b44003890e000c27082f71e3602640568271065603fc1818227020b08448874099800600242c6810501320a0a082c48709c20bdc37787150f5a0ba4105829104b502660bf919f0006138478d83d5076e002400e816104be0cc453681750be629240bb8fb91dea1fec40984f3143e051c53b4003890e05fc004801d0006262437a8fb110721ff404c82a702660c5421a82551f3a0424192897e8133007400189891f6220e42438009020a0a0c0848098820b05fc0018989090e002400e87150f5a04d42e18435020a10143258efb0a0a476c8d186ac81330ce435f400382fe002400e8099000604cc0e88fb110721ff418a82610662)))) (q (q (q (ReplayFast.packedGroup 6 0xc041a080b90b1600e406681cf00c217bc20a406180c2021407a40a19e3a00ec6c4907501421684269856705a6369420e839907e638a491d40c19e3a1c1c80a84471da606ac050824501b60302074c7851dfa11ac16982cd0c5600e2028c003004200dc03880e900a2342c24683570d460c5c108910f06924a1a074c003004201c401b803b01d202e4060836b068203340e785c881d3071c29d918e818302e42098392817314dc1fe923a80730e3c97a8412804316340108d8909fe1c1c6c490750dd612341248361007225741af80d709ca448418b901f1f6a0fcc19a4039849243ac83a825908d600e41aa836b019a0a8c7ea83f30d2900e637587291da60e4c1f3865a80432cfc01c802105a60352010c039088e2cfc748858d00423f541f381fb01720e4c1b591fb019a35bc0e48089032a058c0c38617254e094a05cc1fb07ce3f5410880c1019a0dac05c40c19d2235bc0e4808902c6061c953824a81730f9c1c940218072467c748802115fe146453c8b8d15622e4450a8b8105ea0b0424c4021842200841b680b32516028a059c211015a1c4405385e4815b1b8c471920b0d09029e6a780ad089d028e965845b08aa113a010c2110e224a1c1438a8d24161442002c009004600849628004813f3a440778f97055203fc09440058b1a03843778e91013e00ec0de8d21090e16340708e91013e00ec0de92fb088e029c00282e102be194417180db017247ec10686c5003218e2002c58d0006038404f803b090e3a440de92fb088e08040518617000a111c349848725f60abc05980db016f14a412640b3890e4bec20981c719ca09440a88c16814f1634070809f0076121c74881bd25f61c44108817f01470dac1b6841d019900ee1b18ed30335008601184470012008c01087210e0e109480a90750b1a077401d823122420264180858b00ce0db4043c08706350266243846b1dda05ec34283bd0bd500ee3908707084a4584243872121d61bbc2c6846b0e521a1432d82d31da60e6434f817905010086011800900423a44001858d007601cc11b87130006258431884870dde44140608411070e07dc04c82571e36326418b813d198101ce24381dd0a0a049c17b84e901521fc4039403b890e1bbc8cf87ad01461c4c15083e70e261eb48cf816d090e1bbc1c182190182029c3498201000a185c68982531a0e34441468d9b007631ba053c3e70e26121c77687ad233e1bbc10882910496366c6a387f10306061c1c880b702c6098c72c81328147121c3778505018605dc14886930402001430b8d188043000c4a3919f090e1bbc2c680210166028c04b8453014d02ce243825d07aa0bdc72083a506e1028e38981fb233e1bbc792928b1dea446412c836b019a09042a285d7021a034c2c58e411e2d00fe09180e88043121c0ee850523020da478d82f70be613a43f880d300e5002601184470046000c0048021007e4ab494780a19e3a1c1c87590751d22163404784d30b4215942d9827303ee1a3440386a506aa07fc373817e811f3c7480a878504b20b34122810b020d00fe7488037007e045c78c8e91007e04b4325804b8a060a4c21c4043800a185c65a403f8c961e142358d6d059a104c1a083ff0812369a01bc07107b50086748858d006e1bac83a90eb255a38c40104037967e00e41f4919f0b0e00dc1e88d671f5a04740f584731e463bd488c827908d618fc0c740378b0e192c202801b011e06dc7d6842d0dc60e841ef804a8013008c00492c500061a84377803f1e4616340cc80370c2e09d41298d47073100fe748858d01c2121c1168199006e1bbc791841d0c2e09d423d825307260e64299804306c6158428b40098006008c01b8009007e4a3c8b0403f8e421c1c21292ad0b1a4a3c01f8045a33e07940b08f350aa6116c09580cb04d60f3a01fd0eb251e4054390870702463c5c09182590bce3a441db8185008a0564905814b038600fc1068245019a0e4c1aa830d233e102c16e84d70a4a15c42c887fb1a3a1ecc05086d90e662de436786fd06862aaa050c5ad1bb62cc201fc0a10495002601b86ef0b1a00fc0048e31128d00263778f230e26121408480091dda096c1068237090a3bb432586ef1e461c4c051802f05fe04dc06f8b01023e04441f58f0f09be09942858e4b0c81028e338915101f1002600480a30d0e07ec3418665082602ca084c2fd04163e040f640b388ee19a430b80051a2e106c34d403f807e1a844a3403f806e163401f80b281f7422c18f403f8a0a05dc21285890dbe00fa059c6ef1e46013a056c4570aa5028e5c7851b16b1013e30b80050a0a030c23b86691a2900de748858d0e2208442c092dd05fa00dc02784f51f2e06a4056843a809f1bbc2c68e310366084438885810dde0a7c05180e1009d00de10887110b024b74373894b20ea02cc07d86ef006e0b6c1e28eed032500de2c083e5080600da07dd075128e07ec341841301ef09641c9836b03f902ce10887110b024b7417e86e70dde0a7c748850502ca128c252843b02520d9405983a506d217948ed86890aa503be27a81a90dfd00de1de83b480470c2407d802301de0c2438390eb0dd63a4401b8d870e3e41d427d85e7002b005455f857503d2147c29081cb123e28a469080f7023227c41158a8e802b0ca412f80151496290437e81e9087e14844848d2101ee) (ReplayFast.packedGroup 6 0x1c1c37584ff0056364c01d86bd009203761c980ef00fd00ae27f904b1b021634375815b1b2600ec35e83931b42048406e8d8f00550376348896a806b0004223802f000a40546c48383022a04241cc8395206e19b41b5869905d603cc01a8625025602b4256816d0986131c1898cff01f619cc05a80dd0322156c0ec412b8b1a0e740f981f516d900d61cc8005072a0dac17580e501e640546c490370b1a1894256861b0b5604ac05681370986131c0c3812f006a04cc0a884c9134904ce6718be71c323382095c00502b502b60568be7028a32e2084c001005e00142c681090255003e0e4866d052a381c0074109a02a362430d81c908d61c1c37587290cb63f54066836b042a0e4c007c00f021104ae6c4811509fd04860a6813d17b9047e03f8213010104562c69015000a186c0008721005e44843758115018f4644063411d88d6072414a80ea822b44842c690150c361c8437583931b42031e10480808033362480a87070dd60bfc1a580188103111c39480990cb5000604080c70001043638386eb05960c6a063d0150d7a3882040c0c701020cb41bd4081800a00042a0858d005e0202063c001005e045400285410b1a020680a91210e0e1c8430d800900c34054838836f0b8e018200ac707018e356470482950966150418f831b1b02076a000c0010731002601185c100cd000601780051b121bac825810d1b02002427f800100fe005417e81e71f75000600280c71ab204346c08d89005e002427f8001225a063c00d8217021500062c68005005e04340048dd92242031c134904b0dd6000473283cb029e33dc0a98c5c800304b40408001076209dc65340099b02448406380050b1a1c1c3758721005a0dbc1b6804500920022088cc9b04762f22086c10d02220014825811980fe1542088cd89021a13fc002858d202a186c38386eb0b8e172c2e08110822b00142a84111891a4b8c1c9410d805e44843838721021a03d41b7836d00450436002858d005e44840638269202a186c1048d591b12412c38386eb0b8e172c2e08d930cb60e4c112836d25c605540c7849f093a0132004c00900cd042e1b68139063503fe1178235179903ee21e8bfa805f214c01740f99b2a0052016c707005a085c07ac1a100c100b601682fd01f5020e17580e5030e048c24f829103c901fe03f808281d70e4c030866d1c0d00be002858d1b12405438386eb005e4a3c23b807d0b0203d439080f901fe40dc084839501d203ac08580ad0169042e1e5814f02ad03ae2c683cb073a10cc0a780eb0ce607d48c44109852a072418d8e7b1bd103fe2c0846b07320e4c0e4836b0242470c06640f981ea01f42c0802f08d6001407c866d1c0e07bc0e4830d072903e603e821501ea00bc1cc81c903f903d63758d8900fa00bc223846b012a1c1c27f80f50216018414892c106d603e40e484e9073203940c3812303c903e62c08121019a11442f240f5805e01f4375858108d6025480a8707000a171c2e5805301ea19b41678e0703920e540c1850d25c503d63838d8909fe0e4c077c30d09ad030609f82290c7502d666e822917cd02b60a0815117b9016602c8186810716d41118bee80ff08bc10e8235180100be03e92d50dd6362403e85810e0e00bc03f808300fa1bac6c48581003200bc03f8721025a0254002854102d6382480a90370cda1c1c2c680ad01821a2c2e2839501d2099c78283cb01de1362056c0ad072901fe3838581000a150404a8d8900ce13fa017c07d0b02362438386eb005e01fc041c2fd042602d203fc02f0e4204b425686eb1b1201f42c08019012a00142c690150e0e0e4c1b5836d1ad605ac05680c10d12171407482671e0a11dc1e584d901de38ec82580f501062f3c09e807e8107000464c8ca11946327c1d8808281eb0f2c480834f049e16ba077c58d079601340c7814a81d312fc72c40c18b0213042f240ad8b021bac043c30d1f7502065e7814d177100be6c4807d09fe160404a8707037500660168019005e2c040aa84fe80fb40540028fa880f74764040831a80572f240a28c72802b085c8ff8600800b000c2c68e91000a01e400b8027002a229414c8b35115e00ac7c888630252045403d82d31f3501ee03b807b00f2239c446816f193231f41d8833f071e3272015c003000a051c00ac00500fa3154002807d21d6021c74890750e0e361c27d802b1e3a1bac00f80148057163400b802b07a202c405e80bb017e3c747e380ac80fb021c8758005002e02ec05881d71f0e163405f807d00ee00ac23e80c107a2189a060cf8d0009021e8758005017e02f405d80b10056009c00b8e910b1a41d46c487f1010e3e4478e84fb02523f1c1e88f8f015a1a5c83880bd017e1a5c060841f0a420ab2060cc7b028a2f62056c0b1002e1fc405e802700f63e640b9867c810f001405e90eb017e41d4043869720e239ca043c005004e02b480a836f0102021a056c00521d641d403d807d017e02f434d83d70c810286943822109a20a1a042c66908ee32ca021c4ef0a0e010a028c4051df6144c36f86e30dce482c1fd831e808b015c6b9813a8077422c6b98056804702b40334021888e10941c780450256048c27340098152067a002c02300060024002802100760142030d1d9231500ee78e803b0e0e109487590750dd6111c2c680e901820d541b5836d0142)) (q (ReplayFast.packedGroup 6 0x1eb4243806500fe146c4db4015a1d60e4c168802c8023005400890151b121bac01a802309fe4944033839507320dac336903707460bac0728e3500d21ca40c38599219603a420784ed065a009451e40698e0e1bac068818680cf111c00a80350046405492886931b1213fc23580110bce1bac000904b0392019c33683a305da381c546831b0986131c71a87290a1e14442cf83f302f213b41968a49007a293c0528a46807b0874114803c80cf00540e48d89006a405401184ff08d61c1c375839306d6033439482a30a8a166411c404d816a087411a8be8806b00542358011088e362480a87070dd613dc30d804d006a19b481b83a3023a154c1ca835506d60bac07281870e52127c32a850f00ca0fcc0338673065a1adc5254067935626a46d289b0806b40546c4861b09ee02542358447073200d404d404d806a065a00ad015004600446c486eb0c1a00841b5836d019a01a400a903701ca019c27f812d009a052a034c0111b121c1c37583992096019c27f848d01f20462026c13701d2166c02683e080cf008c04a860f006a065c21b40238022198a010c395002a0e4a008d2710dd6004401182df059a00841f3872903fa196a010c0111b1213dc93880208047362400884f724e21bac1c9836b06da008412c80cd01ee1ca47ea865a804300042314011a4e2111c80a87070dd610943128011048a019c1b680230102026405380208047019c1b68625012a1c1c011406781ea0e52008c6250e0e109404a8447000249c4375839307320d541b5836d00ce096406684870022020404c81590816143c29283bf0d4e1ccc034884b14e6378c55740698d4e1ccc425857f0a361ed46ad8a5480cf109405484871b26019c008809b0a1e0ecc2c592b924dd016607d843d0c6d015607f811080a329cc19689c8806b362480a859b0e0e1bac1e4849d07821192000ce910001001619688a4800717c430c8cfc8003000c0008005003f0cb452640058002001400189ae80033a4402a8035000201643838d8709f63e4442c800100b21c1c6c384fb1f22025478e8055003e0144118806080b301647c4800080b3362427f8f8d00010156000800510e500067488059006a1c1c000871f00aa01646c384fb0dd602ac732806080ab016401a80010e0e361c38f80590bce13ec27086eb00aa1ca4956823100c2073477e878506d60b6413f8107030e1204089806900de0ee41968a3c80df126c3f588010b2e3ee41cb4069865a28fa030c32d0b65015600087071b0e163438f80050c36025402c85e709f63c7437580510e5211ac0e68efd0f0a0dac17581c501ca369c0c181870062142c865815d079a10ac029865a80a300142c680550a422404196890501c6014448a405580c20cb402a858d13c22874028c5b3057201442538a4880b3016497f80050002016474880f30e0e361c27d871f0c123a442f386eb012a02ac477852100d10146180805080d325f44e0898b12da23cc2b981f7015d016674880010e0e361c27d86eb000a016403781210a3e3484034406f80021c1c6c384fb0e3e3c74002858d255a08c42a1814f07960a7423581cd0f0a04ec81b843280b3001407980010e0e1c7c6c384fb1e3a00142c6809500b2148428f88ef08d6073477e878506d60bac0e280e51b4e060c0c3850b02ba10ac4d04059800a179c4be896d03ee01bc23581cd1dfa1e141b5903705d6039402c406f931616342a188f3060201bc4e1805180a2157c102405980b202b2055ce8f0f0901861968a6680ab07d497540199e3a062403040019d2200640008005134a08c4196834c8033006497f800080331c1c6c3851b00021bac002801900aa3484051c069065a0ccc24740558a36111c01f805504620cb426a4055846e26ea00cc519000a006402a807d82420cb408a4055800a00641ad872b00fa146c38386eb09ee0154084832d021a121c14880a3066628aa051c72b0b1a06b40d78a4880ab001428e803b0a36000438386eb0b1a121c02a8069035a0a82034c993065225ea00cc51b0002001401f801900d208c41968a5880d308dc4dc403f8dd600fc1188132807f34842764019800a000403e872b019213dc06b81dd0462006423b8123007e0cb48c480aa803301f4000823108ee1bac24382910e56077400c846b0022364c0028095202a179c06b92ad0e0e01a423480330bda032c15580d306e60e541f192e3061a028a065c03308d2121c3958f1704fa0edc1d3819d0aa6032c22d826d25c60e4c15a81391d3619841ee413983ea08d452491890c45035e28d8231134103269568095202a1c1c06b84f7090e077400480190462032480f81e1210900ee01d88eb065223b2090c12112f904ce1968a5082574bfc30d41218652265208ac333145904361998a2e821317dc5258327158100067488000805f00d4077921506521b02000c00102120ccc0178109800a03ce4c8832912f103be0778333065a28c2077c97f0652265a01dc333065a241a01ac333005f0cb4514402b885e11da000ce91202a1bac01a800100373a3c1cc4001a02a00d46c08001005e00142c686eb209600ac390803b01de0d84079801b052a0b44086401b800a0e4c03f836b042e006c090812f022103ce7478393062601fa077c1f303ea176201dc02b0e42001489a84ec8057362480a80052096360423591210b1a) (ReplayFast.packedGroup 6 0x19740594021821e013a00fc001001e000c18882d301aa001a007c00900022c3428d8ae6801308c40014007801e002400392710315003e00380030012003c28280c30736080c00cc12d03aa05d408b803b192a06fc51c400f8e0e184c85c8723078613fa004c0070002003a003c009003e1894280812d09c6006400381170109007e0048003088e007c1e992710a0a049c1ea84e91d8d007e0048019800224fa004c00900061964169826f1dba1894271812d0a020e0c10c80011f92010c65685ab0422110c652836d051e081c6e787a1057a36dc06790228013000c32c84471c4201ca001c00920c2000a004c0030012006400f81a909c203b200fc003054e000400180191dde016a00cc00900061c5400f8019054e000a00cceef0031007e3c280d900e10066000810f0005004e1988a628007000c01082e48007000c010801e8007002400186ed004200043838f1d202a02547d18ee10bce3f3400c81cd0f0a3bf423582b50cda34ec81b835506d61ca401180cd038a19242cc859f01ca15ac6d080572432060c292850900ca00c4026803d0bfe004c0608c08806326a44d681b11361006600c8009258a008403092c50a85006677780038042002400080031e3a00ba001c003004200dc000802f001200043758095258a360400c8045039a1e1477e861506d61ca42b582eb0cb6039490c81830062432c28583cd00a5011602e8539065a124200ccd8100124b143758019039a1e1477e846b251e19b41b5862b05d6063423880890a1648640ae842a8033002400092c500ba00646c090150dd63f240968539008a0e641ca90371d5603940a5832d24160c4c10f8910808b02540e381cf209603ac16180548007008401b8447000500de000831880070084001800100be00bc00480010dd61c1c80a8095006e388432386bd0f0a036c1cc8393008a412c0a48da10d21017e0108003000244d458e405d937e0cb4531403792e20cb44f340038002186c80a861b1502285c4e9821b172a2e645cb81f10572199400181671a0d00b627a806c80473cd495283af07d90086011802124e240ea010c023001200040108f1d15023c7401640218002008c01b8021061500b600090d08043000438390eb0e3e41d401685e7077e00041f886fd004228cc4f38a7d0cca04d41aa83591ff22882010c001004100de0118037000200e4290910b124100e68dd8ace806f00040118009258a0c2a011c0090072017c06282f300ba3c7401186ff1dde00da02fc0090072016402ecf1d035213d403840599e3a00044b2809f00bd00e6004803905c2036c02c8611060e11b423a80b68073002402c92710dda008c02e84470f0a3bf423582b506aa038477785cd0e5200e45e1864908be2ccc1008233165d017602e805880cf140c08b8293025a00d202ed2711dde453c49b4059801201640d480e1011e140a02cc00900b2017202fc52116dd01760008af70a4224ba02cc001258a2c7201ac2010d2632da017c03513a5002601784fd001200bc00fc01f135d00be02c802f0662290a02cc059088e017a02cc0591e16017202fc00920750176017805f00b20174017801d00ce292c523866509e63d5c2ab8d1e80cf0cc4017405f8662293a02cc02f00930004087402f80122c540178f0b00b100be0048a4d0012012402e802f088e40ea02ec009004640ea017c00916662cbc502802f00922c9402e8b2b00be2a7c39e82b680bf15dc37d866505ea050c640881902b2213c907872e80bb14640928afe805f0164004851b0a322bbc0178afe80b30024024c001163900ce327861122920f1c1a38032802b005452a401180222a0a01dc4ef0a0e04140ea833b022e04b408d81b5192900d61968a808047008c7db836f0e1a181c050402f890e0f0c8c040238e22181c2bc916d042246b422c827b059a104c34c810b07760aea00ac33116a900461988b988013002401180ef00221c8402440118046002400888c300020c640778d4509fe147428d803b006a3c0c051400f801e0052008c00900460044390802e8093146403e40118c4a0004004802306321c1c83c80010012008c18c80ef00221c1c375851b03ba121c2fd80490dd20cac17e83c102f6028a01ac59b00bd008e9388022805b29bc1948ad2804b00542a385192375008e0008009097100861948aba803729541948ac88023002400d801124e203ba00dc0090036147401d401ba4e20046004800100220056539832915a900460008009001f1474488851d06522482004c011202a0024838836f0b8e01ea004c01120ea00540358001202a36240088fa320ea36040288009002a12d423584ff0dd6003c1cc83950cda0e8c1b580cd01ca006c02686730ab6016403a80310986238c86c401b80360e52007c0111f46360400a846b000200246c484ff20ea014480a87070dd6003c1c984b500fe006e2e08086802b00040088fa308c600260089075001201ac00086eb1b1200447d190751b02025427b8009134e00540638d8909ee36047d186eb023d0056004846b1b1213dc0088d8120ea1bac00a866d023a154c1ca836b0105005638380110b0200047d1907501ba269a004cd890022025427b90150e0e41d4010836d0011004600890150dd6006c0088ee10002005489a84b0802b3624875904b1dc2000402887070dd613dc00a836b00ba))) (q (q (ReplayFast.packedGroup 5 0x111c00880070002360480a92ad0bce0144004800f0dfa149c1188013003e35944e7832d1491004e4e8832d14fd00460038003000200340959014801f27541968a82801b016c0174009938e0cb4537400780020024875800d000e488c7858310800f0024875800d00060604003800106220c3c152400d80123c2c00490eb00020c4400680030012194c16b8013000d003600a80030012194c16b8007002200340f185d30c22069c144857d01ce05a401991f5001d00460008011002a006c84a4011802a0074001800921d60004223909306aa3b8c0d1801103a60be407892731b3100560048f0b0041004e77190930d9a07241b580cd21560a8a007c6c92162116c0e0400980064bdc00180190012153c0038f1d001d002600c8007001205f40098009000e006478e8a5b1e3a0b9a009c0130012001c00c8f1d005a0cec29081048027001c00c8f1d0012003e00083108013001c00c8f1d0006000404f80090046004c007851f0029003e001800705a6107406d8fd50261002600780088047001c02c80198032000c0038025034e4184007c657047a0f4c048820f0dda1c4c105820d0046003c13683e10de50096024801880471bb42bd83f9213a106200cc003000e0084012801924e211140ba40198006001c0108025001a0b54015860f09de141c00c823f01aa119c01182b3058e09147f382791c4a0c6a015d27100410096012927107a6195c23b8669047a082c106802b214e02340d2402b8cae08f4106820b24e200ac27781170a0e04b4659402b87a6083c1698713024a003c34f80fd0722011c78b402587a6024416980d524e2111c32b800d0dda08f4105820d004a13bc08b81030a0e00d42bd841907f100961e9809105a603543898bc7024a003c09440218002008418880070e4200040124023812619640808bb505aa00aa010c00100421aac00380011b1213dc258402180061964169802101260a22010c2d307323b4c1b6865903a6022c14440078006001c16b80210046060406a81a680470124010c0071e16008400390eb0006000418882d721d600043c2911b01b610744b281310a4602e45aa402180423c2c0034021800e43ac00180011712146404b8b6e803f1184573401b8a3a1282003c00325ee001a004c65705a6083c1e98ed3083a16c476383f90d3d001e0038001003e0c4496280390012147c00d40098002007c0048310803f001c00182d30f0a007c02080010006001c00f82d30f0a196411b812d1f92012a00fc2d30f0a000496282310a59003e10780df04d9001e00192f7000e000c000800f01860c4422382d300221b3400f802108860d54355801d1b32) (ReplayFast.packedGroup 3 0x2f434e8f8d09de141c8be80bb016201dc03c81d31f1e05c420f8cb68013000c00092f9017e02f4838836f22321a5a003c0031776000c01380170012001c005cf8d025d0026001802706de0fda003c003017a02fc00092f90d3a49e493880071f223e3404e8066800f005c05887f1017a02fc05d8fc70a0a002a000c0030002232a001ce91000e000c0008009202a0032004c011000e000c0008009001b4bdc00640098012001c0018001258a181402e8e210cb2147c007401180224bdc001400980064bdc00480070006004c000800c802700040288721007d003e4db832d14a9002600380010632001c000800d0006)) (q (ReplayFast.packedGroup 2 0x2610887110c0e3fa480740079d22000c003800b000b002419c80048017000c0588017000e018c03c8b3500024be403b80291dc2002c32b9234801702c405f80bd01763f1443982eb00fd0026435833110fd001e0018079000e342c0018027002e002c004800124e2000c05f92f9017a1a7493c92f9017e) (ReplayFast.packedGroup 1 0x1d2200141728003000249c414c4005800600040038fa300123a4400240098006000497c80bf017a0844303916d0012093417082490d31))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28654 : (runProg 6 (evenMask 217) (s28654,get4 s28654 0) p28654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h64 h76 h82 h91 h94 h100 h109 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28654 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R (R Z5254 u36 36) u100 100),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u109 Z1902 109),Z6807,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z2691 u36 36)⟩,⟨⟨Z268,Z4192,Z268,Z268⟩,⟨(R (R Z1123 u82 82) u94 94),Z5406,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2083,Z7056,Z2083,Z2083⟩,Z2858⟩,⟨⟨(R u65 Z418 65),Z4931,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5671 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2291 u76 76),(R Z7551 u82 82),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5082,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1603,Z5800,Z1603,Z1603⟩,(R u121 Z2544 121),Z3491⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z5334,Z974,Z974⟩,⟨Z1956,Z6888,Z1956,Z1956⟩,(R Z2718 u100 100)⟩,⟨⟨(R u7 Z305 7),Z4300,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z5531 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,(R Z7088 u82 82),Z2177,Z2177⟩,Z2884⟩,⟨⟨Z476,Z4985,Z476,Z476⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5698 u36 36) u100 100),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,(R u62 (R u46 Z2367 46) 62),(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u71 Z736 71),(R (R Z5127 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),Z5869,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2607,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z990 28),(R (R Z5354 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),Z6909,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z327 71),(R (R Z4476 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R (R Z5595 u36 36) u100 100),Z1205,Z1205⟩,⟨Z2220,(R Z7203 u82 82),Z2220,Z2220⟩,Z2923⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5007,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5716,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2435,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z782,Z5152,Z782,Z782⟩,⟨Z1746,Z6726,Z1746,Z1746⟩,Z2643,Z3617⟩⟩,⟨⟨⟨Z179,Z4112,Z179,Z179⟩,⟨Z1058,Z5375,Z1058,Z1058⟩,⟨Z2044,(R Z6955 u82 82),Z2044,Z2044⟩,Z2827⟩,⟨⟨(R u71 Z361 71),Z4584,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1226,(R (R Z5653 u36 36) u100 100),Z1226,Z1226⟩,⟨Z2242,(R Z7404 u82 82),Z2242,Z2242⟩,(R u121 Z2957 121)⟩,⟨⟨(R u109 Z629 109),Z5040,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1579 u27 27),Z5759,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2487,Z3382⟩,⟨⟨(R u1 Z823 1),Z5198,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z6759,Z1791,Z1791⟩,Z2663,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),Z5258,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1909,Z6817,Z1909,Z1909⟩,Z2697⟩,⟨⟨Z288,(R (R Z4207 u36 36) u100 100),Z288,Z288⟩,⟨(R (R Z1128 u82 82) u94 94),Z5411,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2117 121),Z7067,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2863⟩,⟨⟨(R u65 Z427 65),(R (R Z4940 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z5676 u36 36) u100 100),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u109 Z2334 109),Z7586,(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u121 Z3055 121)⟩,⟨⟨Z705,Z5087,Z705,Z705⟩,⟨Z1614,Z5841,Z1614,Z1614⟩,(R u121 Z2551 121),Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z978 28),(R (R Z5340 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1971 u110 110),Z6893,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z314 7),(R (R Z4374 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5541,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2187 u110 110),Z7113,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R Z487 u76 76),(R (R Z4992 u36 36) u100 100),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R (R Z5702 u36 36) u100 100),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2408,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z745 71),(R (R Z5133 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2612 u82 82),Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1015,(R (R Z5359 u36 36) u100 100),Z1015,Z1015⟩,⟨(R u71 Z2007 71),Z6919,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4488 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,Z5602,Z1210,Z1210⟩,⟨Z2225,Z7227,Z2225,Z2225⟩,(R Z2929 u128 128)⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5011,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,(R u109 Z2440 109),Z3321⟩,⟨⟨Z798,Z5172,Z798,Z798⟩,⟨Z1758,(R Z6734 u82 82),Z1758,Z1758⟩,Z2647,Z3635⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4126,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1073,Z5380,Z1073,Z1073⟩,⟨Z2058,Z6988,Z2058,Z2058⟩,Z2837⟩,⟨⟨(R u71 Z365 71),Z4904,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1230,(R (R Z5658 u36 36) u100 100),Z1230,Z1230⟩,⟨(R u12 Z2249 12),(R Z7496 u82 82),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u109 Z644 109),Z5057,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1583,Z5771,Z1583,Z1583⟩,(R (R Z2503 u110 110) u128 128),Z3388⟩,⟨⟨(R u65 Z854 65),Z5203,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z6780,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2667,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z952 91),Z5270,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,Z2705⟩,⟨⟨Z292,Z4264,Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R Z5521 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),Z7074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2868⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨(R u91 Z1381 91),(R (R Z5689 u36 36) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7687,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z5115 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5852,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2581 u54 54) u58 58),Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,Z5345,Z982,Z982⟩,⟨(R Z1976 u110 110),Z6897,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2751⟩,⟨⟨(R u71 Z318 71),(R (R Z4422 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5570,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z7158,Z2196,Z2196⟩,Z2905⟩,⟨⟨(R Z492 u76 76),(R (R Z4997 u36 36) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R (R Z5706 u36 36) u100 100),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2426,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z751 71),(R (R Z5137 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6713,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2623,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3927 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5363,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u71 Z2016 71),(R Z6932 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4500 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,Z5615,Z1217,Z1217⟩,⟨Z2233,Z7292,Z2233,Z2233⟩,(R u57 Z2946 57)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5017,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5737,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2446,Z3328⟩,⟨⟨(R Z805 u76 76),Z5180,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1762 u100 100),Z6742,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2655,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4143 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5389,Z1077,Z1077⟩,⟨Z2071,Z7038,Z2071,Z2071⟩,Z2850⟩,⟨⟨(R u71 Z369 71),Z4910,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1234,(R (R Z5662 u36 36) u100 100),Z1234,Z1234⟩,⟨(R u12 Z2258 12),(R Z7506 u82 82),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z654,Z5067,Z654,Z654⟩,⟨Z1588,Z5779,Z1588,Z1588⟩,Z2507,Z3428⟩,⟨⟨Z875,(R (R Z5235 u36 36) u100 100),Z875,Z875⟩,⟨Z1817,(R Z6794 u82 82),Z1817,Z1817⟩,Z2673,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R (R Z5328 u36 36) u100 100),Z970,Z970⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,Z2714⟩,⟨⟨Z296,Z4280,Z296,Z296⟩,⟨(R u7 Z1145 7),(R (R Z5527 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2154 46),(R Z7083 u82 82),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z2875⟩,⟨⟨(R u12 Z456 12),Z4951,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1387 91),(R (R Z5693 u36 36) u100 100),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7851,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z722 7),Z5121,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5862,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2587,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z5350,Z986,Z986⟩,⟨(R u7 Z1986 7),(R Z6903 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2761⟩,⟨⟨(R u71 Z322 71),Z4457,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R (R Z5591 u36 36) u100 100),Z1195,Z1195⟩,⟨Z2207,(R Z7188 u82 82),Z2207,Z2207⟩,Z2911⟩,⟨⟨(R u91 Z538 91),(R (R Z5001 u36 36) u100 100),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5712,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,(R u109 Z2430 109),Z3254⟩,⟨⟨Z773,Z5145,Z773,Z773⟩,⟨Z1729,Z6719,Z1729,Z1729⟩,Z2634,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z5370,Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z6940,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z341 7),(R (R Z4510 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z5636,Z1222,Z1222⟩,⟨Z2238,Z7299,Z2238,Z2238⟩,(R u121 Z2952 121)⟩,⟨⟨Z599,Z5036,Z599,Z599⟩,⟨Z1557,Z5750,Z1557,Z1557⟩,Z2459,Z3353⟩,⟨⟨(R Z810 u76 76),Z5190,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1787 u36 36),Z6747,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2659,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4176,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5401,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2078 u100 100),Z7049,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2854⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5667 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2274,(R Z7516 u82 82),Z2274,Z2274⟩,(R u57 Z3021 57)⟩,⟨⟨Z680,(R (R Z5076 u36 36) u100 100),Z680,Z680⟩,⟨(R u91 Z1592 91),Z5783,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2535 121),Z3446⟩,⟨⟨Z884,(R (R Z5249 u36 36) u100 100),Z884,Z884⟩,⟨(R Z1895 u45 45),(R Z6801 u82 82),(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2681,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z5255 u36 36) u100 100),Z940,Z940⟩,⟨Z1903,Z6813,Z1903,Z1903⟩,Z2693⟩,⟨⟨Z270,Z4201,Z270,Z270⟩,⟨(R (R Z1124 u82 82) u94 94),Z5407,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),Z7060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2859⟩,⟨⟨(R u65 Z421 65),Z4935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5673 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7560 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5083,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1606,Z5802,Z1606,Z1606⟩,(R u121 Z2547 121),Z3495⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z975 28),Z5335,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1962,Z6889,Z1962,Z1962⟩,Z2719⟩,⟨⟨(R u7 Z306 7),Z4304,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5536,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u110 110),(R Z7090 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z2885⟩,⟨⟨Z484,Z4988,Z484,Z484⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5699 u36 36) u100 100),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,(R u62 (R u46 Z2368 46) 62),(R Z3121 u92 92)⟩,⟨⟨(R u71 Z739 71),(R (R Z5128 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5871,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2608 u82 82),Z3548⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R (R Z5356 u36 36) u100 100),Z1002,Z1002⟩,⟨(R u7 Z1995 7),Z6911,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z328 71),(R (R Z4478 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1207,(R (R Z5596 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2222,(R Z7204 u82 82),Z2222,Z2222⟩,(R Z2925 u128 128)⟩,⟨⟨(R u12 Z553 12),Z5008,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5722,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2437,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z787,Z5153,Z787,Z787⟩,⟨Z1755,Z6731,Z1755,Z1755⟩,Z2644,Z3620⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4116,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1067,Z5376,Z1067,Z1067⟩,⟨(R Z2052 u36 36),(R Z6957 u82 82),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2828⟩,⟨⟨(R u71 Z362 71),Z4666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1227,(R (R Z5654 u36 36) u100 100),Z1227,Z1227⟩,⟨Z2243,(R Z7406 u82 82),Z2243,Z2243⟩,(R u121 Z2961 121)⟩,⟨⟨(R u109 Z632 109),Z5041,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u91 Z1580 91),Z5768,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2489,Z3384⟩,⟨⟨(R u65 Z849 65),Z5199,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z6760,Z1803,Z1803⟩,Z2664,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z945 91),Z5261,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u109 Z1911 109),Z6818,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2699⟩,⟨⟨Z289,(R (R Z4208 u36 36) u100 100),Z289,Z289⟩,⟨Z1129,Z5416,Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z7068 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2864⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5678 u36 36) u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u109 Z2336 109),Z7639,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z707 7),Z5105,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1623 28),Z5845,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2556,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z979 28),Z5341,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1972 u110 110),Z6894,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z315 7),(R (R Z4376 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5554,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u110 110),Z7114,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R Z488 u76 76),(R (R Z4993 u36 36) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1407 28),(R (R Z5703 u36 36) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2411,Z3211⟩,⟨⟨(R u71 Z746 71),(R (R Z5134 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z6154,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2613,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5360 u36 36) u100 100),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u71 Z2010 71),Z6920,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4492 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z5605,Z1212,Z1212⟩,⟨Z2226,Z7266,Z2226,Z2226⟩,(R Z2930 u128 128)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5014,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1487,Z5734,Z1487,Z1487⟩,(R u109 Z2441 109),Z3322⟩,⟨⟨Z799,Z5173,Z799,Z799⟩,⟨(R Z1759 u100 100),Z6736,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2649,Z3642⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4128,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1074,Z5381,Z1074,Z1074⟩,⟨Z2059,Z6990,Z2059,Z2059⟩,Z2839⟩,⟨⟨(R u71 Z366 71),Z4905,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1231,(R (R Z5659 u36 36) u100 100),Z1231,Z1231⟩,⟨(R u12 Z2252 12),(R Z7498 u82 82),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z646,(R (R Z5061 u36 36) u100 100),Z646,Z646⟩,⟨(R u91 Z1584 91),Z5772,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2504 u110 110) u128 128),Z3390⟩,⟨⟨(R u65 Z856 65),Z5205,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z6785,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2668,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z5292,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1925,Z6869,Z1925,Z1925⟩,Z2707⟩,⟨⟨Z293,(R (R Z4266 u36 36) u100 100),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5522 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7076,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z2872⟩,⟨⟨Z440,Z4947,Z440,Z440⟩,⟨(R u91 Z1384 91),(R (R Z5690 u36 36) u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7732,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u7 Z716 7),Z5116,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5854,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2582 u54 54) u58 58),Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z5346,Z983,Z983⟩,⟨Z1977,Z6898,Z1977,Z1977⟩,Z2755⟩,⟨⟨(R u71 Z319 71),(R (R Z4423 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5587 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,Z7163,Z2198,Z2198⟩,Z2907⟩,⟨⟨Z493,(R (R Z4998 u36 36) u100 100),Z493,Z493⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5707 u36 36) u100 100),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,(R Z2427 u45 45),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z758,Z5138,Z758,Z758⟩,⟨(R u65 Z1704 65),Z6715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2629,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4060,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5366,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u71 Z2018 71),Z6933,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4504 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1219,Z5619,Z1219,Z1219⟩,⟨Z2234,(R Z7293 u82 82),Z2234,Z2234⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u12 Z564 12),Z5018,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5740,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2452,Z3335⟩,⟨⟨(R Z806 u76 76),Z5181,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1763,Z6743,Z1763,Z1763⟩,Z2656,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4144 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5397,Z1079,Z1079⟩,⟨Z2072,(R Z7039 u82 82),Z2072,Z2072⟩,Z2851⟩,⟨⟨(R u71 Z370 71),Z4911,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R (R Z5663 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u12 Z2261 12),(R Z7508 u82 82),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3018⟩,⟨⟨Z657,Z5070,Z657,Z657⟩,⟨Z1589,Z5780,Z1589,Z1589⟩,(R u57 Z2509 57),Z3441⟩,⟨⟨Z877,Z5242,Z877,Z877⟩,⟨Z1871,(R Z6795 u82 82),Z1871,Z1871⟩,Z2675,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,Z5329,Z971,Z971⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,(R Z2715 u100 100)⟩,⟨⟨Z297,Z4286,Z297,Z297⟩,⟨(R u7 Z1146 7),(R (R Z5528 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),(R Z7084 u82 82),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z2876⟩,⟨⟨Z459,(R (R Z4967 u36 36) u100 100),Z459,Z459⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5695 u36 36) u100 100),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,(R u62 (R u46 Z2362 46) 62),Z3105⟩,⟨⟨(R u7 Z723 7),Z5122,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5864,Z1659,Z1659⟩,Z2589,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z987 28),Z5351,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),Z6904,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2764⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R (R Z5592 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2212,Z7194,Z2212,Z2212⟩,Z2916⟩,⟨⟨(R Z541 u76 76),Z5002,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1447,Z5713,Z1447,Z1447⟩,(R u109 Z2431 109),Z3255⟩,⟨⟨Z774,Z5147,Z774,Z774⟩,⟨(R Z1735 u36 36),Z6720,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2635,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5371,Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z6942,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2821⟩,⟨⟨(R u7 Z342 7),Z4516,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,Z5640,Z1223,Z1223⟩,⟨Z2239,Z7303,Z2239,Z2239⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z621 u45 45),Z5037,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1574 u27 27),Z5751,(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2463,Z3357⟩,⟨⟨Z811,Z5191,Z811,Z811⟩,⟨(R Z1788 u36 36),Z6749,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2660,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4177,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5402,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2079 u100 100),Z7052,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2855⟩,⟨⟨(R u1 Z398 1),(R (R Z4925 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5668 u36 36) u100 100),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2280,(R Z7518 u82 82),Z2280,Z2280⟩,(R u57 Z3029 57)⟩,⟨⟨Z683,Z5077,Z683,Z683⟩,⟨Z1595,Z5785,Z1595,Z1595⟩,(R u121 Z2538 121),Z3449⟩,⟨⟨Z885,(R (R Z5251 u36 36) u100 100),Z885,Z885⟩,⟨(R Z1897 u45 45),(R Z6803 u82 82),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2684,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u27 27),(R (R Z5256 u36 36) u100 100),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u109 Z1905 109),Z6815,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2694⟩,⟨⟨Z286,(R (R Z4205 u36 36) u100 100),Z286,Z286⟩,⟨(R Z1126 u94 94),Z5408,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z7062,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2860⟩,⟨⟨(R u65 Z422 65),Z4938,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1290 28),(R (R Z5674 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7562 u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5085,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1611 28),Z5809,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2548 121),Z3498⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,Z5337,Z976,Z976⟩,⟨Z1963,Z6890,Z1963,Z1963⟩,Z2735⟩,⟨⟨(R u7 Z309 7),Z4308,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z5537,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u110 110),Z7103,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z2888⟩,⟨⟨Z485,Z4989,Z485,Z485⟩,⟨(R u91 Z1393 91),(R (R Z5700 u36 36) u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2401,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u71 Z740 71),(R (R Z5131 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2610 u82 82),Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,(R (R Z5357 u36 36) u100 100),Z1003,Z1003⟩,⟨(R u7 Z1996 7),Z6912,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z329 71),(R (R Z4486 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1208,(R (R Z5597 u36 36) u100 100),Z1208,Z1208⟩,⟨Z2223,(R Z7207 u82 82),Z2223,Z2223⟩,(R Z2926 u128 128)⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5009,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5723,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u109 Z2438 109),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z788,Z5158,Z788,Z788⟩,⟨Z1756,Z6732,Z1756,Z1756⟩,Z2645,Z3632⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4120,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1070,Z5377,Z1070,Z1070⟩,⟨(R Z2053 u36 36),Z6978,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2830⟩,⟨⟨(R u71 Z363 71),Z4668,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,(R (R Z5656 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2245,Z7488,Z2245,Z2245⟩,(R u121 Z2962 121)⟩,⟨⟨(R u109 Z635 109),Z5045,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1581,Z5769,Z1581,Z1581⟩,Z2498,Z3385⟩,⟨⟨(R u65 Z851 65),Z5201,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1805,Z6764,Z1805,Z1805⟩,Z2665,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),Z5265,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u109 Z1914 109),Z6824,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2701⟩,⟨⟨Z290,Z4248,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5417,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7069,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z2865⟩,⟨⟨(R u65 Z430 65),Z4942,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1378 91),(R (R Z5687 u36 36) u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u109 Z2339 109),Z7641,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u7 Z710 7),Z5111,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5848,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2560,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z5342,Z980,Z980⟩,⟨(R Z1974 u110 110),Z6895,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z316 7),Z4408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5556,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,Z7124,Z2189,Z2189⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R Z489 u76 76),(R (R Z4995 u36 36) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5704 u36 36) u100 100),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,(R Z2423 u45 45),Z3231⟩,⟨⟨(R u71 Z748 71),(R (R Z5135 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z6162,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2619,Z3566⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3883,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1018 u82 82) u92 92),(R (R Z5361 u36 36) u100 100),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u71 Z2012 71),Z6924,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z333 71),(R (R Z4494 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1213,Z5606,Z1213,Z1213⟩,⟨Z2230,Z7267,Z2230,Z2230⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5015,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5735,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u109 Z2443 109),Z3325⟩,⟨⟨Z800,Z5178,Z800,Z800⟩,⟨(R Z1760 u100 100),Z6737,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2651,Z3644⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4136,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,Z5383,Z1075,Z1075⟩,⟨Z2064,Z7032,Z2064,Z2064⟩,Z2848⟩,⟨⟨(R u71 Z367 71),Z4908,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,(R (R Z5660 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2254,(R Z7499 u82 82),Z2254,Z2254⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z652,Z5063,Z652,Z652⟩,⟨(R u91 Z1585 91),Z5773,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2505 u128 128),Z3425⟩,⟨⟨(R Z859 u82 82),Z5207,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1815 u100 100),Z6789,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2670,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z961 91),Z5296,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1928,Z6877,Z1928,Z1928⟩,Z2710⟩,⟨⟨Z294,(R (R Z4268 u36 36) u100 100),Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z5525 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7078,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z2873⟩,⟨⟨(R u12 Z452 12),Z4949,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1385 91),(R (R Z5691 u36 36) u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7844,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3071⟩,⟨⟨(R u7 Z719 7),Z5117,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5855,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R Z2585 u54 54) u58 58),Z3521⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u28 Z984 28),Z5347,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),Z6899,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2757⟩,⟨⟨(R u71 Z320 71),(R (R Z4424 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R Z5588 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2200,Z7168,Z2200,Z2200⟩,Z2908⟩,⟨⟨(R Z519 u27 27),(R (R Z4999 u36 36) u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1412 28),Z5710,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u109 Z2428 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u12 Z770 12),Z5141,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1706,Z6716,Z1706,Z1706⟩,Z2632,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4074 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5367,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6934,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z4506 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1220,Z5632,Z1220,Z1220⟩,⟨Z2236,Z7294,Z2236,Z2236⟩,(R u121 Z2949 121)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5019,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,Z2454,Z3351⟩,⟨⟨(R Z807 u76 76),Z5182,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1764 u100 100),Z6744,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2657,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4150,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5398,Z1082,Z1082⟩,⟨Z2076,Z7041,Z2076,Z2076⟩,Z2852⟩,⟨⟨Z386,Z4914,Z386,Z386⟩,⟨(R u57 Z1242 57),(R (R Z5665 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2269,(R Z7510 u82 82),Z2269,Z2269⟩,(R u57 Z3019 57)⟩,⟨⟨Z663,Z5074,Z663,Z663⟩,⟨(R u91 Z1590 91),Z5781,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2512 57),Z3443⟩,⟨⟨Z879,(R (R Z5247 u36 36) u100 100),Z879,Z879⟩,⟨(R Z1893 u45 45),(R Z6798 u82 82),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2677,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z972 28),Z5330,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1951,Z6886,Z1951,Z1951⟩,(R Z2716 u100 100)⟩,⟨⟨Z298,Z4292,Z298,Z298⟩,⟨(R u7 Z1148 7),(R (R Z5529 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,(R Z7086 u82 82),Z2164,Z2164⟩,Z2877⟩,⟨⟨Z472,Z4977,Z472,Z472⟩,⟨(R (R u91 Z1389 91) u92 92),(R (R Z5696 u36 36) u100 100),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,(R u62 (R u46 Z2364 46) 62),(R Z3118 u128 128)⟩,⟨⟨(R u7 Z725 7),Z5124,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5866,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2592,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z988 28),(R (R Z5352 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),Z6905,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z325 71),(R (R Z4472 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R (R Z5593 u36 36) u100 100),Z1203,Z1203⟩,⟨Z2217,Z7198,Z2217,Z2217⟩,Z2917⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5005,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1458,Z5714,Z1458,Z1458⟩,Z2432,Z3256⟩,⟨⟨(R u12 Z775 12),Z5150,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1743,Z6723,Z1743,Z1743⟩,Z2640,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5372,Z1049,Z1049⟩,⟨Z2024,(R Z6951 u82 82),Z2024,Z2024⟩,Z2825⟩,⟨⟨(R u7 Z343 7),Z4541,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,Z5641,Z1224,Z1224⟩,⟨Z2240,(R Z7398 u82 82),Z2240,Z2240⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z625 u45 45),Z5038,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1577,Z5752,Z1577,Z1577⟩,Z2472,Z3359⟩,⟨⟨(R u1 Z814 1),(R (R Z5196 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u36 36),(R Z6750 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2661,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4179,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,Z5403,Z1106,Z1106⟩,⟨(R Z2081 u100 100),(R Z7054 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2856⟩,⟨⟨(R u1 Z405 1),Z4926,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5669 u36 36) u100 100),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2289 u100 100),(R Z7520 u82 82),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u57 Z3030 57)⟩,⟨⟨Z689,Z5078,Z689,Z689⟩,⟨(R u91 Z1597 91),Z5787,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2541 121),Z3469⟩,⟨⟨Z887,(R (R Z5252 u36 36) u100 100),Z887,Z887⟩,⟨(R u109 Z1899 109),(R Z6804 u82 82),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R Z2689 u36 36),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u27 27),(R (R Z5257 u36 36) u100 100),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u109 Z1908 109),Z6816,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2696⟩,⟨⟨Z287,(R (R Z4206 u36 36) u100 100),Z287,Z287⟩,⟨(R (R Z1127 u82 82) u94 94),Z5409,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7064,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z2862⟩,⟨⟨(R u65 Z424 65),Z4939,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5675 u36 36) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7566 u82 82),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5086,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1612 28),Z5810,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u121 Z2550 121),Z3500⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z5339,Z977,Z977⟩,⟨Z1969,Z6892,Z1969,Z1969⟩,Z2738⟩,⟨⟨(R u7 Z312 7),Z4312,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z5538,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z7107,Z2186,Z2186⟩,Z2897⟩,⟨⟨Z486,(R (R Z4991 u36 36) u100 100),Z486,Z486⟩,⟨(R u28 Z1405 28),(R (R Z5701 u36 36) u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2407,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z742 71),(R (R Z5132 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z6022,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2611 u82 82),Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R (R Z5358 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u7 Z1997 7),(R Z6918 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4487 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1209,Z5599,Z1209,Z1209⟩,⟨Z2224,Z7215,Z2224,Z2224⟩,(R Z2928 u128 128)⟩,⟨⟨(R u12 Z555 12),Z5010,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1484,Z5732,Z1484,Z1484⟩,(R u109 Z2439 109),Z3318⟩,⟨⟨Z794,Z5159,Z794,Z794⟩,⟨Z1757,Z6733,Z1757,Z1757⟩,Z2646,Z3633⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4124,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1072,Z5379,Z1072,Z1072⟩,⟨(R Z2055 u36 36),Z6980,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2836⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1229,(R (R Z5657 u36 36) u100 100),Z1229,Z1229⟩,⟨(R u12 Z2246 12),(R Z7490 u82 82),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u109 Z641 109),Z5052,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1582,Z5770,Z1582,Z1582⟩,(R (R Z2501 u110 110) u128 128),Z3386⟩,⟨⟨(R u65 Z853 65),Z5202,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R Z6779 u82 82),Z1808,Z1808⟩,Z2666,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,Z5266,Z950,Z950⟩,⟨Z1920,Z6857,Z1920,Z1920⟩,Z2703⟩,⟨⟨Z291,Z4260,Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5509 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z7070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2866⟩,⟨⟨(R u65 Z431 65),Z4945,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),(R (R Z5688 u36 36) u100 100),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z7683,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z713 7),Z5114,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z5850,Z1640,Z1640⟩,Z2576,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z981 28),Z5343,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1975 u110 110),Z6896,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2748⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5566,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z7147,Z2194,Z2194⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z490 u76 76),(R (R Z4996 u36 36) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 Z1409 28),(R (R Z5705 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2425 u45 45),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z749 71),(R (R Z5136 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z6386 u82 82),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2620,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1019 u82 82),(R (R Z5362 u36 36) u100 100),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u71 Z2013 71),Z6928,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z2809 126)⟩,⟨⟨Z334,(R (R Z4495 u36 36) u100 100),Z334,Z334⟩,⟨Z1215,Z5611,Z1215,Z1215⟩,⟨Z2232,Z7278,Z2232,Z2232⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5016,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5736,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2444,Z3326⟩,⟨⟨Z804,Z5179,Z804,Z804⟩,⟨(R Z1761 u100 100),Z6740,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2652,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4140,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5384,Z1076,Z1076⟩,⟨Z2070,Z7036,Z2070,Z2070⟩,Z2849⟩,⟨⟨(R u71 Z368 71),(R (R Z4909 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1233,(R (R Z5661 u36 36) u100 100),Z1233,Z1233⟩,⟨(R u12 Z2255 12),(R Z7504 u82 82),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z653,Z5066,Z653,Z653⟩,⟨(R u91 Z1586 91),Z5777,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2506 u110 110) u128 128),Z3427⟩,⟨⟨Z873,(R (R Z5223 u36 36) u100 100),Z873,Z873⟩,⟨(R Z1816 u100 100),(R Z6793 u82 82),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2671,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,Z5301,Z966,Z966⟩,⟨(R u46 Z1929 46),Z6883,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R Z2713 u100 100)⟩,⟨⟨Z295,Z4276,Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R Z5526 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z7081,Z2136,Z2136⟩,Z2874⟩,⟨⟨(R u12 Z453 12),Z4950,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1386 91),(R (R Z5692 u36 36) u100 100),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7848,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u7 Z720 7),Z5120,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5860,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2586 u54 54) u58 58),Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z985 28),Z5349,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1984 7),Z6900,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2758⟩,⟨⟨(R u71 Z321 71),Z4441,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R (R Z5589 u36 36) u100 100),Z1193,Z1193⟩,⟨Z2206,Z7169,Z2206,Z2206⟩,Z2910⟩,⟨⟨(R u91 Z535 91),(R (R Z5000 u36 36) u100 100),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5711,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,(R u109 Z2429 109),(R Z3237 u61 61)⟩,⟨⟨(R u12 Z771 12),Z5142,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1712,(R Z6717 u82 82),Z1712,Z1712⟩,Z2633,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4076 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z5368,Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z6938,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z4508 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1221,Z5635,Z1221,Z1221⟩,⟨Z2237,Z7295,Z2237,Z2237⟩,(R u121 Z2951 121)⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5020,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1556,Z5745,Z1556,Z1556⟩,(R u46 Z2456 46),Z3352⟩,⟨⟨(R Z809 u76 76),Z5184,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,Z6746,Z1765,Z1765⟩,Z2658,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4168,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5400,Z1088,Z1088⟩,⟨(R Z2077 u100 100),Z7048,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2853⟩,⟨⟨Z387,Z4915,Z387,Z387⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5666 u36 36) u100 100),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2271,(R Z7514 u82 82),Z2271,Z2271⟩,(R u57 Z3020 57)⟩,⟨⟨Z679,Z5075,Z679,Z679⟩,⟨(R u91 Z1591 91),Z5782,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2518 57),Z3445⟩,⟨⟨Z882,(R (R Z5248 u36 36) u100 100),Z882,Z882⟩,⟨Z1894,(R Z6799 u82 82),Z1894,Z1894⟩,Z2679,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,Z5333,Z973,Z973⟩,⟨Z1953,(R Z6887 u82 82),Z1953,Z1953⟩,(R Z2717 u100 100)⟩,⟨⟨(R u7 Z304 7),Z4296,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z5530 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,(R Z7087 u82 82),Z2166,Z2166⟩,Z2878⟩,⟨⟨Z473,(R (R Z4979 u36 36) u100 100),Z473,Z473⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R Z5697 u36 36) u100 100),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,(R u62 (R u46 Z2365 46) 62),(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u71 Z733 71),Z5125,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5868,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2598,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R (R Z5353 u36 36) u100 100),Z989,Z989⟩,⟨(R u7 Z1992 7),Z6906,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z326 71),(R (R Z4474 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1204,(R (R Z5594 u36 36) u100 100),Z1204,Z1204⟩,⟨Z2219,(R Z7202 u82 82),Z2219,Z2219⟩,Z2920⟩,⟨⟨(R u12 Z551 12),Z5006,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,Z5715,Z1461,Z1461⟩,Z2433,Z3257⟩,⟨⟨(R u12 Z777 12),Z5151,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1744,Z6725,Z1744,Z1744⟩,Z2642,Z3613⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4108,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1053,Z5373,Z1053,Z1053⟩,⟨Z2030,(R Z6953 u82 82),Z2030,Z2030⟩,Z2826⟩,⟨⟨(R u7 Z344 7),Z4564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1225,Z5652,Z1225,Z1225⟩,⟨Z2241,(R Z7403 u82 82),Z2241,Z2241⟩,(R u121 Z2956 121)⟩,⟨⟨Z628,Z5039,Z628,Z628⟩,⟨(R Z1578 u27 27),Z5754,(R Z1578 u27 27),(R Z1578 u27 27)⟩,Z2485,Z3373⟩,⟨⟨(R u1 Z817 1),Z5197,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),Z6756,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2662,Z3670⟩⟩,⟨⟨⟨Z247,Z4184,Z247,Z247⟩,⟨Z1118,Z5405,Z1118,Z1118⟩,⟨(R Z2082 u100 100),Z7055,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2857⟩,⟨⟨(R u65 Z415 65),Z4927,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5670 u36 36) u100 100),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7547 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z699 u94 94),Z5081,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 Z1598 91),Z5799,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2542 121),Z3489⟩,⟨⟨Z917,(R (R Z5253 u36 36) u100 100),Z917,Z917⟩,⟨Z1900,(R Z6805 u82 82),Z1900,Z1900⟩,(R Z2690 u36 36),Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28654 ok28654)
