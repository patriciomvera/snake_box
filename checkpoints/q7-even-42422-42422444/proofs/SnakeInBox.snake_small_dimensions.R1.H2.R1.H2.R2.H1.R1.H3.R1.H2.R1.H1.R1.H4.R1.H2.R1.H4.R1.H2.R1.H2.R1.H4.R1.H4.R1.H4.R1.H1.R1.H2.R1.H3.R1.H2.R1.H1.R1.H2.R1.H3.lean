import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s10557 : Store4 := (node (node (node (node (node (lf 155659) (lf 15101206733) (lf 3473789) (lf 8191327260602071187536)) (node (lf 46732801187861) (lf 69825498701911) (lf 16107044904) (lf 46732801187861)) (node (lf 22542605918217) (lf 1080995317645164718) (lf 128657893703776) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 3326241) (lf 7674539171474529533974) (lf 11953940565910645915652))) (node (node (lf 11074183301) (lf 102762974726248130400632852) (lf 16644104312) (lf 11074183301)) (node (lf 88520954912905) (lf 6913040483) (lf 1026920777309929524) (lf 88520954912905)) (node (lf 12819226795) (lf 2023603) (lf 8486457149184428113996) (lf 12819226795)) (node (lf 15503909063) (lf 3260743) (lf 7674638250666331865110) (lf 15503909063))) (node (node (lf 1663115) (lf 1777753) (lf 116553870114844) (lf 1663115)) (node (lf 14966595743) (lf 13208400238163494748198) (lf 954875276826345524) (lf 14966595743)) (node (lf 1499191) (lf 16712130775) (lf 1080981566769725526) (lf 1499191)) (node (lf 1679437) (lf 3514795) (lf 8191291199919214952470) (lf 1679437))) (node (node (lf 1695903) (lf 16711884953) (lf 1080980466318344220) (lf 1695903)) (node (lf 29140078370853) (lf 7315742821) (lf 123159530176596) (lf 29140078370853)) (node (lf 1564735) (lf 14093884496544902529086) (lf 7969786148149640167432) (lf 1564735)) (node (lf 6375989319) (lf 3457393) (lf 8781532981377116962864) (lf 6375989319)))) (node (node (node (lf 1597573) (lf 15101206673) (lf 3408255) (lf 1597573)) (node (lf 1237015) (lf 123710025162959) (lf 117656200593448) (lf 1237015)) (node (lf 26940786647049) (lf 1657386792662171696) (lf 126459138850916) (lf 26940786647049)) (node (lf 14295867589) (lf 3391797) (lf 7305631311597431685142) (lf 14295867589))) (node (node (lf 1122439) (lf 118761551593620) (lf 10200973336) (lf 1122439)) (node (lf 972865490711134344) (lf 15369789635) (lf 100064014286900) (lf 972865490711134344)) (node (lf 16040583343) (lf 135255098540210) (lf 8855491109851092566092) (lf 16040583343)) (node (lf 1777861) (lf 3244369) (lf 7674701301061115166742) (lf 1777861))) (node (node (lf 112159850864778) (lf 66526963769429) (lf 15033171996) (lf 112159850864778)) (node (lf 1318945) (lf 1974501) (lf 125356540198966) (lf 1318945)) (node (lf 1107989974220161174) (lf 16577650871) (lf 1035951068054077536) (lf 1107989974220161174)) (node (lf 44535388872717) (lf 3457381) (lf 8781650060673777647638) (lf 44535388872717))) (node (node (lf 5436088337) (lf 6241869909) (lf 426024) (lf 5436088337)) (node (lf 11074289796) (lf 7584194637) (lf 126458199326806) (lf 11074289796)) (node (lf 12819292319) (lf 3514795) (lf 8781325796003048243212) (lf 12819292319)) (node (lf 16040730831) (lf 3375481) (lf 8191327243009885143088) (lf 16040730831)))) (node (node (node (lf 1597587) (lf 14430150867) (lf 1138728) (lf 1597587)) (node (lf 84023517546408279848181766) (lf 1843297) (lf 426028) (lf 84023517546408279848181766)) (node (lf 1433647) (lf 974931) (lf 131956831289446) (lf 1433647)) (node (lf 125908377247941) (lf 3309887) (lf 8781370837496880168982) (lf 125908377247941))) (node (node (lf 1122313) (lf 52232641372183) (lf 131951596797976) (lf 1122313)) (node (lf 2214846491) (lf 15772442787) (lf 737332) (lf 2214846491)) (node (lf 16107577518) (lf 958517) (lf 9150593983432754987092) (lf 16107577518)) (node (lf 972891882010476680) (lf 3490133) (lf 7453367393773962166294) (lf 972891882010476680))) (node (node (lf 1187979) (lf 14564384921) (lf 1008918473160097820) (lf 1187979)) (node (lf 3422904355) (lf 61030076604459) (lf 12214845494) (lf 3422904355)) (node (lf 3691421721) (lf 16712122584) (lf 1117019159881777254) (lf 3691421721)) (node (lf 114362968211596) (lf 3457383) (lf 7969786164642314584102) (lf 114362968211596))) (node (node (lf 11879456909) (lf 6510321741) (lf 13690830888) (lf 11879456909)) (node (lf 15302172804) (lf 7315497005) (lf 14362329174) (lf 15302172804)) (node (lf 5033746499) (lf 3260687) (lf 7969786154746709934100) (lf 5033746499)) (node (lf 14966972615) (lf 3473785) (lf 7969930293024530235454) (lf 14966972615)))) (node (node (node (lf 9463472261) (lf 14430134419) (lf 15033171975) (lf 9463472261)) (node (lf 118209782161559) (lf 123709958062288) (lf 1053954470104891436) (lf 118209782161559)) (node (lf 11879702699) (lf 811059) (lf 136355548954736) (lf 11879702699)) (node (lf 12027664488512300269574) (lf 3227973) (lf 8781415873493153955862) (lf 12027664488512300269574))) (node (node (lf 614411) (lf 8191327264458147414166) (lf 112155286634524) (lf 614411)) (node (lf 2080595991) (lf 13134604257418382180388) (lf 15704342580) (lf 2080595991)) (node (lf 12282388643) (lf 8523800679) (lf 8855473100950141190230) (lf 12282388643)) (node (lf 927853687049044106) (lf 3490139) (lf 7969885235038023893014) (lf 927853687049044106))) (node (node (lf 1433739) (lf 136903762026649) (lf 112158642372636) (lf 1433739)) (node (lf 12013854883) (lf 130857656139946) (lf 123158993305676) (lf 12013854883)) (node (lf 8120606761) (lf 1007709) (lf 792710508083281932) (lf 8120606761)) (node (lf 7449747535) (lf 3285391) (lf 7969930282029413957674) (lf 7449747535))) (node (node (lf 10403094675) (lf 6241755165) (lf 15033172008) (lf 10403094675)) (node (lf 1035923583015338118) (lf 69826572574823) (lf 16643981402) (lf 1035923583015338118)) (node (lf 15235342531) (lf 3326231) (lf 8781587009179482718228) (lf 15235342531)) (node (lf 12396716473473078771788) (lf 3375485) (lf 8781560015069509140550) (lf 12396716473473078771788))))) (node (node (node (node (lf 548883) (lf 16174948557) (lf 3506557) (lf 8781623070961850581072)) (node (lf 117108257235091) (lf 69825364451415) (lf 16643981352) (lf 117108257235091)) (node (lf 3288670247) (lf 1974385) (lf 131956428636256) (lf 3288670247)) (node (lf 11953940565911115702276) (lf 3457321) (lf 6272613643467817746454) (lf 11953940565911115702276))) (node (node (lf 13221666949) (lf 118761551708356) (lf 16644137080) (lf 13221666949)) (node (lf 7969714099905612644488) (lf 7181475939) (lf 1035927976698888244) (lf 7969714099905612644488)) (node (lf 16040452267) (lf 1859795) (lf 8634031101774372962380) (lf 16040452267)) (node (lf 8486466157489704943750) (lf 3342663) (lf 7969786155846221561878) (lf 8486466157489704943750))) (node (node (lf 42334217805837) (lf 53332287348821) (lf 13690830876) (lf 42334217805837)) (node (lf 14966579355) (lf 1892581) (lf 1117009263874179124) (lf 14966579355)) (node (lf 4228309031) (lf 16712130743) (lf 1117010363788755030) (lf 4228309031)) (node (lf 44535388921925) (lf 3375461) (lf 8781587010278994346006) (lf 44535388921925))) (node (node (lf 1695919) (lf 52232909905995) (lf 116556688949276) (lf 1695919)) (node (lf 55528357437477) (lf 7315742797) (lf 136353669906516) (lf 55528357437477)) (node (lf 1432179319744348190) (lf 14093884496544902398014) (lf 7231799293808627335180) (lf 1432179319744348190)) (node (lf 7449731143) (lf 3482023) (lf 7969885249331675054128) (lf 7449731143)))) (node (node (node (lf 1597575) (lf 8855446076609906966672) (lf 3441023) (lf 1597575)) (node (lf 84022336846697872777953286) (lf 1008928926440472734) (lf 1080990361923141672) (lf 84022336846697872777953286)) (node (lf 10920688686960707141640) (lf 1657386792527724592) (lf 131956697071716) (lf 10920688686960707141640)) (node (lf 15369609413) (lf 3424565) (lf 7674566193072293806102) (lf 15369609413))) (node (node (lf 1237127) (lf 52232775721043) (lf 100065759117336) (lf 1237127)) (node (lf 972865490711117960) (lf 15369789603) (lf 13690830900) (lf 972865490711117960)) (node (lf 62125695688745) (lf 991349) (lf 1026937269984641108) (lf 62125695688745)) (node (lf 1613961) (lf 3342673) (lf 7969849206241004863510) (lf 1613961))) (node (node (lf 112159649513604) (lf 14564384981) (lf 16643981340) (lf 112159649513604)) (node (lf 10625756950164884619280) (lf 2040037) (lf 126456051843126) (lf 10625756950164884619280)) (node (lf 1107986125593821334) (lf 2039929) (lf 1053965466563592288) (lf 1107986125593821334)) (node (lf 114912724082885) (lf 3359079) (lf 7010483408616565243930) (lf 114912724082885))) (node (node (lf 5436219409) (lf 6241869901) (lf 6040223784) (lf 5436219409)) (node (lf 15302172834) (lf 7584194605) (lf 128657222615126) (lf 15302172834)) (node (lf 1597507) (lf 3383707) (lf 6493929535256949604372) (lf 1597507)) (node (lf 13893198023) (lf 3408249) (lf 8781623053369664536624) (lf 13893198023)))) (node (node (node (lf 1597603) (lf 14295916739) (lf 1105972) (lf 1597603)) (node (lf 84023517546408279781031942) (lf 53332690018385) (lf 15301640236) (lf 84023517546408279781031942)) (node (lf 4228259887) (lf 1007715) (lf 136354877866086) (lf 4228259887)) (node (lf 117111747289221) (lf 3350935) (lf 7010528442413815775254) (lf 117111747289221))) (node (node (lf 10268778629) (lf 103367511432038939215151174) (lf 136349643374616) (lf 10268778629)) (node (lf 2214846487) (lf 1876069) (lf 15033172020) (lf 2214846487)) (node (lf 131953275027600) (lf 8523817079) (lf 1035944470984310868) (lf 131953275027600)) (node (lf 1663051) (lf 3359063) (lf 7674728322658879438870) (lf 1663051))) (node (node (lf 1302673) (lf 15101272277) (lf 1035940071326973980) (lf 1302673)) (node (lf 11208532131) (lf 109412288176133265261609034) (lf 116561923440716) (lf 11208532131)) (node (lf 8120623157) (lf 1040507) (lf 9150666053121420951658) (lf 8120623157)) (node (lf 5436465227) (lf 3391851) (lf 7969786166841337839658) (lf 5436465227))) (node (node (lf 14026940557) (lf 6510321693) (lf 14227767336) (lf 14026940557)) (node (lf 1368103) (lf 1957999) (lf 15033172058) (lf 1368103)) (node (lf 13624713411) (lf 3211543) (lf 8781505944386189901844) (lf 13624713411)) (node (lf 1712209) (lf 3506553) (lf 8781623061066245931070) (lf 1712209)))) (node (node (node (lf 10000343173) (lf 48933972254741) (lf 15033171979) (lf 10000343173)) (node (lf 1253401) (lf 1013431976446263456) (lf 1080976068271767596) (lf 1253401)) (node (lf 11879702695) (lf 111830139851395718072385586) (lf 16107159664) (lf 11879702695)) (node (lf 12027736546106338197510) (lf 3293509) (lf 7010555464011580047382) (lf 12027736546106338197510))) (node (node (lf 1155211) (lf 9076798002144061571222) (lf 116553870016540) (lf 1155211)) (node (lf 4228112411) (lf 125909249589412) (lf 16107044916) (lf 4228112411)) (node (lf 12282388627) (lf 8523800663) (lf 9150621006130030886998) (lf 12282388627)) (node (lf 8634004080183119200394) (lf 3277151) (lf 8781541974282720559126) (lf 8634004080183119200394))) (node (node (lf 1695883) (lf 16711950553) (lf 1008922871206674460) (lf 1695883)) (node (lf 15235080355) (lf 130857655943338) (lf 136353133035596) (lf 15235080355)) (node (lf 8120606745) (lf 1711434936395595868) (lf 792710508485935116) (lf 8120606745)) (node (lf 5302214727) (lf 3375473) (lf 8781623050071129653290) (lf 5302214727))) (node (node (lf 12013707411) (lf 1826911) (lf 15301640232) (lf 12013707411)) (node (lf 1035927981061849222) (lf 69826438324327) (lf 1032282) (lf 1035927981061849222)) (node (lf 1613893) (lf 3490077) (lf 8781623037976501747732) (lf 1613893)) (node (lf 12396644407632502292496) (lf 3391869) (lf 7969930297422576746566) (lf 12396644407632502292496))))) (node (node (node (node (lf 1204357) (lf 14027432081) (lf 3359103) (lf 8781650096957661364312)) (node (lf 117108257235077) (lf 105784551419033653416149022) (lf 1032232) (lf 117108257235077)) (node (lf 26940786663433) (lf 62129856716849) (lf 136354475212896) (lf 26940786663433)) (node (lf 117111747289283) (lf 3260715) (lf 6493974572352735019030) (lf 117111747289283))) (node (node (lf 188423) (lf 118761551708308) (lf 10200875032) (lf 188423)) (node (lf 972865490711134356) (lf 7181492323) (lf 1080963973643681844) (lf 972865490711134356)) (node (lf 12819226791) (lf 1859763) (lf 8855392030659290234956) (lf 12819226791)) (node (lf 1630405) (lf 3162443) (lf 8781442895090918227990) (lf 1630405))) (node (node (lf 79174300680324) (lf 66526426882133) (lf 14227767324) (lf 79174300680324)) (node (lf 12819095703) (lf 1974503) (lf 1080990361923141684) (lf 12819095703)) (node (lf 855784546461073558) (lf 16577781975) (lf 1117015860944044122) (lf 855784546461073558)) (node (lf 44535388921869) (lf 3391845) (lf 8191327228716233981974) (lf 44535388921869))) (node (node (lf 7600842271574581133446) (lf 104576584825608357357961290) (lf 360488) (lf 7600842271574581133446)) (node (lf 55528894308389) (lf 7315742765) (lf 14362034262) (lf 55528894308389)) (node (lf 11732696719070564040734) (lf 3449251) (lf 7453160222693544607756) (lf 11732696719070564040734)) (node (lf 7449862223) (lf 3473779) (lf 8781541988576371720240) (lf 7449862223)))) (node (node (node (lf 1597579) (lf 5839167571) (lf 3506559) (lf 1597579)) (node (lf 84023517438318590189256710) (lf 123160269275294) (lf 1080992560946429992) (lf 84023517438318590189256710)) (node (lf 10994466657705893576714) (lf 1007735) (lf 136354743648356) (lf 10994466657705893576714)) (node (lf 15369674949) (lf 3244351) (lf 7969714098252183502870) (lf 15369674949))) (node (node (lf 1368199) (lf 52232775721031) (lf 125354526933016) (lf 1368199)) (node (lf 86871821664394) (lf 15504007331) (lf 14227767348) (lf 86871821664394)) (node (lf 62125695672361) (lf 958565) (lf 1053958868151517268) (lf 62125695672361)) (node (lf 1712265) (lf 3391829) (lf 8191210135125922136086) (lf 1712265))) (node (node (lf 253969) (lf 119311441764505) (lf 954875276826345500) (lf 253969)) (node (lf 123705863905425) (lf 2040049) (lf 131953610063926) (lf 123705863905425)) (node (lf 1107989974220062870) (lf 8121147481) (lf 9150639029324633423974) (lf 1107989974220062870)) (node (lf 114362968260804) (lf 3408231) (lf 7969741127546529169444) (lf 114362968260804))) (node (node (lf 9731940489) (lf 6241869853) (lf 125351036878888) (lf 9731940489)) (node (lf 125355399856260) (lf 7315693645) (lf 131955757547606) (lf 125355399856260)) (node (lf 4765294659) (lf 3162383) (lf 7674521155976508391444) (lf 4765294659)) (node (lf 14966972619) (lf 3424633) (lf 8781532989073698357310) (lf 14966972619)))) (node (node (node (lf 7158066364012550996100) (lf 14295916691) (lf 1138740) (lf 7158066364012550996100)) (node (lf 100615582834835) (lf 53332690018337) (lf 16107044908) (lf 100615582834835)) (node (lf 4228243499) (lf 1007699) (lf 131957099724906) (lf 4228243499)) (node (lf 125908377182341) (lf 3178821) (lf 7305676347593705472022) (lf 125908377182341))) (node (node (lf 684626317392527492) (lf 103367511432038939215151126) (lf 10201579544) (lf 684626317392527492)) (node (lf 4228128799) (lf 13134604257418382426180) (lf 15301640244) (lf 4228128799)) (node (lf 16107577488) (lf 8121147495) (lf 1117010363385856086) (lf 16107577488)) (node (lf 58829979623499) (lf 3391835) (lf 8781532967083465801750) (lf 58829979623499))) (node (node (lf 1433745) (lf 16711885013) (lf 1053954470104891420) (lf 1433745)) (node (lf 11476967587) (lf 109412288176133265261609002) (lf 117661435084876) (lf 11476967587)) (node (lf 8120623145) (lf 1007723) (lf 1117021358905032810) (lf 8120623145)) (node (lf 5436465223) (lf 3441003) (lf 8781532978078582079530) (lf 5436465223))) (node (node (lf 10805715081) (lf 6241820749) (lf 14362001448) (lf 10805715081)) (node (lf 100617059360931) (lf 62129856929895) (lf 15301640282) (lf 100617059360931)) (node (lf 13624729795) (lf 3227927) (lf 8781541973183208931348) (lf 13624729795)) (node (lf 62128917192781) (lf 3187075) (lf 8781541999571487998020) (lf 62128917192781)))) (node (node (node (lf 11074084997) (lf 51132995510293) (lf 15301959780) (lf 11074084997)) (node (lf 84122774184073) (lf 123709555343520) (lf 1080992560946429996) (lf 84122774184073)) (node (lf 16040468655) (lf 2023651) (lf 16644030584) (lf 16040468655)) (node (lf 14430101703) (lf 3162439) (lf 7231916392896497319958) (lf 14430101703))) (node (node (lf 1269899) (lf 9076770979996205891734) (lf 426012) (lf 1269899)) (node (lf 4228112407) (lf 13208400242012121219142) (lf 16643981364) (lf 4228112407)) (node (lf 3557072917) (lf 8523800631) (lf 1035945570495938646) (lf 3557072917)) (node (lf 1053955576194228362) (lf 3293535) (lf 7674755344256643710998) (lf 1053955576194228362))) (node (node (lf 1695879) (lf 15101272217) (lf 1035944469373550620) (lf 1695879)) (node (lf 8338730055520019054755) (lf 129207784521898) (lf 117661971955796) (lf 8338730055520019054755)) (node (lf 8120508441) (lf 69826438225983) (lf 7969732104954111623176) (lf 8120508441)) (node (lf 6375989323) (lf 3408241) (lf 7969849220534656024624) (lf 6375989323))) (node (node (lf 14161191059) (lf 53332690034775) (lf 15435874344) (lf 14161191059)) (node (lf 26940786663461) (lf 1080995317913796814) (lf 125359358771296) (lf 26940786663461)) (node (lf 55531042086981) (lf 3178785) (lf 5903651740395191353366) (lf 55531042086981)) (node (lf 12396716473473078771728) (lf 3416479) (lf 8781587036667273412678) (lf 12396716473473078771728))))) (node (node (node (node (lf 1335429) (lf 16175079633) (lf 3383707) (lf 1335429)) (node (lf 116558232961156) (lf 105785658228184424395685918) (lf 954875276826345512) (lf 116558232961156)) (node (lf 3288670245) (lf 1657386792662171728) (lf 15033417824) (lf 3288670245)) (node (lf 125908377182403) (lf 3457325) (lf 7010483406417541988374) (lf 125908377182403))) (node (node (lf 581639) (lf 972894631594852500) (lf 10200907800) (lf 581639)) (node (lf 972861642219094152) (lf 15772459235) (lf 1116992771199516724) (lf 972861642219094152)) (node (lf 16040452263) (lf 1728691) (lf 954875279644983372) (lf 16040452263)) (node (lf 1630345) (lf 3178833) (lf 7305766419586253045782) (lf 1630345))) (node (node (lf 918813498284261508) (lf 66526963769431) (lf 737308) (lf 918813498284261508)) (node (lf 14966841503) (lf 2040039) (lf 123157516910646) (lf 14966841503)) (node (lf 1107989974220161190) (lf 16577781943) (lf 136347898544218) (lf 1107989974220161190)) (node (lf 42336231399437) (lf 3424613) (lf 8781623039076013375510) (lf 42336231399437))) (node (node (lf 3288604689) (lf 6510321755) (lf 6040158248) (lf 3288604689)) (node (lf 55528894341157) (lf 7584194661) (lf 123159664394326) (lf 55528894341157)) (node (lf 12819292335) (lf 3482023) (lf 7674521151578461880332) (lf 12819292335)) (node (lf 14027448523) (lf 3252619) (lf 7969930285327948841008) (lf 14027448523)))) (node (node (node (lf 1335443) (lf 6107619411) (lf 1105960) (lf 1335443)) (node (lf 84023517546404981246148614) (lf 122609909481630) (lf 131949851967528) (lf 84023517546404981246148614)) (node (lf 11068532859376786243596) (lf 974947) (lf 15301853284) (lf 11068532859376786243596)) (node (lf 14295801989) (lf 3277119) (lf 8191075027137100775446) (lf 14295801989))) (node (node (lf 1630343) (lf 48934106488855) (lf 126454038577176) (lf 1630343)) (node (lf 10478164982626875768844) (lf 15772442819) (lf 14362001460) (lf 10478164982626875768844)) (node (lf 62125695639569) (lf 958549) (lf 1117009263874228308) (lf 62125695639569)) (node (lf 1777801) (lf 3424597) (lf 8781505945485701529622) (lf 1777801))) (node (node (lf 81605370723245044590002182) (lf 123709622509721) (lf 112156226453532) (lf 81605370723245044590002182)) (node (lf 123156108132496) (lf 136355549855972) (lf 136351656640566) (lf 123156108132496)) (node (lf 3691421737) (lf 1693419988264583256) (lf 9150666050922397696102) (lf 3691421737)) (node (lf 112713499443340) (lf 3424615) (lf 7969786163542802956324) (lf 112713499443340))) (node (node (lf 10805715085) (lf 6510321749) (lf 12214255656) (lf 10805715085)) (node (lf 125355399856260) (lf 7315693613) (lf 136353804124246) (lf 125355399856260)) (node (lf 5033730115) (lf 3244303) (lf 8781325800401094754324) (lf 5033730115)) (node (lf 16040714443) (lf 3449251) (lf 8781541996272953114686) (lf 16040714443)))) (node (node (node (lf 4630683653) (lf 14430134467) (lf 12214919222) (lf 4630683653)) (node (lf 100615985504407) (lf 53332689952801) (lf 16643981356) (lf 100615985504407)) (node (lf 7449600047) (lf 811091) (lf 136355146301546) (lf 7449600047)) (node (lf 1630279) (lf 3195205) (lf 7674611229068567592982) (lf 1630279))) (node (node (lf 352267) (lf 122609976631495) (lf 3489988636) (lf 352267)) (node (lf 6375612447) (lf 13134604257418382426148) (lf 15435874356) (lf 6375612447)) (node (lf 1499315) (lf 8121147479) (lf 9150593984532266614870) (lf 1499315)) (node (lf 99740291179273090748661770) (lf 3473755) (lf 7674737329858134196246) (lf 99740291179273090748661770))) (node (node (lf 1695889) (lf 14564368537) (lf 1080976068271767580) (lf 1695889)) (node (lf 11476983971) (lf 130857656139978) (lf 13690945612) (lf 11476983971)) (node (lf 3557105689) (lf 1007707) (lf 1117024657439916144) (lf 3557105689)) (node (lf 6376005711) (lf 3457387) (lf 8781541985277836836906) (lf 6376005711))) (node (node (lf 1543675923) (lf 6241820701) (lf 737320) (lf 1543675923)) (node (lf 127005875298467) (lf 69826572574827) (lf 15704342618) (lf 127005875298467)) (node (lf 14161600707) (lf 3277079) (lf 7969930269934786052116) (lf 14161600707)) (node (lf 62127843418129) (lf 3219847) (lf 8781587035567761784900) (lf 62127843418129)))) (node (node (node (lf 10000375941) (lf 102762974726248130400632900) (lf 15435874315) (lf 10000375941)) (node (lf 88520954929289) (lf 1859683) (lf 12214255668) (lf 88520954929289)) (node (lf 11745452199) (lf 2023635) (lf 8265096220299510841420) (lf 11745452199)) (node (lf 15503843527) (lf 3227975) (lf 7305703369191469744150) (lf 15503843527))) (node (node (lf 1400971) (lf 9076798002144061472918) (lf 112155286732828) (lf 1400971)) (node (lf 6375858207) (lf 13208400242012121219110) (lf 1032244) (lf 6375858207)) (node (lf 11363716796102272647188) (lf 7986798679) (lf 1053959969005453398) (lf 11363716796102272647188)) (node (lf 1053955576127045770) (lf 3318163) (lf 7969930271034297679894) (lf 1053955576127045770))) (node (node (lf 1433759) (lf 136904298930329) (lf 1053958868151468060) (lf 1433759)) (node (lf 1351717) (lf 7584194667) (lf 14227816532) (lf 1351717)) (node (lf 104465551409306) (lf 14093884496544902529118) (lf 7969741112153366380552) (lf 104465551409306)) (node (lf 7449731147) (lf 3441009) (lf 7969876242132420296752) (lf 7449731147))) (node (node (lf 1220629) (lf 69825498701915) (lf 15704342568) (lf 1220629)) (node (lf 2751782949) (lf 1080995317913796782) (lf 126458870415456) (lf 2751782949)) (node (lf 11953940561512599404548) (lf 3293473) (lf 7010456384819777716246) (lf 11953940561512599404548)) (node (lf 14027448525) (lf 3441021) (lf 8781623065464292442182) (lf 14027448525))))))
set_option maxRecDepth 524288 in
private def p10557 : Prog := (q (q (ReplayFast.packedGroup 6 0xd5427b41b585ee0402061c1b501850b8e24c82e305ca0b7c24d45298502139224ec2f9060d126624c852905e2127224cc2e905d61262316c01f008918ae07384968a6f0a0c13f853682b705640ad842488cf039c2334449888e099c224432186560c82279c26d04e613ca26cc4d90a0918a60ac840e89b309cc225427184e2136413c844884e309c413984428c4f04dc1a183288c4b0564239415f826e057a311c0e701ca1192310c0e70c1d04fe03f813e8c3f09a413784f28c3b0bec19c835e8c2f12fc30b851c8c370564232460d82b211ea1e4c2af03760f241c5851f827e0c6415b4347868e052a1fac32f07e9134e1a480990475116e0ab842688a313841398444889b1144269844d04e2116a269c27304f2147a228c27504de09dc22842fd85fa134c13c84448973056423c40f181e212e224fc49f02aa11a2151c15908e1079e1aa82a305c2072e30682b6837f072c0f38223042606fa158c2b108190d8e19d828306c518660ac84768c2f056424246138132184207fc0ff057d158e19c82f906bd131617b82fb09890fce10c832887630ec41f9851484b7080412d829889870cac19784c287a30be41e8451786a60efc1f5851485630ac42b140f18a2e056423f40c385ee03c201ec0c30079103616f840c87f709bc1fd461184a208e2305c0e305de0ff22b3c03d02bd158606980f8889f0c9c0a543c380e601221b7c0c705190bfe010808685fb09a413b8275089d0ad619f83370676154211bc2370c2d071e0e3830884170bf403182fe82370a841b382f90785023608d80ac80bb082c0d8400187420e7c02e836f0002023210fc323063a08f20b9c2a105690406199835e81fb039c17782b88027083410f400d81fa04042b0400b86720be4173861080130024005800d00260854113404b82e6012a2b1c335069d09961088349065104d612a80da81e30b7c13f8135062e0c4413280f106bd04d613f82df026a123a28ac333069d123e133827f036d103617a82a504c9071e1e083de838b07142b381c30ac507160e281c70b65101e12d835088070d14246440185460ada1b4c2af07920ad2110c36904410ebe1d781ba87eb0fd410f431386560d3c1f5811f878a0efc18982b681af047c06b80ac87ff034c05643d186720d821b3c2e707f90b46184836707e100e61688038876f00fc0908064809f00940274135877210341db83d105ee0994187835e826304d402a813087fb0a8415b43fb841a090c11043c3857e0eac1e143f985ee0d821fbc18904510c2e157836706150fd61d8835a86830d041a843ef869205221f6c211044d0f960c6822887c7094c11143d983220aea1ebc349013205221eac3490132093411d43af875e08821e7c2ab055200521c7c25305310c861f6834e85630eb41ea4005800a03a20dcc2bf079606e214dc39102c5068e12e829a82f30ac40d1417782f205dc194424b8496084406d419b82da0662036c0c5005601b20a6c2a705b902860b6819a80eb01d4050801b07c105160a2832102990e161c2838f02c50d8e1a9836285ab0d4c28a42d386aa0b52132c35505a506de1ab82648337009c0cd4039807206da0ccc0270331024e0128092811b0094046408f804a023a048c0250121022e012808a827f0cc409f4221865e08821afc35306bd087e197821e86c30d4c1b042b9865a0ae215ac32d05690ade19682b6878f0fbc1e743c187de0f1a1dfc3fd077d0db61fa836c874b0fd41d243b987820ee21d8c3c107610dee1e0837a87a30f8c1eb43cb87c60f421e4c3e307910eae20383ca87270e4c1d543bb87b20eea1cbc3f7072d0d6e201835a877f0fec1ad431b87f20d6a157c40106b506ee1ff835a83730f9418d4129817604540b14035805200d2025c041037100ee01d804a81f701040dd40f9805a03ea056c02d01f1011e01d8046808b00ec02240498076012201ec03d015901b6094806c83470abc00a402f805e068a1c8c3bf072103b606980ec891b068411e4371840e0a720dec0410379013e0278371011906fe02081be8917122c24682fb091d0a5e1028064847f0a5c11f436d86da013a1f3c35d02c90e3e1ec838e87a7013c1e980ca87330f9c1cc43a387260e8a11fc04f03fa08fc1b644058042034c074410d806e04321f6c35b07d60ff41fd438387c60e0a1b4c36907610ed61fe83b4875b0fbc1f641e987fa0eb201ac075006901b60f48064803301b400c4363880a0d8a28ac32b0c2610161ad860b0809102e30383c2803300ec00c804486df0dbc027439f87ce0e7a04fc09f009d0dd628d851505f614421b8c37507ce0dba04fc37100ba022a01ac09f00690f860148034873b0fd41ce43d387c20df20f6c04103d903c620480eb87fa0f4a003c0eb000e03c21f0c3f506d90d9e1b383e086d7002400980e886cb1014205836b06ca0f6c1e7830902060afa30bc1f1051d036e0c4822281b3036406d832886d30da41f946158132052a309c3330c250e261fe83888c270d4c1b143af87de0eba1d9c40707650e2e1f7838a8c230d4c1af8307080a101c1ed4377874201761ec837680b7016c02e80148c1f0cb415c860d86b60f1c1f783fe83db07b40df423f87ea0e9a11cc23f063e08e2305c40707f118261f583c587fa0f121c3c35b070e0f8c2004607880e101210ac213042a00521a7c32b069d) (ReplayFast.packedGroup 6 0x86c00b818107360e541c883a5022e04a42e08581008e00e42de81ed002200f2023c1c1008e06f40e24069804e07ac0d780a501da007406980ef0592049c06b84d3056606ac0ea806b00ce15bc2e385b5002e05b410d818107320ea40fd81c10392011c2b44067860a0dd2013c0d301da02b408885610282049c0ae80d7011a07ac0d781a7035a026c0d58075013a0d9405b80bf004e019c2c585850b22163c2c181d500d602c2033c02700d2170c2d085970b52078c0338037016a044a034c06903aa009c065859b0b5e164c2d680b1838e00dc1d3836d016201e401e40cb80d202d4065837f06fa0e041c8836d0726059401b841f03fa0be42cc40bf8b6e16ec2c485a70b3e01a405a81c70c12032a05bc27b034608fc05f81990b7616242cf8595060a01a401b8419016d02fe05f85a8847f16fc2c685c70b7216ac2d18069016a009c20d8305047d0796273824509c105c616180ee81db007407640bf817e162c2e185bf0b6e16cc0f2835d02e10a662d1835d060a146a0ecc26d09bd07160e2835f03b215920f5c01d07c201541ff80ed858603b20ecc1c90b79074e0ea81d903a617e20e3c1d9060a07f2011c0bd004502ee14e80c1053102e61b882070a75000e17f8003057502ce1308350816302c405c80b3017a172a058c1c7016202ec2c341c783d615f20a5c1c702950da60c8832307b1086612b83f680f7186c28e400f84a202640528369001e086403d82b108510d961a4836486d3026405281b90036021a1b3c26d09f10d9611e8125841604941884345849e0d140d2827e868b0844111432f88fa121430e847e8627120425d8157086109f625a842d02ae11ea119c337041e09f41a7846704650ad604180850029045e05f811682930ce40a442b1868a0c4a08ac3350229082610482b084ff093413f406f869601ba07cc32b0a2d01be19982b4808f01bc023402581f202b40a081110049045e08b83e686230c7c2274301840214ba160c26f06220b0217ac25707c9037607b80dc85bb0cbc1d742a5849e08e20e3c1c70a9e0bec2a941c785ee0be42a6414b8aa2155c17a855482930a9417d82be821f010c13c8387021d048e09681c681d30b7416b8123060103660a4814b024a0362053c09906d6029c09d80e885271024149856283bf0bbc07383c50712147a01cc1df00710d7e0e285b0809301bc024431384a21232160c2490641071e17582f9038e182a053c021003a029a158c0cd03450a5610081d0850f14fc29e85410562150a105c31f064e0522039c4cf085614c2022c073008905be219835e807305bc01c41ef84160c040f782dc845b091c12484dc81b3036405640a183aa02820cdc2a7057505c614a819a8127024c1bb8170816f02dc11f419b845a066c14383bb074108fe0eb823e833308b4273411585420b02027c4e30896020425e4023806e0452001c023010d0006027800100060662169c4690c4611ea168c27704f2148208ac115004905362798448807f00fc020814c857b1894277408f80ee023a01dc2a106d1007e00f803a83230644111429b87e60052142c1d503b2179213fc2110692026411e410184fe0402131c21107a908ae18f862e8227044c1e941eb816a15fa0eec14f096505d60f58175005d06e604c80a882c7081c1c7412b865a0c4c187830d039504360b080f3028d03ae1e8840b06cd034615282f7066605541b282d107f206d405f80d106120f741ef80eb078e103416982bd022a08b40b1838d073e05c2068c33305ee0a941b283f9036a02fc168815506aa0cac096812b02060afc1e683c701d60f7c20682d3093a077414980d1037208ac131828505360ef2068c0d1070a0432168c2a505ee0ccc168834f02060fd20f0c485097e053c268419b83c2066a0edc1d5045e066a0b8c1db02e20662269c2a705b11146016802b064a0c740a5422184420d3a08dc3390235097e30f8450813f0d0c12f4025804a027a000c0250001047e196811e895709ac0dd43f382760fca1f7c09909a60c9c1f7449f86661452219c5370a6a151210bc349042d0ad615a849e8547056c219411d854612aa074c0e901a614aa08cc119023a0b62002c00f0009014e02984f489870cc42614515856a1452214c0990a560fbc0aec1250159056e0ad842902ba11a231ac4af0c4b056423a44ad8c4a12b21f9c34907e504ee09c813b0029049e09380ac8a6b0a0429a463384fa13ea318c4b909650ca61a4821902760ca20a2c099028918be1938146886712f424181570865186e27c827f0a0905460a8846880fb01ec03e83288c33056424044b98972141224fc3350a7912660a984990979054e0a9849e8c2b186c248453b80ea06c228ac3390a750b4617b82d10a2913d602b828e84bf097c1a844078686101a133c26709e9100603f84008c130e4c1c044b18c3212c2200c17b04510b8617084008a570d2430a4401869e1824200446787660fa2072c0e508cd14a6166850a87b709fc294429784de099c29541ff83fe0a5a146c177005d079e19681e6847708ec11e81f10519085e10b8328860f0f6c183452f83160732296c3bf08120d7a1fac3f107960afa188c31107e913de1ab83550a59133e13782690a89126e0a98499899e053c241415382b2054c237442b84ce14ba0a8c42b02a2055c237442b8856053c21242e586ae)) (q (ReplayFast.packedGroup 6 0x5ec0a9806300de0d2c25686350c2e0ec4009404d84ae0b240c680bf057602140418325063a0aac154807b009a016c067809d00a2017203dc32300f502260d582ba808f06540c3804680ef01bc0ac809a80e304e406e4067842209341a480990475018e15382c9035206ac098800d01ae019c07a80768073018c038806f011200e404a40e981d2120a076c12d0b9d03ae12683ec81d31464096849681cb03ac086811a81c70a8415f4045808a0732058c0b10399037e06f82eb05de142a06fc49505ce124a06cc35306ae151a069c20303120742068c2890081033e0bb805b051902a606680a881970d4c29640c586ae13ea05ac0b50189031e17c851281770bbc1738494811f0cb40e5402f805e06c2025c353011d010602580e88057038c029401785b20b6c020802a801b005c006855d020a173a00bc5d1002e1732023c04d008e099205cc2290446081c0b180b9017608da05ec0bd09ae09b422140c583b21112046c33506660232061c337048e0c8205fc257031a0aec1918226816b09dc05a40bd84f209ac22340b784ba0b0c0c5830104020a540ba8019036102d61348446816305d40d840ad8c460b4c0718490814f091c11940a185ce05ca048c2490581018e04882d100c5026e04d844104ea10fa04dc27704f2130204ac09508be09d422a409584ee09e429140898112149413c84608043063c010822881270a5c27e409185a21172047c35509ee09242a5408d8a6609242a4408b818e031411c407180e2118c13a845880e309dc13c852680df01c413b806e811309dc13a845680f70c9406c407981320a9203bc1ef09a501d61fc848b06c101c62438279087501be13a843880d702741884069854e0ca2033c0d7024e0b62032c22d03c9018602b8061019d018e13a845280bf0394235405982ce05a401a403180620894111818500b100c6109803100b2064c114405385e2043a011c053041100761748022802300740084059803a0ad202ac01d014d013600e83ce808f007409d403d803a07fa01bc01d076d00d600e80648063007410a402d823201c4099402b803a05e2014c1850445009e1868315044100960e181b680470d5c255401d803a105c209814f081d007600e8421005a00ac18884510c4d00763148412802f04242af400981f2185a000c0d3003a00040b8815c8003034c00e800102e2035a000c01d01a605c400080d30ac202b402f815f00f204dc2b34001835e0004014802501da007406980ef001202240d582cb0592034c09380d70ac203bc269815d0416089c0a580f10c2e12b417d82f7048a14e2000c02501a603b409380d70ac20074056805507c203bc26982b301360444031814102ba023400481ab035a069c00085fd0bca15d42f785d70bea01ac03b821b002e02f4011808b03a60dcc1cb8027030605ac0e080fa800308bc01a80310bda17842ea85f7017a01ac01b81d5000100d60478091017a15ca018c16d06e60de41cb83a3004e076c2bc402981a603b42b0801d015a01640048089005200c2008c3490021009606980ed015a01642b0800901120074014802500630d240d38011847a087c1938010804b034c076812701ae158400e80ad00aa0f8407784d30566026c0a0815d011a00240d580df01e600c40d681a705960b2401a827b004a00f41ba4025824e057406b86030bd617cc2bd85db0bfe075403580bd00ee00dc012403d82ba035c0a5806f069e0fa4303803d008e078c05e804d0aee179c2ec8077006e0094097832e809b078c06b83050ba615c42ef803700ee005c0b68025011607dc1b9839702fd011e2f883050bb900f62fd83050bc500d601a814b00de0d3c1f88383007a0dd402383050aee17ec2f8860100ee02f41188092808f00d40a5806f069e0fc41c1803d060a17ec2f8860106ba08c4143403d8bc617742f4810b06ba08c424440358c0617ac2f9857b0bb61814035807703ae008a00ac2530451004610b829a8013002400880d301da02b42b081af034e0054148806300be0d94145401581a600740f580ed001203bc164803d002206bc0d381ad0c22034c093815d015a016406b808d003a00a401a8014807b0b2c0774035859e134c01a814b09de147414085c8806b08b41238215032213c427684e509d6030c26a40158b7e171c2d582990b89002600880d301da02b4031805f00b2049c06b856103d606bc0d5801d0052027404a809901de005416584d305920024147803500de08b41a783e90c0e0ecc023803d041a083c26f404789e213b427484e505f2040201ec23507b618ca01ac2910296138c277807b04861812008c0d301da02b4031805f024e035c2b081eb035a007407782cb09a60b24008803501320a3c0d1850309fe11e428285010a0e00e616f80d0804f086c00b8180802303b400e80d301de0b2409380d709a6057404681ad002216a42cd80670b5d004606980ed024e035c0f58561003a009c07784d3056602b40888063028202340d781a7035a06ac05280110b42167c2d1856b0b3a1694142801702da086c0c0839b072a0e641c8839d0752028402381fb03f2013417c8164802303b400e80d301de0b2409380d709a6069c0d680110b6e019c2dd401183d606bc076856101a602b401380a5024e035c00e80ef09a60acc0318141035a06ac03485c30b7e16cc2cb856d02da) (q (ReplayFast.packedGroup 6 0x18d4001805100ee03e2001c0010026000c12e832b05ea063420280bd0962088c0308362801b00240028007000202dc009400980120012003c0070586001c1648007000a00240068099069201ec026824f013e185c09880e90a32005c00881b9014a006c03e8086801b00140038009013e0064164861706a6112c24b813101d21464175800d03e602dc02383c3008609e42ac830a801b125c28c82eb01d204c430b849f089602dc023804304f209740d1800d04f6156406380ca8033001c0028009013e0b2430b813101d2146405b8011892e0bac064835308960124023804304f215641ad805306f602bc09e84bc8013101c1514007800a000413e809f0a190016000801100260b2400880070546000400980150c6200e400284ad04de0022002c011000e18c415180010026005431a8247066e0d3c1d6832b000a011c00e84b08013185401c82eb00110056128801700aa000a008c007000214341648007002a0a8c000850d009a130c24b8017008e0bc426c86310a3207d4008401783160b0c1a4809904a201ec02a82ba802b001c000850d09b20b24003801509c6125c28c82eb0c6212f422582bd0102083412180d905b9005600384970a320bac09880e90002143431882a304ae00142258047001a010c0fa85590ab60c2a006c01900920032002c257031a0da410c82c3005200140108405002a005c01981bf0161005e12b8219044600c4042803304560c4406a8017005e01b40584011860603a406c830a800f00040088007059614a2008c001059613f2003c2cb002200040168093003e001c1818131006e0004130802a806f000423d402d8022000413382590002007c0038303026211ec015c4b50a1e124c19880e106a604b416383bf0616173c1498508803f0c0c06f40118596000413e400f866211b2006c01f01550006000802d097a00b430b8353001e00dc12e802d0002125c177844b001a138c040827700210036177802d00020d9c006400f805a000425e8001005a125c31580370c2e18c4225827305de047c20481e701e20cb41a9835b011e00ec1dc829f061e0c5c007816f05e60b5c0d9848f09f1003e007860f00fe00aa01dc073009e003a01bc02d054500d6173833905f2016c1ef8309020e00ea016c343016600d416682c706860c4c09b8037007a00b40ab84b7024612fa01ec48501ca11f201bc425084e10bc0918434805b116c2484023865a0b9c19f82f90045009e20580a080470a040654015808a073a000c04100010036073800d0802003a008c0e7001f0cb41e4400d85de1882000c15b001a0004007805d016a00d430a82ef011e0a84008804a801f003400084ad069618c41378249006a008c30a400184960d140008014801b0034007863500a212b419b8037004e00fc2568337004e0d3c1f583c50566001c1a58035092211a417082b907fa0adc078817b00960a7c14a825d058a00b407684ba804f0d3c1f583c502b2119417780fd03be087401340378c6a0cdc0068051069e0fac0f484ad069618c413783fb006e00f401fc2ef092100f60068051095a0d2c318826f006a04aa01bc159027a1194011c2ef02550036007800d04ae086406981890052006431682c5005d00361a582b3059e003c12b80db063e00c409c8189026218d4159800701760d2c07b8059068e051c0198121012e00f40d8803f032e00dc01182b3000e0d2c318814d048e029c095800d00bd00be02b8205005d00d615980ac8067088c03582288003098c13f81f1049a019c1b780c1028a00040dc4011849e026415881a104160c440928613011603dc1448011006a00cc054406182c208aa013c321025604f4013405d86a6031201fc2cf033e06c201dc103023500ae0bd80ea802b000c00780138c1a12d2007c11d001e09c4009800f05da0d2c1a98015005612e40618634805712cc06184ae802b0cac1768353077e0f340a980f90482056c04c8015042209fc131819704f60b540b0814501e60454201804a802b0d4c00782ed095a05f401f400f801e004e1a58616801f02f4007801300960b1400a401385da03e41208353065600ec0bd80b90029003e0a9813705da0d2c17e80f90546010402883d702c20b54007827b019a004c03c401586a60bb419581bb07820e2c0158159002a1192015c43d092212ec015846880b70a841e083c701fe0ff2015c12d0055005607380fd011e05ec18c813f0029009e1ac802680b30ab40384029842600a2023c11d09b5000e1618002807f0d2c25680910c61000e0ad80030592011c138803f05c60d2c0268009801218d41238630809b0844126818d044500fe023800302a600fc026404b88fa056425b4047800606341f183230575010620a8159082100fe01f819b00d2011a01cc6190975004e0ce80588007056c00181530656004c22682c905c600e4120808d00960abc18d83cb0c0e010403240398006004c16482e3089a0022009c01300a2004c0a9800305920b8c1a6825d06560b9401c82af06360f2c30380418696185c078804102c201d41b08159098901060a283ef01e609ec0a481b50a21004e00182c905c600e4004c34b0011000e1a582a300b60a9c0cd8153059202240d4801300d20264020800300c2028a02dc34b0546066c0a981a505920a9c00980d100f1004e0098051895a091431a40138336) (ReplayFast.packedGroup 4 0x2002400a4001803e001400980250002007401080070036119401580290902003c001802d0016005a001c2f905d6001c013801904f600442b180030196087413b840903be10da000c025000200140098007003600ac006848103ea00b400c801d04be008c014402d800e11c2015c00708f900a6003847a800b0d04002402784b60012004c261000900060028025000e0004163801308fa11bc24082cb05f211ec1738008804b0b34002402186720cec274401f858e001200ec2cb0009006e00384748033001412a8135063e0d4200bc00708ed00560038014802311cc003c017000e055400884bd097612fc16582c7096a00d425b4017800e055400882cd0979001e0088001000e129c16384a3059a12a4252803505961282008c011029e000426882c70996000416682cb099a00d4264400980120c1a007c32d001d002e135820f0506002c2b18409078a0ed401280a0802b00040a8401380020782008c0010935003623c800103ba131a004c2f9067a181c1d583d10286038a003c00102a5001600084988007009c2b140018006000420e82cb0082108a001c001000e002400180150025000e0018001000e0b240094003800e003400480050c2a00e4175834b0c2e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10557 : (runProg 5 (evenMask 217) (s10557,get4 s10557 0) p10557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h84 h93 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s10557 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u100 Z2067 100),Z3877,Z7843⟩,⟨Z459,Z2407,(R (R (R Z5124 u32 32) u84 84) u96 96),Z459⟩,⟨Z973,(R Z2876 u127 127),(R (R Z5634 u32 32) u96 96),Z973⟩,⟨(R Z1736 u36 36),Z3475,Z7183,(R Z1736 u36 36)⟩⟩,⟨⟨(R u65 Z69 65),Z2159,(R (R Z4462 u32 32) u96 96),(R u65 Z69 65)⟩,⟨Z583,(R u57 Z2509 57),(R Z5321 u90 90),Z583⟩,⟨(R u71 Z1169 71),(R u121 Z2957 121),Z5712,(R u71 Z1169 71)⟩,⟨(R u100 Z1799 100),Z3647,Z7243,(R u100 Z1799 100)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2242,(R (R Z4942 u78 78) u90 90),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z740 71),(R Z2637 u52 52),(R Z5363 u90 90),(R u71 Z740 71)⟩,⟨Z1341,(R u121 Z3047 121),(R Z5815 u127 127),Z1341⟩,⟨Z1924,Z3763,Z7284,Z1924⟩⟩,⟨⟨(R u71 Z331 71),(R u100 Z2288 100),(R Z5018 u78 78),(R u71 Z331 71)⟩,⟨Z875,(R u62 Z2777 62),(R (R Z5610 u32 32) u96 96),Z875⟩,⟨Z1553,(R Z3233 u64 64),Z6835,Z1553⟩,⟨(R u7 Z1995 7),Z3829,Z7711,(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u100 Z2074 100),Z3882,(R u65 Z23 65)⟩,⟨Z493,Z2432,(R (R Z5164 u84 84) u127 127),Z493⟩,⟨Z982,(R (R Z2900 u52 52) u64 64),(R (R Z5638 u32 32) u96 96),Z982⟩,⟨(R u100 Z1749 100),Z3564,Z7195,(R u100 Z1749 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2188 u110 110) u122 122),(R (R (R Z4786 u32 32) u90 90) u96 96),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z597 u92 92),(R u121 Z2541 121),(R (R Z5326 u90 90) u127 127),(R Z597 u92 92)⟩,⟨(R u71 Z1175 71),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5747,(R u71 Z1175 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z3691,Z7260,(R u116 (R u100 Z1858 100) 116)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z2254,(R (R (R Z4984 u32 32) u78 78) u96 96),(R (R Z297 u78 78) u86 86)⟩,⟨Z758,(R u116 (R u100 Z2704 100) 116),(R (R Z5437 u32 32) u96 96),Z758⟩,⟨(R Z1390 u92 92),(R u121 Z3060 121),(R Z5846 u127 127),(R Z1390 u92 92)⟩,⟨Z1937,Z3780,Z7291,Z1937⟩⟩,⟨⟨(R u7 Z343 7),(R u62 Z2354 62),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u7 Z343 7)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u62 Z2786 62),(R (R Z5620 u32 32) u96 96),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u93 Z1591 93),Z3337,Z6916,(R u93 Z1591 93)⟩,⟨(R u71 Z2013 71),Z3858,Z7727,(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2112 121),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u65 Z32 65)⟩,⟨Z518,Z2454,(R (R (R (R Z5195 u32 32) u86 86) u90 90) u96 96),Z518⟩,⟨Z1129,(R u57 Z2940 57),(R (R Z5644 u32 32) u96 96),Z1129⟩,⟨Z1755,Z3611,Z7201,Z1755⟩⟩,⟨⟨Z141,Z2207,(R (R Z4835 u32 32) u96 96),Z141⟩,⟨(R u7 Z707 7),(R u121 Z2551 121),(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109),(R u7 Z707 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R u62 (R u57 Z2972 57) 62),Z5772,(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u100 Z1866 100),Z3713,Z7266,(R u100 Z1866 100)⟩⟩,⟨⟨(R u71 Z318 71),(R u100 Z2277 100),(R Z5005 u78 78),(R u71 Z318 71)⟩,⟨(R u1 Z828 1),Z2735,(R (R (R Z5442 u32 32) u96 96) u127 127),(R u1 Z828 1)⟩,⟨(R u28 Z1397 28),(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z5868 u127 127),(R u28 Z1397 28)⟩,⟨(R (R Z1976 u110 110) u118 118),Z3789,Z7584,(R (R Z1976 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z363 71),(R u62 Z2362 62),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u71 Z363 71)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R u62 Z2792 62),(R (R (R Z5624 u32 32) u96 96) u127 127),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u1 Z1672 1),Z3386,Z7124,(R u1 Z1672 1)⟩,⟨(R u71 Z2021 71),Z3862,Z7787,(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z2125 121),(R (R Z4441 u32 32) u96 96),(R u65 Z62 65)⟩,⟨Z529,(R (R Z2501 u110 110) u128 128),(R Z5264 u86 86),Z529⟩,⟨(R u71 Z1158 71),(R u57 Z2946 57),(R (R Z5650 u32 32) u96 96),(R u71 Z1158 71)⟩,⟨(R Z1787 u36 36),Z3635,Z7237,(R Z1787 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2237,(R (R Z4910 u78 78) u84 84),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z716 7),(R Z2586 u52 52),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u7 Z716 7)⟩,⟨(R u121 Z1276 121),(R u57 Z3029 57),Z5808,(R u121 Z1276 121)⟩,⟨(R Z1919 u109 109),Z3739,Z7274,(R Z1919 u109 109)⟩⟩,⟨⟨(R u71 Z325 71),Z2284,(R (R Z5011 u78 78) u127 127),(R u71 Z325 71)⟩,⟨(R u65 Z851 65),(R (R Z2767 u118 118) u125 125),(R (R Z5601 u32 32) u96 96),(R u65 Z851 65)⟩,⟨(R u28 Z1409 28),(R u62 Z3182 62),Z6057,(R u28 Z1409 28)⟩,⟨(R u7 Z1987 7),Z3823,Z7678,(R u7 Z1987 7)⟩⟩,⟨⟨(R u65 Z418 65),(R u62 Z2368 62),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u65 Z418 65)⟩,⟨(R Z966 u84 84),Z2830,(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z966 u84 84)⟩,⟨(R u65 Z1701 65),Z3430,Z7166,(R u65 Z1701 65)⟩,⟨(R Z2051 u36 36),Z3873,Z7822,(R Z2051 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u100 Z2068 100),Z3878,Z7845⟩,⟨Z470,Z2413,(R (R (R Z5125 u32 32) u84 84) u96 96),Z470⟩,⟨(R u28 Z975 28),Z2878,(R (R Z5635 u32 32) u96 96),(R u28 Z975 28)⟩,⟨(R Z1738 u36 36),Z3512,Z7190,(R Z1738 u36 36)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z2183 u110 110) u122 122),(R (R Z4464 u32 32) u96 96),(R u65 Z70 65)⟩,⟨Z594,(R u57 Z2512 57),(R Z5322 u90 90),Z594⟩,⟨(R u71 Z1171 71),(R u121 Z2961 121),Z5713,(R u71 Z1171 71)⟩,⟨Z1817,Z3651,Z7244,Z1817⟩⟩,⟨⟨Z267,Z2243,(R (R (R Z4980 u32 32) u78 78) u96 96),Z267⟩,⟨(R u71 Z746 71),(R u116 (R u100 Z2695 100) 116),(R Z5380 u90 90),(R u71 Z746 71)⟩,⟨(R u28 Z1346 28),(R u121 Z3048 121),(R Z5816 u127 127),(R u28 Z1346 28)⟩,⟨Z1925,Z3775,Z7286,Z1925⟩⟩,⟨⟨(R u71 Z332 71),Z2306,(R (R Z5020 u78 78) u127 127),(R u71 Z332 71)⟩,⟨Z877,(R u62 Z2780 62),(R (R Z5615 u32 32) u96 96),Z877⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z3234 u64 64),Z6909,(R (R Z1574 u29 29) u32 32)⟩,⟨(R u7 Z1996 7),Z3830,Z7714,(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2080,Z3883,(R u65 Z27 65)⟩,⟨Z514,(R Z2449 u109 109),(R Z5184 u84 84),Z514⟩,⟨(R Z993 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z5640 u32 32) u96 96),(R Z993 u52 52)⟩,⟨(R u100 Z1750 100),Z3566,Z7197,(R u100 Z1750 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2190,(R (R Z4800 u32 32) u96 96),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z598 u92 92),(R u121 Z2542 121),(R (R (R Z5341 u32 32) u90 90) u96 96),(R Z598 u92 92)⟩,⟨Z1189,(R u62 (R u57 Z2966 57) 62),(R Z5762 u109 109),Z1189⟩,⟨(R u116 (R u100 Z1860 100) 116),Z3696,Z7261,(R u116 (R u100 Z1860 100) 116)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u100 Z2270 100),(R (R (R Z4989 u32 32) u78 78) u96 96),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z783 u32 32),(R u116 (R u100 Z2706 100) 116),(R (R Z5438 u32 32) u96 96),(R Z783 u32 32)⟩,⟨(R Z1391 u92 92),Z3071,(R Z5849 u127 127),(R Z1391 u92 92)⟩,⟨Z1951,Z3784,Z7298,Z1951⟩⟩,⟨⟨(R u7 Z344 7),(R u62 Z2356 62),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u7 Z344 7)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R u62 Z2787 62),(R (R Z5621 u32 32) u96 96),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1659,Z3341,Z7042,Z1659⟩,⟨(R u71 Z2016 71),Z3859,Z7729,(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2117 121),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z33 65)⟩,⟨Z519,Z2459,(R (R (R Z5241 u32 32) u86 86) u96 96),Z519⟩,⟨(R u7 Z1137 7),(R u57 Z2942 57),(R (R Z5645 u32 32) u96 96),(R u7 Z1137 7)⟩,⟨Z1756,Z3613,Z7229,Z1756⟩⟩,⟨⟨(R u100 Z182 100),Z2210,(R (R Z4836 u32 32) u96 96),(R u100 Z182 100)⟩,⟨(R u7 Z710 7),Z2560,(R (R (R Z5345 u32 32) u90 90) u96 96),(R u7 Z710 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R u57 Z3019 57),(R Z5782 u127 127),(R (R Z1232 u86 86) u96 96)⟩,⟨Z1871,Z3716,Z7267,Z1871⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z2279 100),(R Z5007 u78 78),(R u71 Z320 71)⟩,⟨(R u65 Z840 65),Z2740,(R (R Z5598 u32 32) u96 96),(R u65 Z840 65)⟩,⟨(R u28 Z1398 28),(R u62 (R u57 Z3125 57) 62),Z5869,(R u28 Z1398 28)⟩,⟨(R u7 Z1981 7),Z3803,Z7639,(R u7 Z1981 7)⟩⟩,⟨⟨(R u71 Z364 71),(R u62 Z2364 62),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z364 71)⟩,⟨Z917,Z2825,(R (R (R Z5625 u32 32) u96 96) u109 109),Z917⟩,⟨(R u65 Z1692 65),Z3424,Z7144,(R u65 Z1692 65)⟩,⟨Z2030,Z3863,Z7793,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2151,(R (R Z4443 u32 32) u96 96),(R u65 Z63 65)⟩,⟨Z546,(R Z2505 u128 128),(R Z5265 u86 86),Z546⟩,⟨(R u71 Z1161 71),(R u57 Z2948 57),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u71 Z1161 71)⟩,⟨(R Z1788 u36 36),Z3639,Z7239,(R Z1788 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2238,(R (R Z4911 u78 78) u84 84),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z719 7),(R (R Z2611 u118 118) u122 122),(R (R (R Z5349 u32 32) u90 90) u96 96),(R u7 Z719 7)⟩,⟨(R u121 Z1277 121),(R u57 Z3030 57),Z5809,(R u121 Z1277 121)⟩,⟨Z1920,Z3754,Z7277,Z1920⟩⟩,⟨⟨(R u71 Z326 71),(R u100 Z2285 100),(R Z5014 u78 78),(R u71 Z326 71)⟩,⟨(R u65 Z853 65),(R (R Z2769 u118 118) u125 125),(R (R Z5606 u32 32) u96 96),(R u65 Z853 65)⟩,⟨(R u28 Z1410 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6059,(R u28 Z1410 28)⟩,⟨(R u7 Z1990 7),Z3826,Z7684,(R u7 Z1990 7)⟩⟩,⟨⟨(R u65 Z421 65),Z2401,(R (R (R Z5121 u32 32) u84 84) u96 96),(R u65 Z421 65)⟩,⟨(R Z967 u84 84),Z2836,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R Z967 u84 84)⟩,⟨Z1712,Z3456,Z7169,Z1712⟩,⟨(R Z2052 u36 36),Z3874,Z7823,(R Z2052 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z2069 100),Z3880,Z7850⟩,⟨Z481,Z2423,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z481⟩,⟨Z976,Z2888,(R (R Z5636 u32 32) u96 96),Z976⟩,⟨Z1743,Z3522,Z7191,Z1743⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2185 u110 110) u122 122),(R (R (R Z4755 u32 32) u84 84) u96 96),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z595 u92 92),(R u57 Z2518 57),(R Z5324 u90 90),(R Z595 u92 92)⟩,⟨(R u71 Z1172 71),(R u121 Z2962 121),Z5714,(R u71 Z1172 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z3661,Z7247,(R u116 (R u100 Z1847 100) 116)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z2245,(R (R (R Z4981 u32 32) u78 78) u96 96),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z748 71),(R u116 (R u100 Z2698 100) 116),(R Z5409 u90 90),(R u71 Z748 71)⟩,⟨(R Z1388 u92 92),(R u121 Z3058 121),(R Z5821 u109 109),(R Z1388 u92 92)⟩,⟨Z1928,Z3776,Z7287,Z1928⟩⟩,⟨⟨(R u71 Z333 71),Z2316,(R (R (R (R Z5060 u32 32) u84 84) u86 86) u96 96),(R u71 Z333 71)⟩,⟨Z879,(R u62 Z2781 62),(R (R (R Z5617 u32 32) u96 96) u109 109),Z879⟩,⟨(R Z1578 u32 32),Z3333,Z6911,(R Z1578 u32 32)⟩,⟨(R u7 Z1997 7),Z3839,Z7717,(R u7 Z1997 7)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 Z2086 57),Z3885,(R u65 Z30 65)⟩,⟨Z515,(R (R Z2451 u109 109) u127 127),(R Z5187 u84 84),Z515⟩,⟨(R Z1044 u29 29),(R u57 Z2938 57),(R (R Z5641 u32 32) u96 96),(R Z1044 u29 29)⟩,⟨(R u100 Z1752 100),Z3609,Z7198,(R u100 Z1752 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2194,(R (R Z4832 u32 32) u96 96),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z647 u78 78) u109 109),(R u121 Z2548 121),(R (R (R Z5342 u32 32) u90 90) u96 96),(R (R Z647 u78 78) u109 109)⟩,⟨Z1195,(R u62 (R u57 Z2970 57) 62),(R Z5764 u109 109),Z1195⟩,⟨(R u116 (R u100 Z1863 100) 116),Z3708,Z7262,(R u116 (R u100 Z1863 100) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z2272,(R Z5002 u78 78),(R u7 Z304 7)⟩,⟨Z802,(R u116 (R u100 Z2709 100) 116),(R (R Z5440 u32 32) u96 96),Z802⟩,⟨(R Z1392 u92 92),(R u28 Z3081 28),Z5864,(R Z1392 u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),Z3786,Z7497,(R (R Z1971 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),(R u62 Z2358 62),(R (R Z5082 u84 84) u90 90),(R u71 Z361 71)⟩,⟨(R (R Z913 u84 84) u86 86),(R u62 Z2789 62),(R (R Z5622 u32 32) u96 96),(R (R Z913 u84 84) u86 86)⟩,⟨(R u1 Z1663 1),Z3382,Z7048,(R u1 Z1663 1)⟩,⟨(R u71 Z2018 71),Z3860,Z7775,(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z2119 121),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z34 65)⟩,⟨Z522,Z2461,(R (R (R Z5244 u32 32) u86 86) u96 96),Z522⟩,⟨(R u7 Z1143 7),(R u57 Z2943 57),(R (R Z5647 u32 32) u96 96),(R u7 Z1143 7)⟩,⟨Z1758,Z3632,Z7231,Z1758⟩⟩,⟨⟨(R Z188 u84 84),Z2212,(R (R (R Z4837 u32 32) u96 96) u127 127),(R Z188 u84 84)⟩,⟨(R u7 Z713 7),(R Z2581 u52 52),(R (R (R Z5346 u32 32) u90 90) u96 96),(R u7 Z713 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R u57 Z3020 57),(R Z5794 u109 109),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z1879,Z3735,Z7271,Z1879⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z2282 100),(R Z5008 u78 78),(R u71 Z321 71)⟩,⟨(R u65 Z843 65),Z2741,(R (R Z5599 u32 32) u96 96),(R u65 Z843 65)⟩,⟨(R u28 Z1403 28),(R u62 (R u57 Z3129 57) 62),(R Z5871 u127 127),(R u28 Z1403 28)⟩,⟨(R u7 Z1984 7),Z3805,Z7666,(R u7 Z1984 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u62 Z2365 62),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z365 71)⟩,⟨Z954,Z2826,(R (R (R Z5626 u32 32) u96 96) u109 109),Z954⟩,⟨(R u65 Z1698 65),Z3425,Z7157,(R u65 Z1698 65)⟩,⟨Z2044,Z3866,Z7802,Z2044⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2154,(R (R Z4448 u32 32) u96 96),(R u65 Z64 65)⟩,⟨Z574,(R (R Z2506 u110 110) u128 128),(R Z5307 u86 86),Z574⟩,⟨(R u71 Z1165 71),(R u121 Z2955 121),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u71 Z1165 71)⟩,⟨(R u100 Z1796 100),Z3642,Z7240,(R u100 Z1796 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2239,(R (R (R (R Z4939 u32 32) u78 78) u90 90) u96 96),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z722 7),(R Z2634 u52 52),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u7 Z722 7)⟩,⟨(R u28 Z1302 28),(R u57 Z3031 57),(R Z5810 u127 127),(R u28 Z1302 28)⟩,⟨(R Z1921 u109 109),Z3755,Z7278,(R Z1921 u109 109)⟩⟩,⟨⟨(R u71 Z329 71),(R u100 Z2286 100),(R Z5016 u78 78),(R u71 Z329 71)⟩,⟨Z859,(R (R Z2770 u118 118) u125 125),(R (R Z5608 u32 32) u96 96),Z859⟩,⟨(R u28 Z1414 28),Z3231,Z6802,(R u28 Z1414 28)⟩,⟨(R u7 Z1992 7),Z3827,Z7701,(R u7 Z1992 7)⟩⟩,⟨⟨(R u65 Z422 65),Z2402,(R (R (R Z5122 u32 32) u84 84) u96 96),(R u65 Z422 65)⟩,⟨Z971,(R Z2872 u127 127),(R (R Z5632 u32 32) u96 96),Z971⟩,⟨Z1729,Z3469,Z7173,Z1729⟩,⟨(R Z2055 u36 36),Z3875,Z7826,(R Z2055 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z2073 100),Z3881,(R u65 Z22 65)⟩,⟨(R (R Z491 u78 78) u90 90),Z2426,(R Z5138 u84 84),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 Z981 28),(R (R Z2899 u52 52) u64 64),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u28 Z981 28)⟩,⟨Z1746,Z3531,Z7193,Z1746⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2186 u122 122),(R (R (R Z4771 u32 32) u86 86) u96 96),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z596 u92 92),(R u121 Z2538 121),(R Z5325 u90 90),(R Z596 u92 92)⟩,⟨(R u71 Z1174 71),(R u121 Z2963 121),(R Z5716 u127 127),(R u71 Z1174 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z3689,Z7258,(R u116 (R u100 Z1854 100) 116)⟩⟩,⟨⟨(R Z295 u78 78),Z2248,(R (R (R (R Z4983 u32 32) u78 78) u96 96) u109 109),(R Z295 u78 78)⟩,⟨(R u71 Z751 71),(R u116 (R u100 Z2700 100) 116),(R (R Z5436 u32 32) u96 96),(R u71 Z751 71)⟩,⟨(R Z1389 u92 92),(R u121 Z3059 121),(R (R Z5837 u109 109) u127 127),(R Z1389 u92 92)⟩,⟨Z1931,Z3778,Z7289,Z1931⟩⟩,⟨⟨(R u7 Z342 7),(R u62 Z2351 62),(R (R (R Z5065 u84 84) u86 86) u109 109),(R u7 Z342 7)⟩,⟨Z882,(R u62 Z2783 62),(R (R Z5618 u32 32) u96 96),Z882⟩,⟨(R u93 Z1590 93),Z3335,Z6912,(R u93 Z1590 93)⟩,⟨(R u71 Z2007 71),Z3854,Z7723,(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2095 57),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u65 Z31 65)⟩,⟨Z517,(R (R Z2453 u109 109) u127 127),(R (R Z5191 u84 84) u127 127),Z517⟩,⟨(R Z1102 u30 30),(R u57 Z2939 57),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z1102 u30 30)⟩,⟨(R u100 Z1753 100),Z3610,Z7199,(R u100 Z1753 100)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2198,(R (R Z4833 u32 32) u96 96),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z678 u30 30),(R u121 Z2550 121),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z678 u30 30)⟩,⟨Z1201,(R u62 (R u57 Z2971 57) 62),(R Z5766 u109 109),Z1201⟩,⟨(R u116 (R u100 Z1864 100) 116),Z3710,Z7264,(R u116 (R u100 Z1864 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z2275,(R (R Z5004 u78 78) u109 109),(R u7 Z317 7)⟩,⟨(R (R Z808 u78 78) u96 96),(R u116 (R Z2714 u84 84) 116),(R (R Z5441 u32 32) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u28 Z1396 28),(R (R Z3092 u52 52) u64 64),Z5866,(R u28 Z1396 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z3787,Z7518,(R (R Z1975 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z362 71),(R u62 Z2360 62),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u71 Z362 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2790 62),(R (R Z5623 u32 32) u96 96),(R (R Z914 u84 84) u90 90)⟩,⟨(R u1 Z1666 1),Z3385,Z7052,(R u1 Z1666 1)⟩,⟨(R u71 Z2019 71),Z3861,Z7781,(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z2123 121),(R (R Z4318 u32 32) u96 96),(R u1 Z44 1)⟩,⟨Z525,Z2463,(R (R (R Z5245 u32 32) u86 86) u96 96),Z525⟩,⟨(R u7 Z1149 7),(R u57 Z2945 57),(R (R Z5648 u32 32) u96 96),(R u7 Z1149 7)⟩,⟨Z1765,Z3633,Z7233,Z1765⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2226,(R (R (R Z4905 u78 78) u84 84) u90 90),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z714 7),(R Z2582 u52 52),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u7 Z714 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u57 Z3021 57),Z5800,(R u121 (R u93 Z1274 93) 121)⟩,⟨Z1894,Z3738,Z7273,Z1894⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z2283 100),(R Z5009 u78 78),(R u71 Z322 71)⟩,⟨(R u65 Z849 65),(R (R Z2766 u118 118) u125 125),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u65 Z849 65)⟩,⟨(R u28 Z1408 28),(R u62 (R u57 Z3130 57) 62),(R Z5872 u127 127),(R u28 Z1408 28)⟩,⟨(R u7 Z1986 7),Z3806,Z7672,(R u7 Z1986 7)⟩⟩,⟨⟨(R u1 Z389 1),(R u62 Z2367 62),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u1 Z389 1)⟩,⟨Z958,Z2827,(R (R (R Z5628 u32 32) u96 96) u109 109),Z958⟩,⟨(R u65 Z1700 65),Z3427,Z7163,(R u65 Z1700 65)⟩,⟨Z2046,Z3868,Z7811,Z2046⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2157,(R (R Z4451 u32 32) u96 96),(R u65 Z66 65)⟩,⟨Z577,Z2507,(R (R (R Z5314 u32 32) u90 90) u96 96),Z577⟩,⟨(R u71 Z1167 71),(R u121 Z2956 121),Z5710,(R u71 Z1167 71)⟩,⟨(R u100 Z1797 100),Z3645,Z7241,(R u100 Z1797 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2240,(R (R Z4941 u78 78) u90 90),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z725 7),(R Z2635 u52 52),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R u7 Z725 7)⟩,⟨(R Z1313 u30 30),(R u57 Z3032 57),(R Z5813 u127 127),(R Z1313 u30 30)⟩,⟨(R Z1923 u109 109),Z3756,Z7283,(R Z1923 u109 109)⟩⟩,⟨⟨(R u71 Z330 71),Z2287,(R Z5017 u78 78),(R u71 Z330 71)⟩,⟨Z864,(R u62 Z2774 62),(R (R (R Z5609 u32 32) u96 96) u109 109),Z864⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z3232 u64 64),Z6814,(R (R u93 Z1499 93) u125 125)⟩,⟨(R u7 Z1993 7),Z3828,Z7708,(R u7 Z1993 7)⟩⟩,⟨⟨Z440,Z2404,(R (R (R Z5123 u32 32) u84 84) u96 96),Z440⟩,⟨(R u28 Z972 28),(R Z2873 u127 127),(R (R Z5633 u32 32) u96 96),(R u28 Z972 28)⟩,⟨(R Z1735 u36 36),Z3473,Z7179,(R Z1735 u36 36)⟩,⟨(R u100 Z2057 100),Z3876,Z7829,(R u100 Z2057 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10557 ok10557)
