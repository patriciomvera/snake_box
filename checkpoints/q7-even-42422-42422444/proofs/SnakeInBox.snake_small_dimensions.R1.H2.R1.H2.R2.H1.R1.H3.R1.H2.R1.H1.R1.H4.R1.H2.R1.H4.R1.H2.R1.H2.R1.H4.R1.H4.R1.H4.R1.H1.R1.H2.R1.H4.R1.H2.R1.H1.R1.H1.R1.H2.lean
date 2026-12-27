import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 738671705165299724) (lf 14832803997) (lf 14832803997)) (lf 3293453)) (node (node (lf 83418980732527781374738436) (lf 7896161310237346398232) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17248542897) (lf 9150666047623862812768) (lf 17248542897) (lf 17248542897)) (node (lf 65428391780423) (lf 720657307058569236) (lf 65428391780423) (lf 65428391780423)) (lf 3244351)) (node (node (lf 18143888187405) (lf 7896161312436369653788) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175328519692063694914) (lf 1130491477466808342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856897103) (lf 118753161986074) (lf 62129856897103) (lf 62129856897103)) (lf 3424627)) (node (node (lf 15637733513) (lf 7896044232040197341236) (lf 15637733513) (lf 15637733513)) (node (lf 52232641372183) (lf 138000521052208) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1071984262045827114) (lf 8121147479) (lf 8121147479)) (lf 136350985551916))) (node (node (node (lf 4630683653) (lf 131956697071716) (lf 4630683653) (lf 4630683653)) (node (lf 4228309031) (lf 9150666036628746534988) (lf 4228309031) (lf 4228309031)) (node (lf 53332689952801) (lf 82468338319372) (lf 53332689952801) (lf 53332689952801)) (lf 3195163)) (node (node (lf 12215058583) (lf 123155503644696) (lf 12215058583) (lf 12215058583)) (node (lf 11953868503918561476612) (lf 136355548954736) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243941) (lf 936830091722833940) (lf 62129454243941) (lf 62129454243941)) (lf 3490125)) (node (node (lf 2080595991) (lf 6715425585324827770924) (lf 2080595991) (lf 2080595991)) (node (lf 5436465223) (lf 138000520839194) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662138928) (lf 999887084515311648) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3473789)) (node (node (lf 10994736874783114616866) (lf 117659824472116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1777753) (lf 1130531062973005892) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 999903577189728318) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 102266795671606))) (node (node (node (lf 9887797121270329483268) (lf 6641530511643681980440) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8120623129) (lf 8855473099850629562452) (lf 8120623129) (lf 8120623129)) (node (lf 1859683) (lf 91264431472652) (lf 1859683) (lf 1859683)) (lf 3162407)) (node (node (lf 2214797321) (lf 8486276978811053899804) (lf 2214797321) (lf 2214797321)) (node (lf 15436792007) (lf 74775045685256) (lf 15436792007) (lf 15436792007)) (node (lf 16175145189) (lf 738672807227195414) (lf 16175145189) (lf 16175145189)) (lf 3391835)) (node (node (lf 123156108116120) (lf 8412553061706957799468) (lf 123156108116120) (lf 123156108116120)) (node (lf 12396716473473078771728) (lf 1130525562998865952) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1007715) (lf 8191327236412815376420) (lf 1007715) (lf 1007715)) (lf 128653061865496)) (node (node (lf 11068316686594672459788) (lf 7896161326730020814902) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 136904298930391) (lf 1044957167193227358) (lf 136904298930391) (lf 136904298930391)) (lf 2056429) (lf 123157785346106))) (node (node (node (lf 5436088337) (lf 7822230218754297856024) (lf 5436088337) (lf 5436088337)) (node (lf 4094124085) (lf 131955757547606) (lf 4094124085) (lf 4094124085)) (node (lf 13134604253569890156580) (lf 130849266286604) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309873)) (node (node (lf 972865490711117960) (lf 7527091322972686172188) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15637979273) (lf 138000520839180) (lf 15637979273) (lf 15637979273)) (node (lf 137454927315179) (lf 87965896540186) (lf 137454927315179) (lf 137454927315179)) (lf 3424615)) (node (node (lf 15369412773) (lf 9150593961442522431532) (lf 15369412773) (lf 15369412773)) (node (lf 48933972254741) (lf 138000520839210) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 8781650069469870669862) (lf 2056403) (lf 2056403)) (lf 128653330300956)) (node (node (lf 1450033) (lf 9150639002936354357302) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 8560009900915381501960) (lf 50033349713947) (lf 50033349713947)) (lf 3227907) (lf 1671244)))) (node (node (node (node (lf 286739) (lf 1053962166686400519) (lf 286739) (lf 286739)) (node (lf 33538661834789) (lf 126456320278586) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332690034775) (lf 855765297221763084) (lf 53332690034775) (lf 53332690034775)) (lf 3260687)) (node (node (lf 117110136348821) (lf 8855392002071987912728) (lf 117110136348821) (lf 117110136348821)) (node (lf 17181425840) (lf 126459138850916) (lf 17181425840) (lf 17181425840)) (node (lf 108203214782563847118798886) (lf 8781370836397368541204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 8855392004271011168284) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 42336231399437) (lf 1130507970141470742) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436268774) (lf 1044953867785797658) (lf 131957436268774) (lf 131957436268774)) (lf 3252619)) (node (node (lf 15637815433) (lf 8855274923874838855732) (lf 15637815433) (lf 15637815433)) (node (lf 122610110881991) (lf 1130534360165761072) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 936845484885622832) (lf 7986667575) (lf 7986667575)) (lf 102266661453876))) (node (node (node (lf 319495) (lf 128658296356966) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 9150548947436481200212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457250336) (lf 104457765601292) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440925)) (node (node (lf 14362787991) (lf 9150620972045170425880) (lf 14362787991) (lf 14362787991)) (node (lf 125908377247941) (lf 16845283402) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843598311524) (lf 8560289130689348747284) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342673)) (node (node (lf 6375596055) (lf 7896017206044386557996) (lf 6375596055) (lf 6375596055)) (node (lf 6375989323) (lf 138002668584986) (lf 6375989323) (lf 6375989323)) (node (lf 132507192074417) (lf 8560289137286418513952) (lf 132507192074417) (lf 132507192074417)) (lf 16643981319)) (node (node (lf 26941055131685) (lf 123157382692916) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526963769431) (lf 1130525565549002822) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410180968664) (lf 8560262136579375169606) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 119858981978166))) (node (node (node (lf 647185) (lf 8855139800492854706200) (lf 647185) (lf 647185)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 127550328487948) (lf 6778806307) (lf 6778806307)) (lf 3309863)) (node (node (lf 88520954929301) (lf 94568469331996) (lf 88520954929301) (lf 88520954929301)) (node (lf 13356277897) (lf 1130525561388253192) (lf 13356277897) (lf 13356277897)) (node (lf 1908965) (lf 972859988790034454) (lf 1908965) (lf 1908965)) (lf 3318163)) (node (node (lf 3422871587) (lf 9150422824656682041388) (lf 3422871587) (lf 3422871587)) (node (lf 131956429430988) (lf 936838890701586468) (lf 131956429430988) (lf 131956429430988)) (node (lf 811059) (lf 792724798848761894) (lf 811059) (lf 811059)) (lf 1245208)) (node (node (lf 15839109284) (lf 116560447045686) (lf 15839109284) (lf 15839109284)) (node (lf 15101272277) (lf 666607512983797768) (lf 15101272277) (lf 15101272277)) (lf 2007277) (lf 131953878499386))) (node (node (node (lf 1812127763) (lf 8855247886883911794712) (lf 1812127763) (lf 1812127763)) (node (lf 4094074909) (lf 125358956118106) (lf 4094074909) (lf 4094074909)) (node (lf 9003074085041039229124) (lf 675621310784782356) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473717)) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (node (lf 15638143113) (lf 8254996492) (lf 15638143113) (lf 15638143113)) (node (lf 15906726117) (lf 972868784883023898) (lf 15906726117) (lf 15906726117)) (lf 3391851)) (node (node (lf 10846928735012479320070) (lf 128654404042796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12544308436063486509076) (lf 8254996522) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1728691) (lf 104458571202602) (lf 1728691) (lf 1728691)) (lf 1277980)) (node (node (lf 1369155862660497424) (lf 8265060181606887161914) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1126021967399051474) (lf 855758700957646856) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3482023) (lf 125358553464916)))) (node (node (node (node (lf 872488965) (lf 1785946) (lf 872488965) (lf 872488965)) (node (lf 33538661720085) (lf 8265096220299510841420) (lf 33538661720085) (lf 33538661720085)) (node (lf 123160269373654) (lf 936830091722391564) (lf 123160269373654) (lf 123160269373654)) (lf 3195157)) (node (node (lf 116560313417877) (lf 8855401009271242670104) (lf 116560313417877) (lf 116560313417877)) (node (lf 5033730115) (lf 131956697071716) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 738671707715567636) (lf 131407143297191) (lf 131407143297191)) (lf 3211591)) (node (node (lf 120957017759892) (lf 117658213859356) (lf 120957017759892) (lf 120957017759892)) (node (lf 121510062301381) (lf 1130522263792844822) (lf 121510062301381) (lf 121510062301381)) (node (lf 16108085478) (lf 747685504040091680) (lf 16108085478) (lf 16108085478)) (lf 3473785)) (node (node (lf 127555161342088) (lf 112162266251316) (lf 127555161342088) (lf 127555161342088)) (node (lf 122609976631495) (lf 138001460576318) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 8191291214212866113584) (lf 16577781975) (lf 16577781975)) (lf 119858847760436))) (node (node (node (lf 9739988966106397196292) (lf 1080992560946429959) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 855784546461073558) (lf 8486511196778003169364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025113761) (lf 738678302235164684) (lf 123710025113761) (lf 123710025113761)) (lf 3211553)) (node (node (lf 2214797335) (lf 9150666008041444212760) (lf 2214797335) (lf 2214797335)) (node (lf 56630151012419) (lf 137997836304392) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638257893) (lf 747680004065935382) (lf 15638257893) (lf 15638257893)) (lf 3473749)) (node (node (lf 53328528777241) (lf 9150395803058917769260) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449862223) (lf 138004682096666) (lf 7449862223) (lf 7449862223)) (node (lf 8892402629997261095088) (lf 972867685371428900) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 100065759117336)) (node (node (lf 24741897609229) (lf 131953475846196) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332377) (lf 138003205521482) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007675) (lf 1044953867785797706) (lf 1007675) (lf 1007675)) (lf 128655075131446))) (node (node (node (lf 1140957193) (lf 6715389545532692463640) (lf 1140957193) (lf 1140957193)) (node (lf 32439015923739) (lf 9150593984532266614870) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 104458571202572) (lf 15504023779) (lf 15504023779)) (lf 3244331)) (node (node (lf 119307817394327) (lf 7822230220953321111580) (lf 119307817394327) (lf 119307817394327)) (node (lf 15638143175) (lf 16844537868) (lf 15638143175) (lf 15638143175)) (node (lf 2040041) (lf 855766397539041302) (lf 2040041) (lf 2040041)) (lf 3490145)) (node (node (lf 29140078338083) (lf 112161729380396) (lf 29140078338083) (lf 29140078338083)) (node (lf 5704933443) (lf 1130507971215212582) (lf 5704933443) (lf 5704933443)) (node (lf 2056437) (lf 891803990651093030) (lf 2056437) (lf 2056437)) (lf 102265050841116)) (node (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (node (lf 136903762026649) (lf 666607516607741960) (lf 136903762026649) (lf 136903762026649)) (lf 17249018097) (lf 117661435084876))) (node (node (node (lf 46732801122323) (lf 7822239225953552613400) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576148511) (lf 9150639022727563657306) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074085041038983332) (lf 81366679240724) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277113)) (node (node (lf 10404224882845128286226) (lf 8486340029205837201436) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1044953874094915720) (lf 138003608223756) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16175177933) (lf 118753161723930) (lf 16175177933) (lf 16175177933)) (lf 3285391)) (node (node (lf 88859811120685952352403462) (lf 6863008549512073887796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9003002018649834406084) (lf 138003608223786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 958549) (lf 118753161986090) (lf 958549) (lf 958549)) (lf 116559775957036)) (node (node (lf 1974449) (lf 7896161328929044070458) (lf 1974449) (lf 1974449)) (node (lf 15101305051) (lf 972852292208902152) (lf 15101305051) (lf 15101305051)) (lf 3227913) (lf 136353669906516)))) (node (node (node (node (lf 1409392645) (lf 131956428636256) (lf 1409392645) (lf 1409392645)) (node (lf 134152566751380) (lf 123158993305676) (lf 134152566751380) (lf 134152566751380)) (node (lf 14967062742) (lf 1071938082556772364) (lf 14967062742) (lf 14967062742)) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 8412724187497681911832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 131956831289446) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 1044916484390076436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 129757137731789) (lf 137999715434522) (lf 129757137731789) (lf 129757137731789)) (node (lf 62129856913457) (lf 8560172043696106668064) (lf 62129856913457) (lf 62129856913457)) (lf 3375485)) (node (node (lf 58826892337187) (lf 8855392017465150701620) (lf 58826892337187) (lf 58826892337187)) (node (lf 8191327264458147414166) (lf 1130531062570352702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147497) (lf 882809985535868990) (lf 8121147497) (lf 8121147497)) (lf 128654940913716))) (node (node (node (lf 1253513) (lf 136355548954736) (lf 1253513) (lf 1253513)) (node (lf 1107989974220062870) (lf 8855464092651374805076) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9445746397716005191840) (lf 90164919828492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424547)) (node (node (lf 5972893719) (lf 6715389547731715719196) (lf 5972893719) (lf 5972893719)) (node (lf 12027736550504384708614) (lf 1130500272620437512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 999881586956779542) (lf 16175145191) (lf 16175145191)) (lf 3408215)) (node (node (lf 10805813401) (lf 8633895976193365557292) (lf 10805813401) (lf 10805813401)) (node (lf 62127843418129) (lf 1130507970812559392) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 8560081973902582349860) (lf 974965) (lf 974965)) (lf 119856968712216)) (node (node (lf 33538393350157) (lf 7822338321638029361206) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564384981) (lf 1130525566220091472) (lf 14564384981) (lf 14564384981)) (node (lf 1007677) (lf 8560289168072744091736) (lf 1007677) (lf 1007677)) (lf 1490998))) (node (node (node (lf 2214731785) (lf 8412490000317058220056) (lf 2214731785) (lf 2214731785)) (node (lf 94905178115550791936065562) (lf 9150621006130030886998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 114354578604044) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 720660063086346376) (lf 8486313007608072929308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15638077637) (lf 90168208162828) (lf 15638077637) (lf 15638077637)) (node (lf 13355992209000575549482) (lf 8560289131788860375062) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3424613)) (node (node (lf 10773348923200854310916) (lf 116559775957036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698586323) (lf 1130522264866586662) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 999890383050194982) (lf 2023651) (lf 2023651)) (lf 119857237147676)) (node (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 16711884953) (lf 74771756957704) (lf 16711884953) (lf 16711884953)) (lf 2105585) (lf 126457528238156))) (node (node (node (lf 46731190509573) (lf 100065759117336) (lf 46731190509573) (lf 46731190509573)) (node (lf 11732412989545260630046) (lf 125359358771296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 65427989127207) (lf 972858889278275604) (lf 65427989127207) (lf 65427989127207)) (lf 3506491)) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 81372115451924) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 1044942872669356058) (lf 15906480301) (lf 15906480301)) (lf 3457393)) (node (node (lf 11208532105) (lf 9150404814656219037748) (lf 11208532105) (lf 11208532105)) (node (lf 9003002018649834291348) (lf 1130511270421233712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007253) (lf 999917870841004074) (lf 2007253) (lf 2007253)) (lf 125355869110316)) (node (node (lf 3959873587) (lf 117660227125306) (lf 3959873587) (lf 3959873587)) (node (lf 15101305045) (lf 8560289124092278980616) (lf 15101305045) (lf 15101305045)) (lf 3178765) (lf 128657222615126))))) (node (node (node (node (node (lf 286725) (lf 123159932829786) (lf 286725) (lf 286725)) (node (lf 4094074931) (lf 9150611983537613340730) (lf 4094074931) (lf 4094074931)) (node (lf 14832738461) (lf 747678904554258444) (lf 14832738461) (lf 14832738461)) (lf 3162383)) (node (node (lf 99516339658901) (lf 8265096191712208519192) (lf 99516339658901) (lf 99516339658901)) (node (lf 17248542881) (lf 131956428636256) (lf 17248542881) (lf 17248542881)) (node (lf 65428391780391) (lf 7010483405318030360596) (lf 65428391780391) (lf 65428391780391)) (lf 3277119)) (node (node (lf 33537319477269) (lf 8265096193911231774748) (lf 33537319477269) (lf 33537319477269)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 122052099522586) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473779)) (node (node (lf 11879620745) (lf 8043618184630142189620) (lf 11879620745) (lf 11879620745)) (node (lf 103367511432038939215151174) (lf 1130517867491098672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 855780691190202416) (lf 8121147447) (lf 8121147447)) (lf 11543085063))) (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (node (lf 4228309015) (lf 136353133035596) (lf 4228309015) (lf 4228309015)) (node (lf 53332287299617) (lf 90162369609740) (lf 53332287299617) (lf 53332287299617)) (lf 3244315)) (node (node (lf 14362542231) (lf 9150611964845915668504) (lf 14362542231) (lf 14362542231)) (node (lf 14295867589) (lf 16845283354) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755045) (lf 999880487445544980) (lf 66527500755045) (lf 66527500755045)) (lf 3178833)) (node (node (lf 4228112411) (lf 6862999537914772619308) (lf 4228112411) (lf 4228112411)) (node (lf 6376005711) (lf 138001460477978) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792661942320) (lf 1044923081460105248) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3506557)) (node (node (lf 10994736881380318609451) (lf 119858847760436) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 53332287348821) (lf 138001997447238) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284712) (lf 1044939574134521918) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 112162400469046))) (node (node (node (lf 139271) (lf 6715317487938654404632) (lf 139271) (lf 139271)) (node (lf 8120606745) (lf 126458065109076) (lf 8120606745) (lf 8120606745)) (node (lf 6913040483) (lf 107756703268876) (lf 6913040483) (lf 6913040483)) (lf 3211559)) (node (node (lf 48930482233353) (lf 8633850931400998748188) (lf 48930482233353) (lf 48930482233353)) (node (lf 14027382981) (lf 137997836697608) (lf 14027382981) (lf 14027382981)) (node (lf 16175145189) (lf 8191093041535610290198) (lf 16175145189) (lf 16175145189)) (lf 3440987)) (node (node (lf 2617548835) (lf 8486340038001930223660) (lf 2617548835) (lf 2617548835)) (node (lf 15101206733) (lf 1130534359092019232) (lf 15101206733) (lf 15101206733)) (node (lf 1007699) (lf 8560262117887677497380) (lf 1007699) (lf 1007699)) (lf 131951596797976)) (node (node (lf 11812577444) (lf 8265096208204882935862) (lf 11812577444) (lf 11812577444)) (node (lf 16711885015) (lf 1130531064717836382) (lf 16711885015) (lf 16711885015)) (lf 2056413) (lf 125356808634426))) (node (node (node (lf 5436219409) (lf 7896017195049270280216) (lf 5436219409) (lf 5436219409)) (node (lf 4094124077) (lf 136353804124246) (lf 4094124077) (lf 4094124077)) (node (lf 13134604255219358924836) (lf 999917870841004044) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3326257)) (node (node (lf 17044376608787) (lf 8633895967397272535068) (lf 17044376608787) (lf 17044376608787)) (node (lf 15638143185) (lf 138001460477964) (lf 15638143185) (lf 15638143185)) (node (lf 137454793089250) (lf 90164919828506) (lf 137454793089250) (lf 137454793089250)) (lf 3457383)) (node (node (lf 125906229502117) (lf 123156845821996) (lf 125906229502117) (lf 125906229502117)) (node (lf 12544308436063486623812) (lf 138001460477994) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056371) (lf 96761989693482) (lf 2056371) (lf 2056371)) (lf 131951865233436)) (node (node (lf 62125695672337) (lf 128655075131446) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765696389844703002698) (lf 747672309900558344) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3252619) (lf 117661971955796)))) (node (node (node (node (lf 548883) (lf 128657491050586) (lf 548883) (lf 548883)) (node (lf 4094074917) (lf 128655343566906) (lf 4094074917) (lf 4094074917)) (node (lf 53332690034767) (lf 882786895388639244) (lf 53332690034767) (lf 53332690034767)) (lf 3293455)) (node (node (lf 98966516727957) (lf 9150539907251877609496) (lf 98966516727957) (lf 98966516727957)) (node (lf 17181425824) (lf 9150639028225121796196) (lf 17181425824) (lf 17181425824)) (node (lf 131407277777095) (lf 738671705568083988) (lf 131407277777095) (lf 131407277777095)) (lf 3457347)) (node (node (lf 10478020867438799912972) (lf 9150539909450900865052) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 44535388872717) (lf 1130512368188047382) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436268774) (lf 1071975465952673818) (lf 131957436268774) (lf 131957436268774)) (lf 3408249)) (node (node (lf 96768164659336) (lf 102266661453876) (lf 96768164659336) (lf 96768164659336)) (node (lf 122610110881943) (lf 1130512370872401982) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 972874282441457712) (lf 16712130791) (lf 16712130791)) (lf 112162266251316))) (node (node (node (lf 581639) (lf 131956831289446) (lf 581639) (lf 581639)) (node (lf 105015642841239) (lf 117661971955796) (lf 105015642841239) (lf 105015642841239)) (node (lf 1585320401054597152) (lf 107756703137804) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490077)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 125358554316997) (lf 138003608412254) (lf 125358554316997) (lf 125358554316997)) (node (lf 1621361844068098150) (lf 8781695095570539806740) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3375445)) (node (node (lf 6375858207) (lf 8264952087519248678956) (lf 6375858207) (lf 6375858207)) (node (lf 7449731147) (lf 138003205521434) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 747687703063347236) (lf 132507191877809) (lf 132507191877809)) (lf 85772107743256)) (node (node (lf 33538393350187) (lf 125356405981236) (lf 33538393350187) (lf 33538393350187)) (node (lf 53332287348761) (lf 1130531063107223622) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 8560289158177139441734) (lf 2056315) (lf 2056315)) (lf 123157516910646))) (node (node (node (lf 385055) (lf 9150287705672744402968) (lf 385055) (lf 385055)) (node (lf 34638710399003) (lf 136353669906516) (lf 34638710399003) (lf 34638710399003)) (node (lf 7181492323) (lf 96761989693452) (lf 7181492323) (lf 7181492323)) (lf 3326247)) (node (node (lf 84122774184073) (lf 6715425576528734748700) (lf 84122774184073) (lf 84122774184073)) (node (lf 14564335815) (lf 1130531058946473992) (lf 14564335815) (lf 14564335815)) (node (lf 16712081641) (lf 999881586956910614) (lf 16712081641) (lf 16712081641)) (lf 3375457)) (node (node (lf 6644097059) (lf 102266124582956) (lf 6644097059) (lf 6644097059)) (node (lf 1728595) (lf 1044925281758674980) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 855775193632063526) (lf 679987) (lf 679987)) (lf 94568469331996)) (node (node (lf 129754184655012) (lf 9150548930943806783542) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709622493337) (lf 74769609359368) (lf 123709622493337) (lf 123709622493337)) (lf 2007261) (lf 136351925076026))) (node (node (node (lf 5570256915) (lf 9150395792063801491480) (lf 5570256915) (lf 5570256915)) (node (lf 4094009373) (lf 8634112174264247173210) (lf 4094009373) (lf 4094009373)) (node (lf 9003074085041039229092) (lf 675621312932266004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522869)) (node (node (lf 32437673615379) (lf 7822257242551085383708) (lf 32437673615379) (lf 32437673615379)) (node (lf 1044953874766020804) (lf 16844931084) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906726093) (lf 999890383049900058) (lf 15906726093) (lf 15906726093)) (lf 3441003)) (node (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311307530389) (lf 16844931114) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056518695862450) (lf 107757106135082) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 98967589650476)) (node (node (lf 1450157) (lf 8486421110491804434490) (lf 1450157) (lf 1450157)) (node (lf 137453853442267) (lf 8560172030501967134728) (lf 137453853442267) (lf 137453853442267)) (lf 3514795) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 125359358771296) (lf 1409359877) (lf 1409359877)) (node (lf 93091568025196665124454420) (lf 116561923440716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123160269373654) (lf 972858889278226444) (lf 123160269373654) (lf 123160269373654)) (lf 3227925)) (node (node (lf 954862087519273109) (lf 9150548914451132366872) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 5033746499) (lf 136354743648356) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266394310) (lf 747678906970325012) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 14765260957) (lf 119857237147676) (lf 14765260957) (lf 14765260957)) (node (lf 1062970472298815684) (lf 1130525562327777302) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040935654) (lf 87965896622112) (lf 16040935654) (lf 16040935654)) (lf 3506553)) (node (node (lf 127555161325704) (lf 7896161325630509187124) (lf 127555161325704) (lf 127555161325704)) (node (lf 118211661586583) (lf 1130517868430622782) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 8191327243009885143088) (lf 16577781943) (lf 16577781943)) (lf 123157382692916))) (node (node (node (lf 1188959098322862084) (lf 131957099724906) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1107989974220161190) (lf 8855446078252865290324) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890896033) (lf 87963749056524) (lf 123709890896033) (lf 123709890896033)) (lf 3244321)) (node (node (lf 48930482233367) (lf 131951596797976) (lf 48930482233367) (lf 48930482233367)) (node (lf 56630687948871) (lf 1130491476527284232) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 792716001010728982) (lf 15638257893) (lf 15638257893)) (lf 3490133)) (node (node (lf 10625473221738958618640) (lf 98967589650476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1712209) (lf 1130494776672829472) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 1044925280483098660) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 102264782405656)) (node (node (lf 33538124898317) (lf 136351522422836) (lf 33538124898317) (lf 33538124898317)) (node (lf 66526426865689) (lf 138003608223818) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056427) (lf 1044957166320730186) (lf 2056427) (lf 2056427)) (lf 131953610063926))) (node (node (node (lf 2214731789) (lf 7822194189957278826520) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 123159664394326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15772459235) (lf 107757106135052) (lf 15772459235) (lf 15772459235)) (lf 3260715)) (node (node (lf 119307280507017) (lf 7896017197248293535772) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564253833) (lf 87968782221324) (lf 14564253833) (lf 14564253833)) (node (lf 1925227) (lf 8191210135125922136086) (lf 1925227) (lf 1925227)) (lf 3514795)) (node (node (lf 29140078338053) (lf 7896161321232462676012) (lf 29140078338053) (lf 29140078338053)) (node (lf 6107619411) (lf 1130512369261789222) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 8191246172719034187814) (lf 2007251) (lf 2007251)) (lf 112160655638556)) (node (node (lf 7449485359) (lf 8634085132875273601078) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 675614715862499336) (lf 16711950553) (lf 16711950553)) (lf 17249018081) (lf 119860458373196))) (node (node (node (lf 29139004497941) (lf 7896026202248525037592) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732412989545260630046) (lf 128657491050586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892455) (lf 855765297221812244) (lf 1892455) (lf 1892455)) (lf 3309881)) (node (node (lf 10404368998033204142098) (lf 8633913981795782049820) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1044953874766020744) (lf 127551604064268) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16175177901) (lf 96761989693466) (lf 16175177901) (lf 16175177901)) (lf 3375473)) (node (node (lf 15503646887) (lf 7822239241346715402292) (lf 15503646887) (lf 15503646887)) (node (lf 9003002018649834406036) (lf 138004279394346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958517) (lf 122052099522602) (lf 958517) (lf 958517)) (lf 117659287601196)) (node (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 999873890375778312) (lf 14832853205) (lf 14832853205)) (lf 3260681) (lf 1736788)))) (node (node (node (node (lf 2483134469) (lf 136354475212896) (lf 2483134469) (lf 2483134469)) (node (lf 134152566636692) (lf 8634112166567665778764) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843297) (lf 82465117093900) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 8486511163792654336024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734412128323) (lf 136354877866086) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266164902) (lf 792714903244111892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195211)) (node (node (lf 2214846487) (lf 128653330300956) (lf 2214846487) (lf 2214846487)) (node (lf 129757137707204) (lf 137999849668634) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129856716849) (lf 891800692116209696) (lf 62129856716849) (lf 62129856716849)) (lf 3391869)) (node (node (lf 58827831877675) (lf 9150539922645040398388) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061571222) (lf 1130534361105285182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147481) (lf 891817184790626366) (lf 8121147481) (lf 8121147481)) (lf 131953475846196))) (node (node (node (lf 42334217805837) (lf 1966192) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653868811560468630) (lf 9150611997831264501844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005126304) (lf 972867685371379724) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195173)) (node (node (lf 2214797333) (lf 7527046286976412385308) (lf 2214797333) (lf 2214797333)) (node (lf 12027736550504854511622) (lf 1130507969201946632) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712016103) (lf 720658406570197014) (lf 16712016103) (lf 16712016103)) (lf 3424599)) (node (node (lf 123705863938201) (lf 100067101294636) (lf 123705863938201) (lf 123705863938201)) (node (lf 12396644407632502292496) (lf 1130512368859136032) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007735) (lf 855774094120435748) (lf 1007735) (lf 1007735)) (lf 123155503644696)) (node (node (lf 11068316686594672508964) (lf 8633995060882726027318) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 136903762043093) (lf 1130534362313244752) (lf 136903762043093) (lf 136903762043093)) (node (lf 958525) (lf 8781650096957661364312) (lf 958525) (lf 958525)) (lf 112162668904506))) (node (node (node (lf 3288473609) (lf 9150359763266782461976) (lf 3288473609) (lf 3288473609)) (node (lf 137451705688242) (lf 126458199326806) (lf 137451705688242) (lf 137451705688242)) (node (lf 57731139018789) (lf 118753161986060) (lf 57731139018789) (lf 57731139018789)) (lf 3178801)) (node (node (lf 972865490711134356) (lf 8855247889082935050268) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14027366537) (lf 137999715434508) (lf 14027366537) (lf 14027366537)) (node (lf 13355992209000575352874) (lf 738678302235164698) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3457381)) (node (node (lf 10773348927598900822020) (lf 8486466138791496826924) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698602707) (lf 1130525563401519142) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1044926379994988582) (lf 2023635) (lf 2023635)) (lf 123155772080156)) (node (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (node (lf 9150593986187843240088) (lf 972852292208508936) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2105569) (lf 128656551526476))) (node (node (node (lf 46732801187861) (lf 102264782405656) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 126458870415456) (lf 12819325111) (lf 12819325111)) (node (lf 57731273252903) (lf 1044916484389945364) (lf 57731273252903) (lf 57731273252903)) (lf 3522875)) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979607107) (lf 972858891627593748) (lf 58829979607107) (lf 58829979607107)) (node (lf 8855504637150434525356) (lf 108856617779226) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023)) (node (node (lf 15637733541) (lf 100067638165556) (lf 15637733541) (lf 15637733541)) (node (lf 1761367) (lf 1130512369932877872) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 1044953867785797674) (lf 2007221) (lf 2007221)) (lf 126455380754476)) (node (node (lf 12282405043) (lf 8486484160886587736122) (lf 12282405043) (lf 12282405043)) (node (lf 15101305037) (lf 675621309442588684) (lf 15101305037) (lf 15101305037)) (lf 3195149) (lf 131955757547606))))) (node (node (node (node (node (lf 548869) (lf 125358956118106) (lf 548869) (lf 548869)) (node (lf 3557187621) (lf 8634112156672061128762) (lf 3557187621) (lf 3557187621)) (node (lf 8265136760400524181660) (lf 81366679191564) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211535)) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 17248428193) (lf 136354475212896) (lf 17248428193) (lf 17248428193)) (node (lf 61029808136231) (lf 720657309206052884) (lf 61029808136231) (lf 61029808136231)) (lf 3309887)) (node (node (lf 10478020867438799962132) (lf 8412670146501176623132) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 44535388921925) (lf 137998775959574) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 127550328750106) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506547)) (node (node (lf 15637815461) (lf 8264979113515059462196) (lf 15637815461) (lf 15637815461)) (node (lf 103367511432038939215151126) (lf 1130525564072607792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 882802288954474544) (lf 7986798679) (lf 7986798679)) (lf 1409068))) (node (node (node (lf 73735) (lf 1867876) (lf 73735) (lf 73735)) (node (lf 3691307031) (lf 8265105231896812109908) (lf 3691307031) (lf 3691307031)) (node (lf 1585320401457315920) (lf 91262015455244) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3277083)) (node (node (lf 117659959230615) (lf 125354526933016) (lf 117659959230615) (lf 117659959230615)) (node (lf 15369609413) (lf 137999850315814) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642343) (lf 1044916484390338580) (lf 66528037642343) (lf 66528037642343)) (lf 3211601)) (node (node (lf 6375596059) (lf 7527082324569524437036) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 138001997414426) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792259289136) (lf 8560226086891635212320) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 3539325)) (node (node (lf 10994736881380318601250) (lf 8634085131775761973300) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 66526426882133) (lf 1130517868967493702) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284696) (lf 8560262132181328658494) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 116560447045686))) (node (node (node (lf 253969) (lf 6862891440528599253016) (lf 253969) (lf 253969)) (node (lf 171527438237720) (lf 128657088397396) (lf 171527438237720) (lf 171527438237720)) (node (lf 7181475939) (lf 4966400012) (lf 7181475939) (lf 7181475939)) (lf 3227943)) (node (node (lf 5972959257) (lf 8855211860285916020764) (lf 5972959257) (lf 5972959257)) (node (lf 14564253893) (lf 1130517864806744072) (lf 14564253893) (lf 14564253893)) (node (lf 16712016101) (lf 747680006481952790) (lf 16712016101) (lf 16712016101)) (lf 3473755)) (node (node (lf 2885984291) (lf 8633913990591875072044) (lf 2885984291) (lf 2885984291)) (node (lf 16174948557) (lf 137999715483684) (lf 16174948557) (lf 16174948557)) (node (lf 1007667) (lf 8781695104366632828964) (lf 1007667) (lf 1007667)) (lf 136349643374616)) (node (node (lf 129754184655012) (lf 8855392018564662329398) (lf 129754184655012) (lf 129754184655012)) (node (lf 14564384921) (lf 1130534363252768862) (lf 14564384921) (lf 14564384921)) (lf 2105581) (lf 126456320278586))) (node (node (node (lf 1543675923) (lf 8264952076524132401176) (lf 1543675923) (lf 1543675923)) (node (lf 4094124061) (lf 8634085152666482901082) (lf 4094124061) (lf 4094124061)) (node (lf 128108474179749) (lf 1044953867785797644) (lf 128108474179749) (lf 128108474179749)) (lf 3375413)) (node (node (lf 32437673631771) (lf 8855256896282189807644) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564335753) (lf 138001997414412) (lf 14564335753) (lf 14564335753)) (node (lf 137454927306978) (lf 91262283989018) (lf 137454927306978) (lf 137454927306978)) (lf 3178857)) (node (node (lf 125356406571173) (lf 125355869110316) (lf 125356406571173) (lf 125356406571173)) (node (lf 12544308436063486623764) (lf 138001997414442) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859795) (lf 972874282441244714) (lf 1859795) (lf 1859795)) (lf 136349911810076)) (node (node (lf 1369121227842879504) (lf 131953610063926) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12765696389844703002650) (lf 74771757088776) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3293443) (lf 119860995244116)))) (node (node (node (node (lf 548899) (lf 131956025983066) (lf 548899) (lf 548899)) (node (lf 4094074901) (lf 131953878499386) (lf 4094074901) (lf 4094074901)) (node (lf 53332690034719) (lf 891794094777597964) (lf 53332690034719) (lf 53332690034719)) (lf 3326223)) (node (node (lf 116558702772373) (lf 116558433779736) (lf 116558702772373) (lf 116558702772373)) (node (lf 17181311136) (lf 128658162139236) (lf 17181311136) (lf 17181311136)) (node (lf 131407277777063) (lf 6493992585651732906004) (lf 131407277777063) (lf 131407277777063)) (lf 3178821)) (node (node (lf 121506840682645) (lf 116558702215196) (lf 121506840682645) (lf 121506840682645)) (node (lf 1495239061920104516) (lf 137998776221718) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436268774) (lf 1044957166320730138) (lf 131957436268774) (lf 131957436268774)) (lf 3424633)) (node (node (lf 127555161342116) (lf 8265060178308352278580) (lf 127555161342116) (lf 127555161342116)) (node (lf 119311441649815) (lf 104461456982078) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 999895880608333872) (lf 16712130775) (lf 16712130775)) (lf 116560312827956))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025179345) (lf 4966268940) (lf 123710025179345) (lf 123710025179345)) (lf 3522845)) (node (node (lf 1677910037) (lf 9150638986443679940632) (lf 1677910037) (lf 1677910037)) (node (lf 1630279) (lf 137997836189704) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 720658405899059222) (lf 132506789404901) (lf 132506789404901)) (lf 3391829)) (node (node (lf 1318945) (lf 8412526040109193527340) (lf 1318945) (lf 1318945)) (node (lf 6375989319) (lf 138003608223770) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107210014928) (lf 8191102056431446442020) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 94568200896536)) (node (node (lf 26941055131661) (lf 126455917625396) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 1130534361642156102) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007723) (lf 8781650087062056714310) (lf 1007723) (lf 1007723)) (lf 125356540198966))) (node (node (node (lf 647199) (lf 85772107743256) (lf 647199) (lf 647199)) (node (lf 33539064422427) (lf 119861129461846) (lf 33539064422427) (lf 33539064422427)) (node (lf 6913024067) (lf 972874282441244684) (lf 6913024067) (lf 6913024067)) (lf 3162411)) (node (node (lf 119307280507029) (lf 6862999529118679597084) (lf 119307280507029) (lf 119307280507029)) (node (lf 15638077639) (lf 1130534357481406472) (lf 15638077639) (lf 15638077639)) (node (lf 16712081641) (lf 1044917583901704214) (lf 16712081641) (lf 16712081641)) (lf 3408225)) (node (node (lf 87650737709102135901454371) (lf 8265060173910305767468) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5839167571) (lf 137999849701414) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 8191210143922015158310) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98966515908636)) (node (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 74771756843016) (lf 16711885013) (lf 16711885013)) (lf 1941725) (lf 1523770))) (node (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 8855473103149164445786) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 8559964871516177481748) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178809)) (node (node (lf 50031738740763) (lf 8264979100320919928860) (lf 50031738740763) (lf 50031738740763)) (node (lf 972891882010476680) (lf 138002668584972) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15906726061) (lf 104457765732378) (lf 15906726061) (lf 15906726061)) (lf 3457387)) (node (node (lf 10847144912192639614982) (lf 131952938975276) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510599237781) (lf 138002668585002) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 108856617779242) (lf 991349) (lf 991349)) (lf 100067101294636)) (node (node (lf 16174686381) (lf 8633995063081749282874) (lf 16174686381) (lf 16174686381)) (node (lf 137453719216338) (lf 891787497976676360) (lf 137453719216338) (lf 137453719216338)) (lf 3178761) (lf 128657088397396)))) (node (node (node (node (lf 2483101701) (lf 126458870415456) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 117661435084876) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034212570) (lf 999880487445102604) (lf 15034212570) (lf 15034212570)) (lf 3162391)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (node (lf 5570617411) (lf 8855491124144743727206) (lf 5570617411) (lf 5570617411)) (node (lf 9076870068535266394278) (lf 81368826855444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 14765236372) (lf 123155772080156) (lf 14765236372) (lf 14765236372)) (node (lf 120960239378628) (lf 1130534358420930582) (lf 120960239378628) (lf 120960239378628)) (node (lf 1974385) (lf 792721500313878560) (lf 1974385) (lf 1974385)) (lf 3187075)) (node (node (lf 32438747504683) (lf 8265096207105371308084) (lf 32438747504683) (lf 32438747504683)) (node (lf 122609976533143) (lf 1130522266477199422) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 8560262124484747264048) (lf 16577650871) (lf 16577650871)) (lf 125356405981236))) (node (node (node (lf 1188963496369373188) (lf 136355146301546) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1107989974220161174) (lf 9150593983432754987092) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9445746397716005191888) (lf 855771894291628044) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277089)) (node (node (lf 1677910025) (lf 136349643374616) (lf 1677910025) (lf 1677910025)) (node (lf 12027664488512300269574) (lf 1130494775062216712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 82468338352150) (lf 136905372803303) (lf 136905372803303)) (lf 3539285)) (node (node (lf 87046200935750735069642768) (lf 6863008545114027376684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 62127843434573) (lf 137999447048224) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464106941382832) (lf 792723699337134116) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 112160387203096)) (node (node (lf 33538393350181) (lf 8486340043499488362550) (lf 33538393350181) (lf 33538393350181)) (node (lf 66526963769369) (lf 138004682096714) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056411) (lf 8560262142076933308496) (lf 2056411) (lf 2056411)) (lf 136351656640566))) (node (node (node (lf 3288473613) (lf 7895981166252251250712) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 8855464093750886432854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772475619) (lf 1044942872669356044) (lf 15772475619) (lf 15772475619)) (lf 3309867)) (node (node (lf 88520954912905) (lf 8264952078723155656732) (lf 88520954912905) (lf 88520954912905)) (node (lf 15637995657) (lf 87969184874508) (lf 15637995657) (lf 15637995657)) (node (lf 61030076604459) (lf 8191327228716233981974) (lf 61030076604459) (lf 61030076604459)) (lf 3375461)) (node (node (lf 55528894341157) (lf 8265096202707324796972) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107586627) (lf 137999849963558) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 936839987327483942) (lf 2007219) (lf 2007219)) (lf 116558702215196)) (node (node (lf 3154468903) (lf 8855446061760190873654) (lf 3154468903) (lf 3154468903)) (node (lf 15101272217) (lf 7674521149379438624776) (lf 15101272217) (lf 15101272217)) (lf 2105593) (lf 123158993305676))) (node (node (node (lf 46731190542357) (lf 8264961083723387158552) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432179320012783646) (lf 131956025983066) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 61029942616135) (lf 81368826724372) (lf 61029942616135) (lf 61029942616135)) (lf 3359035)) (node (node (lf 10404369013426501156891) (lf 8855274910680699322396) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1044953874766004360) (lf 138004682096652) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906676941) (lf 104458571202586) (lf 15906676941) (lf 15906676941)) (lf 3408241)) (node (node (lf 15436529831) (lf 7896026217641687826484) (lf 15436529831) (lf 15436529831)) (node (lf 9002984002601856041108) (lf 138004682096682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2040053) (lf 127550328750122) (lf 2040053) (lf 2040053)) (lf 119858310889516)) (node (node (lf 3691421747) (lf 116560715481146) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 8191327221019652587528) (lf 14832853197) (lf 14832853197)) (lf 3293449) (lf 123159664394326)))) (node (node (node (node (lf 4630618117) (lf 1835104) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 126457528238156) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 82466190835724) (lf 53332690018385) (lf 53332690018385)) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 8855446045267516456984) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 131957099724906) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 855765298027413524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244363)) (node (node (lf 4228128799) (lf 131951865233436) (lf 4228128799) (lf 4228128799)) (node (lf 1062970472298815684) (lf 7852081178) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129454063665) (lf 936836688792600608) (lf 62129454063665) (lf 62129454063665)) (lf 3416479)) (node (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076770979996205891734) (lf 1130517868833275972) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121032793) (lf 936853181467017278) (lf 8121032793) (lf 8121032793)) (lf 136351522422836))) (node (node (node (lf 9887652997286160605188) (lf 2031736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3691421721) (lf 125358553464916) (lf 3691421721) (lf 3691421721)) (node (lf 9445746397715736690848) (lf 1044925280483049484) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3227941)) (node (node (lf 1677893641) (lf 7822194192156302082076) (lf 1677893641) (lf 1677893641)) (node (lf 98531217821735768159698950) (lf 1130512367248523272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 720658408717680662) (lf 16712016103) (lf 16712016103)) (lf 3490135)) (node (node (lf 15100813469) (lf 7822257251347178405932) (lf 15100813469) (lf 15100813469)) (node (lf 12396716465226540220432) (lf 137999447310368) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 936838887815856164) (lf 974947) (lf 974947)) (lf 125354526933016)) (node (node (lf 11068316686594672508940) (lf 8855355989767643299894) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119311441764505) (lf 1130525566756962392) (lf 119311441764505) (lf 119311441764505)) (node (lf 208915397509180) (lf 8781695136252470034526) (lf 208915397509180) (lf 208915397509180)) (lf 116560715481146))) (node (node (node (lf 5435957257) (lf 94568200896536) (lf 5435957257) (lf 5435957257)) (node (lf 16778772667) (lf 128657222615126) (lf 16778772667) (lf 16778772667)) (node (lf 13134604255219359170628) (lf 122052099522572) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3211569)) (node (node (lf 972861642219094152) (lf 9150395794262824747036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15638143173) (lf 137999849668620) (lf 15638143173) (lf 15638143173)) (node (lf 13355992207350703931434) (lf 87963749056538) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3506533)) (node (node (lf 12148121765) (lf 117659287601196) (lf 12148121765) (lf 12148121765)) (node (lf 1744981) (lf 1130531060959739942) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8560262118987189125158) (lf 2023603) (lf 2023603)) (lf 125354795368476)) (node (node (lf 7449468967) (lf 8634112154473037873206) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 720650709988802568) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 131955086458956))) (node (node (node (lf 46732801122309) (lf 8412634115505134338072) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819316918) (lf 9150639026026098540640) (lf 12819316918) (lf 12819316918)) (node (lf 61029808365639) (lf 1071938082556821524) (lf 61029808365639) (lf 61029808365639)) (lf 3162431)) (node (node (lf 18143888236557) (lf 8486421093999130017820) (lf 18143888236557) (lf 18143888236557)) (node (lf 12175256455500821782594) (lf 1044916485665652756) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1957999) (lf 972886377069330458) (lf 1957999) (lf 1957999)) (lf 3359091)) (node (node (lf 11879637129) (lf 7527109350565335220276) (lf 11879637129) (lf 11879637129)) (node (lf 52232775721031) (lf 96764875587632) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 1044957166320730154) (lf 2023543) (lf 2023543)) (lf 128654404042796)) (node (node (lf 12550840499) (lf 8634058113476532584506) (lf 12550840499) (lf 12550840499)) (node (lf 15101304989) (lf 81365605449740) (lf 15101304989) (lf 15101304989)) (lf 3244301) (lf 136353804124246))))) (node (node (node (node (node (lf 286727) (lf 126458467762266) (lf 286727) (lf 286727)) (node (lf 3557187605) (lf 8855473085556978401338) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 792714901499052044) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 117110136316053) (lf 8486457120597125791768) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752126112) (lf 9150621013826612281444) (lf 12752126112) (lf 12752126112)) (node (lf 108203214782563847118798918) (lf 7674566191972782178324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3350935)) (node (node (lf 10478020867438799962124) (lf 8486457122796149047324) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535388921869) (lf 1130500273559961622) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090855) (lf 999917870841004058) (lf 132507192090855) (lf 132507192090855)) (lf 3539315)) (node (node (lf 15637717129) (lf 8486340042399976734772) (lf 15637717129) (lf 15637717129)) (node (lf 119311441748119) (lf 1130531061630828592) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 891809488209231920) (lf 7986798647) (lf 7986798647)) (lf 100067638165556))) (node (node (node (lf 188423) (lf 1053968763756265479) (lf 188423) (lf 188423)) (node (lf 7986405415) (lf 8855401042256591503444) (lf 7986405415) (lf 7986405415)) (node (lf 1585320401457315872) (lf 2818785292) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391773)) (node (node (lf 117659959230615) (lf 8855473066865280729112) (lf 117659959230615) (lf 117659959230615)) (node (lf 15369674949) (lf 138001997799494) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 8560262109091584475156) (lf 66528037642341) (lf 66528037642341)) (lf 3244369)) (node (node (lf 4228112407) (lf 7822230229749414133804) (lf 4228112407) (lf 4228112407)) (node (lf 5302214727) (lf 16844931098) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074449) (lf 8560262115688654241824) (lf 132507192074449) (lf 132507192074449)) (lf 3383707)) (node (node (lf 1417261) (lf 8855446060660679245876) (lf 1417261) (lf 1417261)) (node (lf 48934106603545) (lf 1130522267014070342) (lf 48934106603545) (lf 48934106603545)) (node (lf 1121531563521933528) (lf 8560289157077627813956) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 117659958689846))) (node (node (node (lf 385041) (lf 8412417942723020161048) (lf 385041) (lf 385041)) (node (lf 171531867439128) (lf 9150666041026793046100) (lf 171531867439128) (lf 171531867439128)) (node (lf 6778806339) (lf 118753161723916) (lf 6778806339) (lf 6778806339)) (lf 3260711)) (node (node (lf 5972893705) (lf 9150359765465805717532) (lf 5972893705) (lf 5972893705)) (node (lf 15637995717) (lf 1130522262853320712) (lf 15637995717) (lf 15637995717)) (node (lf 16712016101) (lf 82468338483222) (lf 16712016101) (lf 16712016101)) (lf 3490139)) (node (node (lf 2886000675) (lf 8855274919476792344620) (lf 2886000675) (lf 2886000675)) (node (lf 16175079633) (lf 1130500274499485732) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 91264431505446) (lf 811091) (lf 811091)) (lf 10200743943)) (node (node (lf 15839133869) (lf 9150539923744552026166) (lf 15839133869) (lf 15839133869)) (node (lf 136903762043033) (lf 1130534363923857512) (lf 136903762043033) (lf 136903762043033)) (lf 2105565) (lf 128655343566906))) (node (node (node (lf 1812111379) (lf 8412526029114077249560) (lf 1812111379) (lf 1812111379)) (node (lf 4094074925) (lf 123159932829786) (lf 4094074925) (lf 4094074925)) (node (lf 130307497435301) (lf 1044957166320730124) (lf 130307497435301) (lf 130307497435301)) (lf 3424565)) (node (node (lf 50029859676187) (lf 9150404801462079504412) (lf 50029859676187) (lf 50029859676187)) (node (lf 15638077577) (lf 7852343308) (lf 15638077577) (lf 15638077577)) (node (lf 16175177963) (lf 91264431472666) (lf 16175177963) (lf 16175177963)) (lf 3359083)) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 12544308434414017740820) (lf 7852343338) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859763) (lf 1044931877552914474) (lf 1859763) (lf 1859763)) (lf 10469212167)) (node (node (lf 11216124826914795126800) (lf 136351656640566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12765696388194831515674) (lf 792708306174345224) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3318163) (lf 123159530176596)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354072559706) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3557072917) (lf 136351925076026) (lf 3557072917) (lf 3557072917)) (node (lf 123710025195735) (lf 81368826675212) (lf 123710025195735) (lf 123710025195735)) (lf 3178773)) (node (node (lf 116560313385109) (lf 8265105198911463276568) (lf 116560313385109) (lf 116560313385109)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 7010501419716539875348) (lf 128108608413863) (lf 128108608413863)) (lf 3162439)) (node (node (lf 10738704532) (lf 8265105201110486532124) (lf 10738704532) (lf 10738704532)) (node (lf 1495239061920055308) (lf 1130517865746268182) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16108085482) (lf 738678304785334304) (lf 16108085482) (lf 16108085482)) (lf 3449251)) (node (node (lf 127554490237064) (lf 8855355988668131672116) (lf 127554490237064) (lf 127554490237064)) (node (lf 135804250415255) (lf 104461859635262) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130743) (lf 1044931877553127472) (lf 16712130743) (lf 16712130743)) (lf 117659824472116))) (node (node (node (lf 9739988966106397196292) (lf 1884262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802505322647) (lf 8412724220483030745172) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025179297) (lf 118753161592844) (lf 123710025179297) (lf 123710025179297)) (lf 3178785)) (node (node (lf 18143619768329) (lf 128653061865496) (lf 18143619768329) (lf 18143619768329)) (node (lf 47834057990211) (lf 1130485978969063432) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 738672804676976662) (lf 136904835916005) (lf 136904835916005)) (lf 3424597)) (node (node (lf 53328528793629) (lf 8855247897879028072492) (lf 53328528793629) (lf 53328528793629)) (node (lf 7449731143) (lf 138004279394330) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107210014896) (lf 90164919877668) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 98966247473176)) (node (node (lf 33538124898341) (lf 128654940913716) (lf 33538124898341) (lf 33538124898341)) (node (lf 66526963769429) (lf 138002668585034) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 999917870841004106) (lf 1007707) (lf 1007707)) (lf 126456051843126))) (node (node (node (lf 9961593105864873607174) (lf 6641602569237720039448) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 34638576050203) (lf 8855446079352376918102) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459491) (lf 1044931877552914444) (lf 7181459491) (lf 7181459491)) (lf 3195179)) (node (node (lf 88520954929289) (lf 7527082315773431414812) (lf 88520954929289) (lf 88520954929289)) (node (lf 14027382921) (lf 137998775795724) (lf 14027382921) (lf 14027382921)) (node (lf 1974505) (lf 792716002755739670) (lf 1974505) (lf 1974505)) (lf 3440993)) (node (node (lf 1351717) (lf 9150503889449974857772) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 882796791396335654) (lf 2023669) (lf 2023669)) (lf 100066027552796)) (node (node (lf 3288719399) (lf 8634058111277509328950) (lf 3288719399) (lf 3288719399)) (node (lf 14564368537) (lf 666607514460258312) (lf 14564368537) (lf 14564368537)) (lf 1153058959936815324) (lf 116561923440716))) (node (node (node (lf 29138736029715) (lf 7527091320773662916632) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576148527) (lf 8855491117547673960538) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 738671705165348884) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961)) (node (node (lf 50031738707987) (lf 8412553052910864777244) (lf 50031738707987) (lf 50031738707987)) (node (lf 1044949476048404616) (lf 118755510910988) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175177957) (lf 4966400026) (lf 16175177957) (lf 16175177957)) (lf 3244399)) (node (node (lf 10847144912193109417990) (lf 136350985551916) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119311307415701) (lf 138003205521450) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 114354578604074) (lf 958565) (lf 958565)) (lf 102266124582956)) (node (node (lf 16174686381) (lf 112162668904506) (lf 16174686381) (lf 16174686381)) (node (lf 137453853434066) (lf 936823494653067272) (lf 137453853434066) (lf 137453853434066)) (lf 3211529) (lf 131955623329876)))) (node (node (node (node (lf 4630585349) (lf 128657893703776) (lf 4630585349) (lf 4630585349)) (node (lf 134152566751396) (lf 119860458373196) (lf 134152566751396) (lf 134152566751396)) (node (lf 15034212566) (lf 1044916484389896204) (lf 15034212566) (lf 15034212566)) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97322144410151951708749891) (lf 9150666050922397696102) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8781695141208057757862) (lf 972858889278406676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293511)) (node (node (lf 120957017759892) (lf 125354795368476) (lf 120957017759892) (lf 120957017759892)) (node (lf 129756332400836) (lf 137999446966298) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856913489) (lf 855771895097180192) (lf 62129856913489) (lf 62129856913489)) (lf 3219847)) (node (node (lf 58827026571307) (lf 8412670159695316156468) (lf 58827026571307) (lf 58827026571307)) (node (lf 9076798002144061571270) (lf 1130525565012131902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8560289146082511536176) (lf 2039929) (lf 2039929)) (lf 126455917625396))) (node (node (node (lf 1188963496839159814) (lf 1917034) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1107986125593821334) (lf 123159530176596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8302034753247350751392) (lf 87965896540172) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293473)) (node (node (lf 48929945346057) (lf 6641602571436743295004) (lf 48929945346057) (lf 48929945346057)) (node (lf 12027736546106338197510) (lf 137997836435464) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 972859988789903382) (lf 16175145191) (lf 16175145191)) (lf 3359063)) (node (node (lf 10625756950164884619280) (lf 8264961094718503436332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 62128917192781) (lf 1130500274231050272) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818463007429755056) (lf 7969786163542802956324) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 116558433779736)) (node (node (lf 26941055082509) (lf 102266795671606) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709622509781) (lf 1130522267685158992) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056379) (lf 8560289163674697580624) (lf 2056379) (lf 2056379)) (lf 12214255623))) (node (node (node (lf 5435957261) (lf 8264916047727113371672) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550600218) (lf 125358687682646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 128658297356515) (lf 108856617779212) (lf 128658297356515) (lf 128658297356515)) (lf 3457325)) (node (node (lf 119307817394325) (lf 8412526031313100505116) (lf 119307817394325) (lf 119307817394325)) (node (lf 14564335813) (lf 137999446966284) (lf 14564335813) (lf 14564335813)) (node (lf 13355992209000575549514) (lf 8560262110191096102934) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3391845)) (node (node (lf 10773132750418740527108) (lf 9150539918246993887276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14430150867) (lf 1130517866820010022) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 972868784883318822) (lf 2056439) (lf 2056439)) (lf 117658213859356)) (node (node (lf 4228243499) (lf 9150593966940080570422) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930329) (lf 8559964864919107715080) (lf 136904298930329) (lf 136904298930329)) (lf 17248952545) (lf 125358016593996))) (node (node (node (lf 46732801155093) (lf 9150404799263056248856) (lf 46732801155093) (lf 46732801155093)) (node (lf 1432179319744348190) (lf 136354072559706) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 61029942616103) (lf 936830091722440724) (lf 61029942616103) (lf 61029942616103)) (lf 3473723)) (node (node (lf 10404369013426501148690) (lf 9150422815860589019164) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 58829979623499) (lf 738671711003901972) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 107757106135066) (lf 15906676909) (lf 15906676909)) (lf 3441009)) (node (node (lf 11879637157) (lf 8855256909476329340980) (lf 11879637157) (lf 11879637157)) (node (lf 9003002017000365523092) (lf 1130507971886301232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007269) (lf 130849266286634) (lf 2007269) (lf 2007269)) (lf 123156845821996)) (node (node (lf 3959857203) (lf 8265105217603160948794) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 8560262102494514708488) (lf 14832853149) (lf 14832853149)) (lf 3326217) (lf 126458199326806)))) (node (node (node (node (lf 2483200005) (lf 128658162139236) (lf 2483200005) (lf 2483200005)) (node (lf 3691405351) (lf 128656551526476) (lf 3691405351) (lf 3691405351)) (node (lf 53332690018337) (lf 882787994900283404) (lf 53332690018337) (lf 53332690018337)) (lf 3162395)) (node (node (lf 118209782161559) (lf 9150593950447406153752) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412128261) (lf 136355146301546) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 8560145015501272629268) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 5436465227) (lf 16844668954) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792662138960) (lf 972865486348435488) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3441021)) (node (node (lf 10994520702001000833058) (lf 9150548929844295155764) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9076798001593970114710) (lf 1130522266879852612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 972881979022852158) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1474612))) (node (node (node (lf 9887797112474236461060) (lf 6346382606463792283672) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8120623157) (lf 8634112170965712289876) (lf 8120623157) (lf 8120623157)) (node (lf 9445746396616225063072) (lf 882796790993436684) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3309861)) (node (node (lf 5972893717) (lf 8412490002516081475612) (lf 5972893717) (lf 5972893717)) (node (lf 15503909063) (lf 74774643032072) (lf 15503909063) (lf 15503909063)) (node (lf 1908967) (lf 8560009908611962896406) (lf 1908967) (lf 1908967)) (lf 3359067)) (node (node (lf 15100813465) (lf 8043618180232095678508) (lf 15100813465) (lf 15100813465)) (node (lf 101553901350691461298487312) (lf 1130522264463933472) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 972867685371691044) (lf 974931) (lf 974931)) (lf 126454038577176)) (node (node (lf 11068316684945203691532) (lf 112162400469046) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15101272279) (lf 1130534362850115672) (lf 15101272279) (lf 15101272279)) (lf 2105595) (lf 119859250413626))) (node (node (node (lf 3288604689) (lf 6862999526919656341528) (lf 3288604689) (lf 3288604689)) (node (lf 16778748082) (lf 9150666042126304673878) (lf 16778748082) (lf 16778748082)) (node (lf 13134604255219359170596) (lf 127550328750092) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3244337)) (node (node (lf 972865490711134344) (lf 98966515908636) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14564237449) (lf 16844668940) (lf 14564237449) (lf 14564237449)) (node (lf 1126030764565946594) (lf 855771894291628058) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3539301)) (node (node (lf 15369347237) (lf 119858310889516) (lf 15369347237) (lf 15369347237)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 8560289140584953397286) (lf 2056419) (lf 2056419)) (lf 126454307012636)) (node (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 720650712136286216) (lf 52232909840411) (lf 52232909840411)) (lf 3187075) (lf 136353133035596))) (node (node (node (lf 83417800140907063963435012) (lf 112160387203096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243169) (lf 128657893703776) (lf 12819243169) (lf 12819243169)) (node (lf 61029808365607) (lf 6051252713483388846100) (lf 61029808365607) (lf 61029808365607)) (lf 3211583)) (node (node (lf 15944730714125) (lf 112160655638556) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328513094859710530) (lf 137998775828502) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129856929895) (lf 114354578604058) (lf 62129856929895) (lf 62129856929895)) (lf 3391859)) (node (node (lf 15637815463) (lf 7822257255745224917044) (lf 15637815463) (lf 15637815463)) (node (lf 48934106488855) (lf 96765278240816) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1071978764487606314) (lf 8121147495) (lf 8121147495)) (lf 131952938975276)) (node (node (lf 12550856883) (lf 119859250413626) (lf 12550856883) (lf 12550856883)) (node (lf 14832804045) (lf 720657306387382284) (lf 14832804045) (lf 14832804045)) (lf 3260685) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p24851 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c54a8add035a259a56eca5915ba2b945568ae1065e179a54ac0391529010e2da805f00b6015456b8aad1b9e010a1bec37d00c601545764b0786560cbc5d145e78c8219242ef85e70bda1a5c5834b478c0e013a59bc04f0c06181c2ef85e30bda1a4c583ce1f006512ae2db827d043a07a432d85df0c061904027816f09552a5652c85570abe12740e985c30b8216fc2b0855106fa0b9c16d82e50a5e0dc42d08b070a32229c54a8a41152e196c1d985df16b219045704b0794b22eac5d08b5d065e0a3c57082b715b71924364869686fb29642ab855f093a17042df853306f92a562db85b3152a281c0cd81e694b300a40158b5286fb074c2db85b50b660df4192851b152a29b4503819b03ce196c2ef86030c82013c57084ab81da2c6a1becb57174a2b8419786490bce1a5c15b8293175d010e031804303a60df45ad8bb915c20b941738641177a2f0c2ef859d0a321b94255437d80c6010c0e985bf0ac2155c2a88adb15c22d5c5a982e705ca2d742d18b59072e16741be8a5895c3051c0b54adb80c6012402186410c92177c2f386e50d2e2b6c5d282e505ce2e9c5d5859d0a3212aa56dc2b705760a3c1be8adb05b60b945cf4adb973a0b7c5db4acf85260ada4adc5b512b50e7e2db839f04f9256e1ca8418873f001c57a839f17062d3c5b0814703ba00a410e81690c8a178c3038ae115b6158c2ab895b009e014c59b8acf046d2b6e1958b80959f2b842da85610aae373c5c28331009e014455c80cf05ca38c4051495b8b6a2c840928119170a373c59b439f969e2d840a381dd005208740b486450bc6181c5708057064a013c70b8b21024a2e1432485e70d2e0c9401485b508320dec1ca8b7b090a0aea003c5b71712001c1cf827d045a396c4ad8acf02422b421cfcaf5000e07645c485b70b6a390c13e821d045a05cc1cf895b159e1e140d48adb02f22ab4737832506622bb46e78af092b706b43c2439f83b217042df85b515c22c1c1cf8dcf0a662e0c192895b157205e40c08b47170e06c428b896c873f2c1c0ec8b850662256c1cf8ab892b7009c0088051016a39521cfcb85160e17042b0855f0aae15440bc8181168e11ac5c381b112ca116c5bc82c916f60e7c1c0847512b5001e57a8b6115be3964721805503a616dc738827d043a08b458280071cde06dc55b8179168939662db827d045a3962738c5b5064a0cc45b68dcf16e1398e0348e629cdf009c02d80b5009e180c30385df0bc617b430c8e6d805e000404b4e6b807a07942fd865d8e2e1972731ce63009d39a638486189ccf1864732c7090c0d398e3048de7012d39862f386609cbf3974596812915fd397609081251625387e00282b6800f074c0f28e1f0cb6001c01385df160a19340d084d51619396e5908121160d396658f81211609395e38a86149cab00bc70ec04f1c3a17b2729c6f10c4939462f18645044a3882727c1cf0052387a719ce330c81393609080969c97196c0f24e478e2a1902721c5bf0519388e38b862095eb2bd40f58b898b82071a57acb750f0a388c13f8b89035a2bd2720c7150d1d38fe38b86049c7b0734715c05f1c85388e5a18e231c7e391a711cb751c7a38ac1168b5f03aa051c014821d1686388c05580c5177e028c1c58bc51c363904714c04f1c52182a723cb751c7a38ac1168b5f03aa051c10e8b431c4639047234e498b8616dc2d981130ec2066c3a84e47805205a4722c1330c821c543174e438266013c70e862e9c832d0c0298af49c5738f410e8b431c4616fc2b18557162a009c0588237051a38ac04b86150bbe18bc71f813300b205f45664e3f966203f457a4e3d8b6e09f271dc5e30be200da71cc61b0de2191a71bc097005e38d630a8e338e2a17b2308c7170c2138c616783969c5f1c9c37e4e2d80be387a715c069166138a60b48e278bce1922374c71d0dd13896324804f0bce182a711c119166138860a381689c3f0794027865b1c3b1c543014e1b86522ed237cc5210bd317a437c4e1982c237ba70bc5630aae08da70ac57905460ffc1b84e138aea0f3425d85a08bd717ac3894e11813e08da707c0e9020938360418e098af607ec10c44298b7a10a4704871a9c0715d42e88e029c171ab4704c71d0d99377e2bc8357077a100404283728ccf16f46ef86669c0f16341e185d50b4b15d42d247018e021532702c6290d5f1c3c35744b58aea12d42c585a28d7f1c9c35f4e03896a1682700c54d0d861c3c3804dff8d561ade39386b69bfb1c3c333468d8b120eac04a838485430a84007868d0e2a17726fdc4eb07ea0c4a6fcc70d0e1e1b3a6fbc57708d217341b84df587f205026f9c3fb028137c610a808a9bdf15ec10b4ded8c821c5432d425f8b6e097a6f5c7150cf937a634a8de78de2186a6f2c1fd042d378e2b784631bc316f436c8ddf8e1e1c7a6eec3fb0631376e2ac8565073516a62ea85a8867f0c7c19f431d87f60c726ecc3d30b51375e2ba85a89bab16cc2db8a0a9ba71a3c38a86a295932b0c1ef8ac89ba315ec0b0847087330b0c1cc4dcf886210526e6c4030b9d372e2d782f71b930f8c2de86bf1b8f1c9c38c44db8b5e0bdc26d4dc58e161b5e38e86d69b8716bc0dd85bd0cae1bec3904dc18ad2156c0b9823687cf16bc17b83e6949f370451983a5149d37061d483af144d36fe2d7840906a60f8a2cfc56d0b3d) (ReplayFast.packedGroup 6 0x3a7a759c4731c493ac61ef8b6a96f716cc28782fb16f614ac5d24b6196c214ac5b64e778c421c5c73b4eaf8b6a16dc756c24f13fd3aae306804e9d53093c2d985b71cf13a9e58983df16193a965e283df176939d673a81d703b22e2c17d8b9a9ceb2d8c5b282fb1ce93a8e5b5832b16e938ee71d86509d432e5c1ef8b909d3f2dac1ef8b70815f00940578098975710845004b31842e2eac5984e7583ae39d273cc4d514150bee2d98e7881ef075c127800b001a03dc17d81a4966f009459b411b815e046a74ec0af012d2c1e5838bad064e2ed274dc603009d17c62f887090cbe07a274cc025006d3a5e73d81d116c53a560a38e249d270ca45934e91970e122c5bd4e8f9d1e07740ef8b509d1f2d7c0ed8b9a9d1b013c30187150bda00ca712ce2502d509d612782749d1702d471b4e8982de3a1e6f681e88dff1c7437f854c9d0b16cc741c1f10a1d39fe0128e7e9d03093c1394e1d9c3a00da73fc015005d39f601280309cf7075c0e68b769cf312442894e778c6204ca73ac1df16e939ce2df85c10a2a14bc2488b6516f62e2c0eb805b03d138de0128e6d0d9219240b48009000638da736c0250bea18747364e1b8662386a404c80902dd39c637886829ccb1b2432a4e5b8d260ad272cc38b01451a6634386989cab0c845e14e4f8c0a013a721ca0702652b1e0598ac69c7f157c2ab85b31631025e03480969c630d4c20483e48237009402c811b0266025c73486329c5f1bc43294e1f86f6104c5964b3f83422c4601e86550d921802580c27f16412ace36485e4955f16f4385871d0e3502ce0598b0101862aba059c0b701662aca563cb11167e02bc5634e1785260ad26e3c52b0a1d17ae2f586b28d831c74360470d8e1e1c325e1c60b009d1ab638e86ac977b16fc1454217842e154410b8b2f1641085e10b85b303d625a258cc50f0929085e10b8dd495471c243228e208ceb07a428a8508842f085c33a87270e32098c55185ab0b79095e5c8832b1735085e12b8b1f177a085a2a8c5bf0511085e13685b313c62f0c58c81a9164215442b1855f0aae17042d98233042e05fc4d7846b02aa2a325e1c26d0ac6155c2df823302ee0a225decbbd04da16fc144817704422c6a5dec5510ac6157c2e085b3163237bc4d78155151a11ac263823f153d095e13185510ac616ac2d9825504ae07e40fb8195135e085c5918bbd17862ac25dec18317792f0e0128bbd04fe2c5c02c80c1048a19cc33886c90de217d4323802f1c42005458d817716312ef659081ad15a12ede2d985270a1d2eae58f84d5164d2b265648ab0974316d42df85c10b66373c29b850e973f01a44534b2f965e078402185bf0b8216cc5bc85130a1e122c0c88b9d859e14da5c4c1cd039e2d325bcc55f0aae2de425f849896f316cc2894b738a2a143a597c1e1008616cc2db827d02e6144a241c48315fe04645804add809e38fc3274aab8e2a1932553c04f10123882552c7090c89281e31989dd8e1217c2240c0290901229e013804f1cce0272413c7270ce917ee23b84851755178e11289dc8bbf0684282c64d0bbe392a281c14302d5120e08d8121162d010e021800708f91206009802e88fb16dc2b18557046e09f21cfc48116a9010e003847d00862d520f1c7170bf5010e57a8007008611f40f1839f0906229c281448395ea12062428ba288ff0874710447d83c6010c1cf800715ea17042df85b309aa11f458d8477090a2cbc592847f059a14cc54e447f8a360b34594447d95ea078c021800708fe13544138b5b12b62d4c240847d154a13542db85b30a0a0f84555824d141511fe57a81e309aa010c1cf848308fe12142f18a07035614141f08aa7155716ac54a82511ba92a9e553895b15552a562a685bd1b8e1bf2537cba512b62ee2503c47708fe120c26a85c10b6a16cc2d5896914e637540e2815d02be0f84128814f135e2a342b9845f0a9a38bc36a45e395ea281c0f1c04315ea0e7c0e980070b6a16cc5a68b1f005212145b2895b14de2dac5b8832b024a0f7c02786030bbe196c0f484ff14e5010e57a839f03a6001c021895b03c62d345b88b1f0662256c5b881250052178c0278a6f80c6016c5b682cf156d178e01485b70c0e178c322816f1483087413e41e38086256c57a839f03a6001c0f1850309aa29b458d8a4116b529b6014814715c206843218a598e2e193a520caf5000e0e7c02181e30a06281e26a882787be14162da85b31015140e4ad8b2716aa2ecc09283311c9e018c02d8baf059e2b0a0f1c95b03a606b4281851b0a32078c2828b2716aa2ecc092802915c20cc471248099cca1912282c5b50b66135457885050052281c40445058656135428285e30c8a2b845ab82cd16b91bbe09e828c8a0b1bbc282450392b6074c453832b09aa140c37785e30c8a209c5ad883180522b82413c5c10b7e16d42d988310a5e12e44138a4114d520c62da85b3106229bc520cae1140f0f7c58d48a7835a2baa255cdcf05190df62db8a088087001c52c85570abe127457a839f03a617042df85b70b6a010c56f8b4d16ca0154197837d156e00e4453853316da146c53684ab140d229e2e185c10b7e15842ab855105ce0b6c172852f16e616845b783710a32290445383b3152d0df600885e7006605ac2f6800d0bbe1a3c15b40439712001c2ab855f093a2bd41cf81d306fa)) (q (ReplayFast.packedGroup 6 0x2cd20efc55f0aae16cc294419f855a157c2ab85b30b6e2d045ab403796b6143a005c1df024603bc01285b50016106420a837b083600dc0cf8ba312b60e245868bb100d202dc04c86150e2a18bc19f82fb176a0c945d78dcf026e2cf219fcb0d03ae2ee45aa419f83be002c12782f91ba900de2da84150836048c012832706422ebc6e7842d167a2ec40618037140e04da005c1df03ae048c07780250b6a013c30387090c32002c0cf8ea91746256c586841900d20dec1c48099016e2ec20cfc00b03be075c0918025009e181c38486190c061c54351865b04da03bc2da841906f6067c2998b59067e03dc5d1895b161914ce2da8415083616cc28785130a661234739419f8b6a10641bd8025175a067c1c48069013202dc5df453383c216cc5bd850f0a2a0d0219fc5b501de105420d841906f6077c0eb8123004a013c30387090c32181438b864f0c061c54351824f080e16cc5ac8147034a0bdc07b819f052a142428a833f068e29bc5874295804a3aca0cfcbad12b62c5207bc1230a65002e0ef81d70246009402786070e121a4c3028717049e03bc20385b50b5603dc7548aa908320dec15a864f0c42002c006829501e2067c1358dc8973700945b7c00500652d6e289848d0a6d2bae1108e2081ef077c0eb8123004a013c30187150d46093c07785b50b6603dc5da850f15d6105428a8baf114f106c1a045298a1e144c294849881ef077c0eb8123004a013c30387090d26181438b864f0c4203bc07b8b6083bf03bc4538ea316b6077c09180ef004a16d402786070e121a4c30c8b6b17362d944ad8b05083201a41bd8389013202dc5b74b9b85262d8601285b516c12d6601285b516a6256c581841900d20dec1c48099016e2d625b0c41906f60ad25adc0ef16ea229e09180250b6a16cc20a841b114e0bec2878b65175614545ad868f0d261c5438486a30c0e0d0402781d116c1229e2da84190246229c5d48b9b1756256c1c48b4d16de2c146f6c0b7177308a471b4bab96ca0c9c5b54ba983a2076c5a74b9b8246009402786070e121a4c5ad8b650b6a10641bd812312b62d342998b0496b716d420c837b004a385c5b548a78b6a10641bd81230abe155c2d981e10a1e144c294849912b62dac5a68b61160a076c18f853380d208a445342758b7e17042db83330a3614cc50640ef84ea03bc0288af096831274553c485140903be0778275178a2ecc19580250b6e2e6c5cb8b7103b22a9c5ad800704fa09fc10e822d1682030472f8e631d4d2a9e0778275178a2dc40ec8043004a16dc13f827d1682087408c8aa6973703bc13a8bc51d522dc25c2c1a5001203c2589cb5104fe2ccc06081328d072bd45cd427581de0f7c5da8e1b024a00942db8b6b03b22e145c8827d043a2c4c02786070c121c2437886190c8a1a0c5d482749627016402d8b1316792e165c28b6a97532ea40034a09976a157c2ab85b7093a0e7c5044ba9845a09fc7538e9d16792e162db824f0f992b865d785c30b7e16dc5d5427583b216dc5aa8275172209f410e80251c4109d60ec812504e91a56019811b93ba1942077c69502362ecc077802d0b6616dc287852b0a4e2e145b88ae1024639745cb827d045a0642570c1cd00b616cc2898473004a2cdc5d482fb16b6051c5708e250c8a0be4384865103492cde02d8327166d1a5608d8bb900ba00942d985b70a1e14545b886950096048c72e8119172e2d0413e827f043a08b45c28b5b170307a46f68e208d2b16cc289847302362ecc18f805d004a16dc5c08b9704fa1a545678ba905f62d6c0ea8e94959f0c7c0128ace970316cc2898473063e017401281d7009e181430387170e12188432786930c8a03dc5c08ba905f62b845ad4b81804a0ada34ac21d17660c7c02e80250d261a5438486f10c0e186c02781cd03aa2e145ad827f045a2d0474e8ea68cc30cb4746447d809e180c38a86a30679046e1ef8125004a16cc08d850f0a261454295847316d62e0402d81cd03d2197c33087090d9219143058ae1009e2d5419682fb1745046e2d985130a1e03bc08d8eb107be04942e185bf0b6e2e4475c8baf08fa09fc5d5c43b17562cf223ec5bf0b8214dc246847c962709fc5c04aeb8b66143c2958b810b8216dc575411b87be03bc2e085b30b6e046c287852b16d62e04575caeb038e06b43b7411b9d62075c1ef8125004a16cc5d7805d0646013c30186070e2a1c2435186930c8a143c289851508e6046c5d182fb15c22d5208dc32300ba00941a08409057503be07680e901de3adc75a8b130b6616dc7608b9704fa087408d8b4104fe2e145b8805b016a073473686c90cc2143c28a81e89d6b3af42d9851308e6143c2958eb507be3adc0768b911702016c23e82fb16d62e8c0e6832d166d3af675a83df1d6e03bc07480ed0b6e3a9c5c88baf04fa0c8c10e811b167a09fc5c08b6b039a39ba75bc0ed004a16cc2db8ebd1d822e5c13e821d045a2d6c75b850f0a26145429584731d7e2e1275bc5b704fa08740128bb900ba2ecc5dc831f1d6e2dc2760c24f16e13af601285b30b6e0f7c75a8ea104fa08741168ebd0a1e144c28a852b08e62d545c08ebf80b6073c7444ebd9d6a0f7c0768eb11d732ebc1918eb89d77157c2ab85b30b6e2edc13e8513045a126275cc0250b6e2e445d7805d04fa08741168b551d6f07545534eb5849e) (q (ReplayFast.packedGroup 6 0x13c742819e81df180c30387150e1217b432280ee823b001408e8b22806f373c01b411d8bf2001408e82fb023a12ac5d480050b6a2c845928b1b00b60a5420c839507122bfc59581271bd90a560028b1f028e2c8402d812b165a3a4c14a411d895600142da85b316422c9c0e88529006e144c2398b37023a04ac6e78b16895712ac2fcc005166116ae5ba8485169912ae0578005165212ac05780050a67170c2da85c115a20c6412b8b268a57076c5a642fb85f62c92255c0af000a085c2e185c1164e0c6417b87e0885b39042f6412b82562cb219fcb510d0616d42af85570b6612745c5848514d50be60128b80852b009402786030e2a196c2d982950ce900de2df85c10b6600da13ac4190c1a105212bc3070fa507660918125172d067e57a8e1b06562c1c4ad8bb281df0094060802f000605a2073c809009d030e0ea8e20815f16cc6e34005800a16d440840318d22002e38b869a800f158c2ab8233014d0016077853301de16fc2d980af006200140038513091a2e841464005806202bc002800b17162ddc17d8e9704ae039a018c0af006200142da80ef082a1064005802d0b8616dc0cf80c304fa08b40ec842d158e037c399811301d21caa0ecc5c30b7e2e941c4843e8187078400280af00622dec00582570d2502be05781d9018613f402140c383b200c400285b501de105420c800b0b86158c2ab85b7033e16ac216827d046e0e5404f8b3b174e2b9408980c301fa1caa0ecc0af09fa002c12b8604815f00c400285b501de105420c800b0d06076405780b316ae2e0c0e78274816716d42df84aa815f03bc00585b50832105401881d9000a106c1bd802d16a22e2c5c98b770bf20cfc4ad8dcf171202cc08c8b9116122d8c07382f900d2051c05786150c361c54378862f0ca604d407481a483b3170c2df85b303be067c1c4850f0a5610fa018c0050b6a03bc20a8419001600c43478683064a07640038b7703a6039a0ecc00b01de16d420c8415000a00c43478683064a0ccc1bd85c30b7e16dc453827d04fe08741168aed087e0e245b28b0b03b22e7a453c00b01de16d420c8415000a00c43478683064a1a4e73a80e68d1f155c2db856105f62e2c13e822d0c1b0efc1ce4031866603bc00580310d060c9430285ab0085181674780e68b5716d420a84190b86158c2ab85bf0b6e09fc13e843f071608da156c04f1cce0262018c333000a03bc2df85c10b6600c4156850f0a2614dc24f848b1d22073c5a942ad81de002c0188333000a09d4073831f172109d601285bf0b8216cc2db827d0a1e144c10e85150a6e11cc24f848b1d223a245a940e7800a03bc2da8419001600945c5895b07122c245ca8121016e3872018c5b5083216cc0ef82bf0a25001607785b508320dec20a800b004a039c13a85ab055a1a0c003832f16ee17e419f81d30232030c02786030c0e1c5438485ed0d2600c400282b4855b0ab42da80ef082a106400585570b7e17042d985610a1e144c3478473091a14dc5d0842d15da0e7475d8b771cf62cdc5c845ab84ea039c00580ef004a14a4341832f140e16ac34987090c0e013c08c8043067f16d419f45f9972610b45ca4529855a2de21bec04f0c06181c38a87090bda1a4c5b782b4867f2e4c6e78b3884eb039c2da80ef082a106c20c837b00160094190837d067e1a0c0038b6316ee076428d83410d521a1c306804f01da09d21bec32101ce16d40778415083610641bd800b004a0df434185ab0a5203b402788a715ad14a62ab82ad0abe1274302437d804a0cfa073c2ad0b6a03bc20a8419001600942ab85b70ac2039c1be819f0a521a0c583868f03b22bb40278a6f172217e45d74aed8b6e04642418b39155308b413e4a6f85260dec01286070e12396a347c5b5082a10642ab85b70ac22db45b185f9885a09f4116839c8a53170c2df85b30a1e14ac1df843e86fb039c2da80ef082a106c20c837b001600942db8321067e1a0c1be8b9116d609fc13e81d9167a08741168119173e2c321bec00b004a03bc2da841906f6105420d833f0d060c842d985b705260ad434786930e2a1c24351860706760c1c17b837d009e03b43e3437d83b22b7a19fc3210b66143c289851508e62bb2073c2ad001603bc01281df0d060cbc1be8a6f140e1a4c3848607009e04640738b3d033f16d46e7827f1725039e00582ad03be1a0c197837d14de00940778a070d261c24303804f01ce03b408c868f0e2a17e42e185b50b6616dc294833f002200fc17b819f11e6373c0894a07865e0ab42da841906f600945038293155129be0ec81dd1699281e1978b6086fb002c15681df0d0629bc587802501de16d420c837b00160ab40ef868314de2b5c19785570abe127415d837d0d1e03b40748715009e18bc5034b0f855a0e7a576c2bb1ba60d0256bc32f055a181c384869315530e7c15d4a6f80160ab40ef8683065e16d40778415083610641bd802505260ad434786930e2a1c2431786a30c0e0cec17b8dd501da03a40278a0783ba2c4a453c6070e121a4c30187150d4600942da8293159e0ad4242837b169e104c28d88a68c0b0df42428275169d16ae0e981dd169d002e077800b0a670164028805d0b6a2bb46e78ad68a530ab42da855f0aae16cc2db81df093a14a46e78b3d16862ccc26a8aa68a532ebc5dd84d5033d0cfe2da8aed1b9e) (ReplayFast.packedGroup 6 0xa40e88279017235c40c382e505a635d46b78d6d064211ec073404180aa00a40a181b7003605a432486410d921c5430585e50c02187432d804f001e010404e81e7055e0cd415ecd6d059e35ba12bc1d1028e0af412b8cb4857b051c01481d104520be411481470052074412782bd03490be661681ad03420af65518650852b07446a38ce71882093c02a81ad0a0a068a13cc229012e185430d87150de2196c336864700520744123816902de050c697827500c635bc17282e71ae216746ba427583d212940c38d7484af093c0d286510e12191401481d1024e388204bc123005208a404b409b834a193c38b809a847710bc0a04217833e06920efc415082e0d6c1f6419f9c5e189207bc0f7033e048c09381df1a92351c5f18cc503a2016c05a8e811cda1b2434241df8246076c0ef8be7199e312c05a80511c6d077e0ed8123032e331c5f2805b1d15065e0ed8029032d07662e38288833f352c6c18be919a2073c02d80b5033b04841128e36832f048c1278e2104f219143848680824f08841118cc481ef339c67a8bd919e632d40ed822900b602d40938e36815f001c2db827d000e09fc2e18113015e085c2da85b314e637542d980e9123502be00385570ac608dc13f85c30abe044c057895b03be127457a8b3109aa2d3459a8adf16ca03f4242875e815f170c003827f0b6e16fc2e080f7162e2cb458f8b3115a202bc18c8b290876108418389e9033607ac4a640f7800e09fc2d980f7166a13547418af481ef170c08985b50b6e03dc1ef87590f7e03f456f819b03d61dd207bc5b316e203dc578850f01fa07bc724874a82e30d1418941378e2a187a095c00f1566192207bc0f716e100de2d98036800f15440958007000a05f4558412b8256001c2a8800502fa2aea095c551000e04dc095817d049e00142d985b7158639e45664137800e001409b817d158504de003812b02fa093c00280af158a170c2e085b7155a0c6418387ba8257001c002817d156d047656e81a481ef13545e240ef8c12013a003c0070aa102ce1108e80813719fc740404b87aa10fa003c55f0aae16cc2db800700962cc4091812103b22e445a88b630d062c244ad84d5093a2e2c19f848501da2812025c09b1646049c095804b15fd026e091812103b22c24025c95b03bd001e02585630aae001c11d809b166203bc05980f717222d443418b0909aa089403481470052001455d85b50b66273c750841906f6027430d86f10c8e05c423b82d5173103de2b185570476047411080f6823b093c2db87a0816703bc04d85630aae001c11d855f0b6612740598b9116a22e2c3418b09090a13542f140b38aae026c2af849d01de2cc42b18007047616dc12780b316aa2c345da839f045226d2059c0ef01362cc400380b30b6a155c2b0827481ef088c58140ef81362cc42b18557000e08ec02580050b6a2adc5b18b6b169a2c145ba8229065603bc08e841906f603dc1678b6d00ae2b7a08ec5b51d3e2742077c55f0aae2d9424e85ab13bd026e2b18557000e08ec2e185c1015e03bc10b8b23164e2c6c57f8b290452026c29940ef800e16d42d980ef03be144c08e82bf0831047605785630aae08ec2e185b50b820c6408e8b911d422e4c12b8ae2823b16d42d985b7049e1e843df87c70f763a9c17b822916a903be05785630aae08ec2e185b50b8216cc5b18b6b169a2c1411487b10f52026e18c82f70f45001e04d8007166203bc09b809b000e2cc408e895b01de065c5c88ea10d0613541678b971672170c2da85bf0b6610ec5c9842114c9065e4ad8b31049e065c7548bb3059e2b820cbc95b1d4a3aba08ec0ef023a04de06785630aae08cc050411d8aae157c24e80ef0b6604745c88b5117161a0c24284d5105104761278a09049e155c2af849d0b8616d42df85b30b6e02cc20a8419071610fc173811d09aa28142fd8b5308ea2d7208ec5570abe12742da85b30b6e2d7c5d68bc708f627ec50282f7068627aa059c24f0b6616dc73c80b3178903be00285b50abe155c2d985b7156a2aec5618acd049e13544fe8ac912b612745538abc800f026c00285b3177a077c289895b000e03bc5584007857e001a077c0050b6a16dc5648ead1575001e067800681670f7c757409b809600142da8ab716d62d34014809b16ea0cac059895b08322d941bd82930b560af434b86c9030619242818b4481672c7c5b585b516e20f7c408409b800a2adc2d98bbd019e077c28982bf0145012e02581d703aa2d42025c52b16c500de71f850a800b047400285b704fa08b404d85b50906397c2fc827f006d0016059800516362c84002809b008a012c08e85b30b6e17e458f827d043a2dcc17c40b38136047400285630aae16dc13f827d046e2c5c08f8b2d12b6077c2fc409b81de026c2db8005042e16cc2fc8b1f039a06740cb8b210a1e07bc3b7409b823a02cc2db827d045a08740028b270bf22bfc05a809b164239bc19382fa813704742db827d043a001401285b504fe02bc58b8b29063e013c30186070e2a1c243178619026e026c20d84211c3d02ce05980ef80b6016408e800516022c5a059c0b3000a2c6c0ea8b1e816703bc0028b271636067c194831f165a02cc594419f800a047401285b7009e181c58f87090c8a11fc13e40ef823a001401285630aae16dc13f827d043a08dc58d8b1701de)))) (q (q (ReplayFast.packedGroup 6 0x10cc62d837918a60d8439b46b3828e1acc04d81ad18711b9e00c803c8dc7032c3704345868a14da370c6d119791b6e09286d9865a2f0a369c47b05751b4611280c31c72157a364c147013518ae31585aa88171afc20583e28237068408d8e7c8ce319c4688805f188203f4363c1ad039a39ac001809a8d7b13b40e346bb8036051459f46b383521aca338c04f188201540d681cd0ce2324c07f80191cd519c662086bb17c6004402a81ad039a0794338865e8d771aec69581871ab6035402a81ad039a0a0c04d80031cd603e40a08659011a022c1e4815d1aae16743c046bb80aa06b4359c14501351aa673e8e350abd1a0e14185ce84ef051410781a102ae068e31e8650809f013c10e81a304ee1a0a350c0ff0d0909de13b82868d3f179431c84248d17073c02a801b036e39aa13bc04f03461a2c6778c450462087434f8d69188a2f9410e82768d1303e407f8c9501921a2213bc01100aa073c091827700651a7e02a8cef1ad2048c0e78029000e033c3498d2f030e35d434d8d6d08f6039c15e83211ae635bc21881d903bd1a6e1678d6f0a3a07a432d80a30c8a0e5434ac2bd1ae51a4e02a81cf028606dc0b48e471c951a2e0d181cf009e08740a3868b185a06b411cc23903411a2e0a381cf04721a2a347caa501851a2e0d281a1049e06b4628427784ee17b2344cdf10d0f028c2ca823284eb05bc13a82468d0b019c14a46839b0633cc6b181d7049e051c0d282398ca22a940b442318462157411c467f9ada0a3c23d816f0cfb2b6c15b467b8a3a07a432f865b0c92191433a83211ae20b4c6b64675817e19ce2ce82468347013c10e8ce71a96351c6a4824f03ae31040d681a30ca639c4139467193ba00ca000c1d7000119be0148e2481cf00a407345e78056179a14ac1d7052912d62ec84b48cdb100c6f9466b880237d232ec1d514d919662ba8dd8806700940194035804a00d226ec5ad09b913662d684d889af16b426b43e38b5e0f8a230c56f08c105a60148168857300ac15c42b780560ada15ac02b05690aee01582ba82db00a40b6416b805205aa0b7c02902dd0276013809c8133009c04c42138ae6084a1b4c57106d10d9e2b8836686cb15c41b242538b62094a1f2c5af07c909662d8825884ab16c412a43638ae20d8a231c56f08c511762b7845c88bf15bc22f43298aea0ca232bc70f0e010536387814c8cab1c3c370464f8e1e1aea326c70f0db1178e38e85e28c4f1c7431345a38e12168a324c7090cdd18f6384863c8c271c2430946458e2a3a6a2d0c7150b411906344867a8c7f1a24335463b8d121962316c6890c5918e636986d08c6b1b4c363462b8da61af2312c6d30d65188636986a08c3f1b4c31542978df60a5a30dc6fb0dd9186637d86e28c2b1bec34f460d8df61b6a2d3c7270b4d182e39386e68c131a1c35446078d9219ca302c6c90c7d180e37886708bf71bc431a45f98e2e18ea2dec7250b79179639185bc8bc71c6c2de45e18e3216f22efc7210b79177638f85bc8a9b1c1c2a645ab8e0a15322d4c7030a99169e37e854c852f1a2c14b414d8c720532007c5e5001d168e2f0800e8b431774007456380b200be012802e84e7093c09181d704e5030e01480c28abf01a40138e4c8a17046428545518b5e38c2299c58b1c2513962ba85a888d715dc23544e38aea16821b9c57906e513862d984e287d716d41f543ed8b6a0fb21f4c5b507d111a62bb846888e315dc238446d8aee11b2237c57708dd0de62bc837886eb15e41ba43718af20dc21bbc57906ed137e2d984e0890316cc272443b8b66137a10cc57b0431086e2bd821a885f15d42d143ef8aea169a12ec5b704b9096e2db825a873f16d41f742f98b16380a157c57b1bc900160028ac28453001455c41d1800a2b2a04dc1cd0bbd013e027809b1a960a1c6b4814719ea360c0e78529193a314402a81ad003203fc59f419f81020d4454a409b809e0e7c21781d1033e026c6738c2d19de33840d68147034208a4157409b8246026c01482f917ca3114689805b002203f4060802f9c8600ba17cc1d1049e0be204dc1d11a8e2f8c6888c41049e016c07e8011035a026a0cfc1d10a52067c64a8cef1a8e2f94091805b014202ac24085ed044209de38a867d04ed067e29481d1033e31d46738bd9185a004c0a3805b035a10ec0d0419f8a520744091824f033e0be60a382f9034914ae5e880ff1799067e6208c93035a019c07f81a3033e03c2294c0c90141142e03380fb01e1141637d86568a07016c255c0251c75127612b81328907016c240447f828e00a401985ed0e2a19043268e2104e2069221dc0290d2910be6798d491ac60f7e0ed83c3828e02ce12781a50c9e1c5c33f812301650e7e02780f7050d0af6191832d05790ca61e18328867f35b41648d6a865316342d042fb85f603f407d8c0e85f730dc07f8c848003093c0d286550d92180414a800100790abe0e882ae85f3194438486450052074457542af80be07920cbc221032d0a56091824f042f085c07842798bb60a2212bc6350c621bc438b86530c422e12114c65d0c9d03de06780a081372c440d1404f81ee013c6a58d831ad233440a381cf005231440d681a11ca21942027c04f19e635246b18ccf0246093c0ed81470452026a027c1d1052a095c6778cc7188a048c034822900aa010469782290246) (q (ReplayFast.packedGroup 6 0x6e600880fd0ac5034e6898cef0232017c0e7826d188a03f4099868b0c6618dc6978aa50c92398413a8cef1a26017c0e7865b0d76331c08c80fd026618cc309863103c6388c014862f0c8a18dc73081e903ca06e430b80fd0196034c64a8d7100ce0064338803f010219dc19a83610c2a0c32129c48304a5196e08c805f1cae18bc09980fd1889010601680410c0301546224041809e140c0168cef039e01045f2819d198e31140088e7d0bde078c308865b009a04946b9866d01a203246b88c9500ce03fc03f8081007a08041078361034e34bc6b5860102c919b65f280111cfa17b47238e41039e0674663861702d20034051837b072a0ad46b6465b97ca004473e85ef0c22078c2f68137039e0674663802904da191432d80d1019235c464a806701fe03cc078807f010200fc1a78261040e0d8412986770cf2185431a830d06460f8a32dc029039e2f940088e7d0bda1914723819d198e185c0b780a30cb635cc191832d1ade1c1c6b6465b88e60e546b68321065e11ec6b78d771aea149e29385108c2f0874050455f87ee077a280c2970b510fbe22984e08083013c281802d19de073c6228041009a04940908d73198e033c1f78529043a08bc051869306f60e546978d6d030e03bc0b78adb05750fbe06781cf192a14040c38d7501ee087411780ef02de191c72386030cb607a428e86751ade046e1728d70808300b4622850319de013c1368041019e0354663811b19290106016804f0a0633bc0e7804105ca0b3c1738d711ada35d42ce847b0abe331c07b822f07de22b445484550931157e112855f1c7205ba020c02d188a013c2818cef039e35bc30b80410a52087411780a30d2634bc0c380ef01ce0c8439f82bf1ad903be6ba847b1ada0b4c6b883ef0b3a1d12020c1cf0052331c03482250abe010430e8de71a5e389c077818702de0c846ba84730e821cc46b6851d0582165411b87430ace139c27046179ade311467781cf005209b464a811b198e14040c38d750dda19ea280ccef188a325407f868b1a5d046e00c80ff00ce2d9c5b481cf044a157c02086170c3a34bc0f186111c46389c0c3803d00fe020407980f102d205bc6ba81b9040e0d3c129814b08f2046a016c503028e19b46168503039e00a4016805f0232140405580c50162316c61080a10146396410e838d18ba030c3648c568a03017c08c81cf00521c145e68e990bda17d472385010c891c163808119025a1c14384c0f905f6032c373470580be073c0148e3d026618cc31b8aa50a03398441881e908e61454280851118c11bee05080a31cb208741c68bf301861b245f646e78142022c10e82010db71bec061447d8a3a0c8423e46bb844a157a359c1b10d7519c6033850b00fe07dc129450399ce19c46a34483904e17820cfc47b0cb9046e320854c8137171414640999cc207a2016c671028e073404c805b005a30dc0d68011034219444ee87031cf900b604c805b0ce2051c0e6802d013602ac0648701035a004408d409b80b6051c01481cd0dce026c06380b518b63084294821d01463964061838d18ba389c36d8c568137051c373805b0e021acc294402d8132016c0168671028e00a40e6809b0156140c0d581ad15ce2ba4607870100ce004c24185ed0bde27747238aab0b4218440b48831034a1134113821f0e0a31640cf82b118ae1c1e16681908e0b11340338ae915ce0734382819f968e03940cf470588e60ac41918c5718ba0e5416045038156140a04dc0990ce2051c3738c0f013608740618e270bea1c14241409b8ce2051c04c86e70e0a026a373c05b0dcd1c1605e8c0e813719c402d8147013606b405087008e0702ac01480c7016a347c65e80a10146396410e838d1a42030c68d86fd824a1b2671386d88d6708740618e270bea3a62300c4650321140e0a381cd0a06068204cc671028e02643008c370cdb06b402a809a8c030734300804900c601545e68c5905b6314c1738c5f059e19b462b864b08f60a3c34c82b68c03051c30086e71799180605581cd0d66061c38186fd05b60b9416786c9035a317c6298c5b18ae19b414780b908f6192c61086990c02028a381c1cd0d9206b462f851d1d0e19b60a381690cda089461046fd828e3164373c1ad01351b8e147847b0cfa20c2300c37b057110ce0148121044a02e40618d1f1c4e0b4c5e183211a35026633881cd01320124031805518b230dc5e682e70e02317c33682db0c96314c167869918ae11ec14782b6856713b40e240998ce2051c0e68099186e2f7c0d681a10ca23994552860102d2087415986e30da2028465e42b3986e0bec3738c848133051c01481cd08662f340d6865d034211cc3288e651cd22a943008169043a1bf42948bd3024201a404c8bc306f60acc1608bec8dfb2f3429586e717a110ce0e6843301aa1acc0c386fd035a1c0462f85290cda08743238e470c06196c0f4851d048e31642ce82e518b51bf639686bd0e811bee3238603048910ce0e686b30dfa1bec0c386c9035a1c0462f84331d0e19b2378c3470a6d19b60a386f088671454219851d18b2045433683488dfb033c38081ad0df91c063688c208dfb051c0e681a11cca18043688c6b1842006407f803c8df7051c0e68141030e026c0d68c5f0da2308421981e90cbe2a94378c1690ddb087407b4433981e147462c82e505b6) (ReplayFast.packedGroup 6 0x39f42f68e47067d01ae2fb8609068100fe000802f03aa051c014806b01a6048c15c8b8d171e31440088e7d0bda17bc7238aab03c618440618831034a068410e858704a2039407581b10a5200fc2d08d3b193a0c0c226808106ba0d4414d85a91b320a5c155847b08ca368a0d9c2850b9d034e017800101a601aa0abc4eb09c1034e069819718a206e468b40d383aa051c0148197171a2e3c62880111cfa17b42f781371c8e19140f18611018620c410e8587043e14a464e806701fe1684079803f01021134158835505361402035c1d5028e01ac668824f034a19444ee8e7d00223082035c1d503390006017801d0002034c5ec806b196a07540c181eb19c630b40d8804f0e5a032c63a40f584fe3382035cc2d044a01aa069c0f504fe2f7c5e680fd023207540698133049218cc55281359482030a07ac1d5026a09fc0ab87090d66060c687811901ea343a0abc27f03aa055c35981b28473114c23441b383061b44660415781fa1b8209ac70104fe30dc08c870901eb00e4050821d01e90006017801d000233d40268bd881eb04cc347863280d701ac0ea8147036208e2035c18319c501360ea8147185a060c67181b10939000601781d5028e00a400e804d0a560ae40ab8277157e2b045f48bdf049e0a540008257034a01ac0d981350ca629647298e4f0bc2102c07a427783aa1acc28181d50d66060c13b8d0e82af07540a380f901fa0bec5ef8d17049e06943288e690c7a025c65e80cb0306022c6878201003606c40ab452b83aa051c06a852b17d2093c35085fb034914ae0ea86b30a0607540a3824f034a194455281270abe03da06ac1d5028e03e407f80d517d214ac19ac24f034a0cd432940d587be327406a86d10dce3342093c127018517ee3298bd1066b39c419a455f843a030a281c1831a75013601781d5028e013224ec1a10ca22a9419fc22101850ae609181191a2d01360598c50805f0074673804d17c6310415c849d1a22046419f8051002200ba24ec01d04fe0ae223ec051002239f219fc0fd04fe344215cc04d17c6310402880111a8e339c6a5833f057217b473e433f99ce351c0268be3188201440088e7d01fa344407f8c931a9617b46f5833584e6087429481268573093c0eb813715560ae400481a48573093c09180f084ef075c12780d282b309fc6a5404d803a351c0268d111882014c67380fd0232060c6958189028a006c0d88d5b007a17f42ff863d0bf6056409a845b1a9e0b7c16d8d550846355a0d1c1450342068c0ac42758a22143c113c45509c1039e1dc83571c29038e211833a81a7046424e407f851e0ad2026c01d04fe0132027c01901cd01366a38ce7003a352c620802d030634aa016c123049e075c0a2801b036206943288a590c7a06240ac8d5b08b6353c16482db1aa2355401580570642393a00ec02d1a9233cc6b1802903aa0074055804d17ce030406380b5017a34546c58ccf193614a4625821d1cb2028c02880c31b1a0e3471381250db2361a026cd49009a012413a8d62809b02ac6a48d63028e0754625804d1a2a046406280b11b16333c72c80a31b1a0ba41c68d8f1b0e11ec196866e809b35240ea80ab00520134667804f00fe361c07b80a3043a0dec061864b1c4e1a645e182bb01c611ec0c38d8e80ff02ac0ea802905a6362c05f8c9b0a52087405180c3072a389c6c681251785013e0ea804f1b120b9c1678d8f1b0e11ec418864b01461a6403f404f809e028a026c1d50052048405c82251b16030c17282d31c4e362472a8d86803b00b46798d49003a2f9c0268d15023206e4625404d9ac601340288c4a809b1b44667814703aa00a45bf8b7d1d3217b42f78e4703c618440618831043a089c10f85291936019c00985a1089a312c07f86b3010200fc69a835d06a20c0c14d85a91b0a0a5c155847b08ca363a00ec02d009a34546a48d63003a012403080d2803b35246798d150232312c07e81d50d6634d40c38d8f003a361c23d8e451061007616782d3059236246c58d8508460c2c00e8135007e078c318404d805a358c6a4804d009209d6625805701a7362416d80d31b09039e0d8827681a7075417382cf1b1e1b8c6c3404d805a358c6a48cf30da2333c0678c4b01a601340928d8d01c6061c6c780f7043a030c325869901460dec1ca86d31b0d038e6a4814703aa00a469a818d003606c435982d505c206840718d871b0a3994147800e81a7033c0a381d5005203dc10e80c30c86192c7138a590d322f0c0d081b11a6a061c6c780a300ff0dec0278d8905b60b3c6c28d87051e11ec15c404f86420c8c6c383951b19010600f820f00fd00b62818029039e00b467780410156013c5f2805b018e02d46b88cc7188a028c72c8011071a35cc6b681250cc1013e0558cef039e013c689805f023203140588d71198e028c0508e59071a08746b98d6d065a039c23d82e91ae9013e3008cef039e3114027804d0242331c37686931a5e061c6ba827501a635ba13ac2db059e19fc6b540d3839e14740f4865f0cc62a94304816f067a11ec185833e809f311405581cf0052013c66386ed0d2634bc0c38d7501a61a6c6b640d396d611ec0738321057a35bc6b984310282157c6e7404f839e00a405c8d7105be0ba46b58d7505ca0b4c6b78d6d061611f2020c503005a33bc02780411a2604640698be5188a))) (q (ReplayFast.packedGroup 6 0xbe01481db024638a2016c02900d2089405c8d7105be0b4c6b58d6d08f60a3c095816c803f02ac15e83211ae635b41698d71017201246634009830634bc03380bf003e083c6b882df1ad6060c69781891aea0b4c22d80091ad9003e00e800f005a00bc02c8051186e30b41ef8040805f00bc016803d007e2f7c0298bcc807f00b40078001003a060c0c482cf05ca011c02980c518b500f601780ef005900be016802f17b200f4616805719fd00be007801d04fe011401f402d800200b4017804d01823382026c02f005a003c00081d501821c0a017c02d001e000400e802f03aa00a4055827f19ea30b406380b5044200446808cb50186389c72c80a31a0611fc1c68bc3065a33ea017c01d005a003c000802f03aa051c01480ab04fe0cd406380b51b3e334429480a31cb208741c68da101861bf46cd402f84fe07541e180bd193900b600781d500520004055802d005e2f645ef8119018a02c45f886fb17a501261ca80a2805f003c000801d005e012467082e5018a3402024c18303aa062416782e5008e031402680fd18b5011e61b8d0f1a46346c0d8819e805f007400781d5028e00040558189005e338467f8d05018a02c46808cb505a633ec72c847b0642340c08f866e805f007400080ab001e011c0c1802f00920674050404d98b61acc69f404983aa012402680b118421acc660404d809202c407e8c208093075468e8433197900be0c4818303aa051c059802e808f011c67080bb18e9011e0c181d505f6011c3598c910176343a023cc0f017630da016c00f03aa051c000801d005a011c026803d801e007416d82e7030607540228c2d19c633dc682801b036200f2023c04717b209fc01f4047808e31d417280bf1a0100b600e800f03aa051c0168049009b01345ec403f83aa00fa026c27f066a2fa2024c00f03aa00740c181890092338c6828c2d003606c40d1865d08b611ec67b82c919f5012600e800f008b06240c1819704fe00be0ea8c511a76368c00d81b10346197422d847b1b320b246cd402d803a003c0a38029000202ac016804517b22f4405f8bf1005e03e413f8080805f08ec5f9827f024a0c8c0178be8808b007400781d50306011463a8ce3009e30b2022c01d0306011400740478306011613f81d501a900b60ea8bef1942060c69e804f18b1003e000800f17c600b40608d10805b003c5f1802d00a23102016c0010156003c5f180c71aae02d4662801d1cb23564051838d1aa20cb4673812506f600940ac81d7005e3aac00686990569003e000800f005a34440308d5505ca03146ab400f803a000405581831a560514673800f005a344408c80c50162355c66282d305ca35446aa802b064200bc6a580a1014608ac1dc8def011d00be0eb824f023900b600e81831a56339c620802d02b1003e00e8001030634ac6498ce700ce05140c18d2b003e062410780bf1ab6355c16f82d31a9e354422d802b00130a3c0ad8605001d00060008009005e2f940288c44805f00240008049008e00bc00e8c4500ae35bc0c182db059e0b9c6978d6b1ada35d40a1847b051e19f40b54009800200240288c2d000200240288059008e00bc00e8c370786010613f8c5080130004017801d00122f640268cf5185a014c07a403d88b6068a004c001005e00740048041008a09fc01e80cb0142060c0cec22b1bde05be0458127811e03ae200811280830104022cbcd00a609fc5ef4041828e0114023802904fe0bec0758067042e16c4128824d0306049c0298ae71872007c020860f026e391c2d080f3018620c41aa8587089a2a52093cc37009e343a077c0ef00a6018462c40ef986e015c68e403d8e02014c3704009801200bc0a38001008e007401e8049008e03bc68b80611b3a062416d8da3059e36643718d9a81df051c02380b28013002400e802f028e0004023803d008e060c0c480ef18a234ec6d18057003606c40d18d9d08b60b6c6cc40ef828e093c0d28651154a049c061821d0a5103ae6428053181d00260178147003a000402380090102060c06ac3c3193a31440278d3a81032fa43428bd0801302040a380b30011020606a819718a100fe0a3803d81662fa2004cc9d01f6345a000c001003a00fc0048cef188a09fc6898013823206e2004c03f000233bc017801d1ad2076c11080eb1a5e00240c28d74801335a40ed822101d634bc0ce8cc702462d9c0f08013192a31140088e7d0bda17bc09b8e4703c605a40048081007a03c4079824b1b85020607e8d130d1214a2009c1db044203ac0918b6716d2078403380131cfa17b42f781371c8e078c308816902de052c0a48479188a03fc07880f3007a0204125834f037618ec2a640eb828639fc7198168807f0004017801d007e2f946778c4501d6331c0c18d2f0286062413f8d13023203f409986330c262a940208c950196028410e822f01de05b2075c1831a5e050c0c48d75044a1aec30e8e270c0e05b423d8d6d05a619cc6b8409783f637ba01fc00117ca0074000802f19de35a401f82210246076c014814302d2389c5e1822103b6050c0b486471bce025c6638603048a091c0c4820f1aea32542ce80cb1ae2396434a404180ce010201fc1831a5d0006017800101d600fa09ac48304a903ae0a381d5095606941248e990bda391c09a40d38cce084a01fc001007e00bc67a8c2d0022) (q (ReplayFast.packedGroup 6 0xec42d4c34f06c916861b2834f0f51157e1f98078889b11342af872f00f61cda2afc07500e61e32226c72b0e9a01dc3aa43c7869a0e9c1b243858b1202541d38075070a37fc1b24359888a066c17b84dc84df18fc35a4127824e043a03cc35907d9006600c80a1015209bc03c83c7107909be2ea883c80f302a400c8078849b177c2f4851e838316c412c8b1d0905055e27981c6826b1be42ef407984ee20f200cc24d0f9a006403c876903821134137826d026a055a137c76904ca09ba281c5df0c1a1172137c26d0b9a15b42d8827509be04d441b826f0b7a190412c819b0f09113600c807904da07c40ec4157815203a40ab443d984e33740808c7087170c1c3ed4157902210f40ab835b07160e7a21ec00f07e600bc40e41c1803217340e0406780ce136203cc24d00f21da21f7c27509bd094e2d8826304a501e600c87cd04fa01e21b0c0e9101507060f581c680f301e409ac5c70a0501e62e685c7026a09942b685b1014202a403c812d027e09bc2f285bd0c72190412a80e9038209c611f879e83831eac3d4835b073e0fcc2038501084d04d614582890a52086410d826f0ace13840eb815d029e0784132856d0b6207c40c285df0b7a1834282864104aa04d43be877f0ef21114253845e826b099409a81c11066207c07f84a7193d04d62b685b104a501e609a807884df07cc0fc81f704321e1a00cc0a100320f140544019803202a42a6881082af093c62380ff192d04d621e8c8301fe30d200cc3ef0142006409f81b880f3113466f401981520fbc0cf824d0f9a028405585a101ee1da407480190f4a140463c8c2f17b601ec03c8051048a39f430385f4803302a40cf876901d2099409685b100321f9c2af82190436159c09a821b029e15b42ce81d7102617946f1861f06c2041209acc2f19e205743bb819b0076205c0ab87d4803307e407482650ada16c409a80f70152067c05080ab04de09c400c802f875e1fca00ccc791a0230bc5ed8221003200940288e7d19d217b40ba802f0c8a342c193849119f916861f781b90141157e11f879287df09f41f7454f8c8209521f7c5030b8a0fba281c52905150fbe1f785db10390fbe05080a9049a1f341f780870a9a140c408454d86b60fb2281c76901d217643f98275075e137c6858d0119e2135441b43ef8f3e02a4126809106ae0fb41b8806d0f9a0fbc24ec23f0f510fbe2b6823f03ee09842d8874f01d20a8c3d185e50bba187c6fe8109042600ec0a781c90ed9093628183ef0ada028424e80a91bbe1f342d88139005a04ec087811300da020c1fb824d0f4a1e1c3d587a9069e0984295c3af018909362b685b103f2160c11f878d0f161e4c3c8834f075e0d9435586250b4e093422084e10f3109362d882f71ae2340412685e48a471f541d787ce8a0717340898529022914063d283af0f5504ee1fe813b02250fbe05087cd0272028424e80a91bbe16c40878113010617342e385c30b96100c1fe82770fbe206c3da87f10f3a07e42b8826107de0a3413681e103d607c43c08839066e178c12986f5106a148c27e84de895717ac1b244a98272043a24ec0cd01a2043a23fc1eb051911e61d7834f018b03142ee4285850a0d8a232c56d0b3e1c2c22dc6d70bc6150422f444d98e60404614443d81f603f460442538336094a21bcdbf07521024219c6c10d9a109a216c44508c10ab61838305181502de60980b717f5068631c85e4804f009c1564145839a05140d481a088170cbc23a82b687df0a2c08685ce87d309ec0ff825a87bf0f5421c43c387b213921bac26712950d56221845e86a30d341d18364867f021c10c433587f200f2196c3f906e10cae152846885bb38141b242db86e20b4e2b28468859f0d641b842c98baa173a15ec4e70b9d0aee22e82b98c9a1baa158c5d10b9d0a5e2778536852b177c2f48524850b18942f242778b1a169212bc1fd04bd094635686d708ba151c1b1424b898211a2123c1fd043108ae2298512843f07ec0b642178bb207c429741e3854e0d5c1ba41db854e0de20ebc161043506e601c80e08347177c30d84dc833f0d5c1b9419d89e207c41a2419787920dc20b6c595013e08d20adc5db02b315ec2e7412b8bb604f4145411d87ea0fa208dc3f707d103d6366842481df165404f83bd073503561538df6819700e417a40c58d5e0d9205ec5d903e20a32059c62d0b7902060ae809680cf182c2f0405986b20fa2027c54f0b9d01361e484348093114c2354047955e167a022c1f704b1010638686ea807f07ac144403d8bb6173a017c32b0c8900b6201811280530fd41f64023856e10b4019401f80b600ca00ec4550a1d006e1ea843d0b8e10da007c35b07e2103c1f4400989d20fba000c01d0002003c6a3800917ca02ac06380b51ae2331c0518e5906f60e346b98d6d065a31140088051006617b472082bb056a11ec1478d7505ba35aa004c0ab030634bc0a180091a2603140588d71198e39640c48d731aea0b7c16982bd1ad635b4011845b08f60a3c15b86910d2e17e4713815b047a05b2004c01b1ade002402b8c448037060c697814305b635ac00d82e505ce0b3c6b88d751ada02e42ce845b08f6331c25485290dca0874723816c8037325405f811a8013060c6978143005233bc6b78009192a31140c4801b1aea007c0168cc70a520874017827f1ad1) (ReplayFast.packedGroup 6 0xdec08381098baa036a083c55b082e0e7a072c1a1084d036e268842e80530f0413b40018f7200642f787850052041c00085790abe042406d80e5066a200a072c1f904c615b42d880e90b7a070432080e504aa06b40d88221044632c465781771965036e3c280290032041c00081090abe15b411f8241032a200c3c880db0e7106562e281f904c616c407485bd038219040728255036209b41108223051232c40bb8cae821300643ad823f04821d3439580db879604fc04380da804f04fc14640018f0a00a400c81070ed200040cd81f904c615b412981c1103a088c60e80fd01fe32ec634813f011900063c28029003217bc08380010ed2009c40b823f0f2615ec08487d509d6137c27085cf08aa176428841098fce205c0048813060600ec14e81bd0556307c2738225103230fc2538175097e3152013c7f3106e1e140148019020e00043b4858304c615b42d88009021206f427385e30e16009c3ee87d7094e167c1d083b30c261cd2013c56d04c616c42de86410c5a002408482ab0bb6006401d80e501d2009c1f6827d0ad20a2c096813f0216023410c860481cb07e460d822304a9009e01d82630ada16c42f1870b0bca18840048019101a201414e85f71886307c1878c5318560ecc1d2819500d20c7c19c80e5004d06f60fc858304c615b42d884e10aca110422a83ed0c6e05d401d84830b5504262758318800307e400c87850052041c2b6810907e20fec000819b037a1d643a982f70436331a0dec1f90ada066c13185b104a616f40e0826d0c7606f42fe40018f0a00a400c810702120fec1f885cd03f2160c131856d0b620d841ae800086c31d543ac8761069e17ea000c1f904c615b42d880010fb60d8401d8c1b0b7a088c2a740018b0615b400484e1088211540ba80010c6e00ec2ee8a950b5619341f087e5101a2014253863d853a117231bc7cf152a0d3c3e945ab9836089461241098b9a07e42c182630ada16c43ad87e702120fd4401834f01d216ac40b85fb89c2110454a45ab83f2098c2fd41098fce1d6c0fc82630ada16c400c87d5007608fc3c98109102e066c60e821b8446094a084c5cd001213841ae88130ace206414e8def094e053c6f141078bd61eac10d81090bd6041c3d545a18c4a0d8a23cc6250b55086e2f58401022604e4083c2410e7500a63c280190052041c10d84790b4218c620085cb8272044a2d0c0290ed111e623c82410e5511e620081150112090411f872e8437006408387690836042423c85cb075e04b431886250c72109c2038241047e1cbc2d0811507d601b410d45a188060fdc08687350e72075c1a7873d053a0d8a23cc41b0212098c2b685b10226043c1fb806d0bca172c31283af0482086e1b2834f0e71042609c8113021e0fdc0368083047e11e2083c41b04c615b42d8874f020e14043d285e50c4a18e408487310272044c08783f700da1682084c21b025a044c08783f70211086e2158427080e086c20183f70f461ea41a785c306c60c2c18280ad1841086e08a83eb021301b42e187a8820f1004089811502720224398810584861e1a014c78504c615b42d88019043600a43d285bd0bc2157c31686bf0f5203a42a887a706ae041c08480f908361cc40a08131020a02b4656410986ae0ef4617803b1c2a1e8a083c3a1076a1cc470a87a300760424083806d025a036a014c21b00521fca2fbc5830bed18762af88108053157c241855f102200643c2821b0052098c2b685b10bc21afc2a888010abe090420d801906ae10543a483bd0736376c2c8833f89c212042738510805315b419f81f90b0600a42af883704c607e40cd81c1090703a4408402984c616c42de863b0bc21fb40cd844504a607042d3826d01d20d2c3f2802907da1f3c0dec1d9007607840de433f83f2106c2b6823f04820cfc30e863709061fb231bc241047e18dc3cc8741010e075a31bc1f9083615b4241c19b0906094c2ce82230992333230ec2630fd2207c2af819b100a03a40e0433f80121fa439e8795067e021c2b4856709c217341e7837284371e141d786310c4a006410d861d0a7e160c2c085ff06ca0d8c3d3807505321cc401c84bf078a0afc178461d8c3a2092241c2630b62120c31b461d875e098c2b685b10bc61c2c2fbc59f094e20ec1aec5d903e209f4144421b875e18c4312835d01f2002410d820100f602441b2834b047e1ec42fb819b0052301401d87a2843713241d786310c4a098c2b685b10b7a190410d878703ae05840368def06d2159c14c846c8437002407c841b04c615b412086370f321d0430e81610b8a17346f7821b0ad20fb41b0463783f203e4131819b04a609641118c1d199203f407f8cbb18d2035c0a0461d801211643cc861d02c218ce2b38dee8c63098c2b685b10bc91876270881f0f320584235421b83f20954136861d0442088c144828b01ae32c40bb821a8c3b088c65b4613827e184601c80de86330d0c18c460f8c1a19a2304c1ef02ad181e1fc83b7033d1816226855f0e7201cc3c8460198fe03f460045ff8b0615fc3d745fd8ea603a43e945fb833607022fcc44508bd10f621e85f901fa03fc64045f9887a301407d8c328bef1d3c3d287a90f621e1c074807b033631c22f7c27d000d0d861b087608bd70ff409e81128b971cdc12087a488f3098c2d8856d0f261e3423c87908b87))))) (q (q (q (ReplayFast.packedGroup 6 0xfa424e411794de16b45518aad07d215cc2cb82010802290419b81a1025a045c0428ab18486198a556ca151bbe2a9e121887e954715cc20483531b9608fc1f489be94df10041d083a9076a0dc41bc8357010a2252329c2a70ca6090c4574809879a1882329c401010a0f3c1bc44af810a202224ac59302e611442598494885f0a9c53f896304ce16b45338573080216dc5378a8514fa2a0c5368a190bbe0bdc30d835d14f612bc2c586530b8a10ba53ec4ef056129be53f896304ce16b4533857314ca2a0c5368a190bbe0bdc30d835d14f608fc3a189d894db100427a831a8ceb09ec33a4a6b8f6211a21ddc35707760dc2532c4010aee13bc24d470189ea1c0252cc57709ea23e2520c9e5154229841208ddf116528d611f89d893d30f444f44a1b8b5e29ca25dc4bb04ed23b62d788ec941300ec56c4a0782aa378a502c3cd153d27f6361864f0d1927ee133896893f3193c36149e9810a0de24c4c26702aa26224e9cdfd0a92084a4e7c26712dd26d60fa89e6933f09a413388be932f37142cf40478ada011a4c4c5dd126337f43268213126211824adc23f137d19e61a38678895b13bc22884ad08d125362bf8a1c926f16442b54931853201b41bb45a18b421b72404c139022d132e2658808921f08fc4ed490580da084a47cc5b71b9923b61a78284917308fc49b48ad853a09423a1c27b02e61d0a454c23f1275219e1338866840f081c54a48a79276257404a885c910300ec085486782aa1c7a418c07510d90da61b486dc901307c4298480387b218822c3c1f50b0e169a3f2c27b0f9f17640f882888f6b130c29b47b18ace097a3d7c593046d0a162b882848f57163c21740db8b1e036a296c591057e0e5a25bc4b70a591e9e11f89c88f4b193422f849f03911e8609f84388f0f15c40aa871f0426152c2ce83648edb0ccc29b475384ce08fc45c474f847e0fa44f147438b2619d239ec60f04251ce6251841086d318941b4473598fa322407e8c188e671144256846a8e6308fc4f1472f847e2382396c269122d1cae2e884cb1bad1c9e03d80c48e4b0a7432047238b22124a390c3a5121d1c7e2d684450e0b378422f404186ba0104382471d8b02160c4e6471b90da09044bd47198486229238bcdf90b3d03d636080f48e2b023c08a470f869a195a379c60b0de51c261b387078c4a1b72382c4a508211c0e2b28559072d1c0615282548dfb1abc10683648df702cc08546f98886128428146f182be11c2329c4af0ca51bb60f5815f03951bae25782768dcf01ec03b884c856315d415846e58152037a022c26100890b262ba82c88dc713fc52146e18b3e16044d046d98ada15c44cd46d388a212c423546d184c209a447646cb94fa08fc4e941a38b5a068a364c26104d223e2363c8db04ca262215cc2b908bd1aee385859e8d6f07ac0e546b3897e125a350c3a911011a7e2c1897a8d370ebc1d1899e8d2b16b44d7469380aa1b1a348c2651c1d0f862bc83e08d1f175c378434589e20d120cbc3f9032d01661f980588d1712841aa46598ba61962344c5b10f9917be2db85ee8d0b1214006467f899e14c233dc56904bd19e62e685c5009919de19b8424837f05540df467583fe08ca1e3c077078d19ce1dc837088a70dc42ad84e284b7114c274846a82d707f412d400d801a05aa338c91104ca27e2337c29d085919b6134826b126119a62c285811535199e1aa845f088a286a1c8c3910831198e43c886d047e22d2330c25f04f919761d383ab075a28d22fdc4850bf5196e1a7836283430684215465388a211a20a5c14302d102be0ea8830800b02bc0024149829605242d3464788a211aa24dc5d90905125e24d8559092d0bf614982fc80470554231400d801a000c01146438b1a0722320c34d06c518de24c801d0935188626884e48c3b11dc6af8d5308ea358223bc61d1b5611dc6d6461d88f612146de46138b1e07222fec5fd0d19181622884988bfb1adc36545e780ee0d420b5c5e702d517ee0ee816a80d30484034809c8a6b032405145318a62171429a45f78c361b122d5c5ab0bee211c03b89048bef01cc03d88848b57219c46b8075132d153e428803b10850c6601d826b0631120e2db85ce882315fc2cf43e186ae0f4e2ca856a87830b041784385888a11721afc54706be1182187c26b061d0d862e6811284ab114412a430f8076177c30a830e8577111415d84d686bb13fc22584d6867313e40e34319821638141b3428b810612a213bc58b03931754217416389ee058c0e4422183d605740e141bd8baa0f442d240298072064a000c0010f99006609f828a80031ee400c80010f0a17ac3b485db037a00a407483d30b4a09dc13e8221033620da110cce5044233b213bc5590b160cfa014c5db0c3a20441f8802907d60fb440087f3080e0d2c2ad83850b4a0f5c3a4426d80ea0f1a12ac4b108d1088e2c3844b1529006600c8001800220f210dc3f70225036e265842e8033175400c80da820f110c2b78a9481b7036c2c688008033041c00c840703f207061fb83ea8033041c3dc837b0baa06f400c827d082e0a2c09c81c0837b05d40de858b085d07060e0821b049e1d2404a8cca820f0dec3dc8019020e1044084858b02ea07e40e0881101d21da210dccd3044a35320fcc811081220720e0ccb9044a33aa0dec4bd02e9065619b869e820f) (q (ReplayFast.packedGroup 6 0x10042b7844504060d4c4b48aa2841329cc2228208886708f444b43738f6215bc2f183730d7229cc216ca5d13c6170c4574211880208421b9c4450ade17542f185df0bba1ae4306820904060d4c204842d06e624ec43c8867093e114a216c68d127627940aa868b0a66277a101c95d04062732104c95f13a2080e0aa81f50f4a156c498414d87d209243d8856f01f217842ee86bf0d5e05345398a5d148a154420485e7078505362b785e10d7e178c35c85dd01f211141018209029a02ac09c83bb069e25d46e583c3005a28521e1c5dd0d5e178c36683a306a20394212850b0232018473b43bb94562724158c35306e5053635782b1069e053444a887906e707d42c48656856328ac4e483bb1119080e222856f0bba1abc1018209081225744e78866841329344e88a2d03ea162438742038406102444a814d1455080e5268a2d0bce225a088c56f01e20fa412b8695134226bc19589a314de0d4c2f185dd1b961ae435789910b46100c09c87b7022103c6703807901e2095c4b28267135503c61f4832b136a095c10185bb0b72256c22280f10412099c4ae895112760d4c17b81f50b1238046df4209888a2684499899105ee36fc36186c50c9a186c26e81af085a19bc14c86eb133903c64fd85bb0b7203c4133895d127621741a981f50b1218ac34640f1934226441a982f701e2168a101c25712b6100c19589b504ae104c4fd8203041208460de855b06e5082610183e9014e229c1048267127608f442e4209934221b41d583cd19a9080e2db840305621bcc22285bb0b720fa44fe813904060f0c1338209042211e21e1c933035e10cc25e83c28407175414683e9040606141e14203840626844ce83a307b23502101c5bb0b72099c106820308f325744ac893b06a20d4c2c4847893fb100c38a48a7914e099c4d0897b012a21b24fdc40914de099c4ae49b58656095c4da49f987461c924f4c4030561273e24f83c2936b257c13389a292b727ec4d746f39362099c4b64433926626b425084ff03561bcc3d343d1875610cc6df40db8ba2036a15cc337034106d60a78dee8357111429081ab036a0ae43d34373810a0f441b947b780da02141a8899c856313c415847a7888a1362391c3f707d917de2fb84d686cf0d9c38383848cb715bc38f45fd853a196c3838462873710541cd45a3934221b44bd8a6f0d1901e603c83e783820fdc2a68416865317f421240f193f236fa03cc07907ce095c4d7407980f20f9c19489a280f301e41f38329135101e603c8a590baa03c203cc07901e303c4194c1fd1c3101e61f38079098a17541f483c30652095c537899d069e26444d0897b10da0bdc2d1467b82c211b231ac6af0c6a0d921f2c6bf07c918d603682188b4727f46df43e784020f9c2d181c90aba097a2e1c35308121a322d1c4c507cd113e27a82a514d50c4e1528312881b0ebc07243e781e20cae1fb825f0ad20fb214fc5ad0bc50a6e19984070849092e2288a7c81e303c43cf4199857e1144258850f0e450546277824a829b01dc2e140f1865603c453b89cf13d205340cc8a9f07420d3c2b98a8507460fa45118dcb136a101c531815113cd06660a6857313d21794312834f06ca01dc31a8a9f150a097c0f981ff14460bdc6e58dbf080e298c4f388b5078a0546111867b1535053603c8a4a81e3290419587a701e2099c1f488a881e303c4538414988a211b2078c3af069e16bc2b980f904920fa42f285e10bba08fc476895b0c4a18d414f829b06ca01dc03883e704be07cc43c893b0f6e278c17b8dcb1b7e101c20689cd01e20f14311867b0b4617fc0a8844f033205240a643e7869e0f9c4f14a7d857e1c8a33dc2bf0b2219ec1cb4a7187d228d250dc59314351cce277873294370afc24c47a780f20fa43d34975869e0f92428c53f05091ec62d68a1a865713d43d884c9065514a651b83b51119124e34f859e873314a41cc44219b6a349c2108db8885f08fc4284079854e01e21ddc3530d190dde22584ff09b1045e2c1858112e901e62008079022d0b4e2878492822f045c0fe80890431045e1bb8401022e0e841b88565098a10bc2e28468822f0ddc2008117093e0f3421783710b8a0b4a08bc11708020ddc1dd89a914de10541e684c51b7129be4d1840913410dde08b8377010a02244d9825f14db07fc38d4377880219ec1bb4115880204524f4c5af0b5a29c2339c5e10d7e0f9a08bc40100f2045a329c357080219ca229c3d11bad10be1e684c508a5045e21782a7022e29b43298a770dd6225c1f4823d13a11bae20089e88ca715cc200865307420dc41bc8357010a1bac537826712ba0eac42e4a6f87420dc41ab834b100225a620483ab1b9621fa375ca5d075622ba329c4010ca61bac133896912de25b44a883bb066e0bdc07a895c8dd7194c2d785730802177c2f2861b0c7229bc5518a7d05ee2ab41dd8a6106ba1bac52d4aad94c6377c45a83e9047a279a551c5af0bc21afc2ee864f080210246df835301ca0bdc09683e9022226fc042868d10fd29f651183bb142929be54f8a9d143e0eec19b8a5d08121092329c5af0ae610042db84ef14fa194c5118a9f0bc20bdc35f8dbf14c629961ab86728ca7099c164896e822f0a9c3298a6f14ca29b408b826712da257c4a8833705ee03d44ae8ddf0486217207ac40901ea36fa08bc1171483) (ReplayFast.packedGroup 6 0x13bc0b285d304fe08d22e9c001093e14c442d851288cf16d41f3814107e20fac00780a307da154c2ad856904be00044da855f0aca10c411d855d046a08dc13f846709ea05942e944678aba127c2338173067d119e27d85d308ce05e417a45d38e92174c1d683b30fc5174e2e982430ed526d6341823487cf04f41f345f78abe086c04641ed83da05921f1c2f70bee0f8a270c5c3073e17342b284e08b8716d42e149a5836206b4646499780f6303a4c4c25704420002309c173032115762ae883c87df17ac09c80bd06c2044c2e3828d03d600041f780788abb127c309855d039118063008c6e92eb30c466d80ff18fd25a627a82a50635257e2ec82968ddb13dc376495b84ae00024abc2df08e125560f580008cc30fc41f6455d8aba19840e34637905e20ec2508824893305cc31b425d8b2612620e3c25d000207ac01f85c5038d12660b984990ace08ca4a9c77f1066066c3e442f990420be44114345899e0d12498c4d10f55122627a8468870b265c1c241678d1612240a78167031517262aa85c904be071c000490b84fe08ca281c4430a0522e609f80bc910f28c41da888691370ebc1d9889a913b242c03b88dc8e1f0ebc1d9889c89bb1374450425983ee066c12c435d89fe1c3c1ae48b1846e0f8405141bb84c606ea454c2510d75229e0af888f89ee11aa433c5790b6a0fcc2e740ef86ae03ba06ec09f01b90c5e22a83168d0b13d4238432f865e1a1242dc1730319215e2b885e28f7b1ef403d878890ab208c3c081550f3907960d681cd03c91ede2af84188d2708b4143442589aa1a4a198c4f708d10c9619883250849130e27784c28f4f027c06f47a58812109a19ec31f06791e861fc83470bae013235cc0390d7111962b784650a7a14ec38247878112382238fc71f10ae0ebc429473192ae25841d8885a8e3f0ed41d98954859316cc27582c88e1f0c1428f46ff82e61bce2c98b188dd705cc11846d9897e064a365c4bf031d14be0f582b2898717640f884c30a5d1b160b08096845707c42ec8733098614bc115846a8d7f04e414346a989e6126a15ac2250185014619382930569012627484c90091004602880110d5117ee19781430bf519f613f81908b4f16c40fb85a68b1f134430944ab8956167a283c14f038909561538254862f139c283419d899e06720b8c3ff02e10b3e1f982ce81e3163c07842238b5a088a18ac3170b9a0c522fdc4850cfa17ea35cc2bf078a0bca22dc56f08b51a6e03a80c48d1b16041d6859e8d0f16c413285e28cff1294023467387961e82337c039013e0f1406e466987ee153232bc5930931124e33484928c670ed450841bb833606ea114cb2f045118ae2d885ad1415186e2d785b113fd141e283843a8ba7174c6b28c4d036234da2e9c5d3035206dc62345d3987606b469843d386b60f4a2e1c1df07d507be0f781ca8b77028c11b45b78ae61b622c5c58b12dd169653789a88b4707ec1e945998d0e08c22c5ca9f0336283a1c7c63308d50e1e1c783870ad516266bd8da5049e3422285c5ff0b3d137644b84af88122252249c57f14b5114e1338a06885f0eb444443bb948e22c41d38a5e873b0e741d283b310a90e764a983ad10a50286050839c86bf133c175432b8b022982158c58313c908462f5807883fb0d1c33f41f38b5a291208bc13d017903c62e983d70b49012e1a1804a80f301e4078821107d2095c48789aa81e303c412f81fd03fe045c0f986cb134907ce15882110656100408b825f03fe07cc2b484dd11710cae108811704be07fc0f982b1117211142d6856f02aa099c11f88670bca177c2f085dd13861664312860d0b4e37f41af87868563045c12f81fd1351045e12f811704220ac40ff87308563097c08b81fd135d045e12f81ff03e615a4108811707760ac42858ddf085d0c3614c830c85630eec195821104be07fc0fe81f3056211142d6856f04ce08fc4338599093a2a541a789c88777045c1dd8ddf08a50eee108825f03fa0eec195821104be07fc0fe81f308a604e422285ad0ade268c4bd899d069e160c37f870b017a14cc24944538422097c0fe8a6c87770ebc4ce41178422097c0ff81fd03e615a408b83bb0a160ac21ddc11704be15a4391821103fe07f40f982b1088a16b42b78267093a219c2ee8599152a0d3c1dd411784be07f408b81ff04221004257871a822f097c10881ff03fa07cc0788453088a16b408b856f134226741a6871b0dfe04e438580bd0b3e14ce25389b08a17100426ec4450b5a15bc4c444bd8b5a19ca0b8c4f1054605c223cc3ad114110be121842e833b17640ce445387521a6c4c9442d9a5a089466143c38772067a1b9c23f135d0ac64548932849308fc4f2421181e220f20dcc3c5037108262ca8e1084070a741b4866e837b0d3c31a41ab8ade06ac2f185e10e3e1bd4305852103521e9a0d5c1ab0dea1b5c37485f9035e1e9a0a6c59f1b8a17e2088c3b3074a223a078c0f100f229e408880f114fd0446703832b088a16b407883e904ae15bc53389631352044413385dc8223276452982b1135103c670380f107d201e407c82490222095c19587b114ae29a454689ab13b60d4c204857303ea178c2f082230d721afc544868d0aa2162c45283c3037a28f2088c1110ade03c41f485b706561ec40a6840104220dcc4f485e30bba1ae4104842d0422))) (q (ReplayFast.packedGroup 6 0xbe2ae856d008a04b4408855f02460394087860901fa058c09b835b073e101c3b4802f0f1a0c5c3c98695081900be1ad839f080e157c2ae80b3005e0362059c55f0aba15b43bc87e70faa1ddc2d680b281b3109c366816f0c4e1f8406c878482c7058c0d9c2690e75058e3a6826b0ed504de2ae812d0abe048c08780e50c1203f40a981370f3e157c3b481630fe505be2af87f282c715b403d81630fa208fc1a887a30c4a0fa434485e482c701ec0b1835106ca1dcc2a180b3816603620b1c6b50c4a1ab431685e50d9a042c57c8307085504de3c987e70fea1f543ad8777069a01ec16e80d8826716b441b40e5824600142ae8133001204dc3cd813f106616b42af87ef025a15b440c83af01ca1fec1a681390ec609a439340e5906616b41ad8669073e1d8c203826901c904de09181330012127c09b850f04961574252882e826f043c091855d094a04cc004855f025a15b40a981370f2e1fac41487f7102a1f642d6834d066e10ac0d086fd0d9d04de0878123026e04ca0a9c153074a0ebc3fa41538fc60ea43f3413788a200242af855d093e170c20b85cd07ee0e7c234834b0ad20a6412f862b026e167414287f2826f04dc134826b06b21daa09bc74d04c21d42099c55f000a127c155813307e20f541f58431019504ce230855f140e18dc155812d0aba15b41a4813307da0e7c2e683f7080e089c09b84a70f3620643b18833075e109c134829f0d9904de2b687951042204c3ae881f066e0ebc13485ad034104ce2ae8637000a127c099879500720bd40688dc1121d04ce002855d093e129c3cd803905ea03446e0824882470fd4002813f0b85043e09f800481fb12a400240f3866e10aa06cc267007601ec08540458aba01143c880bd09e2203400484a5100e08fc3d4807d8a1e1252038c55f0eaa0e941d78757001e1d6a022c0bd0089014e1a683a506c90116233855f021e0024022879b10661d8c3f7843d02de0bea022c0090abe043c2ae84a5008a14343af88290fd61e5c21e82fb09aa01ec39a4045821e01143b480050abe00e438081b901b2038405483d507d20d243de87c10f760cdc07e404588a21574004855f021e0014055856d093e16c40b187610e9a1d540fb8261114e178401c874b104e066c12980450246054c03e807101e6188c09b89dd0c5e00d45ee8bcb00a604ca0a9c56d0bba37f41098c81179e054c2b1416388a2127c21e8163087a09942d8855d0012157c002856d093e229c0d9819b0fda01ec2f2859d0c4a06e41b2834d0ff106ce17d843d0abe1df43b8816f89aa01ec0b7416380120e3c3cc40058aba127c00281b313d212640048163038e075c3c8879b0f3217dc252810f0f2e1d34228843d071f229c0cd876a83af058c24c89e9000a157424f89fb0bee28b440684a5100e191c0a48361054e02320e3c163000a071c12b89ff0f7d05be287873482c700141ee816302de0e3a0b1c163093200244f480050aba127c12b87c90f8e12943e281610e02191c0a487bb06c20a9c17b8751011a0bea0b1c3dd02c6075c1c7c005021e126400489e9036619e441d41d782c6075c24c4163893227a40d98005093e26d40b1879b0ec628b41b0838e82c726d424c81b3000a157424f84a51422023404783610226058c1fe8a2d0c8e11c43f5877b11360a6413188ec945b058424c4a1194221d343cb836104a92846044875f02c20a9c0a449b5893203e410c808a92a71dfc4a989b50fb90aa627a82a8893327a424f8637142226240fd859302e608dc05182bf093128464f481b30aba1e6c2538794940f15743f784a70fd10c5e2ae8009062e1e54251879693ff17dc4fdce09131127a600280bc939f066c4dac03b188a309c17b80e90f8d20ee3c8874d0f161e6417b82fa8edf095c135826504421dba3bcc55d102e002418b88130946205217dc2fb0ef233840808c2c8e7f1cfc1d987ea81fb321c63b80fd182120161d987408ef30bec63a473b84ce1d2a154c3ff05520c6a33cc55d0f36129c25287950e021e5a278c55d101a129c40244618aba1f7425387d687c30a9c532437587f20f240ed43598aba1e6c25386ed0f2908ee121873a800b00140e3c79f036715741218748807b09841ba4005931207ec4c480970432053c704806d0aba00f40a08089000a00dc27384f1104a06cc3a487f3106e1f841da820283671cec3f388170faa0ecc10140378432119a002c9891c12025c10c81c70af6127c002803702b2176423340378b7e001c114804302f22de45ce8036800b06cc0bb8183000908663628988807b262470481c70442025c0368257093e04f404682190d8a053c09e803d025a08ec27884e70b8219e43db83e114ca110414c882508c21b5430587cd10221e1441b83590fc108ee30d855d0ada08ec41d84a7100a1f0c3bc875c90771f2440687630ef3098c2a9c0b30d21119e2ae883b094e20921f3c55d0ebe128c3ae423b8aba1dfc25387788433176c0ac800704fe08a40bc80430d1e00da0e3c10d02820fe4046403d8abe0f9c0a0808d07e20fb42b4821907ce05041f883ed0ad2097c2b2855b0aa60fac11d800f0146157c2da849f08ce00f430484ed09f213dc15581eb0386071c37f82370582174e0bc82f0838f09f40e3446787ce05041f883ed0ad2097c2ad855307d610c400780a30b6a00044da846709ce) (q (ReplayFast.packedGroup 6 0x302c1688c1300562f2403f805c816f06a40f3406380c601a60bf80e280c7018c60382c1072a2fec05b809d0bda395c0348bfc80c70e241604003839e016c4ee8aa51d32000c0558617016d007e031801e8067005402d80cf0065031e0618c04806b305c0e3848b181a0b9c5e4847305c60b646098c0b002e0a3c06380350bda390402f82b6838f149c60b4189859a038a02fc005181e305c193805e813b016c74c401f858e305a001c01f000605a2034c175058208741bd8068810f02746f4805080ff04945fe405d804a1074191805d0c8a1a8c02e8333181e021c18f833a80c301840bf8c0280c311cc2428511183100ae03f802b17fd017602e80610311017e1668c0c80b7017c02d818997fe01fc5e4414b83a6052a0c0c17b1801052e28c81e8828b123428840f7802a123428684d30376033e2f68aab028a301203fc0e305aa30340c08189030e300c60080f7180e073c0a5864b0d32068c067807f05c2302a0c0c18101c503de10e8c03044a03dc5fd402b800a303c60b82e718220b540158c0c837b0c7c60740d181a23962071c005182d00ae0c48c07005604645fe402b837a00ac18f80610c8a1a8c1748061063e304c0e380e2837b073c0de41c785c20ab20dec1811805033e1bd81bd019e2fea0dec37f0379033e06780a2837b0ba460941bb80ba00ca031c0630a3a0d020dcc06303ba0cba0d1c327181d026660381d30a36018c0d18c1701321a5c2fa8b9b0815068e0e98063065e300c28d817b180200542f88032811b0234704417187660ed4517416f878a184209dc96f12c60ebc4ac41378e3e1cc207ec0fd026e22f403b88b6826f01cc03a892681fb214c41f807b109d03960bb8286810f021c65083091821021e1858305181d002e182808709aa1a9400582fe810f0c1419e40838dce20c446f403786ae24da017c2c308d1001601b808309de00242bb802f07ba001424f85d9098607c414b80870bde0fbc45c85cf0a2612b418882a70809021e01b80830986127c0f880050012055c2894083806e00142ae849f01ca128c07e80830ef607c401c8191032605cc4c48164810703f401b8005093e00e4041816503e2064a041c0050072157407284a3006e00bc24f89fb131202f40f8819d00da021c041812d032205cc1f387d90fd60a741a783188247022408a40fd8c1200da072c0e5006e001424f860903e2059401440e584ae1f0c01b802f000a15744fd8989017a01b4043808303f622e409687e90eba204c348834f075e18d43144045853223b201bc005008a00e431b849f01ca05cc0c78191006e02ca072c55d01ca129c02287ad047e26243ca40e5808a00bc2d780050aba15b4072879b0b3a0a2c3b1876f0bba27ec4c4808703f606f450340e58402001402280390c6e157424f823f0f6605cc0c78191016707ac0b24045805e16bc002855d0ada002402286ed01ca0c0c05987ef10661dfc1a782f701fa254c3e4876304c612a42f5806d0a56206207ec77f0fde095c07e879b01221d8c01d899681671574059825707d2032e13887b8816700bc2d7855d0dda03942b680b30bbe185428285e10c16032c17b84a5093e04dc000813b03c2048c0cd81bb09b6068c0a7851708820c34236412382461dea09dc55d094a001424f813b03361dec0abc0390c2504ee01782f709b614646b141378f8a048e004807d000102ce3768009000a048c01e828b016500f601e878904c61daa091c25702c603f609d807881971bb4004877d0196099c131879904ae1f1a065c009019600bc02287ed0dda157424f80fd0532167447640fd8012114433d87990e9e1bfc00040e5801203943ed87010195039607287dd09ea00bc02287ef069e1bb43bf85af0aba15b424f81230f92098c38082a5105637442bf844b01fa07dc54a41238aba095c1f4824901f90396376855d093e129407287e10246113c38087c48247127c2ae810b029e00bc2d7856d04c6066c2f085df0c1614140dd851909b21104087c2a50911042e152868481cb157425280e50ef503f633c878a81cb1c044a840cb8aba20cc2528828808b0aa4002849f079e0a9c0658349027e176c1fc8a650f6e0f7a017c005005e011406cc08713f5011606c8609008a00bc12b80d90d1200142ae849f131227ec2ec8e0d00da02cc072828d025a04fc07e856d0bca187c3b488810fc103f62b687750ee21ddc2e183af034217343b640e583e2036601b802e8167095c3b7875104c61d2a022c19d005e26240fd80451c3213c2022c00507ea170c09f85db01c900be01780450166024410d80d881cb012c00240d9805e02cc048806d0aba15b43c880e5029e03f406c863f021e042c0b281ed02ad043e2ae856d09e2042e004880b0b5a16f207ec00504c21efc1f483ee81cb011401780b301220d8405e855d093e13c44068647094a201a059c045005e01b4002855f010a1e443ac80bd0165036611f87a9042607dc1f487be816709a42af80050aba15b424f84f1101a0024252880b100e16b42ee83cf054e11446fe8df7029215a40a7825f042607dc3df4045805e00142ae849f01ae032402280b30122157c3c884f1101a129440382a708a237dc11f8dc10f5102ce09c8004808b001409c802f00da02442af81710f2218243ac82690fa604b42ae87750076042c316823f0f5215b41f486890b79) (ReplayFast.packedGroup 6 0xb461a3835e859b131c3d542cb949e2a0452f83a3148d0af61d2842e85370c1426b411d9bf60a6c08e42b7856e349420e8420856f107c21042b593420e944ce42ad88ee357a14fc063109201ec43442978aca0fb2149c26b12790a3e147829310ee0e944394293874e0ecc4e5428f90e227041d689c683db2694001405194960ec4542403183da00c4028428b853a0da431e4285899e1a3a138c5af0b62260a137c56f0d0d096619b852484ab0ebc2d4416f813e05ba129c915075e2432017c2cd005d092e1ab832c8493092444e807500e6266a124c88b109601ec4354119894a0462123c3b30c6505fe0bf81c28473160c4df422b84de084a113c6c704c209a447a422584d209944c0421b8da223543688265130906e609081b8819f100406741e589de1ed201bc579006d015602a81e483df13bc11541ed864e0bf20acc5db02b103d62ec80f483d3124428641e38772078a0f3c5970925077627981ee83b713a411c41d7976e001413f8b2f170d07562bf867e835716b40d541cf8af6168a0e6c5b507a5012e1fd804a838f0fec27a8343062506fe14e83af115102162008085079e076a0dec4bf0d7106ee22189f909421c1c31e41b980f213e447c41b783e20a5a0d6c2c105e506a622882d2834b134432c40c58ae203120d1c4c90de1066e0af84c9021506262b8869a83030afc2c88357072d05a627c84828287050c196416784d617720acc3f90ce5049622f860f0249052e53a80e91239051e54d8aa109fe2a7a0a2ca2b076622520a1c435073210e2092c1f704c2084a090c4eb11f10466221857f0a3e1bd437b86d70caa059a069c573076201dc08c857300ee034a08cc54b0189038e28880e30a25044613582651291040e0cd837681ff17742a0845c81ef0a741b340f589e6219a076c2650aa5033e07680cf079a0ee453140cf81da0ffc06783cd1445033e1fc83f301ea03b406780f705ee0f3454283cf116a102409883d081ef0f3453b40f5940a03b606783f307f203b453f8a73079e22bc09880f70d9a1b0407a824113c6154407483e9141503de1d087a501eb0ee452e40ed81ea0ffc07b836d079e21fc120824301da26fa07bc3f305ee03dc1e7889681ef0bdc1f9836d01ed03d61fc83f307fe033c07a856d06da03fc53383b9079e294c4508353048626a408884bd01d2040a088c3f904ca040e1238a0081ff0fcc06780ff07f20ffc07a856d06da0ee41e7841309ba225c44a8353086e372c0818ca281ff0db407f8243077226841208e09139903fe09883f3086e03de12189a3048238244e840f5942e28641dc83cf142a21fc098843681db38244c840cf923603b448b844507f20f3448f83ff11fe0fcc48982f7122a171c2e683a1077224441a9840901ea0f8c199833709fa033c48e84b7123103b61fc83cd123e0ffc47f83f312260bdc48a85cd07720954488891906a6102422580cf07c5038e2eb80ae81a300e436c40cf875216041a98dbf08121b0c386864f0b3e11d41c140c7875e011a05bc3370a3d02be2d982bc813b0afc04e40a98a7e14ec062409d82e61aca04cc1fb041101fe121889680d70afc302406987f210fa031c06300ea01dc46d4063921201cc4cc406192d6258419b894e806b197401a83b3076a289202fc89b110d00360068c4f187a06a4624405d8b8a0a2201ac65d006a294202dc343063900d632e83b1145100ce0198db70a323642019c5170a36365a015c02b113e222c1d18892805700ac088888280570ebc350402595a62b5437d401f83ee09a40aa8259033606fc07f8212802f17640ac4015874a1c92006c00d1ace06c469c400d836e06b46994003802e00340018015180602a4051821d0156007c2f68e47018d007e0158bc9013a0172001c017000600360308bfa800700d46088033001a303400a8c0300ba016c0158bc9071a0e546098c15083a000c60786a70676007c15640178066017400a8c03039e00ac5e4805b004a2d1c0158bc900ba005460180351822277400b8c0b001a30341628002802f005c0dd403580be001401a405f98320034606805d002a300c0158bc900b60b341658003182e197c0a54033837a017c608400d8346005460180331822018c02e81cf00562f2402d800c80c7121423d8035183100ce6028015180600ac5e4805d039e0c8402d800d08e606e460c8147006601845fd8bfd181e049408c8293182a2ffc06885130006134c328869d034a03b4180406182422ff2019c0151806051c190802b179201740e7805b004a19145a3837d0bda2a941bd8e9902d202ac04a80a317f500566078015182201740158bc9180a001460b8035183213540198180802b038c0308c0d00ba07840bd8c0100562f2400a81bb0bea398404c8c1900b6051428a8c05039a02da030c05d00b600ac5e4848f02f6018c6008c15002a0c8c0308c190a3601ac1688c1280c301740158bc902f6300426780f680bb01a46088c0700ba0182034cc07031201860028c17181a018401a8c1900d2300c16c8c0b051e17ec0c28c0080c33014606806100562f246088c0f159e1a5c7138069015e300a030c07f00c2303203fc05d0312304202ec02b1792001460b8185180200540348c03028630140ea81bb0bda391c0b482b5043a2fec054839500ba3052030c00503e2018460b406b883a01ac0dd405d858e)))) (q (q (ReplayFast.packedGroup 6 0x36dc1c58c66856f039c1dc8407000a20741a482b6806f039c1dc85b3006e0f9c2e6800503be0d2440e82b705cd0a560c1818502ee087410080051a4e2fdc0608294883b0ecc45041019b2636bc6318dbb084a35e202cc41700b1014602888b4808328845478a970082291a012c96f123e0404511826b0049106654c83551521103e0a38dbd08132a1453b840914c509be464896504de252a206c0971311102e27583ea85b7098c6f1411185b6044447b42198432011a063c583018d0ff6072823287f719f411943df87be011a1f8c4e70a6d00de2d98455006d09f604b827c810f2fdc06080870a6a349a10cc219029a0f8a1f5c51108750f9e28884de8617346467c8c5500262faa183c30706150e460558201043a091430185f3072104ce1ef8132876f2fdc6938c650026342202acc651af601546ca439197ee11f4632435b8dae1ab42fc83650fd108a61148288851736f46be84d51b65040645a8a850262247a020c443051500c6020810109fe00c2196c5ad06450b4619687a107220b42195c57f06790c8e0548046863f16041d4804681ff1c2c38686d701fd047e19b80b701e619dc292832503a6047c715431790c20ebc43241c589ee071214fc075060a215a031c29f00c62222018c031090d0b562b985a6852f12fc18b41bf875e06fa090c403024101ae258806a80d3176c03440d5898a0352110c5cd052d08262b682d480cf16b403340ff8ade03fa076c5b101d9002e18f800a815314e4054409d8ae6161a00dc0050036027406c898903f605cc04086c5012e382470682090e86053c036829304320f8c2fc86dd0c4a014c338412386b60ebc1d48900813b02741d089890b2607ec0b982370146048c04685eb097e0c5c15f87030cd2105204ec005024626243628e0907de01b425f809d062e067422083b68247048c110429386460994149432391d6098c45e42218036095c3b482650f99086610c826b04c623ca10cc94504ca230a0a4c4b30291006e1108219000a006c25c89890b2607ec0b982371c1202f4036853501920c8c18b819d08820cac04685eb0cd2105429683a1076f1f84412828b0fe50cae00d8989033a1d0c3c3855f106e1e143e687e10ed2273c408401b8402001400d83e70156262410e859303f605cc1048237012e382406c8369019a04cc0138185052a0edc0b980050ada177c30681b50de504ce1958a4f008d006e10080050ada12fc1f58989043a164c0fd8173046608dc04e83ef015600e430981e104fe04cc3798e090aca033400d8153052b35ec36d8d5c8037006c199829487df07ec2c981730b750276287809c836b11042b381b508bd0fae06c83e79312164c0fd8173046e143c04e80a286ff16c42d6837f15e623cc01d89ec81430afc2c880a082bf057c0f5819287c70f8c477826b12810f8e1318265117d0f7e1ef88f504c623121efc26504d6251a1b9c5ad06e50f4e09f80390dc906061dc818084b70f5401c809104b5012e2ed813f00950af615e8a27076622421c4c389116e098c466439987320ebc1da887087a308fc4ea83af13890f061348752876f28e41d28a5481c30244070439990ea0ecc4e14395872a23041328942872b09ac13188f0871f28f41d78a78867b290c1d78a7a82e305c419e419183e205d40c8438d871a098c1308920871b24d4133897081430d5c050430f8a9e21ba157c29d061d09f6157827c871309ac132892286fb0f3c16742178b5a278a0ebc5ad123501ae2c8806a802f02f43e785d903e2085c0eb80168287103c0a1414b829628320ebc1d70a6d0ba6174837d04d6236a1c1c07b00050d8e2a18362845709a41154381827a01e21bfc5b10b5a25121bec20104ce0ba21bcc2a700720f3c1e041a389ee068a1b4c5ad15390b0e3878a33076a222212dc13f01c106a60a481a905ae191c2e685c50292096c1b4843e8353191c2e685c50292096c21f82c303510c4e23684710aca0c4a1bbc57f12cd0da616281a88023318c5fa8cd50022341a1afc9f1075227ca1adc72112050d66423887d007621621a0c26900f6031219ec899075e221219dc9ad048622aa197c535046101a61e5813f00d10c9e26e82430b490c8e2b283930cad0c861908861075a264a190c3a50766218a0a2c145074a0eb4446431d863a294c1da8894863b0ea423c4319877e00e409f87a683130d340c4431782e6286a115c34d00f608ac1b243138b9a0dc2125c337061d050e1ab83f9028508461db824a8287181c1db814282d307ac013c5db004d009601d802482530a646f1408797ee02d466b406582520194043412182d204841084311894e0a74188830c837f0a740df83118a7a14fc2d0845c861b22b435d42c988060b2215dc2f705750c2e5eb80c1197d0c262d7830e860f02d40588be0860b14ec2a184aa86070d3406240198bb60062180c5db0ddd0bfe14c82ce85fb16bc14a404d87f2013217dc56f0df10bd64cf892d04d6235a00fc6d50dbe209c31d863f003d0ba64628269125d0b6e1318265118d0a6e26282a7079a138c2e285c705b5040627f829b0a3d03562ac855b079a035207dc60112ea040407d8c2285cf34a42118db685c700ec00142dd90461f7c14e87f0810f0e0404342d58ade15c451d403587920fe41bc402b806a00aa02dc4f900b5006e00d866108310b4e22584ff07c5) (q (ReplayFast.packedGroup 6 0x4602c8013131238242c7821d01b200e405584130036102403880bd01ae032402a801080e300144c4858f00b2006c2048413006e025c10e8013015608040308509028e36f46bf817b0db63582030c58f03f6382406c80390156164c0b984bf046e0fec02a80cd076d006e02c80131312382404b814f006e02042c78e0d0d8a087406c8201003600140308025899e07c405e80d700aa0092030c1e70c5604cc0a9823080b3004c06c89890d8a163c704806d012e053c0fd8e0d010200dc01c857b0b2a0f143d3821f01320014141818102f605cc1c8822908ae15ac1a58061033a016441e8523075e205c07b881280c3207402c83af0f0220e441a8823028e06aa02cc7e90526196c3f640518412177c30685e10c160934028806114062a1c0818a8a80a3196c6f1866706aa0a7451f403784ae00da021ca49075e2a0a01bc01301b200e42bd898901021b147068e090b1e082401b84cf033a17640f880bd015e0fc409680d7080a0ccc27080050d12101c1c880430fe21e043b28823055e1f7a021c07100860a4c13283af0f81010e214881c806f004c4c48e09012e163c0fd80d9007200dc028800500aa0e4425f818502f6010c1f38535013501560a987f110360e8c3fe405180262624704809703f6035c066804302ee05cc14685c507cd010e11b87af0ab20cfa01bc013131216541e2809f003a0cfc2b283e704420e6a009c013006e045c4c4808d002600dc26781f1068e14c427e82850b9a176c1f8865912be067428a857b0792157c00280e305a2006c17c8299106a203c15d87de806f004c2f58989011a004c206825700a205840ae83f9006e0014003815b09f60a8c1a18314800f010c003405193120234009840d02ba058401b833f0aca065c14c855f029e186c00288250f0a0b6c3e64037931200741f74013881a05740098e0912b5005e1a48050802710341008989043a163c00984cf03e202f40a08089002e0f6c0158005004b01546bd80870cbd005e002840d00da26242c78013033a02f42ec8141011204342bd80af099e005c2e0802502c2016422b81cf069600dc0b881b50a461f9c07b881680b3103403689890b1e004c0ce80bd0bb20504044810d0af602bc26780170b8200940b0814f08ae073c1a580b50e16039401bc7f1106a208c07b87de804b0584002801b0a9a1fc441a880f10461f7c1a780f680272624009827b02d5004e00289890b1e0094044803700560f6c1f7840d0186028c02c850901f2105c0e08013020207e440040598b1e05840a7833f07ce016411084128187087410080c51b4a35ec043868104e63422043caa50c92030c1228d5d02f2021a062c18502f60cbc1434037800a10344c4801d02c206b422b803680a30bac0c382ec806f103401b8989004a02242c78051003a010c0ae80890b1e08540368161029e03120d6c40d1312009400e80890b1e05840a7833f07ce17340d68051903a01440dac3b5075e1cda0d6c0590a9a1052062c57b039a073c30d834b067e06b43f887810f96098c06241ad81ca02d438540e5882220ba05ac6ad06b60d943f6405989c20f9c2758361103a04b402c87f10fbe203c2fe882280b301642bf882e80b3167c38587130dae18e40da841908560cdc3eb40438b66142402181850306074200ec2bf052e05cc25f801d092d00de4c48595004a02242c7840d042a01b40b0815d046a08cc1fe817b02ee05e40b9810d051201742df8037000a153428884df08ae073c1a5839305e20a6402c8137016a1fc441a8367104502d630d873f058605c417d82630f99016600285890f9900de20689890b2a08541198177051216fc02e8173046a05842bd838707ce115a012c989011a095c4c4803707de103410a80b5004a0a8c70a855b0b760b040bd85d2804b02d43108989006e0fbc206816102ba06b42ad802500b208bc072800507e6171c2068013043319ac14640e586e20fb414c861b105e0c74088883905f6208a02cc40d042a05040728598804b00144c48037016a10340ae81ad0afa15642ab855b0c420fbc0368161029e15ec02c822f004a17341f983eb0a220a542098409028e36ea012c3ed004901663108058835b0fbc2068215014608dc0bd8179069206b205ac989006e0fbc206816102ba0e841b683cd06d60a0405a85590afa157c0028413029e102c2848219028e10242c58d7e816b262401b83ef081a085405183ed046e05ec0bc80050826186c206816102ba15ec0e8856b056e10245fc8cd9178209d405a88a2856f186c0f3859f0e161b5c0da83e3008d0a061e6836b06da0dbc1d08989006e0fbc036840d02c205742bd82810aae15642be8059045e0fb40028025829e004c01286830a22120427d42958c360f7c118c59f0e161b5c02383e30d160e52012c28d0b8a0fac01282198c360862009c185030609fc00940598afa15640a780a3046205ec0bb805d07d6144402c8417000a186c10c840e850310344c4803707de0854051823702f605e4160834905dd004e209830709ba319c5fc8d290026343201bc989006e023213ac1b50c1a1c442ef81110e720e5201bc989081a050401b418182ee242a01bc357042a058401b828d0b8a16fc2e381cf03be09d40c084df08ad00de2ca83fd02c2057407383b9030a0a0414a803709f6219c15b8005069210542878db30516) (ReplayFast.packedGroup 6 0x6409580790022000402881e10f9e132400285970ada1424315802700be0b0c09b80dd0a4236046a286f5035e178a028c1d90e29009e03c862b0ada056c01e8aae800300640248001002200142f58139099200e40b7815f03ce054c03c862b030e011a00cc001009201f4000805104f600440028019054e009c2af809903460e841dc815d03ce01fa013c06300330004028804904f618ac00c8011000a15b403581e1017207bc0f58059004e017c16186f501ba148205cc06b03c20064000805104f60124008800503de02e40f583a100b101ae00c8049002200140f7850900d6030c049805f0586037426480fc81871324014406b80020144024827b0c560044002856d00d6056c38581c5004d01ae000805103de00640248011000a071413d862b02ba059c023816f03cd0146028811100d6014415381490092000400880050ada056c38584c903460fa41bf802680d70144031c3cf0131014600c80490002165c03183a101860144035802a8187018c00c804900220014061809300be13240f782c30a12037407ecd45195602fc107831681bb010427f88048187006403183a10002004401c815301220372031c0490002018c03ec73300f9018e061801900920004008800503de03f40f081eb00c503f60c9805d039605e2062c46f05c211aa061c001018a030c0a484b1058a0972062c0010032012406180518e6612c401c80510929030e00080190092004400281ef099200e4014815f03c2018e1f480598c5615b40ae8027008e1bd40bb402782ba178a00cc161074202640b08001003207bc002802708a212c42c98117111e09fc09f800d00d60e72013c001003209ec024862b02c207bc00880050b2e009c0f080c5099207ac0ae8059018601041d9874880b301640078062818b0064013800102c20e8405cc27f099200e406f822d031d009e0e280110002058400c8027012609ec00284c9031a003455480fd18da02e442e401982c20e8404c8001018a006403580a30dd5031613c81eb02c20014008800104f2006402480c507d20784264862b026a15b40a2800f0bc2182c03180c300820ecc39f885d115e040c43d40638126018c0a58c7a818b07c4062416181f205c40f5816082e305c41df8049000200440028181029212c42c982c502e618120c0c1e707d205740c0417182c201240008011000a05c413d827f02ba18ac0f780470a7e15f42bf8117148626b41a0891882e30044002801902f105860e280490022000413c827b02ba18ac0b88005099200340b041938992064c02e895682f313240bc406b82e601aa0c3c079007905de2bf817712990606315804682f3024c6bd8d4318ca329c0d880fc82ef29ec12c8a9882e312cc42d416b8f6e056204fc357077a165404f839a82cf18ac2b6812d02ba011c2bf894d14f60ae454c416186ee011a0aec1b30711056e208833a808b04e43d340018dda056c022804900f200020adc5eb0089045e25881a8821b089446940e391a21a1c4bf40c787e6126a022c045015313dc35b404583de038c0248011000a1324022811705d2031c1e8810d047e057411f8047138a239403d80a8818f26bc4cc89a712ee16b4063411782b6045c0718045047e1402028c18f03d201420adc1170782045c07184c90092001411f815b02ba011c2ff81990e3905762d68af3127200ec471411781c6011426480490022001434a89af022e05840ae80390326078406184ff02a6066419e416182660ebc07b88d482bb0e641208316826b04041d9813382ba09a413388bc808b0584022804901c600442cb823f0266090c09a884310e2024c187838282c3011402480e300220ad406c8135899200e40cc803682670e841e9828e808b045c0d981170092001409a8044822f01240088005022e1a7c2cf813311bd0576493826b11a1056e47089b9137601ec19640e581ca233a09ac135008e003c38e4135847e085a08bc6950d3e011a022c0490f62038c00280470bfe160c4088149008a2722071c1ef01c604461d08098820304041348267107d0406427826b108103de135811081c70124008800501c60ba41b482b1008d038e07c80490022001407180f70472167a07bc0f70e16039408040e3802200142b681170a16167c0a4853b0b06038c14c88e9049624ea08bc56d0e16045c09a81d70bc504d6464826711bd045e385811702671c342b680d6822f15b42f18373042d0446134892a821b08fc4de41018ada178c2d68a1e81f3132415383c9062503de39788ce81cb09ac134892481c728d44d440d98b2e2ac438d40d78b72059c134893280ff011c2d7807f134503361b185e281930ebc20e40c589de130434740c38ada04d205ec29d0a0502d61a98106815f16bc2d8893e81330a9c2648312811b074c71640898b62150c4f7808113e9021e1af83a5075e27da040c29d0e1218f2030c87f111a06fc4504059857a0eea028c34905e5010652486e3148900de0ba818e804b150c1b2888c80370c1419140138ade1c12008c01100260f5400c8989007204fc3d3804b004e09f40b0818510060364055800505560e4418582dd0fe60e94400401184ae001400989891c1a020404b8e09002201c401b805900c2163c00d811101b201b40a786c5043a0804012862b028e0144165804080e30fd42e1404180a20102030c00500c1))) (q (ReplayFast.packedGroup 6 0x442b68043076a21b445988ab109a0cdc221826900b2018c2d6805c80c7093427f805d8a5e22ba02cc84d04d2217401dc15500762b640094043847626a2014c56d0bba1934281835505320814083834b06e2173435b401d83ba000c00d801d03e228641da802910fd0076001801b003a07c402183b5005221744268155099e045a021c1f1048600a4450401d83e200444d483b5005221b200dc0050036007413482670d922324297891b047e090c10588e9109a053413d874303fe05b40f3401d803a006c0088003136226a44c888df04ca09ac4c5893303d6010c2e2805d051a09ec096869f0e2e03ca021c0110036237c13586b71265007600d801d04d2099c0ee88c8803b006c00c85790022264446f826504d6262c499852f0d5203d44d780cf13460bdc2678db08037001400c80030036010c00e8aa700b216b42978a1e80b328642b685df047e011c18f860d137e14f450a845d077a0bfc04f401d808607ac0d38003003600640ee806300d6007429d859f01fe0a641be852f0f610076055856d0bbe17942f18047063e17a431c857f01020224046801d032a04bc203805901de1ffa046c0d11531022648e8767023d020606885fe80d72a0c035807b8b5a14bc53f406b83aa034453d4063802215b411d80d9048622cc4268747003a04b4097828700b209ec03540438036010c4a8805f82aa1192021c0010006006c021846502aa25b44b188c90f060074097823f127601641f4826e80b31b3437a8259016e0c94046404383e211940aa82430052217200dc0190022000c4d4899111be006c4d8801d025a04c443680430b5e14ec4d1859f01fe0a641be40438022011c18f869f02de268200ec56d057203cc29d87168037004400d80470afe1a7c06e89ac803715e42d785b10d2a268c4c584e7018d00660028019000600041c7801900020074396801d0032000448b8a3d00f6006a00ec019002200044d54019800a0224031805f0006006400e81eb008609a448a83af11f6242401c80d105660cdc48380410231010e0018063003200740f5808900be010c12980d1067a148c0f5803901a215b402c8a37066e0464297804080b3110c05e807b0101007600c80110006007409983af0151007603180190112165c001805f0ada08fc02c85df0c1a04ec280804302a6055400e868b0679035e0b9804c80b3165c2a08545027614040a981550cde117c036873c80330224001806300be004406b81eb003209a448e805911fd006600880d708ca0064509820f0035006606880191492290c0ea82b303e5006614e801881af025c134826705d204cc18888ba812f11940aa80508113018c00885330022000c034c9a9133a06fc4c8406380be07c4014c4cf0051017e02f80010e32017c002800300c3090c030405f802200044d5801100d2000c0028063010a166c02f408580222674188899080ff056c385886d133a0a7c46f4069802200044d580f70fca03740088003000a01a40ad832b00bf0c5c12383b500bd01a62b6870b010a038a02cc3111219000e0018069063205ac09f809700720f54070404d80721b2a01ac04708ca150410780888007000c013c1eb0385008e0118243004601f42ed813500b201342af8407112a22cc43f88ab115e225c1a982d2804726ac43681e70ada005402c862b135e008c113810d075a1a341c2870b0e2217a407e4023808e0eb44d040158ada0394190810d0dc21c2c35680e3002a01fa001c00100d2001404b856d0222000c121810110ba213443f88a502aa00ec56c85dd1bfa19340aa802300260a642a489050069000e0018069000a025c2b68027020204dc346870d01ad009e03480970222000c002886d126626840138581075a011c1e48aee8223000c0ae800100d2001404b81110486040409ac44d111a051400d41118642039408882e881cb0c8437089ab01fe267414e89908007000403480970292024c07285ab1356090c1ac800281cb01a404b814902ba057c1748133026a040418880e482bf01a404b814901260574002856d02be090c00e88ab089a223442e887f02aa2bdc05e415f800a26744368991053a0ecc00c40e5848603920aec06901ba07c42ed8347099e07f40a5c3f10a2505261e483f90116067a0a1c4bf10b503760f884b910b501a62ed80dd01ee04fc1e58069066600e4372821102860a640b4856d029208fc49d88e9137e0c244e8414982d200442b689331322237c18489a2826f24a413588d281af035c46f412b802226c2093c155022f00ec61e40818a860202088c13305ea0c4407240fd8dd201fc1ae89ac81f3024c023844d15f5037606e80f78022036206ec01104b5035606a829a819b0e9c0c4400b8522002a061c4c906f102e60bd817e815303dc48a40999082099442f40858ada1c2c03f81bf0436263414e80fe80c7018c4c7407f919e1a1c4be407d84d20984422406b909a1a1c43d40598af2016202fc99500be2192031c9a7037e266202fc3b3061901662d984ed066901464b18951037e2562013c8df0076264200cc56d00321c2c2cf853b10a1006635680cc8003004400c800102921b4c15385cd0b961c52000c0a90032000404280490022001407c80990742009a000c6ed00020064008805100b209fc0934059809213240008019002200142cb8301001a04dc01340518092) (q (ReplayFast.packedGroup 6 0x142c787450f3a0fa43e5800d0bd61d940458073002607ac0e186bd029e020441a401390aa1e040b280fb191631bc0f6824f04fe323a006c0110002163c3ce801f07d21f2c13085b10e8a001440d800d106a111400c81eb0386053c0094019888a1e74002845910aa1e04092801900da01dc3b281150fe1003600681eb0d790036008879d0e8a001422c88550f02059400d883903e2133c006401b84c216c439480050ade034c22980590036004c01086cd017e01bc05d8447089203cc15040238bd6052200fc02307d2007a011c0050022000422c83e9004603c42f58169027e1e743e5876510aa059407d81f700da02442af81250426056440785470cca101c07483e48047200c1f480010f9600a441680110f3a15bc012816f004619bc096876500da02442af80ed101d00a622c8027802200e400780b301ad00963fe8585088615bc2d881f7004a203c2af87f100aa005a012c585016900660aa8018803f163c0088001136609845074017869a081c181400f897e184a001c1b504760172000c0010022001a000c00108b2000c00881650bd6007a000c011004a00040a980170046054a000c0250006004401380910cde0fa401e800500021e3c0078772800311640b2800107d200142c0859f0e1601c401440278022001409c802d00a10096001801108b20594318800101ce0fa42af861b002200f4002881d063e200200fc04b0001006e2b78062801f099c02f40038022001c0b4800303d6055c304801b001e005633780230121003e0f583390c1207ac00d80150272003c35f401b8c62157c03d808c800f1d24121879e800700140038003003607ac18080230672007a011c039078a011200dc003000e0044002801b03d60c044fe801f80220184034401b8006001c25f81eb06021afc09c8339001f0044002806904f6001400781e70b3e1c2c36b803504160d5400f400f84f600e400283a1010e037c13086930316053c0134003800e12fc2678003001e006c012837b004600aa012c4f9004900ae008805d133a26c4008800502b61c2c12882990e2618e438885e90c321ba4356802b088615fc021808304aa0d944d18031069604744d7402b802226b2011c01109f20014011806b004b0d0c6ee4023848615bc0ad870b0e1a1ab404280230bba083c012400f897e001c001800f0056176c01f827b03ce0044002856f028a167c38586ad00b601fc02980e280b712fc003800f000605140f3805a805707ac27c801103ce00142cb802b0b3e1c2c1ed80f9010a01f2029c10d0106014a042c20b0045003e00181eb097e079c27c80070022003c02d807d8a0e00142cf870b0dae0d5422d88d904ca0fa44c3405b800a167c38584f90046053c35b40238d5a1b5c1aa845f08b6151c134820d06ca241a007c0030096001c0a94003800e133c008856f000206140bd80150b2a006c33a80030bb60a34096844d0e92003c12187890e9a03b43c84003800a008c008800300b6089a011c001029e01ac23240158022001422c802302d2176c01f827b002a090c03e8134804700040a78005004e0fa400882270046016e3648084804f054c23240238436048c1d482248037004400bc0910cdd001e00d8401000e13e402d40078036008c25f8011000a18c40f5800707420ee40ad81e70e2618e40e181eb080200140a7814d0b8603ac35e880b025a1fe43d28816800f133c25f80230036100400280170b2a194c1ab82c7072e009c00381de802f07ac0e184bf099e008c00d81e70c62005a00dc07b0abe07ac01184bf099e0044046801b0132022c1e1401b899e12fc0118001011a053c008800503ce0c9c04b83a10b3e1c2c389870d0c721b5c044856f06aa17741f4801b043619dc1134097800212fc0f384cf011a005e0a78005002e0a6404b84628133171c10c40978c1a1c4418e859e811b0fa4000809f012e0a640f3814f0022001404684630c1a1c442cf821b075219c204bc3cf002d023604f83cf011200040a780050252005a044c3e90c35005e160801680f713e41ff805b85460c6a011c4bf099e0044002845900f617ac0b4805b07d205240114081888a049202dc2a300b501ee16c81970ab615842b2856902d202e4458406b819214a2031c5dd13a6004a028c05100d2099c04b404f8aae013a02ec31707660ed44ca40598b6209842f1401f803e2872026c443013900a62b785e308b609c40aa80ae803f29ec0df8a42803b0044065401b91fa1a1c4f54019803e17e2001c21b076a01f404c40018006000441240038036167400d8003003a00a4026801914320ed41d4887f142a0d240de404d8022058c0f580d100860ed4436826910990066014801b07420064001804d03d603440a180a106390136014801d0006006c00c80110ada016406884bf009a07840b9855f00ba08fc49d812711d101764d889a913460cdc17e40598022010c1da886d109a217425f812680531f8401d802904d2099c01388c88053009c01d801b00520ea402c801d00060e8400c805d00d60cdc03d80630f0901ee2d788c9122605541678b4b05b22d22035c91d12da018e0aa8a0880bb15b411f882f0bba1934281835505320554167895d013e24ea01dc0110f3d00a60018011122a26a453d8269088600ec03d857f00360e84014801880772454134803b12c5016600e80030036) (ReplayFast.packedGroup 6 0x220024003800509a2200c00180110202000400c4005800e200c00d80030009000600388031c0e2254003800d001e000c00880211006024c2688001001600ec2b9862107420d342268879115621341a881f50d5608ac0a78013114a012411188ae8027128457e804c801f001c401802100262232006c00d000e004c40188b2801712ec00340038016001c00181391c0e004400488948017001c00a801709761754001813d001600740108139025a003431083a100262234007887f115610ac0dd86cd114a1ab4262864103920a642ac81db06620e0200bc003027a04e400988a0802b000c09c800d00220024459400b80161344003400b800e00840018139025a003401d85730c420e8400881c904ee15f42c68009003221ec2d88261112a22ac45982b910fe0b244468017089622ba001c0071c0e069426880250baa044c00a800b06c204242ac88031262029c25d828d001a00ec310801102ea0024001801f004e00dc0b28469058a144401140278306031421688a502aa2172012c0070baa11fa011c0110012007c30e88aa801b001c06d800c800b175400240219012001a00fc4af1141006e00d800707ae188200dc1a5003500561fb8014802f15cc00b4007800e20f200dc007003500760dc801d0002172200ec0010aaa097c4aa401b802622d200ac01514ee188400889a30002274400a8a7707b210ca00ac0150022268a00ac0010939004e00880098002004c11e824100360024006c5d1096a1334395819103e20b940a584ca8013004c11e82410036188400a84c70012156c2ac858d021e00841e68013047a2684011801f066e106c009823d133a0d3400e84070b4a003436686ad04da1c8c46f400d803e0cdc009823d0482006c31083a1001a046c46f4023802608f44c84021802608f40954015802608f40958013047a26ac009823d0482006c31080ab004600842688e07079a00540558093133a020c46f89a102c62bf406640218042008e009823d0482006c25d84a113590086009823d0482006c00f841b000202ac2688e070212029c2ad89a1012a105c66c811b0b49007e009823d0482006c0d289a88027004c05584d10005004e0558012803b0eac194401b802226ca00cc003003208f400e88a08033007400889a8802b175400e8005828211fa001c01d0002276400880130022000c00f80010aea276c4bd856f04ee07242ea84e513be15f42c68443139a00144f284a1079a272403b85e7069a06ec35886ab0d5e0b544df860d136e1a2c090820b01262bf42ee4005800209dc27285d50c1207c40c8893b02aa0e841e6834505ca27244df83f100ee080c4f140038022007c0008003000a004c0e484e501aa190c2ac83a105ae054423480150b9a04b4098811311d1004e0098001004d004e011801e800b007c00280010042000401380058baa06dc27283a10c860354001801f0002001400a80c10162004c0528bd4802b00044df897b139227944e680f31c160f1a002c4e5074207242ac80d50006007400082df03b611a4236821709ee060c04d812d028201e41c680050342004e4df833713c900162b889c8800725a41ff801509ea007c00e8001054a042c0ed8469029e15640e4801b000600640cd8013048600144b98921135e09ac19640138002004c4bc89e10cda16b406940158002009420184f5002a009e38d8978804b007c27a8403002a008e00080218486279a00fc00110f1007600e86590002004433140138026266a00ec001003a004408286590002279c00ec011048208f432c879c8037006c11e82410022237200dc00111ce090c00888ca803301d40398972802b175402781c88027000411e89c6801f21fc459833711410036098842a80170f742094009898e0722001c0030732271c1d889d6800f000400e4003873221da000c0110006001c0008009092a00e4741800e800f009c000c001063200040b5801a800300040038014800300042c783e90dda00f4004862b000a144c26180c30b6e015400981e7008d001e2af809e800300044124003800600340b985930966181424a84510012143c0f884ef0bb200bc0f24003802200340048005003e144c00384c3000617ac011808b089a13241df8cab193232946538147008213544024003801a000c047808b08020f82001c00d003e002428984c30dda0fa401e862b000a078c2db882f0bc61784385860b0016000c0ad400b8f9620d43c081031071001e160800d003e002400285130986002c00680090dda144c00c8569003e001a00cc2c1001a007c00480050a260064261800b811e022c2af85eb105e008420984c900160ab200cc00d003e1bb40048513004a156c003c4c900520dd42f58007003100a60518005082e0e7c0108cd919520a2c0568740804b0034004851309860b0400f8005043a16ec264802506ea17ac2268cab000e051a012c4c90146001420b800b00aa0f6c6538da91b62335c0328db88017132400282a90abe0a9c1a4802105de319c6de8db31b6e35f46d3817d00ae00cc005400d80220032010c3270811007e2ea82cc803717ac12d40198b1e092404981c712de247c1718a22801b163c000800c8027051c54f858b00262a6a006c00d1355004e2258066801b22941218a928003000422c8011003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24851 : (runProg 6 (evenMask 217) (s24851,get4 s24851 0) p24851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h63 h64 h69 h79 h84 h94 h96 h100 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s24851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u69 (R Z4620 u63 63) 69) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,(R (R Z5571 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u126 Z2393 126),(R Z6887 u70 70),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3378⟩,⟨⟨Z462,Z4859,Z462,Z462⟩,⟨(R u96 Z1641 96),Z5850,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2630,(R Z7070 u85 85),Z2630,Z2630⟩,Z3609⟩,⟨⟨Z663,Z5012,Z663,Z663⟩,⟨(R Z1897 u5 5),Z6176,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2831,(R (R Z7384 u77 77) u101 101),Z2831,Z2831⟩,Z3837⟩,⟨⟨(R u84 Z1006 84),Z5331,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2207,(R Z6512 u101 101),Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z7687 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 Z4248 69)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u69 Z4684 69),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1346 28),Z5750,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2463,(R (R Z6911 u70 70) u101 101),Z2463,Z2463⟩,Z3443⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z4888 u63 63) u127 127),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R Z1734 u36 36),(R (R Z5872 u63 63) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2667,(R Z7158 u101 101),Z2667,Z2667⟩,Z3677⟩,⟨⟨(R u7 Z716 7),Z5193,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1984 7),(R Z6252 u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7476 u101 101),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z3877⟩,⟨⟨(R Z1046 u5 5),(R (R Z5389 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2242,Z6624,Z2242,Z2242⟩,⟨Z3118,(R Z7784 u101 101),Z3118,Z3118⟩,(R u69 Z4316 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4735,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u28 Z1404 28),Z5780,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2507,(R (R Z6965 u70 70) u101 101),Z2507,Z2507⟩,Z3498⟩,⟨⟨(R u28 Z563 28),Z4932,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z6007 u101 101),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u100 Z2704 100),(R Z7209 u101 101),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3735⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5229,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R Z2055 u36 36),Z6340,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2942 57),Z7561,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R u69 Z4036 69)⟩,⟨⟨(R Z1102 u54 54),Z5464,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2274,Z6701,Z2274,Z2274⟩,(R u126 Z3197 126),(R u69 Z4396 69)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4789,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1507 62),(R (R Z5815 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2585 u54 54),(R (R Z7026 u70 70) u101 101),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3550⟩,⟨⟨(R Z598 u92 92),Z4955,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u100 Z1860 100),(R Z6060 u70 70),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2769 u85 85) u101 101),(R (R Z7301 u77 77) u101 101),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,Z3787⟩,⟨⟨(R u84 Z905 84),Z5296,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2151,(R Z6452 u85 85),Z2151,Z2151⟩,⟨(R u121 Z2959 121),Z7631,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R u69 Z4108 69)⟩,⟨⟨Z1182,Z5504,Z1182,Z1182⟩,⟨Z2313,Z6791,Z2313,Z2313⟩,Z3321,(R (R u69 (R Z4552 u63 63) 69) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1293,(R (R Z5580 u63 63) u127 127),Z1293,Z1293⟩,⟨Z2402,(R Z6892 u70 70),Z2402,Z2402⟩,Z3386⟩,⟨⟨Z485,Z4865,Z485,Z485⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5856 u63 63) u127 127),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2635,Z7081,Z2635,Z2635⟩,Z3620⟩,⟨⟨(R Z677 u46 46),Z5018,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1931,Z6200,Z1931,Z1931⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7393 u77 77),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z3854⟩,⟨⟨(R u84 Z1015 84),Z5337,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2220,Z6532,Z2220,Z2220⟩,⟨(R u57 Z3034 57),(R Z7718 u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4260 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z4696 69),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,Z5759,Z1358,Z1358⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6923 u70 70) u77 77),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3454⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4896,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1755,(R Z5930 u101 101),Z1755,Z1755⟩,⟨(R (R Z2690 u20 20) u36 36),Z7170,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),Z5199,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1992 7),(R Z6276 u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2911,Z7486,Z2911,Z2911⟩,(R u69 Z3966 69)⟩,⟨⟨Z1077,(R (R Z5402 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2248,Z6644,Z2248,Z2248⟩,⟨(R Z3123 u92 92),Z7828,(R Z3123 u92 92),(R Z3123 u92 92)⟩,(R u69 Z4340 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4748,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1447,(R (R Z5787 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u57 Z2516 57),(R (R Z6980 u70 70) u85 85),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3505⟩,⟨⟨Z573,(R (R Z4936 u63 63) u127 127),Z573,Z573⟩,⟨(R u100 Z1848 100),Z6020,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7234 u85 85),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3756⟩,⟨⟨(R u1 Z825 1),Z5233,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6383,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u57 Z2946 57),(R Z7582 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R u69 (R Z4048 u63 63) 69) u127 127)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z5472 u63 63) u127 127),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R u100 Z2279 100),(R Z6713 u70 70),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3204 126),(R u69 Z4412 69)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4796,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1519 62),(R (R Z5827 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2607,(R Z7041 u85 85),Z2607,Z2607⟩,Z3568⟩,⟨⟨Z609,(R (R Z4965 u63 63) u127 127),Z609,Z609⟩,⟨(R u100 Z1864 100),(R (R Z6079 u70 70) u101 101),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2803 126),(R Z7328 u77 77),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3803⟩,⟨⟨(R Z938 u20 20),(R (R Z5309 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2162 u46 46),(R (R Z6471 u85 85) u101 101),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2963 121),(R (R Z7654 u85 85) u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R u69 (R Z4120 u63 63) 69) u127 127)⟩,⟨⟨(R (R Z1207 u20 20) u32 32),Z5535,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2342 u101 101),(R Z6850 u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3335,(R u69 Z4568 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R u69 (R Z4648 u63 63) 69) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1305,Z5710,Z1305,Z1305⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6896 u70 70),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3413⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4873,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u1 Z1666 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R Z7089 u101 101),Z2658,Z2658⟩,Z3644⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5028 u63 63) u127 127),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1961,Z6220,Z1961,Z1961⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7417 u101 101),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z3862⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R (R Z5372 u63 63) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2226,(R Z6580 u101 101),Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z7724,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 Z4284 69)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4709,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1388 u92 92),Z5769,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2489,(R Z6932 u70 70),Z2489,Z2489⟩,Z3470⟩,⟨⟨(R u28 Z552 28),Z4901,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1777,(R Z5968 u77 77),Z1777,Z1777⟩,⟨(R u100 Z2695 100),(R Z7175 u77 77),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3712⟩,⟨⟨Z771,Z5206,Z771,Z771⟩,⟨(R u7 Z1997 7),(R Z6292 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2927,(R Z7508 u85 85),Z2927,Z2927⟩,(R u69 Z3992 69)⟩,⟨⟨Z1082,(R (R Z5416 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2255,(R Z6660 u101 101),Z2255,Z2255⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7838 u101 101),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R u69 Z4356 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4769,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1464,Z5800,Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R (R Z7003 u70 70) u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3521⟩,⟨⟨Z579,Z4942,Z579,Z579⟩,⟨(R u100 Z1852 100),(R (R Z6040 u70 70) u77 77),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z7259 u101 101),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3762⟩,⟨⟨Z869,(R (R Z5267 u63 63) u127 127),Z869,Z869⟩,⟨(R u57 Z2091 57),Z6416,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2950 121),(R Z7612 u101 101),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4068 69)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5487 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2284,(R Z6742 u101 101),Z2284,Z2284⟩,(R u126 Z3301 126),(R u69 Z4520 69)⟩⟩,⟨⟨⟨Z450,Z4803,Z450,Z450⟩,⟨Z1565,Z5833,Z1565,Z1565⟩,⟨Z2612,(R (R Z7056 u77 77) u85 85),Z2612,Z2612⟩,Z3585⟩,⟨⟨(R Z620 u5 5),Z4974,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u100 Z1868 100),(R Z6092 u70 70),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2812 126),(R (R Z7339 u77 77) u85 85),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3823⟩,⟨⟨Z943,Z5313,Z943,Z943⟩,⟨Z2183,(R Z6484 u85 85),Z2183,Z2183⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7674 u85 85) u101 101),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R u69 Z4216 69)⟩,⟨⟨(R u96 (R u84 Z1226 84) 96),Z5542,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u126 Z2377 126),(R Z6870 u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3353,(R u69 Z4584 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4664 69),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5737 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z6900 u70 70),(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3425⟩,⟨⟨Z515,Z4883,Z515,Z515⟩,⟨Z1712,(R (R Z5867 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2663,(R Z7116 u85 85),Z2663,Z2663⟩,Z3651⟩,⟨⟨(R u7 Z707 7),(R (R Z5050 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6240 u77 77),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2885,Z7466,Z2885,Z2885⟩,Z3873⟩,⟨⟨Z1030,Z5379,Z1030,Z1030⟩,⟨Z2237,Z6596,Z2237,Z2237⟩,⟨(R u28 Z3080 28),(R Z7770 u101 101),(R u28 Z3080 28),(R u28 Z3080 28)⟩,(R u69 Z4300 69)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R u69 Z4724 69),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1392 u92 92),Z5776,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2503,(R (R Z6953 u70 70) u101 101),Z2503,Z2503⟩,Z3481⟩,⟨⟨(R u28 Z556 28),Z4922,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1789 u36 36),Z5988,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2699 84),(R Z7185 u77 77),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3718⟩,⟨⟨(R u96 Z796 96),Z5218,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z2046,Z6316,Z2046,Z2046⟩,⟨(R u57 Z2933 57),Z7520,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R u69 Z4020 69)⟩,⟨⟨Z1090,Z5454,Z1090,Z1090⟩,⟨(R u100 Z2270 100),Z6680,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 Z3183 62),Z7849,(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R u69 (R Z4368 u63 63) 69) u127 127)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4778,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1472,Z5809,Z1472,Z1472⟩,⟨Z2560,(R (R Z7022 u70 70) u101 101),Z2560,Z2560⟩,Z3534⟩,⟨⟨(R Z593 u92 92),Z4947,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1856 100),(R Z6047 u70 70),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R Z2741 u54 54),Z7290,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3778⟩,⟨⟨(R Z887 u20 20),(R (R Z5276 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2115 121),Z6436,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),(R Z7620 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4092 69)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2288 100),(R (R Z6773 u77 77) u101 101),(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 (R u96 Z3305 96) 126),(R u69 Z4536 69)⟩⟩,⟨⟨⟨Z458,(R (R Z4812 u63 63) u127 127),Z458,Z458⟩,⟨(R Z1579 u63 63),(R (R Z5842 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2622,(R Z7064 u77 77),Z2622,Z2622⟩,Z3595⟩,⟨⟨Z652,(R (R Z4978 u63 63) u127 127),Z652,Z652⟩,⟨Z1885,(R Z6147 u101 101),Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R Z7375 u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3829⟩,⟨⟨(R u84 Z999 84),Z5325,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2188,Z6504,Z2188,Z2188⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7682 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4232 69)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5558 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2386 126),Z6881,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3372,(R u69 Z4608 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4624 69),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1289 28),Z5575,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u126 Z2394 126),(R Z6888 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3382⟩,⟨⟨Z478,Z4861,Z478,Z478⟩,⟨(R u96 Z1642 96),(R (R Z5851 u63 63) u127 127),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2631,Z7073,Z2631,Z2631⟩,Z3610⟩,⟨⟨Z664,Z5014,Z664,Z664⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨Z2848,(R (R Z7385 u77 77) u101 101),Z2848,Z2848⟩,Z3839⟩,⟨⟨(R u84 Z1008 84),Z5332,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2210,Z6516,Z2210,Z2210⟩,⟨(R u57 Z3022 57),(R Z7699 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z4688 69),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1347 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2472,(R (R Z6918 u70 70) u77 77),Z2472,Z2472⟩,Z3445⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4892,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u100 Z1749 100),(R Z5890 u77 77),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2668,(R Z7160 u101 101),Z2668,Z2668⟩,Z3689⟩,⟨⟨(R u7 Z719 7),Z5194,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1986 7),(R Z6260 u77 77),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7477 u101 101),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3878⟩,⟨⟨(R Z1047 u5 5),(R (R Z5396 u63 63) u127 127),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2243,(R Z6632 u101 101),Z2243,Z2243⟩,⟨(R Z3119 u92 92),(R Z7785 u101 101),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R u69 Z4328 69)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4736,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u28 Z1410 28),(R (R Z5782 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u57 Z2509 57),(R (R Z6974 u70 70) u85 85),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3500⟩,⟨⟨Z564,Z4933,Z564,Z564⟩,⟨(R u100 Z1845 100),(R Z6008 u101 101),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u84 Z2705 84),Z7212,(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3737⟩,⟨⟨(R u1 Z814 1),Z5230,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z2067 100),Z6348,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2943 57),Z7562,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R u69 Z4040 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5466,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u100 Z2276 100),Z6704,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3198 126),(R u69 Z4400 69)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4790,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1509 62),(R (R Z5816 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2586 u54 54),(R Z7031 u70 70),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3551⟩,⟨⟨Z600,Z4962,Z600,Z600⟩,⟨(R u100 Z1861 100),(R Z6068 u70 70),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2770 u85 85) u101 101),(R (R Z7314 u77 77) u101 101),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,Z3789⟩,⟨⟨Z908,(R (R Z5297 u63 63) u127 127),Z908,Z908⟩,⟨(R Z2157 u46 46),(R Z6460 u85 85),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2960 121),(R (R Z7637 u85 85) u101 101),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4112 69)⟩,⟨⟨Z1198,(R (R Z5505 u63 63) u127 127),Z1198,Z1198⟩,⟨(R Z2316 u46 46),(R Z6812 u101 101),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3322,(R u69 Z4556 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4636 69),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z1299 28),(R (R Z5583 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2403,(R Z6893 u70 70),Z2403,Z2403⟩,Z3388⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4866,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5858,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2645,(R Z7083 u85 85),Z2645,Z2645⟩,Z3627⟩,⟨⟨(R Z678 u46 46),Z5019,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1937,Z6208,Z1937,Z1937⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7394 u77 77),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z3859⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R (R Z5339 u63 63) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2222,Z6576,Z2222,Z2222⟩,⟨(R u121 Z3046 121),(R Z7719 u101 101),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4272 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4700 69),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1379,(R (R Z5760 u63 63) u127 127),Z1379,Z1379⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6924 u70 70) u77 77),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3456⟩,⟨⟨Z546,(R (R Z4897 u63 63) u127 127),Z546,Z546⟩,⟨(R (R Z1763 u66 66) u97 97),Z5942,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7172,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3707⟩,⟨⟨(R u7 Z725 7),Z5201,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1993 7),(R Z6280 u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,(R Z7495 u101 101),Z2914,Z2914⟩,(R u69 Z3976 69)⟩,⟨⟨Z1078,(R (R Z5407 u63 63) u127 127),Z1078,Z1078⟩,⟨Z2249,Z6648,Z2249,Z2249⟩,⟨Z3124,Z7830,Z3124,Z3124⟩,(R u69 Z4344 69)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4749,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1450,(R (R Z5788 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u57 Z2518 57),(R (R Z6986 u70 70) u101 101),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩,⟨⟨Z574,Z4937,Z574,Z574⟩,⟨(R u100 Z1849 100),Z6024,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u100 Z2709 100),(R Z7235 u85 85),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3758⟩,⟨⟨(R u1 Z827 1),(R (R Z5234 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2083,Z6395,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7599 u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4056 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z5479,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2281,(R (R Z6719 u70 70) u85 85),Z2281,Z2281⟩,(R u126 Z3205 126),(R u69 Z4416 69)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4797,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u62 Z1520 62),Z5828,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2608,(R Z7047 u101 101),Z2608,Z2608⟩,Z3570⟩,⟨⟨Z611,Z4969,Z611,Z611⟩,⟨(R u100 Z1865 100),(R (R Z6080 u70 70) u101 101),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u126 Z2806 126),(R Z7329 u77 77),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3805⟩,⟨⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2166,(R (R Z6472 u85 85) u101 101),Z2166,Z2166⟩,⟨(R u121 Z2964 121),(R (R Z7661 u85 85) u101 101),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R u69 Z4192 69)⟩,⟨⟨(R u96 (R u84 Z1219 84) 96),Z5537,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6861,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3337,(R u69 Z4572 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u69 Z4652 69),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1313,(R (R Z5716 u63 63) u127 127),Z1313,Z1313⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6897 u70 70),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3415⟩,⟨⟨(R Z492 u66 66),Z4874,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u1 Z1672 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2660,(R Z7101 u101 101),Z2660,Z2660⟩,Z3645⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R (R Z5035 u63 63) u127 127),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R Z1971 u101 101),Z6224,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z7428 u85 85) u101 101),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z3863⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z5373,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2230,Z6584,Z2230,Z2230⟩,⟨(R u121 Z3059 121),Z7727,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4288 69)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u69 Z4712 69),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1389 u92 92),Z5771,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2495,(R (R Z6934 u70 70) u85 85),Z2495,Z2495⟩,Z3471⟩,⟨⟨Z553,(R (R Z4902 u63 63) u127 127),Z553,Z553⟩,⟨Z1782,Z5972,Z1782,Z1782⟩,⟨(R u84 Z2696 84),(R Z7177 u77 77),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3713⟩,⟨⟨(R Z779 u32 32),(R (R Z5207 u63 63) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2030,Z6300,Z2030,Z2030⟩,⟨Z2928,(R Z7510 u85 85),Z2928,Z2928⟩,(R u69 Z3996 69)⟩,⟨⟨Z1084,(R (R Z5417 u63 63) u127 127),Z1084,Z1084⟩,⟨Z2258,(R Z6664 u101 101),Z2258,Z2258⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7840 u101 101),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R u69 Z4360 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4774,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1469,(R (R Z5801 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u121 Z2538 121),(R (R Z7010 u70 70) u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3522⟩,⟨⟨Z581,Z4943,Z581,Z581⟩,⟨(R u100 Z1853 100),(R Z6041 u70 70),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2719,Z7262,Z2719,Z2719⟩,Z3763⟩,⟨⟨Z881,Z5268,Z881,Z881⟩,⟨(R u57 Z2095 57),Z6424,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),Z7615,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 Z4080 69)⟩,⟨⟨(R u7 Z1139 7),Z5490,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2285 100),(R Z6758 u101 101),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3302 126),(R u69 Z4524 69)⟩⟩,⟨⟨⟨Z452,Z4804,Z452,Z452⟩,⟨(R Z1574 u32 32),(R (R Z5834 u63 63) u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2613,(R Z7059 u77 77),Z2613,Z2613⟩,Z3586⟩,⟨⟨(R Z621 u5 5),Z4975,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u100 Z1869 100),(R Z6095 u70 70),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2813 126),(R (R Z7347 u77 77) u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3826⟩,⟨⟨(R u84 Z952 84),Z5317,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2185,(R Z6488 u85 85),Z2185,Z2185⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7675 u85 85) u101 101),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R u69 Z4220 69)⟩,⟨⟨Z1235,Z5544,Z1235,Z1235⟩,⟨(R u126 Z2380 126),(R Z6871 u101 101),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3355,(R (R u69 (R Z4588 u63 63) 69) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4668 69),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5743,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2454,(R (R Z6901 u70 70) u77 77),Z2454,Z2454⟩,Z3427⟩,⟨⟨Z518,Z4884,Z518,Z518⟩,⟨Z1717,(R (R Z5868 u63 63) u127 127),Z1717,Z1717⟩,⟨Z2664,(R Z7122 u101 101),Z2664,Z2664⟩,Z3663⟩,⟨⟨(R u7 Z710 7),(R (R Z5053 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6244 u77 77),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2888,(R Z7468 u101 101),Z2888,Z2888⟩,Z3874⟩,⟨⟨Z1032,Z5380,Z1032,Z1032⟩,⟨Z2238,Z6600,Z2238,Z2238⟩,⟨(R u28 Z3081 28),(R Z7776 u101 101),(R u28 Z3081 28),(R u28 Z3081 28)⟩,(R u69 Z4304 69)⟩⟩,⟨⟨⟨Z267,(R (R u69 (R Z4728 u63 63) 69) u127 127),Z267,Z267⟩,⟨Z1393,Z5777,Z1393,Z1393⟩,⟨Z2504,(R Z6955 u70 70),Z2504,Z2504⟩,Z3489⟩,⟨⟨(R u28 Z558 28),Z4926,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1790 u36 36),Z5996,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2700 100),(R Z7190 u85 85),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3719⟩,⟨⟨Z797,(R (R Z5221 u63 63) u127 127),Z797,Z797⟩,⟨(R Z2052 u36 36),Z6324,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2938 57),(R Z7533 u101 101),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R u69 Z4024 69)⟩,⟨⟨(R Z1098 u54 54),Z5460,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2271,Z6688,Z2271,Z2271⟩,⟨(R u62 Z3190 62),Z7850,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R u69 Z4380 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4782,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5810 u63 63) u127 127),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2576,(R (R Z7023 u70 70) u101 101),Z2576,Z2576⟩,Z3545⟩,⟨⟨(R Z595 u92 92),Z4949,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1857 100),(R Z6048 u70 70),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2743 u54 54),(R Z7293 u77 77),(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3780⟩,⟨⟨(R Z888 u20 20),Z5280,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u121 Z2121 121),Z6440,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),(R Z7621 u101 101),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4096 69)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2291,(R Z6775 u77 77),Z2291,Z2291⟩,(R u126 (R u96 Z3306 96) 126),(R u69 Z4540 69)⟩⟩,⟨⟨⟨Z459,(R (R Z4825 u63 63) u127 127),Z459,Z459⟩,⟨(R u96 Z1580 96),(R (R Z5846 u63 63) u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2623,(R Z7066 u77 77),Z2623,Z2623⟩,Z3596⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨Z1888,Z6155,Z1888,Z1888⟩,⟨Z2821,(R (R Z7377 u77 77) u101 101),Z2821,Z2821⟩,Z3830⟩,⟨⟨(R u84 Z1000 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7683 u85 85),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R u69 Z4236 69)⟩,⟨⟨(R u121 Z1265 121),Z5561,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2388 126),(R Z6884 u70 70),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3373,(R u69 Z4612 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4628 69),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z1290 28),Z5577,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2396,(R (R Z6889 u70 70) u85 85),Z2396,Z2396⟩,Z3384⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨(R u96 Z1652 96),(R (R Z5852 u63 63) u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2632,(R Z7076 u101 101),Z2632,Z2632⟩,Z3611⟩,⟨⟨(R Z675 u46 46),Z5015,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1925,(R Z6188 u85 85),Z1925,Z1925⟩,⟨(R Z2851 u63 63),(R (R Z7386 u77 77) u101 101),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z3840⟩,⟨⟨(R u84 Z1009 84),Z5333,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨(R u57 Z3032 57),(R Z7706 u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R u69 (R Z4252 u63 63) 69) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u69 (R Z4692 u63 63) 69) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1349 28),Z5754,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6919 u70 70) u77 77),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3446⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z4893 u63 63) u127 127),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u100 Z1750 100),Z5902,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2671,(R Z7161 u101 101),Z2671,Z2671⟩,Z3690⟩,⟨⟨(R u7 Z720 7),Z5197,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),(R Z6268 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7481,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z3879⟩,⟨⟨(R Z1049 u5 5),Z5399,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2245,Z6636,Z2245,Z2245⟩,⟨(R Z3120 u92 92),Z7792,(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R u69 Z4332 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4737,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5785 u63 63) u127 127),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u57 Z2512 57),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3501⟩,⟨⟨(R u28 Z565 28),Z4934,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1846 100),Z6012,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 Z2706 100),(R Z7221 u101 101),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3738⟩,⟨⟨(R u1 Z817 1),Z5231,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z2068 100),(R Z6356 u85 85),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2944 57),Z7566,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R u69 Z4044 69)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z5470,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u100 Z2277 100),Z6708,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u126 Z3201 126),(R u69 Z4404 69)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4792,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1510 62),Z5819,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2602,(R Z7032 u70 70),Z2602,Z2602⟩,Z3563⟩,⟨⟨Z602,Z4963,Z602,Z602⟩,⟨(R u100 Z1862 100),(R Z6076 u70 70),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2771 u85 85) u101 101),(R (R Z7320 u77 77) u85 85),(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,Z3793⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z5302 u63 63) u127 127),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R Z2159 u46 46),(R Z6468 u85 85),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2961 121),(R Z7639 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4116 69)⟩,⟨⟨(R (R Z1203 u20 20) u32 32),(R (R Z5507 u63 63) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2318 u46 46),(R (R Z6823 u85 85) u101 101),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3325,(R u69 Z4560 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4640 69),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z1300 28),(R (R Z5585 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2405,(R Z6894 u70 70),Z2405,Z2405⟩,Z3390⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z4867 u63 63) u127 127),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R Z5859 u63 63) u127 127),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2646,Z7084,Z2646,Z2646⟩,Z3632⟩,⟨⟨Z691,(R (R Z5020 u63 63) u127 127),Z691,Z691⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6212 u101 101),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7395 u77 77),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z3860⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z5366,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2224,(R Z6577 u101 101),Z2224,Z2224⟩,⟨(R u121 Z3047 121),(R Z7720 u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R u69 Z4276 69)⟩⟩,⟨⟨⟨Z141,(R u69 Z4704 69),Z141,Z141⟩,⟨Z1384,(R (R Z5767 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2485,(R (R (R Z6926 u70 70) u77 77) u101 101),Z2485,Z2485⟩,Z3458⟩,⟨⟨(R u28 Z549 28),Z4899,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1765,(R Z5956 u70 70),Z1765,Z1765⟩,⟨Z2693,(R Z7173 u77 77),Z2693,Z2693⟩,Z3708⟩,⟨⟨Z758,Z5202,Z758,Z758⟩,⟨(R u7 Z1995 7),(R Z6284 u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2925,Z7498,Z2925,Z2925⟩,(R u69 Z3984 69)⟩,⟨⟨Z1079,(R (R Z5411 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2252,Z6652,Z2252,Z2252⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7831,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R u69 Z4348 69)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4750 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1455,(R (R Z5795 u63 63) u127 127),Z1455,Z1455⟩,⟨(R u57 Z2521 57),(R Z6988 u70 70),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3517⟩,⟨⟨Z576,Z4938,Z576,Z576⟩,⟨(R u100 Z1850 100),Z6028,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u84 Z2710 84),(R Z7236 u85 85),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3759⟩,⟨⟨Z833,Z5261,Z833,Z833⟩,⟨(R u57 Z2086 57),(R Z6404 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),Z7602,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R u69 Z4060 69)⟩,⟨⟨(R u7 Z1132 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2282 100),(R (R Z6725 u70 70) u101 101),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3207 126),(R (R u69 (R Z4420 u63 63) 69) u127 127)⟩⟩,⟨⟨⟨Z440,(R (R Z4798 u63 63) u127 127),Z440,Z440⟩,⟨Z1553,Z5829,Z1553,Z1553⟩,⟨Z2610,Z7051,Z2610,Z2610⟩,Z3581⟩,⟨⟨Z615,Z4972,Z615,Z615⟩,⟨(R u100 Z1866 100),(R Z6084 u70 70),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2807 126),(R (R Z7334 u77 77) u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3806⟩,⟨⟨(R Z941 u20 20),(R (R Z5311 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2175,(R Z6476 u85 85),Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7667 u85 85) u101 101),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R u69 Z4196 69)⟩,⟨⟨(R u84 Z1221 84),Z5538,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6863 u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3351,(R u69 Z4576 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4656 69),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,(R (R Z5724 u63 63) u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6898 u70 70),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3422⟩,⟨⟨Z503,(R (R Z4875 u63 63) u127 127),Z503,Z503⟩,⟨(R u1 Z1674 1),Z5863,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2661,(R (R Z7112 u85 85) u101 101),Z2661,Z2661⟩,Z3647⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R (R Z5041 u63 63) u127 127),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6232,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2878,(R Z7438 u101 101),Z2878,Z2878⟩,Z3866⟩,⟨⟨Z1025,Z5375,Z1025,Z1025⟩,⟨Z2233,Z6588,Z2233,Z2233⟩,⟨(R u121 Z3060 121),Z7728,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4292 69)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R u69 Z4716 69),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1390 u92 92),Z5772,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2501,(R Z6937 u70 70),Z2501,Z2501⟩,Z3472⟩,⟨⟨(R u28 Z554 28),(R (R Z4903 u63 63) u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1787 u36 36),Z5980,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2697,(R (R Z7182 u77 77) u101 101),Z2697,Z2697⟩,Z3715⟩,⟨⟨Z780,Z5208,Z780,Z780⟩,⟨Z2033,(R Z6304 u85 85),Z2033,Z2033⟩,⟨Z2929,(R Z7516 u101 101),Z2929,Z2929⟩,(R u69 Z4008 69)⟩,⟨⟨Z1087,Z5426,Z1087,Z1087⟩,⟨Z2261,(R Z6672 u101 101),Z2261,Z2261⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7844,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R u69 Z4364 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4775,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1470,Z5804,Z1470,Z1470⟩,⟨(R u121 Z2544 121),(R Z7014 u70 70),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩,⟨⟨Z583,Z4945,Z583,Z583⟩,⟨(R u100 Z1854 100),(R Z6043 u70 70),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2735,Z7287,Z2735,Z2735⟩,Z3775⟩,⟨⟨Z882,Z5270,Z882,Z882⟩,⟨(R u57 Z2100 57),(R Z6428 u101 101),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),(R Z7618 u101 101),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R u69 Z4084 69)⟩,⟨⟨(R u7 Z1141 7),Z5491,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2286 100),Z6759,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 (R u96 Z3303 96) 126),(R u69 Z4528 69)⟩⟩,⟨⟨⟨Z453,Z4806,Z453,Z453⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5836 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2619,(R (R Z7062 u77 77) u101 101),Z2619,Z2619⟩,Z3589⟩,⟨⟨(R Z623 u5 5),Z4976,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u100 Z1870 100),(R Z6100 u70 70),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u126 Z2815 126),(R (R Z7364 u77 77) u101 101),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3827⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5318,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2186,(R Z6492 u85 85),Z2186,Z2186⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7676 u85 85) u101 101),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4224 69)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5550 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2382 126),Z6878,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3357,(R u69 Z4596 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R u69 (R Z4672 u63 63) 69) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R (R Z5746 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2459,(R (R Z6905 u70 70) u85 85),Z2459,Z2459⟩,Z3428⟩,⟨⟨Z519,Z4886,Z519,Z519⟩,⟨Z1729,(R (R Z5870 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2665,(R Z7139 u101 101),Z2665,Z2665⟩,Z3665⟩,⟨⟨(R u7 Z713 7),(R (R Z5055 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1976 u70 70),(R (R Z6245 u77 77) u85 85),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2897,(R Z7474 u101 101),Z2897,Z2897⟩,Z3875⟩,⟨⟨Z1038,(R (R Z5381 u63 63) u127 127),Z1038,Z1038⟩,⟨Z2239,Z6612,Z2239,Z2239⟩,⟨(R u28 Z3091 28),(R Z7782 u101 101),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R u69 Z4308 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R u69 (R Z4732 u63 63) 69) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u28 Z1397 28),(R (R Z5778 u63 63) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2505,(R Z6957 u70 70),Z2505,Z2505⟩,Z3491⟩,⟨⟨(R u28 Z560 28),Z4927,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1791,Z6004,Z1791,Z1791⟩,⟨(R u84 Z2701 84),(R Z7196 u101 101),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3722⟩,⟨⟨(R u96 Z800 96),Z5225,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z2053 u36 36),(R Z6328 u101 101),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2939 57),(R Z7552 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4028 69)⟩,⟨⟨(R Z1100 u54 54),Z5461,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2272,Z6692,Z2272,Z2272⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7852,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,(R u69 Z4384 69)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4783 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R Z5813 u63 63) u127 127),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R Z2581 u54 54),(R (R Z7024 u70 70) u101 101),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3546⟩,⟨⟨(R Z596 u92 92),Z4950,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1858 100),(R Z6052 u70 70),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2744 u54 54),(R (R Z7295 u77 77) u85 85),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3782⟩,⟨⟨(R u84 Z901 84),(R (R Z5284 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7628,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4100 69)⟩,⟨⟨(R u7 Z1148 7),Z5499,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R Z6781 u85 85),Z2295,Z2295⟩,Z3317,(R u69 Z4544 69)⟩⟩,⟨⟨⟨Z460,Z4853,Z460,Z460⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5848,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2625,(R Z7067 u77 77),Z2625,Z2625⟩,Z3606⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R Z1893 u5 5),Z6163,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2825,(R Z7379 u77 77),Z2825,Z2825⟩,Z3833⟩,⟨⟨(R u84 Z1002 84),Z5329,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2194,(R Z6509 u101 101),Z2194,Z2194⟩,⟨Z3018,(R Z7685 u85 85),Z3018,Z3018⟩,(R u69 Z4240 69)⟩,⟨⟨(R u121 Z1268 121),Z5562,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2390 126),(R (R Z6885 u70 70) u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3375,(R u69 Z4616 69)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u69 Z4632 69),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u28 Z1291 28),Z5578,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2401,(R Z6890 u70 70),Z2401,Z2401⟩,Z3385⟩,⟨⟨Z482,Z4863,Z482,Z482⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5855,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2634,Z7077,Z2634,Z2634⟩,Z3613⟩,⟨⟨(R Z676 u46 46),Z5016,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1928,Z6192,Z1928,Z1928⟩,⟨Z2852,(R Z7392 u77 77),Z2852,Z2852⟩,Z3841⟩,⟨⟨(R u84 Z1012 84),Z5335,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2219,Z6528,Z2219,Z2219⟩,⟨(R u57 Z3033 57),(R Z7712 u101 101),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4256 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4693,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1350 28),Z5758,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3452⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4895,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u100 Z1752 100),Z5926,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2677,Z7168,Z2677,Z2677⟩,Z3691⟩,⟨⟨(R u7 Z722 7),Z5198,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1990 7),(R (R Z6272 u77 77) u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2910,Z7484,Z2910,Z2910⟩,Z3881⟩,⟨⟨Z1076,Z5400,Z1076,Z1076⟩,⟨Z2246,Z6640,Z2246,Z2246⟩,⟨(R Z3121 u92 92),Z7815,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R u69 Z4336 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4745,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5786,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u57 Z2515 57),(R (R Z6978 u70 70) u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3503⟩,⟨⟨(R u28 Z566 28),Z4935,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1847 100),Z6016,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u84 Z2707 84),(R (R Z7232 u85 85) u101 101),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3739⟩,⟨⟨(R u1 Z823 1),Z5232,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z2073 100),Z6360,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2945 57),(R (R Z7572 u85 85) u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4045 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5471,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2278,Z6712,Z2278,Z2278⟩,(R u126 Z3202 126),(R u69 Z4408 69)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4793,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1518 62),(R (R Z5822 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2605,(R Z7034 u70 70),Z2605,Z2605⟩,Z3566⟩,⟨⟨Z603,Z4964,Z603,Z603⟩,⟨(R u100 Z1863 100),(R (R Z6077 u70 70) u101 101),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u126 Z2800 126),(R (R Z7326 u77 77) u101 101),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3801⟩,⟨⟨Z917,(R (R Z5306 u63 63) u127 127),Z917,Z917⟩,⟨(R Z2161 u46 46),(R (R Z6469 u85 85) u101 101),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2962 121),(R Z7641 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R Z1205 u20 20),(R (R Z5508 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2320 u46 46),(R Z6833 u101 101),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3326,(R u69 Z4564 69)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4644 69),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u28 Z1302 28),(R (R Z5586 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2428,(R (R Z6895 u70 70) u101 101),Z2428,Z2428⟩,Z3412⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4869,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z7086,Z2649,Z2649⟩,Z3642⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5022,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6216,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z7405 u101 101),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,Z3861⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z5370,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2225,(R Z6579 u101 101),Z2225,Z2225⟩,⟨(R u121 Z3048 121),(R Z7721 u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4280 69)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R u69 (R Z4708 u63 63) 69) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1386,Z5768,Z1386,Z1386⟩,⟨Z2487,(R (R Z6928 u70 70) u77 77),Z2487,Z2487⟩,Z3469⟩,⟨⟨Z551,(R (R Z4900 u63 63) u127 127),Z551,Z551⟩,⟨Z1776,Z5964,Z1776,Z1776⟩,⟨Z2694,(R Z7174 u77 77),Z2694,Z2694⟩,Z3710⟩,⟨⟨Z762,Z5205,Z762,Z762⟩,⟨(R u7 Z1996 7),(R Z6288 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2926,(R (R Z7506 u85 85) u101 101),Z2926,Z2926⟩,(R u69 Z3988 69)⟩,⟨⟨Z1081,(R (R Z5414 u63 63) u127 127),Z1081,Z1081⟩,⟨Z2254,(R Z6656 u101 101),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7837 u101 101),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R u69 Z4352 69)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4768,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1461,Z5799,Z1461,Z1461⟩,⟨(R u57 Z2525 57),(R Z6990 u70 70),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3519⟩,⟨⟨Z577,Z4941,Z577,Z577⟩,⟨(R u100 Z1851 100),(R Z6036 u70 70),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z7242 u101 101),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,Z3760⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),(R Z7606 u101 101),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R u69 Z4064 69)⟩,⟨⟨(R u7 Z1135 7),Z5484,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2283 100),(R Z6736 u85 85),(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u126 (R Z3210 u94 94) 126),(R u69 Z4516 69)⟩⟩,⟨⟨⟨Z443,Z4802,Z443,Z443⟩,⟨Z1564,Z5832,Z1564,Z1564⟩,⟨Z2611,(R Z7054 u77 77),Z2611,Z2611⟩,Z3583⟩,⟨⟨Z618,Z4973,Z618,Z618⟩,⟨(R u100 Z1867 100),(R Z6087 u70 70),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u126 Z2809 126),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3821⟩,⟨⟨(R Z942 u20 20),(R (R Z5312 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2177,(R Z6480 u85 85),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7673 u85 85) u101 101),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R u69 Z4200 69)⟩,⟨⟨(R u96 Z1223 96),(R (R Z5541 u63 63) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6869 u101 101),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3352,(R u69 Z4580 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4660 69),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5731 u63 63) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6899 u70 70),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3424⟩,⟨⟨Z514,(R (R Z4882 u63 63) u127 127),Z514,Z514⟩,⟨Z1680,Z5866,Z1680,Z1680⟩,⟨Z2662,(R Z7114 u85 85),Z2662,Z2662⟩,Z3649⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R (R Z5046 u63 63) u127 127),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R (R Z1973 u70 70) u101 101),(R Z6236 u77 77),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2884,(R Z7455 u101 101),Z2884,Z2884⟩,Z3868⟩,⟨⟨Z1027,Z5376,Z1027,Z1027⟩,⟨Z2236,Z6592,Z2236,Z2236⟩,⟨Z3071,Z7730,Z3071,Z3071⟩,(R u69 Z4296 69)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R u69 (R Z4720 u63 63) 69) u127 127),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1391 u92 92),(R (R Z5773 u63 63) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2502,(R (R Z6940 u70 70) u101 101),Z2502,Z2502⟩,Z3473⟩,⟨⟨Z555,Z4921,Z555,Z555⟩,⟨(R Z1788 u36 36),(R Z5984 u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2698 100),(R Z7184 u77 77),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3716⟩,⟨⟨(R Z783 u32 32),Z5215,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2044,Z6308,Z2044,Z2044⟩,⟨Z2930,Z7518,Z2930,Z2930⟩,(R u69 Z4012 69)⟩,⟨⟨Z1088,(R (R Z5430 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2269,Z6676,Z2269,Z2269⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7846,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4777,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1471,(R (R Z5806 u63 63) u127 127),Z1471,Z1471⟩,⟨(R (R Z2556 u81 81) u97 97),(R (R Z7016 u70 70) u101 101),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3531⟩,⟨⟨Z585,Z4946,Z585,Z585⟩,⟨(R u100 Z1855 100),(R Z6044 u70 70),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2740 u54 54),Z7288,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3776⟩,⟨⟨(R Z885 u20 20),Z5275,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2112 121),Z6432,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2954 121),(R Z7619 u101 101),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4088 69)⟩,⟨⟨(R u7 Z1143 7),Z5492,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2287,Z6762,Z2287,Z2287⟩,(R u126 Z3304 126),(R u69 Z4532 69)⟩⟩,⟨⟨⟨Z456,Z4811,Z456,Z456⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5837 u63 63) u127 127),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2620,(R Z7063 u77 77),Z2620,Z2620⟩,Z3594⟩,⟨⟨(R Z625 u5 5),Z4977,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1879,Z6115,Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R (R Z7371 u77 77) u101 101),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3828⟩,⟨⟨(R u84 Z997 84),Z5324,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2187,Z6500,Z2187,Z2187⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7677 u85 85) u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4228 69)⟩,⟨⟨(R u57 Z1242 57),Z5552,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),Z6879,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3359,(R u69 Z4604 69)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u69 Z4680 69),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1343 28),(R (R Z5749 u63 63) u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2461,(R Z6909 u70 70),Z2461,Z2461⟩,Z3441⟩,⟨⟨Z529,Z4887,Z529,Z529⟩,⟨Z1730,(R (R Z5871 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2666,Z7143,Z2666,Z2666⟩,Z3675⟩,⟨⟨(R u7 Z714 7),(R (R Z5056 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1981 7),(R (R Z6248 u77 77) u85 85),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7475 u101 101),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3876⟩,⟨⟨(R Z1044 u5 5),Z5388,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,⟨(R Z3092 u64 64),(R Z7783 u101 101),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R u69 (R Z4312 u63 63) 69) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4734,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u28 Z1398 28),Z5779,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2506,(R Z6963 u70 70),Z2506,Z2506⟩,Z3495⟩,⟨⟨(R u28 Z562 28),Z4931,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1799 100),(R Z6005 u101 101),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7200,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3733⟩,⟨⟨(R u96 Z803 96),Z5227,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2054,Z6336,Z2054,Z2054⟩,⟨(R u57 Z2940 57),(R Z7553 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4032 69)⟩,⟨⟨(R Z1101 u54 54),(R (R Z5463 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u100 Z2273 100),Z6700,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3195 126),(R u69 Z4392 69)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4785,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5814,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨(R Z2582 u54 54),(R (R Z7025 u70 70) u101 101),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3547⟩,⟨⟨(R Z597 u92 92),(R (R Z4951 u63 63) u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1859 100),(R (R Z6056 u70 70) u85 85),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2766 u101 101),(R Z7298 u77 77),(R Z2766 u101 101),(R Z2766 u101 101)⟩,Z3783⟩,⟨⟨(R u84 Z903 84),(R (R Z5291 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R u121 Z2958 121),Z7630,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4104 69)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R Z6787 u101 101),Z2310,Z2310⟩,Z3318,(R u69 Z4548 69)⟩⟩,⟨⟨⟨Z461,(R (R Z4858 u63 63) u127 127),Z461,Z461⟩,⟨(R u96 Z1640 96),(R (R Z5849 u63 63) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2626,Z7068,Z2626,Z2626⟩,Z3608⟩,⟨⟨Z657,(R (R Z5011 u63 63) u127 127),Z657,Z657⟩,⟨(R Z1894 u5 5),(R Z6172 u77 77),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2826,(R (R Z7383 u77 77) u101 101),Z2826,Z2826⟩,Z3835⟩,⟨⟨(R u84 Z1003 84),Z5330,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2198,(R Z6511 u101 101),Z2198,Z2198⟩,⟨(R u57 Z3020 57),(R Z7686 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4244 69)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2391 126),(R Z6886 u70 70),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3376,(R (R Z4617 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24851 ok24851)
