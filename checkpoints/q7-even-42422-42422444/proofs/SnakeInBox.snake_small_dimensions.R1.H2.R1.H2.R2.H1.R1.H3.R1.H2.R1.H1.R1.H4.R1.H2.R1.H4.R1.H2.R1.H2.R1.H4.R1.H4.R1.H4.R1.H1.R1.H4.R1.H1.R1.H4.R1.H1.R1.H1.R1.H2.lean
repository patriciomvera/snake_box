import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s41458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8781505937789120135176) (lf 90117)) (node (lf 1324114369164140578) (lf 1117021359777448042) (lf 882809986475393086) (lf 1324114369164140578)) (node (lf 55531042054213) (lf 9150666023434607001652) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007335) (lf 8855473108646722584676) (lf 15504007335) (lf 15504007335))) (node (node (lf 614411) (lf 3391859) (lf 855760900920426508) (lf 614411)) (node (lf 103915460059277) (lf 8265096191712208519192) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921869) (lf 1080963974583681078) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 137998775795732) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 94566456066059) (lf 6493992586751244533782) (lf 10403111059)) (node (lf 12550856883) (lf 85770363420700) (lf 12550856883) (lf 12550856883)) (node (lf 8855378520966094717072) (lf 1117004865827602496) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2039929) (lf 1130517866820010022) (lf 2039929) (lf 2039929))) (node (node (lf 85772310036618) (lf 9329164352) (lf 936838888352776228) (lf 85772310036618)) (node (lf 16711622809) (lf 8855491092258906521644) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 1080973870188331080) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 7453115184498247565320) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3260747) (lf 828739301008375820) (lf 1138823)) (node (lf 1515687) (lf 7822194189957278826520) (lf 1515687) (lf 1515687)) (node (lf 5839069251) (lf 954863182198341686) (lf 5839069251) (lf 5839069251)) (node (lf 16712081637) (lf 1117024657439916144) (lf 16712081637) (lf 16712081637))) (node (node (lf 6346382602072256233604) (lf 109960223064075) (lf 882787994900283412) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 9150611964845915668504) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301325) (lf 8633977048683239768122) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194321) (lf 1130493676490096662) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 900819990092513334) (lf 882787996242837526) (lf 1237015)) (node (lf 1098979476296319140) (lf 810742499382820908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 117656200593472) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126034063100707004) (lf 1130504673351368752) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2080595991) (lf 963886877550231636) (lf 909818390100131878) (lf 2080595991)) (node (lf 9224227824150619963546) (lf 9150404814656219037748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 8265105231896812109908) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 1071931485487005704) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 7010456379322219577356) (lf 1409392645)) (node (lf 58827831877675) (lf 819738699360550936) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973286921) (lf 7822338321638029361206) (lf 5973286921) (lf 5973286921)) (node (lf 13355938164155175485482) (lf 1130504670667014152) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187979) (lf 810733698323546123) (lf 1071947978161569812) (lf 1187979)) (node (lf 16040452263) (lf 810733703289798684) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 1035930175722438714) (lf 778319) (lf 778319)) (node (lf 2007251) (lf 1130500273828397082) (lf 2007251) (lf 2007251))) (node (node (lf 963870386017198214) (lf 1035930177937129530) (lf 765696604954247194) (lf 963870386017198214)) (node (lf 100617327796375) (lf 963864884029161516) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 1080989262411497536) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 1130525564609478712) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1080981567373705302) (lf 936842186887659562) (lf 2617548835)) (node (lf 69823350956063) (lf 1053941275965259828) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 1080980467258097748) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 693629115311538184) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3391845) (lf 7453250294686092181516) (lf 1122313)) (node (lf 8633913990596238000266) (lf 963853888912883736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99739700883462732043010058) (lf 963870384271835190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 1130488178260787212) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 900814488306286603) (lf 882809985133166612) (lf 5436219409)) (node (lf 16174686383) (lf 1035913683047809052) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 954873077803057216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 1103489671851704356) (lf 2007221) (lf 2007221))) (node (node (lf 101715094462601) (lf 9328869440) (lf 7231889378995314442276) (lf 101715094462601)) (node (lf 66524816023607) (lf 8634040091381441675308) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106505241) (lf 8265096218100487585864) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227913) (lf 138002265997386) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 9329164378) (lf 7231979461982978293816) (lf 55528894275619)) (node (lf 4362592305) (lf 8855401024664405458996) (lf 4362592305) (lf 4362592305)) (node (lf 8634112179769926238370) (lf 126452293746778) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 6789194527430081380360) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 909801897425715208) (lf 155659)) (node (lf 12282290339) (lf 131950456062064) (lf 1071961172301512766) (lf 12282290339)) (node (lf 97926681115941660810297348) (lf 7379535399074901999670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526567) (lf 9150666049822886068324) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3539315) (lf 8781532961585907662860) (lf 1663115)) (node (lf 130304007577741) (lf 954846692342661144) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104460) (lf 954865381221597242) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994799) (lf 138000520839188) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 954862082686615563) (lf 747680007421476886) (lf 14161240211)) (node (lf 12550824083) (lf 1026906485403975708) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 1008922871206674496) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 1130534359494672422) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1286173) (lf 1026930672914726923) (lf 765703202024013862) (lf 1286173)) (node (lf 34638576050203) (lf 1080958477025542188) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 963882476483821644) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326229) (lf 675614712372822024) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3457357) (lf 936825693675880460) (lf 1204363)) (node (lf 1450149) (lf 6715425574329711493144) (lf 1450149) (lf 1450149)) (node (lf 6912925763) (lf 1026920777310011446) (lf 6912925763) (lf 6912925763)) (node (lf 1876169) (lf 137997836255240) (lf 1876169) (lf 1876169))) (node (node (lf 7527046286980775231620) (lf 810731505138958360) (lf 855768595756695572) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 9150620972045170425880) (lf 7449468971) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 8486421110491804434490) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177905) (lf 1103483073842315286) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256632915856673923090) (lf 1080963973643681803) (lf 999881586957287446) (lf 10256632915856673923090)) (node (lf 34638441930791) (lf 9150404810258172526636) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531272257522401300) (lf 128649974726720) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523604031) (lf 1103496269726875696) (lf 8523604031) (lf 8523604031))) (node (node (lf 6375596055) (lf 1053958868151468043) (lf 6789194546121779052586) (lf 6375596055)) (node (lf 12685107373) (lf 7896044232040197341236) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 963886876946251860) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 6493929528659879837704) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 8781343810401557757964) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 8412535036313332006936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852041) (lf 918834387998048310) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207851638955) (lf 1130511267736879112) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433739) (lf 85766202163211) (lf 93464394285076) (lf 1433739)) (node (lf 35737416622125) (lf 819740902544556060) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 9150593969139103825978) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 1130514567479771162) (lf 2023635) (lf 2023635))) (node (node (lf 31337759301653) (lf 1116994971229945914) (lf 8191183115727181119514) (lf 31337759301653)) (node (lf 135801968320663) (lf 1053936877918748716) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1080990361923141696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 1130517868430622782) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 125351037190155) (lf 7674674293757002055728) (lf 11208532131)) (node (lf 69823216705567) (lf 7822320306140008218676) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321425) (lf 117656200626262) (lf 15101321425) (lf 15101321425)) (node (lf 3440941) (lf 6272640657369000624136) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1188989885118226436) (lf 3539301) (lf 6789194529629104635916) (lf 1188989885118226436)) (node (lf 26941055131661) (lf 1053925882802470936) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 9150593966940080570422) (lf 113813212455107) (lf 113813212455107)) (node (lf 8855504637150434525356) (lf 1130500272888872972) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14026940557) (lf 963864887317676076) (lf 936856480001851412) (lf 14026940557)) (node (lf 1080961229026328720) (lf 85770363207708) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353743) (lf 1026930672914726976) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 1130517866685792292) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 126452897726528) (lf 792723700276658212) (lf 32437673631771)) (node (lf 66524279119897) (lf 1053936877918961708) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287332377) (lf 8265105225299742343240) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178765) (lf 138002668650576) (lf 3178765) (lf 3178765))) (node (node (lf 10773348923200854310916) (lf 1080987063388209163) (lf 882806687940509752) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 98964502954036) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1117024657037197402) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178809) (lf 8781442887394336833544) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 999873890375893000) (lf 548883)) (node (lf 11879637157) (lf 136348771008632) (lf 999910174259609674) (lf 11879637157)) (node (lf 125908377247941) (lf 837769592289312822) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711999717) (lf 9150639029324633423974) (lf 16711999717) (lf 16711999717))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 8781559983183671934988) (lf 81000833945388945089052676)) (node (lf 8707709976289488486564) (lf 8855401009271242670104) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1026922976333267002) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080995317913600174) (lf 134703328296980) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46731190542357) (lf 1026919677798285323) (lf 8191147084731138834454) (lf 46731190542357)) (node (lf 31339638464533) (lf 1053928083168247836) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 1117009263874179136) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 1103489672254357546) (lf 2056413) (lf 2056413))) (node (node (lf 1279038238836817932) (lf 963882479503720524) (lf 7453313359374526644262) (lf 1279038238836817932)) (node (lf 1414164371814563866) (lf 7822239241346715402292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 792708304429285384) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3244369) (lf 6051207673089068548108) (lf 1597587)) (node (lf 12416589961) (lf 7527082313574408159256) (lf 12416589961) (lf 12416589961)) (node (lf 1468229559387799624) (lf 1116992771199598646) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 2040009) (lf 1103472077786349576) (lf 2040009) (lf 2040009))) (node (node (lf 647185) (lf 954846692946640920) (lf 792723697592205332) (lf 647185)) (node (lf 11879702699) (lf 1080947481909264408) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 8634031091878768312378) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130517865746268182) (lf 974899) (lf 974899))) (node (node (lf 10256777044239291965458) (lf 102263910039610) (lf 738675007189975066) (lf 10256777044239291965458)) (node (lf 93696104730989123407855638) (lf 7822257251347178405932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 1026943867054456896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1040481) (lf 1130525564072607792) (lf 1040481) (lf 1040481))) (node (node (lf 15100780689) (lf 116556688949259) (lf 7231952432688632627242) (lf 15100780689)) (node (lf 12684992669) (lf 900818886352961588) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424395685918) (lf 8855464092651374805076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162407) (lf 7453160220494521352200) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 738667310608580620) (lf 13221568645)) (node (lf 102815948431523) (lf 837753097870065688) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490495625) (lf 9150539923744552026166) (lf 13490495625) (lf 13490495625)) (node (lf 9224435015574619766954) (lf 134699301928968) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 909823886718533652) (lf 1695919)) (node (lf 62126769446929) (lf 9150422815860589019164) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 8634112156672061128762) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1130534358689366042) (lf 2056371) (lf 2056371))) (node (node (lf 48932092846103) (lf 102263910547514) (lf 8191210137324945391642) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 7822320301741961707564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1117021358502264896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 1130534361105285182) (lf 3293443) (lf 3293443))) (node (node (lf 11476983971) (lf 128649974726667) (lf 7231979457584931782704) (lf 11476983971)) (node (lf 96114251522628260181950494) (lf 8265060178308352278580) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 1053959969005453398) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 747672310840082440) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004101) (lf 3457387) (lf 792710506137124876) (lf 13490004101)) (node (lf 1351106279510458380) (lf 7822320290746845429784) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053955576194228418) (lf 1026920779055136822) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 69826572574823) (lf 1103489670241091596) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1450129) (lf 1008900880973791243) (lf 114355115524116) (lf 1450129)) (node (lf 3557187603) (lf 9150503880653881835548) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 109959619084352) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 1130534359360454692) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 131950455947328) (lf 8191183121224739258404) (lf 50031738740763)) (node (lf 101717107974297) (lf 1008900882987483180) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769417) (lf 1035937872303833160) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 138003608223832) (lf 3326221) (lf 3326221))) (node (node (lf 11611185285) (lf 123153758814219) (lf 909828285704781880) (lf 11611185285)) (node (lf 14161584323) (lf 9150593965840568942644) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1026943868799320160) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473723) (lf 7674674271766769500168) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 738667307118788620) (lf 1138821)) (node (lf 12416589991) (lf 7822122132363240767512) (lf 1071978764487606360) (lf 12416589991)) (node (lf 8412634141899923931268) (lf 9150422830154240180278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974503) (lf 1117019159881777254) (lf 1974503) (lf 1974503))) (node (node (lf 112711552868493) (lf 3187075) (lf 765694402843820052) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 83571340165144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 1116994970222854202) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211025) (lf 138003608223764) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801187861) (lf 1116991672963498036) (lf 8191183113528157863958) (lf 46732801187861)) (node (lf 1387139475112755220) (lf 7896017206044386557996) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430134467) (lf 1035945568885194816) (lf 14430134467) (lf 14430134467)) (node (lf 2007229) (lf 138000118513706) (lf 2007229) (lf 2007229))) (node (node (lf 14832345243) (lf 1080976068271767563) (lf 8781478932684030279718) (lf 14832345243)) (node (lf 105015911276699) (lf 8412535051706494795828) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 1026932873683042380) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 909801896485748744) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3424597) (lf 8191029985643268849676) (lf 872488965)) (node (lf 828759099600830600) (lf 8855247886883911794712) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5973286981) (lf 8265042165009354391606) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545429098570) (lf 1130496974085505032) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385055) (lf 1026904284635267083) (lf 828753594659684372) (lf 385055)) (node (lf 11745452199) (lf 774704906270769180) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 8634040099078023069754) (lf 7449747535) (lf 7449747535)) (node (lf 1666396739890462770) (lf 1130534358420930582) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782145171) (lf 963872580610506763) (lf 747682206444732442) (lf 118209782145171)) (node (lf 105015777091735) (lf 8633913990591875072044) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 1117015860944044096) (lf 52232775720983) (lf 52232775720983)) (node (lf 991297) (lf 1103496270263746616) (lf 991297) (lf 991297))) (node (node (lf 15033663640) (lf 1026938371845161046) (lf 7453367404769078444074) (lf 15033663640)) (node (lf 35738356244511) (lf 98962086821940) (lf 35738356244511) (lf 35738356244511)) (node (lf 15034212566) (lf 1035944470984310868) (lf 15034212566) (lf 15034212566)) (node (lf 3309863) (lf 8781325793804024987656) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882795696314450053) (lf 3318163) (lf 747674509863337996) (lf 882795696314450053)) (node (lf 129205167022243) (lf 837753102030815256) (lf 129205167022243) (lf 129205167022243)) (node (lf 50032947060803) (lf 8412679167994082541622) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726093) (lf 1130534357481406472) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288473613) (lf 85770362912779) (lf 882806686598234132) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 963856087936139292) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62127843418185) (lf 9150639005135377612858) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056518695862450) (lf 1130500274499485732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48932092846089) (lf 116557561364544) (lf 999883785980543002) (lf 48932092846089)) (node (lf 35737953558581) (lf 918828888023990316) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 136347898544192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 138001863344196) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 136347495645195) (lf 909823887658270768) (lf 15235113123)) (node (lf 12819284142) (lf 8265096207105371308084) (lf 12819284142) (lf 12819284142)) (node (lf 15772459235) (lf 1117015860944044122) (lf 15772459235) (lf 15772459235)) (node (lf 3326257) (lf 7453250292487068925960) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1138699) (lf 3285391) (lf 8191183108030599725068) (lf 1138699)) (node (lf 97318390292621) (lf 9150485864056349065240) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053954476615417994) (lf 1035927978309894198) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826438324271) (lf 134699570364428) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 1053936880133685292) (lf 7010456384819777716246) (lf 1543675923)) (node (lf 12282405043) (lf 8265105201110486532124) (lf 12282405043) (lf 12282405043)) (node (lf 123709085524113) (lf 1008918473160097856) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 1130504672680280102) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 136347495432203) (lf 882795692824231972) (lf 85232590957989897477251082)) (node (lf 136901614297241) (lf 8634112148975479734316) (lf 136901614297241) (lf 136901614297241)) (node (lf 103971162662587912732344344) (lf 9150611991234194735176) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260687) (lf 630578715964833800) (lf 3260687) (lf 3260687))) (node (node (lf 8412526040113556504708) (lf 125352782102539) (lf 999900278654959672) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8855473082258443518004) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 9150666047623862812768) (lf 7986864231) (lf 7986864231)) (node (lf 3211583) (lf 7453340364479616499720) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7674728314962298044424) (lf 155653)) (node (lf 1324114369164197927) (lf 128651317035019) (lf 909831584239665214) (lf 1324114369164197927)) (node (lf 55530236715013) (lf 1080962875072053300) (lf 55530236715013) (lf 55530236715013)) (node (lf 16577847527) (lf 1035953267077333092) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155211) (lf 3424627) (lf 7453367388276404027404) (lf 1155211)) (node (lf 130303739125901) (lf 8412670144302153367576) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 1116992771602710582) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 137999044263956) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013723795) (lf 94567329153068) (lf 738672808166719510) (lf 12013723795)) (node (lf 12282388643) (lf 9150593952646429409308) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609906933904) (lf 112158642372672) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8120901689) (lf 134701315194918) (lf 8120901689) (lf 8120901689))) (node (node (lf 102265051635850) (lf 954873081225707592) (lf 999889283538681892) (lf 102265051635850)) (node (lf 1116994424628740248) (lf 9150638997438796218412) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 52232909840411) (lf 1117002667207360584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 7674476113383164837896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3293515) (lf 855760899175251980) (lf 1204359)) (node (lf 1368201) (lf 774702704831594520) (lf 1368201) (lf 1368201)) (node (lf 6912811075) (lf 963870381587300406) (lf 6912811075) (lf 6912811075)) (node (lf 16175112393) (lf 1103458883646619656) (lf 16175112393) (lf 16175112393))) (node (node (lf 7526974222789667537028) (lf 117656804573195) (lf 909809593067159572) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1026904286380720152) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323533) (lf 900822188511789114) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194289) (lf 1130494776001740822) (lf 16175194289) (lf 16175194289))) (node (node (lf 30238650343447) (lf 900819990360948790) (lf 909809594007109654) (lf 30238650343447)) (node (lf 1098981675319574692) (lf 6863008545114027376684) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1531272257522516036) (lf 123151745499200) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800671) (lf 1130507971886301232) (lf 8523800671) (lf 8523800671))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 936839987864404006) (lf 4228112411)) (node (lf 9224218816401005428890) (lf 819754096684089396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 8412679184486756958292) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375389) (lf 5682272789415183171592) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 7453178237092054122508) (lf 2483134469)) (node (lf 58827831861283) (lf 7527091320773662916632) (lf 58827831861283) (lf 58827831861283)) (node (lf 48933703852101) (lf 7896125297933001785398) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 1103486371437723656) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 810733704162213916) (lf 792726996127137812) (lf 1187975)) (node (lf 16040583343) (lf 819740898383806492) (lf 16040583343) (lf 16040583343)) (node (lf 909391) (lf 1053944574500356154) (lf 909391) (lf 909391)) (node (lf 2007219) (lf 1130504671874973722) (lf 2007219) (lf 2007219))) (node (node (lf 963870385950048390) (lf 1053944574500093963) (lf 792718202718519322) (lf 963870385950048390)) (node (lf 105015642742935) (lf 94564040310828) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1117018059967332416) (lf 135804653068439) (lf 135804653068439)) (node (lf 3187075) (lf 1130534360702631992) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 1117010364392734806) (lf 999892582073565226) (lf 2885984291)) (node (lf 34638576148511) (lf 1080962874132135988) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018385) (lf 1117009264277127252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 6789140484234552836104) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209157) (lf 3424613) (lf 7674611223571009454092) (lf 40133852209157)) (node (lf 8633913991695749628042) (lf 83568924033048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291179273090748661770) (lf 1080963973643976758) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 1130493675819008012) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940489) (lf 918828887084204043) (lf 909831583300042772) (lf 9731940489)) (node (lf 16174686381) (lf 1053928081825726492) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 963880277192015936) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 1130511269615927332) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393353) (lf 123151745286155) (lf 765702102512386084) (lf 12416393353)) (node (lf 66524279136281) (lf 8855401020266358947884) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 8855392028460266979400) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 1130525565817438282) (lf 3260681) (lf 3260681))) (node (node (lf 55528894341157) (lf 1026943867054456843) (lf 7674701319752812838968) (lf 55528894341157)) (node (lf 4362543153) (lf 9150548929844295155764) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1080992560946430042) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 7010555456314998652936) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 8781559980984648679432) (lf 286731)) (node (lf 12282355879) (lf 131949851967499) (lf 936856480538820676) (lf 12282355879)) (node (lf 117111747289283) (lf 7527109351664846848054) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1080989263351119972) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 3252619) (lf 7674755338759085572108) (lf 1155085)) (node (lf 103915460010125) (lf 8265105198911463276568) (lf 103915460010125) (lf 103915460010125)) (node (lf 1495237412451287052) (lf 963872580610555962) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1080995317913796814) (lf 134702522892308) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 945853788618670227) (lf 954862086377865268) (lf 6494019608349008805910) (lf 945853788618670227)) (node (lf 1482805) (lf 8634112140179386712092) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1026937269984591936) (lf 6107603027) (lf 6107603027)) (node (lf 2056427) (lf 1130500274902138922) (lf 2056427) (lf 2056427))) (node (node (lf 15944730714125) (lf 1035937874518523976) (lf 6789194543922755797030) (lf 15944730714125)) (node (lf 32439015923739) (lf 1116987274044571692) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558295504352788506) (lf 963882478899740748) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 738665108095533064) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3490125) (lf 76971719688204) (lf 1335435)) (node (lf 12416491657) (lf 6862999526919656341528) (lf 12416491657) (lf 12416491657)) (node (lf 1468220762757857346) (lf 1035927976698970166) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 16712081609) (lf 1103464381204840456) (lf 16712081609) (lf 16712081609))) (node (node (lf 139275) (lf 837753097467133963) (lf 882790193923571732) (lf 139275)) (node (lf 4228243495) (lf 1035911485635477528) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898132620) (lf 8633995063081749282874) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174948529) (lf 1130504671606538262) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256777031044749778962) (lf 100064887291958) (lf 1071939182068957206) (lf 10256777031044749778962)) (node (lf 34638441930775) (lf 819749698637578284) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364932) (lf 131948912263232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826438225983) (lf 1130517867491098672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375858207) (lf 1080980466318344203) (lf 7010555475006696325162) (lf 6375858207)) (node (lf 12685107357) (lf 8633913994989921583156) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451359) (lf 116556688998484) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195173) (lf 6789077433839769534472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 6272631652368769122316) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8855256894083166552088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12101460473106039078920) (lf 8265096208204882935862) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9224444023324234498250) (lf 1130514566271811592) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695883) (lf 85771235622940) (lf 1071950177184858132) (lf 1695883)) (node (lf 35737416605713) (lf 837755296893321244) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 1008908579568877626) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 1130517866014703642) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346069) (lf 1116994971498381370) (lf 7231979445490303877146) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 1080958476085624876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254360342678) (lf 1117019159478976576) (lf 135254360342678) (lf 135254360342678)) (node (lf 3252619) (lf 134702925807678) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 126452897726554) (lf 828759094365454384) (lf 11476967587)) (node (lf 96111964126363120197550110) (lf 8265042163909842763828) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305041) (lf 9150593984532266614870) (lf 15101305041) (lf 15101305041)) (node (lf 3457325) (lf 6494001586253917896712) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1188989885655097348) (lf 3359083) (lf 7010555458514021908492) (lf 1188989885655097348)) (node (lf 24741897609229) (lf 1080947480969347096) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 8486529194683838267446) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 1103483073171226636) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 963864884028997643) (lf 107758045659156) (lf 1187977)) (node (lf 1466419) (lf 7822320292945868685340) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1053952271081603136) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800663) (lf 134701180977188) (lf 8523800663) (lf 8523800663))) (node (node (lf 50029859676187) (lf 126450682822667) (lf 7231952429390097743908) (lf 50029859676187)) (node (lf 66524816023577) (lf 1116987273641672748) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426865737) (lf 8855401035659521736776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 1130525566220091472) (lf 3195149) (lf 3195149))) (node (node (lf 11611185315) (lf 1117015861950873696) (lf 8191237175415384080440) (lf 11611185315)) (node (lf 614467) (lf 8412724202890844700724) (lf 614467) (lf 614467)) (node (lf 195719848296484) (lf 131949851967578) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359035) (lf 7010591485112017682440) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 1071931485487562760) (lf 548899)) (node (lf 12416508069) (lf 6641530511643681980440) (lf 999913472794493008) (lf 12416508069)) (node (lf 117111747289221) (lf 8412553067204515938358) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1053968765098475622) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 936825694213242892) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 9150548914451132366872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849541) (lf 1035930175722225722) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080995317645164718) (lf 138002265882644) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029701) (lf 1053941275965161483) (lf 7231952421693516349462) (lf 29138736029701)) (node (lf 1387139475112869924) (lf 1080949680932519964) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430150867) (lf 116556688949312) (lf 14430150867) (lf 14430150867)) (node (lf 2056381) (lf 1130511270018580522) (lf 2056381) (lf 2056381))) (node (node (lf 156132597465100) (lf 112156226453515) (lf 7674674288259443916838) (lf 156132597465100)) (node (lf 1414162721943142426) (lf 7896026217641687826484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304989) (lf 1008918475173527628) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 828737101985120264) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3342673) (lf 6272568601973985820684) (lf 1597603)) (node (lf 1515697) (lf 7822230218754297856024) (lf 1515697) (lf 1515697)) (node (lf 1468229559387799618) (lf 100064014368822) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1117024664420122824) (lf 1130493675550572552) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 253963) (lf 954846693215076376) (lf 90165859352596) (lf 253963)) (node (lf 11879702695) (lf 1116976278928293912) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 9150539925943575281722) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 134700241453078) (lf 811091) (lf 811091))) (node (node (lf 100615582834835) (lf 900822184887795723) (lf 6789149501329412243482) (lf 100615582834835)) (node (lf 93696104730988573316399126) (lf 7896044227642150830124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134155184283844) (lf 1035951066443415616) (lf 134155184283844) (lf 134155184283844)) (node (lf 1040449) (lf 1130534360165761072) (lf 1040449) (lf 1040449))) (node (node (lf 15100747921) (lf 116557561708628) (lf 7674674290458467172394) (lf 15100747921)) (node (lf 851282596235411612) (lf 918833285130879028) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 105785658223678075989245982) (lf 9150611997831264501844) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 7674521149379438624776) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 6272640659568023879692) (lf 11074117765)) (node (lf 129204227498147) (lf 7822257240352062128152) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027399305) (lf 954863185017077814) (lf 14027399305) (lf 14027399305)) (node (lf 9224444022773874507946) (lf 137997836812296) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 927837190414745734) (lf 1080949679992307723) (lf 96762929217556) (lf 927837190414745734)) (node (lf 11215908654132681342992) (lf 837755301054070812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978771065200842) (lf 8855473085556978401338) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1859795) (lf 1103473179177041956) (lf 1859795) (lf 1859795))) (node (node (lf 31337759285257) (lf 109960223064128) (lf 882790195266093082) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 8486403088396713525292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 128651317035072) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 1130514570298343492) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 131948912263179) (lf 855780692129726512) (lf 12013854883)) (node (lf 105015844192430) (lf 8486421107193269551156) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181475939) (lf 9150666042126304673878) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 8781397851398063046664) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10268844169) (lf 3506539) (lf 7010591487311040937996) (lf 10268844169)) (node (lf 1351104630041640972) (lf 900803494398197784) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 927853687049044106) (lf 8634112154473037873206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574799) (lf 1130511268005314572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1712273) (lf 1026915282369413164) (lf 122052099637268) (lf 1712273)) (node (lf 3959873587) (lf 8265096193911231774748) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 954875276826345536) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986667575) (lf 1130496976098770982) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 131948912050187) (lf 7231979450987862016036) (lf 50031738707987)) (node (lf 136901614297269) (lf 8855464070661142249516) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287234073) (lf 1117002666804461640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 134706147213400) (lf 3162383) (lf 3162383))) (node (node (lf 12148056197) (lf 1053967664244621323) (lf 936849883469054008) (lf 12148056197)) (node (lf 15235326147) (lf 1008905281033994292) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8855491120846208843872) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 828737104132898824) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 747674506507747340) (lf 1204357)) (node (lf 11879637129) (lf 9150287705672744402968) (lf 11879637129) (lf 11879637129)) (node (lf 8412670170696942895236) (lf 837769594705231926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999689) (lf 9150666053121420951658) (lf 16711999689) (lf 16711999689))) (node (node (lf 95118293049477) (lf 3219847) (lf 792716001010696212) (lf 95118293049477)) (node (lf 1433647) (lf 9150593950447406153752) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 102263037624378) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584210993) (lf 138004682096660) (lf 7584210993) (lf 7584210993))) (node (node (lf 83417800140907063963435012) (lf 98964502642699) (lf 8781478923887937257494) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 8264952087519248678956) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 1053959967663112256) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 1130525563669954602) (lf 1941725) (lf 1941725))) (node (node (lf 12684861581) (lf 1117004867103031372) (lf 7231979452087373643814) (lf 12684861581)) (node (lf 105015911211163) (lf 8486322028001467220020) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1035940072937799756) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 936823494652624904) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 6125012663782550487052) (lf 1409359877)) (node (lf 1400875) (lf 9150395792063801491480) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 8855337975369133785142) (lf 4899512329) (lf 4899512329)) (node (lf 1630363545429098538) (lf 1103478674856214536) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 1080947480969019403) (lf 882796790993436692) (lf 647199)) (node (lf 12819226795) (lf 6715425576528734748700) (lf 12819226795) (lf 12819226795)) (node (lf 647243) (lf 8855401027962940342330) (lf 647243) (lf 647243)) (node (lf 2023669) (lf 1130493676758532122) (lf 2023669) (lf 2023669))) (node (node (lf 819738705199775878) (lf 102263641817146) (lf 6789167515727921758234) (lf 819738705199775878)) (node (lf 101717107859607) (lf 837764097147093036) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401623) (lf 123153758814272) (lf 5973401623) (lf 5973401623)) (node (lf 925793) (lf 1130517868027969592) (lf 925793) (lf 925793))) (node (node (lf 15033663632) (lf 1035945571099918422) (lf 8781532978078582079530) (lf 15033663632)) (node (lf 69823350956091) (lf 1008905279020466228) (lf 69823350956091) (lf 69823350956091)) (node (lf 15034212558) (lf 9150639019429028773972) (lf 15034212558) (lf 15034212558)) (node (lf 3326247) (lf 6789095448238279049224) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3342687) (lf 6789167508031340363788) (lf 1122439)) (node (lf 6862972516324592599178) (lf 900803493190172696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 8486466144289054965814) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 134699569807372) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957261) (lf 837764092583575563) (lf 936849882931986452) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 85767947288604) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 1053944575842664506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1103483074781839396) (lf 2040053) (lf 2040053))) (node (node (lf 10330573028832560988180) (lf 117656804573248) (lf 6789149506826970382372) (lf 10330573028832560988180)) (node (lf 31339772813337) (lf 9150539918246993887276) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 8855355999663247949896) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 1130525565414785092) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 136348770959450) (lf 936845485422542896) (lf 8338730055520019054755)) (node (lf 105015844192430) (lf 9150539922645040398388) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772475619) (lf 1117018059967332442) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 7674611221371986198536) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106507) (lf 3309935) (lf 8781478918390379118604) (lf 106507)) (node (lf 130304007577771) (lf 900803496814116888) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053955576127045770) (lf 9150639002936354357302) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826438291535) (lf 137998105247756) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 1080958476085461003) (lf 693636811892932630) (lf 1812111379)) (node (lf 12550840499) (lf 8634040082585348653084) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353681) (lf 1026932871938015296) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781975) (lf 1130507971215212582) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 136348770959424) (lf 8191237164420267802660) (lf 85232590957988797898440714)) (node (lf 12416622745) (lf 8855473077860397006892) (lf 12416622745) (lf 12416622745)) (node (lf 103972048137830297584173080) (lf 8855473093253559795784) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3293455) (lf 5534653800828964536328) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 126452897923174) (lf 1071957873766629432) (lf 1368103)) (node (lf 55530236715075) (lf 9150620987438333214772) (lf 55530236715075) (lf 55530236715075)) (node (lf 7449927719) (lf 1080987064327864416) (lf 7449927719) (lf 7449927719)) (node (lf 3244351) (lf 7674701293364533772296) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 882780299661443080) (lf 286725)) (node (lf 10847144912193109418018) (lf 128652189614186) (lf 936853182003937342) (lf 10847144912193109418018)) (node (lf 55531042086981) (lf 1116991672091082804) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 8855491123045232099428) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269899) (lf 3473779) (lf 7674728317161321299980) (lf 1269899)) (node (lf 97318390243469) (lf 8855392002071987912728) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 900822184887844922) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 137999849668628) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 98960341893131) (lf 8191093041535610290198) (lf 14161207443)) (node (lf 12282388627) (lf 1008892086894460956) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609772716176) (lf 963886874261880896) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1693419988264353848) (lf 137999850078246) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 837755303000948874) (lf 963880280480464968) (lf 6789167522324991524902) (lf 837755303000948874)) (node (lf 1531963) (lf 1053936879261270060) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 630578720528236552) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3342667) (lf 882782497342128140) (lf 1335431)) (node (lf 12416589989) (lf 9150359763266782461976) (lf 12416589989) (lf 12416589989)) (node (lf 6912860233) (lf 100061598449718) (lf 6912860233) (lf 6912860233)) (node (lf 1974501) (lf 1130480481410842632) (lf 1974501) (lf 1974501))) (node (node (lf 7527046280383705464964) (lf 702645114081869848) (lf 82469277843476) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8634112137980363456536) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 7822338323837052616762) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 1130496975025029142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836387863) (lf 954863185889493046) (lf 936831191771381782) (lf 47830836387863)) (node (lf 1098981675520925860) (lf 819749694476828716) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531272257522515988) (lf 125351037190208) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523735135) (lf 1130511270421233712) (lf 8523735135) (lf 8523735135))) (node (node (lf 6375596059) (lf 1008922871206674443) (lf 8191291208715307974694) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 837768491032854580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 8855401042256591503444) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440925) (lf 6051207670890045292552) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 693631314334793740) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 7822239225953552613400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 918834385582129206) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 1130507969201946632) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 819740903416971292) (lf 828755793682972692) (lf 1433745)) (node (lf 8781505959783715651750) (lf 8412535038512355262492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 1080966172667232314) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130507970409906202) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1053944576715079738) (lf 7010591495007622332442) (lf 1253401)) (node (lf 135802505322663) (lf 1008900880973955116) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145746) (lf 125352782102592) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195139) (lf 1130511271360757822) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 117656200593419) (lf 1071950177185234986) (lf 2886000675)) (node (lf 69823216705591) (lf 1116991671687970868) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338129) (lf 1035945568885227606) (lf 6510338129) (lf 6510338129)) (node (lf 3326251) (lf 7453223270889304653832) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1188963496839159812) (lf 3457381) (lf 765688908372852748) (lf 1188963496839159812)) (node (lf 1417261) (lf 1026904284635594776) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 1116992771199811638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 1130494775330652172) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187981) (lf 954857684640038923) (lf 104459510726676) (lf 1187981)) (node (lf 132503030833297) (lf 1080949679992602652) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 109957203165248) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147495) (lf 1130514568150859812) (lf 8121147495) (lf 8121147495))) (node (node (lf 101165338640520) (lf 125351036977163) (lf 7010555471708161441828) (lf 101165338640520)) (node (lf 35737953542169) (lf 963864886713696300) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 9150539933640156676168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449))) (node (node (lf 55528894275589) (lf 1035951068658057312) (lf 855785090176237624) (lf 55528894275589)) (node (lf 1597507) (lf 1035926877187555380) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 1117021358502264922) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522869) (lf 7453277314084833198088) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 936823495189987336) (lf 548875)) (node (lf 15503646887) (lf 136348502573176) (lf 999906875724726340) (lf 15503646887)) (node (lf 117111747322053) (lf 7822257256844736544822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 1117018060370149476) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 3375481) (lf 909804096448970764) (lf 42334217805837)) (node (lf 130303739076749) (lf 8412679151501408124952) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 102260621705274) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796782) (lf 138001057775636) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29138736029715) (lf 963869285364187188) (lf 765694405930991638) (lf 29138736029715)) (node (lf 31339638579237) (lf 8855473069064303984668) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107619411) (lf 1053958868151468096) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 1130504672948715562) (lf 2056379) (lf 2056379))) (node (node (lf 156132597514260) (lf 1080973870792310856) (lf 7010591501604692099110) (lf 156132597514260)) (node (lf 1414164371814629418) (lf 6863008549512073887796) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765570287405265141786) (lf 1117004865827717196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 747672307484491784) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3178833) (lf 999876089398591500) (lf 1597579)) (node (lf 1515685) (lf 810731500105793560) (lf 1515685) (lf 1515685)) (node (lf 1468229558850879554) (lf 1053942375476887606) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 2040049) (lf 1130485978969063432) (lf 2040049) (lf 2040049))) (node (node (lf 253969) (lf 83567178874891) (lf 84668301131796) (lf 253969)) (node (lf 7449468967) (lf 1053925884144992280) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 918836587021303866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 1130507970141470742) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10256777044238889312274) (lf 102263641604154) (lf 8781650060673777647638) (lf 10256777044238889312274)) (node (lf 31339772698647) (lf 837764092986343468) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184283858) (lf 136347495645248) (lf 134155184283858) (lf 134155184283858)) (node (lf 1040505) (lf 134701986283568) (lf 1040505) (lf 1040505))) (node (node (lf 10537345169) (lf 1117009264881107028) (lf 7453277332776530870314) (lf 10537345169)) (node (lf 12685058221) (lf 9150422829054728552500) (lf 12685058221) (lf 12685058221)) (node (lf 105784551419033653416149022) (lf 9150593983432754987092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 7010438362724686807048) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7010501415318493364236) (lf 9463472261)) (node (lf 102816082665643) (lf 9150404799263056248856) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399365) (lf 8412670160794827784246) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234498218) (lf 1103496267042521096) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1433735) (lf 954848892238331932) (lf 828759092217905172) (lf 1433735)) (node (lf 62126769446957) (lf 7822257242551085383708) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 9150611983537613340730) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 137999044771866) (lf 2056419) (lf 2056419))) (node (node (lf 31337759301641) (lf 102263642112058) (lf 7453340374375221149722) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 1116987273641459756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830145686) (lf 126452293746752) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260675) (lf 138001460691006) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 126450683035659) (lf 8191183127821809025072) (lf 12013838499)) (node (lf 96114251527134608856825886) (lf 9150485879449511854132) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709958095056) (lf 1008923972731666518) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506477) (lf 6789149491433807593480) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1188989885655154697) (lf 3391851) (lf 7453277316283856453644) (lf 1188989885655154697)) (node (lf 26941055082509) (lf 1116976278525181976) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 8855464076158700388406) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 1130504670935449612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456905) (lf 963864887586111532) (lf 1071964470836232212) (lf 11879456905)) (node (lf 3691421747) (lf 9150485866255372320796) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 1080973869248479296) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800631) (lf 1130525563267301412) (lf 8523800631) (lf 8523800631))) (node (node (lf 50029725442067) (lf 128649974513675) (lf 7674674287159932289060) (lf 50029725442067)) (node (lf 11511056563710617616408) (lf 94566456442924) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48933972287513) (lf 9150548940839411433544) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244301) (lf 1130534362313244752) (lf 3244301) (lf 3244301))) (node (node (lf 12148056227) (lf 1117015862219309152) (lf 8781532985775163473976) (lf 12148056227)) (node (lf 680003) (lf 8486511179185817124916) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 136347898544218) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 7231952413996934955016) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342663) (lf 675616911396077580) (lf 9518817198302440800260)) (node (lf 11208532105) (lf 6862891440528599253016) (lf 1071971067906162768) (lf 11208532105)) (node (lf 8412670172896167502018) (lf 8486340043499488362550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081639) (lf 9150666050922397696102) (lf 16712081639) (lf 16712081639))) (node (node (lf 81000834017453136398098442) (lf 3473785) (lf 999876089399148556) (lf 81000834017453136398098442)) (node (lf 8707709976289488486540) (lf 963853891597418520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1053944574500143162) (lf 112713566560397) (lf 112713566560397)) (node (lf 1076488969238724782) (lf 138002668584980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801155093) (lf 1080962874132037643) (lf 7674674279463350894614) (lf 46732801155093)) (node (lf 1387139475112869908) (lf 1116978477951549468) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295916739) (lf 1008923970718318656) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 1130514568553513002) (lf 2007277) (lf 2007277))) (node (node (lf 10537361549) (lf 1026932871938015243) (lf 828753596807315494) (lf 10537361549)) (node (lf 105016045559979) (lf 819754094268170292) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 8855464088253328293964) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 855758700151996424) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 6493929530858903093260) (lf 7158066364012550996100)) (node (lf 1450121) (lf 7896017195049270280216) (lf 1450121) (lf 1450121)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1103473177297993736) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 963853892201398296) (lf 765703198936973332) (lf 385035)) (node (lf 12819243183) (lf 8486276978811053899804) (lf 12819243183) (lf 12819243183)) (node (lf 663631) (lf 954865384040333370) (lf 663631) (lf 663631)) (node (lf 811059) (lf 137998776336406) (lf 811059) (lf 811059))) (node (node (lf 118207768879251) (lf 954865381221548043) (lf 7010510430214329516058) (lf 118207768879251)) (node (lf 101717107957911) (lf 837764094731173932) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1053965465221333056) (lf 1761367) (lf 1761367)) (node (lf 991345) (lf 1130507972423172152) (lf 991345) (lf 991345))) (node (node (lf 10470228112) (lf 117656804606038) (lf 828755795830571050) (lf 10470228112)) (node (lf 1564735) (lf 954862082686713908) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 8855473099850629562452) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227943) (lf 675614716802023432) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 6789149493632830849036) (lf 13221601413)) (node (lf 129205167038635) (lf 8633913979596758794264) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362699776136) (lf 963870381855916086) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175177963) (lf 1130525561388253192) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 1071953475719790612) (lf 1187857)) (node (lf 11216124835161333678124) (lf 900805692213428252) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1035930177333149754) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1130494776941264932) (lf 1859763) (lf 1859763))) (node (node (lf 48929945329673) (lf 112155286831115) (lf 909811793030365210) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 9150485875051465343020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 1117024657037197376) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 1130517868833275972) (lf 3326211) (lf 3326211))) (node (node (lf 15235080355) (lf 131950724382810) (lf 7674728336952530599984) (lf 15235080355)) (node (lf 12819316918) (lf 9150503893848021368884) (lf 12819316918) (lf 12819316918)) (node (lf 6778806339) (lf 1080981566769725526) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 6494019600652427411464) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13490135177) (lf 3539307) (lf 7674674273965792755724) (lf 13490135177)) (node (lf 97318390292645) (lf 8265042148516679974936) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 8855473083357955145782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324327) (lf 1130514566540247052) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027202705) (lf 1053936879865249836) (lf 130849266401300) (lf 14027202705)) (node (lf 3959840803) (lf 9150539909450900865052) (lf 3959840803) (lf 3959840803)) (node (lf 132505178579089) (lf 963882476215304256) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 131950724382784) (lf 855774095059959844) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 9150611975841031946284) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 109959619231816) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 138004682096728) (lf 3211535) (lf 3211535))) (node (node (lf 15369412773) (lf 1080989262411497483) (lf 8191291218610912624696) (lf 15369412773)) (node (lf 14161633475) (lf 8486529193584326639668) (lf 14161633475) (lf 14161633475)) (node (lf 7449927779) (lf 9150639026026098540640) (lf 7449927779) (lf 7449927779)) (node (lf 3522875) (lf 8191183105831576469512) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 765688905285664780) (lf 1335429)) (node (lf 1450151) (lf 702645113209454616) (lf 1450151) (lf 1450151)) (node (lf 8412670172895966150788) (lf 900819985864589366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 1080992561886003306) (lf 2040039) (lf 2040039))) (node (node (lf 112711552835717) (lf 3416479) (lf 828744798566531092) (lf 112711552835717)) (node (lf 3288719403) (lf 1008889887871205400) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323589) (lf 900822186095870010) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 1130488178931875862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980732527781374738436) (lf 837769595577647158) (lf 855766398478565398) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 8633886968994110799916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 963886882651390098) (lf 1080981565829988416) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1941693) (lf 1130534359763107882) (lf 1941693) (lf 1941693))) (node (node (lf 14832345229) (lf 112158642372619) (lf 855775194571587622) (lf 14832345229)) (node (lf 9224227824150620029098) (lf 8633895980591412068404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 9150639015030982262860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 74772696432648) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 6272586616372495335436) (lf 2483101701)) (node (lf 32438613270563) (lf 810731504266543128) (lf 32438613270563) (lf 32438613270563)) (node (lf 5973352521) (lf 9150485880549023481910) (lf 5973352521) (lf 5973352521)) (node (lf 1630363545428901930) (lf 1130500272620437512) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647215) (lf 1116976279532273688) (lf 909818389160312852) (lf 647215)) (node (lf 16040452267) (lf 810733699129049116) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 963872583295090746) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130494776270176282) (lf 2056437) (lf 2056437))) (node (node (lf 963853893275631750) (lf 102263910252602) (lf 7010528444612839030810) (lf 963853893275631750)) (node (lf 135802102669463) (lf 900814488306450476) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054867) (lf 1035953265466703936) (lf 6376054867) (lf 6376054867)) (node (lf 925761) (lf 134702523154488) (lf 925761) (lf 925761))) (node (node (lf 15033630864) (lf 1035945568885194763) (lf 909820589123387434) (lf 15033630864)) (node (lf 35738356211743) (lf 1026919677798383668) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269340878) (lf 1053958869493825620) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162411) (lf 7010456377123196321800) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3514795) (lf 7010528436916257636364) (lf 1237127)) (node (lf 8633859947400709554314) (lf 918817891968090136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979639883) (lf 8855401025763917086774) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 137998104690700) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 101160975794196) (lf 3288473609)) (node (lf 11879702701) (lf 1008892084880932892) (lf 11879702701) (lf 11879702701)) (node (lf 101553901283135817486237712) (lf 1080966173606936634) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 1130504672546062372) (lf 2007269) (lf 2007269))) (node (node (lf 10268893321) (lf 117653516058635) (lf 747687704002871332) (lf 10268893321)) (node (lf 66524279136309) (lf 954857687458938924) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348761) (lf 9150503904843137646664) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 1130534361507938372) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 9060728922) (lf 999895880608448560) (lf 1351717)) (node (lf 35738356228145) (lf 954862085505450036) (lf 35738356228145) (lf 35738356228145)) (node (lf 15772442819) (lf 1053968763756265562) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 765686709349597192) (lf 3391797) (lf 3391797)))) (node (node (node (lf 221195) (lf 3482023) (lf 7231979437793722482700) (lf 221195)) (node (lf 103915460059301) (lf 8486421091800106762264) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1053942376819408950) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 1130525561656688652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 8191048005539336503318) (lf 1812127763)) (node (lf 12148170915) (lf 9150548916650155622428) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906966728) (lf 1035940071326974016) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577650871) (lf 1130511269750145062) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 9060728896) (lf 8781532974780047196196) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 9150620983040286703660) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 9150620998433449492552) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326223) (lf 6272523563778688778248) (lf 3326223) (lf 3326223))) (node (node (lf 1324087980348203042) (lf 126452293746699) (lf 8781650079365475319864) (lf 1324087980348203042)) (node (lf 46734412161093) (lf 1035926878798266420) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1117015861346893920) (lf 7986798631) (lf 7986798631)) (node (lf 3277119) (lf 855758701897170952) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 7674755336560062316552) (lf 548869)) (node (lf 11745419427) (lf 1117024658312331376) (lf 999903577189843006) (lf 11745419427)) (node (lf 97926090784102505085681668) (lf 837769590544482358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 1053967665586847844) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 3506547) (lf 882782498684698636) (lf 1400971)) (node (lf 103915728511117) (lf 9150539907251877609496) (lf 103915728511117) (lf 103915728511117)) (node (lf 1495239061920104516) (lf 918836583665762362) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192090799) (lf 138000118136852) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 918833285130780683) (lf 6789149499130388987926) (lf 12013756563)) (node (lf 12550824099) (lf 9150611967044938924060) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 116554273030208) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 1130525563401519142) (lf 16712130745) (lf 16712130745))) (node (node (lf 102264984453258) (lf 1008916276754251848) (lf 7453250308979743342630) (lf 102264984453258)) (node (lf 34638576115739) (lf 9150666019036560490540) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277077) (lf 8781280757807751200776) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3375437) (lf 909804095509004300) (lf 1597575)) (node (lf 11879620745) (lf 774702707247513624) (lf 11879620745) (lf 11879620745)) (node (lf 6912925769) (lf 1008906378532094006) (lf 6912925769) (lf 6912925769)) (node (lf 2040037) (lf 134699301371912) (lf 2040037) (lf 2040037))) (node (node (lf 7527046286980976582794) (lf 774702701744422923) (lf 1071939182068416532) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8855473066865280729112) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132676) (lf 918836584605384762) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177937) (lf 1130500273559961622) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447000599) (lf 1035927978913873974) (lf 8191291199919214952470) (lf 47832447000599)) (node (lf 1499191) (lf 8633895976193365557292) (lf 1499191) (lf 1499191)) (node (lf 1531270608053633044) (lf 126450683035712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523735103) (lf 1130514568956166192) (lf 8523735103) (lf 8523735103))) (node (node (lf 4228112407) (lf 1026937269984591883) (lf 999890383050309670) (lf 4228112407)) (node (lf 12685107381) (lf 7822257255745224917044) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938719) (lf 9150548947436481200212) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490077) (lf 6272568599774962565128) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 8191048000041778364428) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 7896026202248525037592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 8412634131997808754742) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 1103489669972656136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 837755301926486044) (lf 882798990016725012) (lf 1695889)) (node (lf 1450033) (lf 9150404801462079504412) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 102263037837370) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130511268944838682) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 1080966172666970123) (lf 828746999737548826) (lf 13745439023113)) (node (lf 135802505322647) (lf 1035922479140831276) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060220809366) (lf 1053968763756265536) (lf 122060220809366) (lf 122060220809366)) (node (lf 3219847) (lf 1130514569895690302) (lf 3219847) (lf 3219847))) (node (node (lf 3422871587) (lf 123151745499147) (lf 7010591507102250238000) (lf 3422871587)) (node (lf 69823216705583) (lf 98964502741044) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321437) (lf 1117010363385856086) (lf 15101321437) (lf 15101321437)) (node (lf 3375405) (lf 738665111585325064) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143287027277828) (lf 3506533) (lf 8781415867995595816972) (lf 9740205143287027277828)) (node (lf 26941055131685) (lf 1035911484024553496) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 100064014581814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 1130496974353940492) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 909834881834975252) (lf 11879456909)) (node (lf 16174686353) (lf 1116978477548437532) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573321) (lf 1008916274136809536) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147479) (lf 1103496268921569316) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 125353654517824) (lf 7231916400593078714404) (lf 1269787)) (node (lf 66524816023605) (lf 1035922479141044268) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 954873080621727816) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 134704133767248) (lf 3326217) (lf 3326217))) (node (node (lf 10773132750418740527108) (lf 1053965465221333003) (lf 7674728341350577111096) (lf 10773132750418740527108)) (node (lf 565315) (lf 1116991671688183860) (lf 565315) (lf 565315)) (node (lf 195719848542244) (lf 128651317035098) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424567) (lf 792708307113869320) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8191291192222633558024) (lf 286739)) (node (lf 8486322024707295297670) (lf 136347898544139) (lf 1071964470836396100) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 7896044233139708969014) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175128805) (lf 8855491124144743727206) (lf 16175128805) (lf 16175128805))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 8191264172823892541452) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 8634040080386325397528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301387) (lf 1008908577555349562) (lf 121510062301387) (lf 121510062301387)) (node (lf 8855513644349823500462) (lf 138001460477972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 29139004497941) (lf 98962086723595) (lf 792716003695263766) (lf 29139004497941)) (node (lf 29140480991253) (lf 1035913684658733084) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107586627) (lf 1080980466318344256) (lf 6107586627) (lf 6107586627)) (node (lf 2056429) (lf 1130507971483648042) (lf 2056429) (lf 2056429))) (node (node (lf 156132597514252) (lf 109960223506504) (lf 7231952430489609371686) (lf 156132597514252)) (node (lf 1414164371814629402) (lf 819754092523339828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305045) (lf 112158642487372) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 765686706262409224) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1071933684510261260) (lf 1335443)) (node (lf 1351817) (lf 7379508360984463310872) (lf 1351817) (lf 1351817)) (node (lf 1468229559387750466) (lf 1080963973643763766) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 1974473) (lf 1130488177992351752) (lf 1974473) (lf 1974473))) (node (node (lf 385041) (lf 900803497418096664) (lf 765702099425329172) (lf 385041)) (node (lf 7449600047) (lf 9150666008041444212760) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898083468) (lf 954865381624414266) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1130514567211335702) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291973655) (lf 102258876825611) (lf 7453223280784909303834) (lf 10256777044239291973655)) (node (lf 34638307581975) (lf 7527109346167288709164) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154714497220) (lf 8456454208) (lf 134154714497220) (lf 134154714497220)) (node (lf 1040497) (lf 138000521166896) (lf 1040497) (lf 1040497))) (node (node (lf 15100780697) (lf 116557293273172) (lf 792726998811541546) (lf 15100780697)) (node (lf 12685058205) (lf 837768495193604148) (lf 12685058205) (lf 12685058205)) (node (lf 105785658228184424664121374) (lf 1008922873220038740) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 7231799291609604079624) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 7453223273088327909388) (lf 11074084997)) (node (lf 129204361732267) (lf 819738703521300504) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455598217) (lf 8855392018564662329398) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 1130517864806744072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1695879) (lf 963856091224653852) (lf 882802288551657492) (lf 1695879)) (node (lf 62125695672337) (lf 837755298638151708) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 1026922978078392378) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 1130525562596212762) (lf 2056403) (lf 2056403))) (node (node (lf 48929945346057) (lf 102263037575179) (lf 855768597501820954) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 94566456229932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1080992560946430016) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3285391) (lf 1130525565012131902) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 126453166162010) (lf 8781478938181588418608) (lf 15235063971)) (node (lf 96114251527134608588390430) (lf 900818889976905780) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 1035945570495938646) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7453232278088559411208) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10268778629) (lf 3441003) (lf 7674638245168773726220) (lf 10268778629)) (node (lf 1351106279510458404) (lf 83571339952152) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509461699) (lf 9150611981338590085174) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574827) (lf 1130507969470382092) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 94564040146955) (lf 111056580591636) (lf 14026940553)) (node (lf 3959857203) (lf 900805695837372444) (lf 3959857203) (lf 3959857203)) (node (lf 114912724066449) (lf 1117002666804314176) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798679) (lf 1103512761596231716) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 128652189450304) (lf 828752497295687716) (lf 50031738724379)) (node (lf 12416639157) (lf 9150593961442522431532) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865689) (lf 963880279876485192) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 134705073340504) (lf 3293453) (lf 3293453))) (node (node (lf 12148121765) (lf 123154363039840) (lf 7674755362948341383224) (lf 12148121765)) (node (lf 13624713411) (lf 8855446060660679245876) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 9150612004428334268512) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 7453313342881852227592) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 693631310173995020) (lf 1106053)) (node (lf 1368229) (lf 702645109048705048) (lf 8781650092559614853200) (lf 1368229)) (node (lf 7822338331541218279556) (lf 8633913996089433210934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175128777) (lf 1080990362862747750) (lf 16175128777) (lf 16175128777))) (node (node (lf 81000834017453136196747268) (lf 3506553) (lf 1071933684510818316) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 1116976278525394968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 1080966172667019322) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 16442392596) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509573) (lf 1116991672695062580) (lf 828744800714293270) (lf 46731190509573)) (node (lf 1387137825643986964) (lf 6715425585324827770924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 1026938369496236096) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 1130517867088445482) (lf 2007261) (lf 2007261))) (node (node (lf 12684861595) (lf 1053954470104891403) (lf 8191183122324250886182) (lf 12684861595)) (node (lf 105016045559963) (lf 8264961099116549947444) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832803997) (lf 9150611993433217990732) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 882780298318872584) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3391829) (lf 675616915825278988) (lf 1089541)) (node (lf 1515657) (lf 810731501850624024) (lf 1515657) (lf 1515657)) (node (lf 5436416069) (lf 7896107283534492270646) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 1130494775062216712) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 1008889888475185176) (lf 792724797103849492) (lf 647179)) (node (lf 16040468655) (lf 9150359765465805717532) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 963872580879171642) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 1130525562327777302) (lf 679987) (lf 679987))) (node (node (lf 118209782161559) (lf 963872583899070522) (lf 7453232287984164061210) (lf 118209782161559)) (node (lf 105015777091751) (lf 8486340038001930223660) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376071255) (lf 1080987063388209216) (lf 6376071255) (lf 6376071255)) (node (lf 991329) (lf 1130514569493037112) (lf 991329) (lf 991329))) (node (node (lf 123155772539024) (lf 1008923973335646294) (lf 855777393594843178) (lf 123155772539024)) (node (lf 35738356244535) (lf 963869282075672628) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269340878) (lf 9150621005030519259220) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 8191029983444245594120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3293535) (lf 7453232280287582666764) (lf 13221798021)) (node (lf 102816082649251) (lf 9150422813661565763608) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 1103512759717183496) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 855785088431357972) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 954848888547180572) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 8855491099955487916090) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 1130496975964553252) (lf 1728691) (lf 1728691))) (node (node (lf 48932092846101) (lf 116553870213131) (lf 8781559990880253329434) (lf 48932092846101)) (node (lf 1515577) (lf 900814491930394668) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 131949851967552) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 134703328460868) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 136348502523994) (lf 882802289893998640) (lf 12013887651)) (node (lf 12819316910) (lf 918833288486420532) (lf 12819316910) (lf 12819316910)) (node (lf 7181492323) (lf 1117010363788755030) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 6789167505832317108232) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7379382255801213173892) (lf 3162479) (lf 828739303156154380) (lf 7379382255801213173892)) (node (lf 103915728511147) (lf 8855337958876459368472) (lf 103915728511147) (lf 103915728511147)) (node (lf 1053955576194228362) (lf 9150620988537844842550) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826438324303) (lf 1130517865075179532) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 1053936877918584843) (lf 6789095455934860443670) (lf 1204243)) (node (lf 3959840787) (lf 954848891365916700) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353737) (lf 112156226453568) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130775) (lf 1103483074916057126) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 136348502523968) (lf 7674728330355460833316) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1026915281496997932) (lf 16711622839) (lf 16711622839)) (node (lf 66526426767385) (lf 9150593976835685220424) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 1130534363252768862) (lf 3244303) (lf 3244303))) (node (node (lf 99517413499013) (lf 1117018061242564708) (lf 8781587028970692018232) (lf 99517413499013)) (node (lf 15235375299) (lf 1026919679543509044) (lf 15235375299) (lf 15235375299)) (node (lf 6913024039) (lf 1053965466563592288) (lf 6913024039) (lf 6913024039)) (node (lf 3162431) (lf 7231979435594699227144) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 792710503452540940) (lf 1597573)) (node (lf 12416508041) (lf 7379472332187444281368) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167501956) (lf 918834384642506806) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 1117021358905032810) (lf 1892553) (lf 1892553))) (node (node (lf 112711552966797) (lf 3383707) (lf 855766396733407252) (lf 112711552966797)) (node (lf 3288719399) (lf 8855464059666025971736) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 8486403096093294919738) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194349) (lf 1103472078725873686) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840616371454885892) (lf 100064886784054) (lf 8191210135125922136086) (lf 83418980840616371454885892)) (node (lf 1098981675520925874) (lf 9150395803058917769260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1744981) (lf 1117010363385823296) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 1103483075587145776) (lf 1810621) (lf 1810621))) (node (node (lf 990895282651873420) (lf 112159515197516) (lf 882796792335859750) (lf 990895282651873420)) (node (lf 9224227824150620029082) (lf 8855256909476329340980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 1117004866230616140) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 999873890375335944) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 6493947545257412608012) (lf 4630585349)) (node (lf 58826892337187) (lf 6863008534118911098904) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436416009) (lf 900819989488533558) (lf 5436416009) (lf 5436416009)) (node (lf 1630361895557480490) (lf 1103483072902791176) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9961593105864873607178) (lf 774704900767711243) (lf 91265370996756) (lf 9961593105864873607178)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1008908577555562554) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130496975293464602) (lf 2007267) (lf 2007267))) (node (node (lf 7896026202252887867526) (lf 1008908580441292858) (lf 7453250302382673575962) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 918828887084367916) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376054807) (lf 1053967664244621376) (lf 6376054807) (lf 6376054807)) (node (lf 794689) (lf 138001058037816) (lf 794689) (lf 794689))) (node (node (lf 1335331) (lf 1053959967663112203) (lf 8191264189316566958122) (lf 1335331)) (node (lf 69823350956087) (lf 1035926877187342388) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967029966) (lf 9150666041026793046100) (lf 14967029966) (lf 14967029966)) (node (lf 3195179) (lf 7674539163777948139528) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3375461) (lf 7231889365801174908940) (lf 1368199)) (node (lf 8633913991695816810634) (lf 954846689523925016) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 58829979607107) (lf 9150548930943806783542) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177933) (lf 1130485979237498892) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 94562295316491) (lf 1071957873766367252) (lf 5435957257)) (node (lf 132503030849709) (lf 1026906483658850332) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298487312) (lf 1116994970625966138) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 1130507971080994852) (lf 2007253) (lf 2007253))) (node (node (lf 12416393367) (lf 6040322059) (lf 7010528450110397169700) (lf 12416393367)) (node (lf 35737953558553) (lf 8486466138791496826924) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882121) (lf 7896161336625625464904) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 1130517869235929162) (lf 3211529) (lf 3211529))) (node (node (lf 29140078338083) (lf 8456454155) (lf 1071953475720118320) (lf 29140078338083)) (node (lf 4362592313) (lf 8412679166894570913844) (lf 4362592313) (lf 4362592313)) (node (lf 15772442787) (lf 1080990361923141722) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 8781415865796572561416) (lf 3424565) (lf 3424565)))) (node (node (node (lf 352267) (lf 3359091) (lf 7453340366678639755276) (lf 352267)) (node (lf 95119232770189) (lf 9150503878454858579992) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 9150666024534118629430) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 1130534357749841932) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 82814444134824463330082835) (lf 94567060717612) (lf 6272631657866327261206) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 963856090620674076) (lf 12148170899) (lf 12148170899)) (node (lf 8265082710607389065360) (lf 1080976068271767616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1117028512710705334) (lf 1130514568285077542) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 102814874558611) (lf 8456241163) (lf 909817290588504100) (lf 102814874558611)) (node (lf 136901614280857) (lf 1035922480751755308) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297584074776) (lf 8855491107652069310536) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3522835) (lf 6789032397843495747592) (lf 3522835) (lf 3522835))) (node (node (lf 1324114368627269666) (lf 1080992560946429963) (lf 7674728344649111994430) (lf 1324114368627269666)) (node (lf 55530505183301) (lf 1053941277307781172) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911075) (lf 8634112179761805312100) (lf 16040911075) (lf 16040911075)) (node (lf 3309887) (lf 8191210127429340741640) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p41458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6a969c54502794b4614f870d017e1ddc3a583d50f6a0c9c0fe52cf96d64b3619383d49207240c3d84b87970e4a847b684c1254d4b1e0d08128a5834b2419392c102f60a14799822f1cb2037413f8f1d053a1c341eb82bf1e123a6c5b5803b0f621d0c3ae92c700ca3d0c0a383391d714b2e0ca92aaa58f03743ae92c6a5931c341ea52c79d364b1601d815300c94b0e44c87b0a58305ec95b92bca57f226c3cc52bd8e261c3c386870b052a0a6404382bb07154ace06283d696db0a641c5c1cb04c505ee5118f1d07164adc79982691cfe03945118f1d256e3ccc1c582691cfe020c1338ef100a62db47a180a11d36065476892b3031205ea959c1571ee94ac62598b7282f74acc5b686d10e261af41c58a231e3a4adc79982691cfe020c1338ef100a6028418f80a5053a01fc0bd92451eca160c7bb923b1eda4aec29a8f7509660fac21e842b10161d0c3ae806d25614aee38687230b7d491623e849509223d747b684b507ce10dc4108f77099a16ec2df85c10a6a491295cc8991015208625a81a5017e1dcc3bb87430e9620b440784db0b3a10aa0bdcf3304d239fc74d80fb053a020c1338ef100a601fc0bd8f65092a12447ae8f6d096a10dc4108f77034a05dc05f92af8f3229ce44d877490431c2c266847b0b7600cc0d781f90c5229ca0bdcf3304d239fc74d80fb08fa01fc387870b255e3db435684b3257220843a7879d02f609046f182cd1a514ae603f83eb08c14abe23e923b093e3ddc7ae84c1034a4aba959d2b70716288c9598f1ca56f1c3495ac2b507ad4ace799826701ba3bc4958c22f1cb14abe1f4817708c21e7443c88208eb302fc3ac877aa5571c34954c08503052db65b6929b8e1a0f5a5b6c70d07aa03140648a231e3a0e2c15a8f3304ce3bc41348e7f00a6028419383391d7206545b6525d8f2221e43db4b6d9da203f40d08e9b045639640a3803b01ba2ae60948065144f1e2c481c8990eb923fe44d878287170e2c5b6873316850e2e1c5870d0d8a1af41ea83d7169e034492e83391e8623fc5b28137144e0dac3848b8a91ff1c3459d890325463b440b78ab911fe1c2c29a85bf1eee16742c18b711eca06bc23d803102794976386838b07ae0afc5a783d50da21b141a883770e722e2a911c89f10fd288e386870b010e4aa2441c49108ed0e2e1c5870d07aa0f5c193834305360ad415d8f091e663c740e281fd0f621d0c3e887330e5e0b521c5ca230e1a3ae41c58f7707ae034415d85bf1e3a14d444180f701fa4a6a5b9d23b1ed92d86044925c87173ae4511870d0b4a0e2c2c18ed1010a061c95580f711063c72599c311008e079a441c70d07aa0f5c193829b057e04c47848793038a1d660fe86238ea61ee21c5c5a50b36188c5b9870d0e161b3c3628f6501124aac2a78f1d16662d842e9863910de1d64441838b1da2061c018847b0e4703441eb438b8b020e2c391922290db227443652ad8f7202fc3a9877aa5471c3495152ab8e1a1c2c954c2bb04bd4a9e91d8f7694471c3451183d6a54b1c3419c83d496d707140fe4a23817202cc056870d0192034415f82b505764a947848f331e3a3ddc0e285bf0a6a0f5419381fd0f621ecc3db87430e8e1d3c3e887bf0f220b4c1228a231da2061c07b81011d723a6c096814b1ee9288e36286bd034205c475c8339026e3d0c3848a2306d62daa952c70d0352069475c8ed1254704040c352a185a64a7e05f87d1253b22643b94b8781c20b4c3e887430ee612d405f46238c4e188c94e8625170d4a76311872f17154a6e7688b5d8e1a2d5e04281868c471cb45ae8b570c461cd45c44b5d9eea1c4436786bd0ad614b45ae52998e1a4a5e16183d6a52b1b7c20685950a554a2694487ea83ab1b7c38441d383a6075436c5293826e0d42948c16f03194a3e44787dd913a1f72946c6e105f20c7a945c6df0a26165c2965289913e1f6a943c6df05f60c7a942c50b0a490cc6093833096ef220c35c4b758f4a20e64498838908f211c44f87a296e72ddc3968b750e5e18b45b9475b8eb6211c2c25283909e21743f95281906a49fe44f8846a4fb1e943efc8930fbd49ee5b9872f16ed49e62868586a4ef00bc01885e0a4eb0aec12d451185720972282c50b0a22101c00a880511321d0227ec4fd018e1412939c55324e314242915087a10e09b48eb526f873e499c04381cb0576097213ec1cb04fa096a936c2d724d71ec4934c8990fa10e8e38683a90745499e38683a28fef22643fb5265800e000c25a843d0a7610ac09592639022498643c8790a4bf032c0678034839b07340e786d8a4bb133423d525b81d649660ae81b4a4af134406952558b2212aa929c0eb02ba06da928d23b2479493e2c884aea49b2d341d48c98a49717242648502a4931c2c3868cdaa48f03c417452458856136c921c80b24832264416454d856e1a4a2a3c54d0d92151a91fc5cb0e4148f672585831ca948d604483ef246948ee2e49239899216ea91bc05b01de113c03b5235891a131c23952338cce1b3c36092318b320ec4390522f8b321c82916c1d104b548ae4478861913a2182914c6cf0d82199c913c5910e41489622d858aa447174c35c44f989ce13e406952218a2a145c01a521f85e60edc1c6521d83a20ae41074c578b3a14342c24c37a43a30dc2b88c56a43b156c2af8c38a437347c69c855919dd) (q (ReplayFast.packedGroup 6 0x5a615187130e1e1c2c11782911dae07040ff87b50e961ddc9978169161619bc587416982d205bc05f82cf16cd4cbe386870b19aa19bc6684b0d8e1a377c669816f16194cb602e8753263f057403b47538e261c44026819e8e9f05ec29592e10d8a1b3430684650e1e1ab478b869d1af610f478c452ba5c21b14366860d02f61194151870f086a1d3c95e8a230ea6399c77980d909864b7c71c84530d5a3c5c34e852aa5bf00e4982806903fe1d740098743101610b23a9d2a30e9e4af451192e5086a4b8436286cd0c1a05ec23282a30e164cb496f931f0ea60224263847709da4cbc1348b7916fe2dee3378b7aa65f399471292bb09864c1296fc0dd01b2389491d92dea65b4c6407080d91ced1d3e21a92e10d8a1b3430692a308ca05ec3a7827f25ca4c9499692e326314cb63a98883898e220a3a9c2a30e16130c3a980dd1c5e392c92886371bb94c563a58171264d1d4e99692bb0f724c143a98e4b10264c52996c70d0e163af477f863707d633446ee842d02e21d5e40a80bf0eae1df2982c7b10f721d0c3a9875d10264c12992d2e104fe020c36286cd0c1a4a8c0bd846505463bcc71c84c301ba4c94074932d01a2220c78a83eb085a202c40987430ea61d743dc8069000a07fa996d2a31d7e4b9402e870d07b6034c19384c904063c6c995c7b5034a4ca63a593278eee02fa992c70f0d5a4c8a13fc0830e1a1c2c15d825f07b609fc19c8238a6474b8c151870d25ca3afc78b8e3909861a746ef8cd302e24c8605f87730eee1d0c3a5875d101e4c1697480688e9f020c97086c50d9a1834951817b08ca1c3c07180750e9e4c7c22986ad260a14aa79fc88b101d36d613f825e8a5701d455387130e221b4436786bd046e08bc2288631063a14ac70a8bf91b6a0da42b78f3ea60b10d402e82a30e1a1c2c36786c50d3a3c5c26182bb260a098c2a2802f02794c7e21a845326314c763dc885910254c6603f86c50d9a1834151870f0d5a4c4c98c92bb0f621ed43a1874b0fa21ddc98d869d1d963dac26181a5017d4c6e386870b1c1e334c12082d6a63301fc151870d0e163c0475e8f0709721a740d28e0f19a602fc120877b0fae0b5a989c07f05461c34385931309721a747078ddf19a6090416b87d10e861dcc3d880bf257605c475e53139e024aec26193188e9f038c041843525c205ec23282a3016203843a7931308a63c0495d93198f721d4c409842d08620fac29a8f5f262f13342df5313a4764c1602e870d1e2e3c0415d83db01a60c9c26682031ebe1ee41f58753102610b23a7c0e101060a8c386870b25be4c143a784531e2e3c0415d81ff262306fc13152df81c24b7c982c4531ed54b7e07082a30e9e4aec2298f00a57707140ff474f81c202c43dc8753102610d4216843107ce14dc7b4844f1eb11196970817b1dea0ab426192bb25be03543a7805d25aa3c2c0e28465009a4c44795815d00ee10d49828f310bf607fc3dc8753102610c429b8f2ea60b0ab498288130ea61ee4989530589864c142668f270bf64c561f5842ca623013402e815d2613114c03b44659dea4b5478581c525463b0406a80ab055a38f406f8f2b254a48ec11c8f3100a611943a387b32625119604184c30f7e207498488831e4e18dc2c1824708ca0994966c47d0149220e041870b11051d3e96f80ad257605ec9708ef5055a3a9c96a8f0b038a4c4471e92cb259a3b040fe80fd0f6e1d3c3c88129028e3a22988d2e11dea05ec95d92d51e16071475392df015a0ab411b8f21065a4b2c0fe8ec10f6e03f43a7879102520544797530f8482334a985c3eb0a7e10ca96fd2bb01064b8477a817b261e4b54785929b01a24c4496f930aa62307141569311262717ec0ff5311a5463b0426182ad0f6a1ee43a587530eee204c05f81a51e6248ec9828f2aa61f1c34385807d00fe3b047858b5d05764c360178262a617130c15680bf0eee1d2c3da92cd260f1c3438581fd16d606fc78582bb04c54b3638692cca5bf4b2c96f52bb8e1a0f54970817b260e3cac77a92bd14463c2c0e282ad064e07f43db874f0f221ed43a587771cd201ec26186d10d8a4aec05f80d71c7a4c2c11b8350a61739a403d923b1e62131405f80d71c7a4a8c3898711033e496a984c4c5098e3c9c31b83eb0b06119a95dd2bb25463b040d2923b1e614c1e77a92bd14463c2c0e282ad064e07f43db874f0f221ed43a587771cd201ec06d84b9017e4aec9518ec1034a4c1c79852a3810a4a8a983c07b09721ee43a988130f661d1c40e9305099a3c9c31b848107d6118a982c4b90b7e14d4797843d0bf610c295dc3271d4e4b7c0d48b5d1e6203dc95d8e890a6a04b40a58f2e97031c2c5bd8b810cea2e22981c0f701fa2d7475f530180ca000c09442d981c212e416c52ff811e0b4c97ec76b25f7226c3e952f981124bde26380d2a5df4bbc05f52f591161e3a979c78f25e3222c3bb52ef8ef24bb6930812885b302fc34e877b05b21f5e3a987d6a5d706840d28eb6a5d3001c21652e78c6e3aba972c07d00fe3afa971c0e101ba393a970c2bf25354b7e76081a11d4d1fa675f81a11d490db6188814906da04a43f492dd91321e2a96dc06525b302fc94ed29d0eb91e7643c879c9dc73b8c21d8e32a5af1c3438581d104c54b0615d83d682f705ec95b8f3282f74b040bd87130e1e0b1c14892d58576) (ReplayFast.packedGroup 6 0x393c34e82d7263609945118e3890ef1ec43a1876901121c2c01e9305087e10ec43b8f5525360fbc068847a90ef02243858883098e48d4739847700f609b43f4c47d01251d1e70788770fd207140bd8637257a020423282a30e1a1c2c1ea832706ee2dac3d987470f7e091c1658ea19aa21cb46a94e0f82f61fa431b8ea1257a21dc25f808108ca0a8c92881a11c1e099c134822d1d764b2c7314e0f838a383a928c2a30e1a49423f4c17b08ca05a404084bf10ee4af475092cf25fa4b44511930305461c3494d80c501a20f541938375036a06243f492cb1cce09b497847e981021fa475f80bf0eea1ddc3a3874b0f321e3c0bb81310b0614d42df8f1aa5fb288c06a80e101ba036478b8e391cce016c0b1804d00ee020c05292d389d606f2968ca2325a24b4c3f452d1a5a20704978c22d1dad4b4e5118e8725560624151870d0e164b2c1ea8e67064e010404787690ed61d0c3a387b10fa6080c16b866d0ce22e12967d2bd0e261c3c96a822d05213a8695e887702f605a42328ea125aa3a92750c08105461c4c387870b047618dc0e28237045a38b4750829101ba099c3398247170a19c4966c7bf25f60b5a95ec16925c21c3436886c524454a961338e6290ef05a4970870d0da21b1443b922386a20f525bcc03b00c921de0bd92e108ca4b5477986370e261c3c385822d05223b541338b850e662d220b4c70d258205a211ec5fb1dfd05a60b492a302f6119415192e10e1e1c2c9728b7910ee379c9118eff0112130c66c823d0cda19d470d86ad1106131c91a8e6508ee3bf4134804508fa0b5c97e8092a53f226c3b54e1b8e1a37ac66e824102e2384694f82d6847b4b842328cd902f64a9411e4cd981c203645b4cf011106399211ec17b25c21c2c261846505461c3c11e82d70fa21d0c66c8b691bc64af46bfc8830d5908f6385870f0e1a099c1348ed51cca08bc11688831c6e3be43568f011bc6335c21f823d1afe384431887431c361d743e8806d06d60b6a952c70b0d3a19c47808883257a39941348b84a4a302fc3bb874b0f6a4b3a43bd2a302d24b840bd88771bcf17ec75e487782f62de423292e1244621da5afc0e124763c0243bd2a325ca1a6c31b92a30e16379c34d8637097e115c151887719b21d0c3e882d705aa035406e873316bd33663b987bd048e09240e181711daa02fc11780dd1c6d21de34d8637097e0a8c386870b04ce3b54117822d1c6e3be406e83e305b61f443a188771c2219fc11e872d19ae18b466c522382f617ec0b44e118ee61ef405f81710495379e6f38de30c5a1cb46f24b5f8e1e1c2c9248e1d02de1ab43178b5f1621383e38682470f7e1d1c3d992ce96fb1ae4911885e8e4b1c946f34b7982d205ec9708b538bf63bca59bc0e9156b014c050467380fe071495d852b848e0b3e3d9827f91361efa121d2f10f6905a6951817b08ca4b84387870d0d9a1b14306852b02d209fc041824304ca099c1678ab50d5a18b407488830ce618dc1208ee5193e014c11780a51c96127c21d8f528ce71c2c59b42cf84ce099403f82a30e161a7499782cf0482384c6ee8b530ce603a44418b79017e05c42d5923b1d9d2de6041807f0eea1ddc3a3874b103a1ed495d8eff1daa0fac231805325992d4e03f8f011d964aec26193150f692ad6386870b261e383a121c27f02d201fc97086c50d9a1834951817b08ca0a8c38782431d7a071495d87b10f661d0c3a387d10f7e091c31b8ec911061ab476580e10d3a4c6a121c7130e1e05a411d8243052209fc03f92e10d8a1b34306817b08ca0a8c55a86ad16f22d4c5be869d265e3c040e292bb098608bc3d992e30e8e4b443df8171048e2e063378de096fb020c3858b0d013e11dc068929a96a701fc3868f5f09863bfc070869d038a4b446ef817119a52ad6389870f02d208ec121829104fe01fc29592e10d8a1b3430692a302f6119415180e91106130c5a98b791dfe071495d87b30e8e1efc123824516fa2c349968ab496fb19bc6f0822f02e2392c06e92d096f31c2c31b869b1c1d2d4e389870f04760a44151870b0d2e18b41178ab50c6e2cde709872d1c212ad677f8e4b25760374936424384fe05a403f852b25c21b14366860d254611940bd870f0e1a1c2c5b38b3716f22dfc5a982430c6e19dc35680e911063bfc764817102de4b4455a80dd16bf4cb4928427f8a5611940bd8b5f098609fa5afc05d0d9e1b1406a80e101ba036473b8e252476057403b801b25a509fe38692b3257a05a429592e10d8a1b3430692a308ca05ec387827f0d5a4c645a982691cc239dc34e843f161a4cb47124b538e162de45bf866f170109fe95292a305461b3c36286bd247609fc1348b6716fe2d4c384854516fa2d7c2d2855f1ee109fe03f8e651cc239f499592ba82d34b840bd8465054605a413f8ef31c72130c06e931f1cce1d3c96f5337817e0244992c77311321da298fd31f02d24b8413f8e3901064c9421f843b1e2e3c4c074849f266b0154052531f82d24b8413f8e39257a4c943a7c4411e3109fe386870b010e0aec12f827f257905a6295805d0e1a1c2c0b480870576097c13192bd003a038c98f41698a564b8436286cd0c1a4a8c0bd846505461c4c38792e51de63afc261874f01de4cb40b4822f05223b5c0e081ff0f621d0c3e893311cce4cce06c826d05ad4cc6041804d0141))) (q (ReplayFast.packedGroup 6 0x1c2c3868e9d06aa0cbc63e8c16a69f1ed40fe534d84260a4217ad2b705e92e76119835085eb0bd436886c5173a3b1463e823326994d1e119834c970b2e141dd8b4898fb1c2c9a3870b18fa0eec6164b9d84662e72964c73d1c392e7695186d10d8a0d3c17a870b173a30b46a983c525923ab25cec6d10d8a0d3c17a870b173a0eec1db8c7c973b1b44362834f1d5a4b24114870b1e6a1c4c35e86d10d8a0c745ce83670e1231ea964cf35065a087477d42f58e261af436886c50e161c349248c95256e0bd49518233069e305c1df8ead1e6a0cb41ac8efb1756084418e42f584664b2476242c985ea4adc164533d91161e0e3da8b6a85eb0b2417a878304664cf29a2c3bf182d4cf6762870b0e1a3254964d2490da21b14385870d077e4d3460b4783a4921c4c35e86d10d8a1c2c38692a304660d3c60b8c95077e3ab479a8359065a2eac77d821706390b2617a92490da21b14385870d26724cf4951878305923c8c9648c9485931c2c3868c950f064a8c92486d10d8a1c2c38682c925930efc60b822106a90b2616582c904ca4d04951870d0e16250c7568f0f2592099c77d8edf038a08ac1258e451d1e1f0499d81470ec3222c3b080648f0709949a092a324921b44362870b0e1a0d3c64a8c17077e1e0c791533d85ea4ce4385870d1d8a3b0499e8ec307ba325299ecec105ea4ce4762870b0e1a25149248265267a031406893451d76099c1368ebf1cc2098415e801d1da202943958ecf0b764d3c66b82cd19294d3e387934989e21ab29a2c2f526723b0499e870b0e1a25141328213045638bc06e93531d7a03447628ec105421c34385894324923afc16281c52687092c3e087bf1116226c3da87d316d64aec1df85f305b61a5c345533d8e1a1c2c17a894504ca097c75f8267045a3aea3f5c6970d190bd699c82f485ef0bbc18942f585ee1fac791823305ee0bd476292a3267a1ccc9a247eb85ee3b1413293410f073c3c134934885eb0bdc17a87eb113e1f6c17993430f064d3a964c21304323b7c1338f228f070c9c964826526823c3c9518ead065a1e0c1359348a6ab3d1c25f8f50a6830214385870d26811e0e79a8edf062608ac1128e450f063c8a9a9c1cb04c11e0e06e933b25463ab474780f9028e1e0c5bc534f864e4b2477d934f042e3b7a9a7cb5d064e4b2404282650e161c3401782611e1e099c10e8f22a6934b2c7375343864e0bdc3868ec526560f6a17bc70b268e0bda9a0c261005e2d7217bd341076a1b44362870b269e0eec17b934925464d0a9a4c2650e161c3475f9349010e4d2a9a7d341076a0994385870d140a4cf49518ebf26924d2e0df826085ef1c2c17b83771d410bde3858c2c85eb1b44362870b05ee0ed49a0839305ea0bcc177934925464cf41dd934b269e084c1aa8c2ca69f4a8c38986bd0da21b14385834f063e2e729a5c7130d7a1b443858bc1185a0dbc18e534984ca1c3c385870d1d7e021c130825f003a00cc0e581d1018a034414d82b1057a11ec75d8ebd1d823b44764826d03fa020425f8e610f72029442c847d0ef6208c23183e91d8e127c76586ad01c21a7405f83c91c394d061da934126924d2c1dd934f045a4d3c36886c50e1630b49a8c21706994d3e38986bd0da21b1475d82671d8208cc18e934d1d861c2c5ce83111d054d2e1da870b18fa4d2c75d82671d8208cc36886c5269b08741a6534b876a1b44362870b045a0d3476182111d820f746a953498e164d1a9a0c70b26824d1e1e283b71aa54d0695183b5267a0eec9a05345a5461b44362870b26854d0695186d10d8a1c2c9a09343869e30b29a0d2a3267a1c2c616870b06ee1cb46a8533d8da21b143858c7d069e0ddc6a983918e72387a17bc38f07220bdc177933d267209947628e45267e39bc071819526614cfe13582691dbe089c791533da6723b149518ead259639bc74780d7028e4cec03287838ebe226c3c180850e1a3a3c08d818903054cee01d8e8ea6731c341eb932b85860ad40b4531f85e60f141c7531b8e160b0c98cc4cb262b1a84348530f8f06226c3af53039d7e18dc764523da47a38ba97ec70b259d4bc626580d2a5db0fac00a52d181c64cc2967c6950c321a4295ec05d067204ea952c0eb036919ee97687790f6e02fc33d8204a4a3091c539c0bf14e61efa911c8990f793b8e39c8b4e8e971d2c9528e669daf17ec1014e73817e090c5b54e4991161ed270acea51d0e38e4707c1470251336606e80d91c491d2e13682691dad1d1e44587608e8718dc77f4465817e4bcc0984169a5c205ec386870b08ca0a8c0b487470e863bfc7518cd90112130c96a8ef300fe0f54193929b01a211ec0188b5d1d7a068407e80bf0eee1d2c3c781311af714d429f85bf1e0d1d0e0b492e10e1a1b4436287432445288e07080be8e8708b43a147e9913e1faa3a1c2370e8e05ec23282a325c21c3c36686c50c1a1d0c7728e330fd2130c2fd8a230d5a3ba434e843f1c2e35ec318872d1c29288e7198883246a398c77192de8e8705ec232874705464b840e087431c9608f426180dd03fe4c1443bc4411ec11d0e0bd85fb08ca1fa40e092e10d8a1b34306817b05461d0c0ff47e981ba036497188831c491d0e0bd84c30f621d0c3e887690112119438588771446220c26392351c4a11dc724807b04da01143f44a2382f61194151870f0d5a) (q (ReplayFast.packedGroup 6 0x11ec23e83e507de12bc04593fb05360b0c41093a4a7f74fbc9fac4cf25f94fbe9da858325323d1a9dac5830e161c341c493ef004a008401380cd019e098c9da52ed80fa1c4c387870b0e1a0e2478d8087170a0af412f93f104c63c1c7b181bf03960aac776803d25da3dac26593f4a5db037c25980bf0eea226c3a292ec9ce73d7c25b870d1e8e3d7c16180df07b60c9c1a18eff054a39ca9fcc4f501a54fde07280d2a7eb1a4406986a527e703a414c53f18e1a021c38582bd04c600cc267847aa7df0e242c1816f02e201f438584c127d2135407984cb27da3c549ee808908ee035c01c80d308fa024414d9324a7d313042c1807d0e221c3c38593e70112133c23b847b08fa00cc1f283ef095e4fa407293eb01a60af478b53e78e161c3478a8f5f010e2e1415e80df27cd4fb6265870b057a4c529f5c07d1043037c21f8820a7d31c2c386829b0542034c13180e71e154f9e131843f1dfe072c1558ee5279f02fc01e93cea7cb3ddc29f8eb8a7c71b3c362854f1e1e3a9478d8f1d0a7e1cac6e453e19cfa220c7b553ad8e1a4eb29efce7f11063db29e0cf651ec61cac9e053a59e9e3d24737858327494f7678d8e671e2e160c4418f148e4b1c947a353db8efa02fa9d8c3890e161c349d853d99d6e160c75753d791161d229ead3811e1e0aa47a84b49a5ca1c349ea8cc702fa03f45a453d5a6da0e247528f1b0e5614fc2d953d38e560f429e8c0bf279f1dcc44c93cd8eba01a29e5c47d08ed4f2621f814700cd4f1e23e84daa78b051c09553c3806e01a29e0c6cf0b361b142a7870d198e32f42c1853f1d5d4efe08693031da14ef631b8466a7030a9c9c053bb817e4ee63b988990eba4ede01f843b00d14ed623d8f14a7671d1c41853b18c6e1c9c66d53af854e0e24008801302fa117c12553ad8a7e1cac65e53ab8a7e11929d4c4c309763d929d3c773017d4e964418f46a747001403453a1a7060a84787539fa5ca3afc9cec1c525594e6e21f84e0a7334e6415682af1df54e6678482ab1ea14e5e7878f150e56160c6f053958bf64aea956d2ad03fd1c9631b8724913b21643dc81fe9103227444086b8a727023c63ecc7d0f714d3e445934ea6f71c349bd83b7077e331a9c8c70d184a34bc1e28c8ca71f0e241e5538d8e8e1f529c5c5350b8216e29c4c03d00c94e1e2f98694a70b3c749ae8ef0a7070a9c14e8f22a7030abc78e537f9e8e0cac79b537d8c0a1a52980d30110b21ee40fe800f000a2ae2980c7650f264c02121c24304054dee3868c67077630429bcc8790ff94dde791832f1d4d4dd697a879aa6e71dec12288590f854dc6351868c87171c2c3868ed91e16021c1c5536da6da3b429aec1cb26b94dbe407842aa6db0e2478e536b85623bca9b4c80110294d9e041870b0e1a09e412f5365856e1a8c348528fa51e0bda992d325017d4d8e3ba80bea55f0e2405f92af02e94d8678583891e454d7e0438b84a6bb1c2c386808704ea09829adc0d7011e019c9acc7470ed94d4e07e8128a69b0e24122534580fe091296bc7130e1e1c2c3868299052e4a761588262970b1c2c3868b848fdb22743f6526990663a0e40087709bef1f0c63ec8590edd2eae3978d52956b020c073828515692ab6556873314d12e160e882b904c51d4642c875096933adc3958eb8964f1b143678544963b10fc52ac0bf253a019a502c6a50d21212644e884894071cfc6fb4891912622424a1c77b017d20de76292a31d591ef644e883685930bbc18a411385de0e3a086c2c905ea4ce4089810c830708dc72241138226250c9518ead1e461c2c386818703064b2c0178031031239bc747807b01b20104047876b0ed2226c44c87750fa61ef4501826301a20a6c15e847b05ae3d447a3869d097e3d2405f923b03523d3a501ce6f00f63c8c38986bd0da21b14387870b1e1e0a5414e8247169207140e18efb1dbe084c1a78f35063e2c9c1ac8b1c92874a8c50182d902261c4c36886c50e1e0d541a7820b25ae084c14889429407044c38986d10d8a1c3c4a18a0306aa0d3c10592d72699280e385870d1409043699c870b0e1a3b140868a03140b31f49a2924894074ce4762810d05b114ae3de926905a513e691d8eca85b31c2c38684f8821b043417a8ec126723b1415082c9064e082c75e852b057a3b4476082a10e16280c1f08d5307921cac767923b1d9625b416c4a039da23b04387870b0e1a49243958ecf24763b2c356896f8d3a335a4a1c70b0e1a25ba295cebf25ca07142958b6a821b4ce417a82c9021a3b14089870b0e1a4b5c4a1896f970a2ce24a1c7130e1e085c14844f998fa3252089c7130e1e1c2c0438083052a23e2086cebd05ea3b0499c8ec505420b24389870f0e161c3427c924919862ce44a28943192a0efc1ee8c1726ae3b0c3dc87b506de0dd442c888b175629543a887c104923afc1318033037e072c14c80e5036a027c74184791956044c0868ec908b2005227cd33926a6017475e82f51d823b1416486d10d8a31f41a6837512de035406e80e101b206d40de8e2f1d963984996808309f125be63e832705421c2c4b783bb077228149ab87b90f62216444c877b0fa20b5c34b9359140602fa9acc70b0962034c34880f31da212e476553578e161c349ab496f8e161c344b782d30faa222c3da935796d607f49888ebea6a73af476286d10d8a) (ReplayFast.packedGroup 6 0x847b284c1034a01f41c4872b1ec20acc79380dd017e1de443c87fd07c20f327b0c0210b063d9439593431e2a0e24924829b034a1c3477f81c5269e0cbc19493d91e6e057c52c8f6102aa3a4a9a7c3d1269e1fea9fac53502814d0e01084c100fa0694924829b0b060ac479380dd01922e147b282bb1e8e1cac11e92ed817e1dec42c887b0d361a02924d2490042160c7b284c1034a01f49768f1505524d0c9fc8f4727ea02fc3bb8779111621e43da87fd25c2505a9fac0dd27e94fe678a870d07121cac4a8894d278303cc06953438042160c7b292ed1e2a0aa426081a500fa4f0405f80dd1e4e4adc7a383890e564d0a9e0c0210b063d949768f1505521c343bb888b0f6a4f047a383db064e2dac9708efea7831de443c87fd019e3d9415481a50d8a1b3c1c4872b07a20f349e0832726863c9c1ee8f3702be15140a05343843a3d9436686c50e1a5072976c0210b063d9426081a500fa4fe406e80d71e4e4d9c73a52498042160c26081a500fa3d7c06f9343053602fc3bc88790ffa4bb478a924928374cac7a35249818a160c7af8f650e1e1c341c4872b24920acca0d52498b0649247b2541d8c1a08f466a52ed898201f40d28f5f01be0a6c05f877311321f447b282bb05623d1c793869d25d94d0e2c18f5f01be00847b284c1034a01f49a193f91e2a0aa405f87770ef2222c43c87b50ffa505c02f941d25c23d1aa0ecf5f1eca1c3c38683890e56254406980f128371ab479394198d3a3372a0bc2a90e1a3bfca0b8f4707b60c9c5b554178552069438683890e5625444a683cd01a603c41f08f26a7f31c2c3868087170a098c77f81bf055a08f495653438042134a924c389034a0aa439583d10b061c4477f832f06524f6479b815f104317340de402180fa1c2c010882124920224267847727e211ec23e8f1b07ca0fbc7ad803f08764d0c7b588831cfa035c9dd829b056e0b047988f0704d20714122806927e71d1c3e053bb8112133c385847b004e4fe4348534380fa037c25a934305360b0c7a781a327a14d0e25a80df0e161a4434a86970be6137492193faa4932084010807d0e163d8c9dd84cb27e60a6c15b82c105860af47988f071e9e3c6c06e81c50346505c22e93432491505e265870b28224ab29f9d315277720847b1807d0e163dac06f84b32776034414d82b705820b0c15e8f311e0e3d3c78d81c503464fcaa0ac7d125d94eee9dd92fca82712cc1f593fb887e10b29ddc8211ec63dac38693fb104210fc1f580c7019612cc06f802100fa1c2c0d18e731e360a9c05f87730eea1ddc44c889b111620b43df880f085a17cc346869709ba11f422d847f090209247ad8e7d266b099499a4e738e161c345c282631e0e072c15593cf1dd9208603e870b034a160c41080c901a20a6c15b82c105860af473993bb1e1e3d1c7918477091a11ec06e83e5281a50462f9940f8d421a2a9ddce7309aa208415e82c1056e0a6c06880c90b060694010807d0e164eec23b8883091a11ec1f2940128161a84385868b0be6503626093292811502e06e80d71cd1502640787b5085a10ec95d8efca803069403e93dd1e26035c01c84c128114eee15e82c1056e0a6c0688f151e4e3bfc06e86a1038a1c2c386868b0be607fc95687b50b52222c66e87c10ff6091416683cc9ce72084161829b01a203242c1870b1ce63d1c7a4847708f611f41f293ea9ce7208416082b7053603440648583034a01f43858e73280211dc23d847d07ca0fbc9f58f2b1eaa037426093baa81310ec9e85407905a1372a02c43b264150063858f5f1e4e3bfc06f84b7038a4fce05f92ad0ee617cc44c868b0fa24c6634b92ed87c20b6a739c821019a4bb2410c5830e161c344108e7309961a4498c93a38e164e8a739d2fd10424fcc2c181a500fa1c3425884cf1e8e39cc7af83db27b2037c19380fd0a7e119414e93f5a56e3c9a9f9c5830e1a4fa49f883d71e1d4fa6386931987ae3d1a410c70b263220829d1c08908f6009c9fc48dd8e161c340438263004a4fca410d3f510420a9c46e8583034a008403e870b27b23d7c07e80df096e02fc3b987750eee226444d888b0eba20b43cc87bf101e05d4a028f5f01be032c063843f27464fa412248218b06069403e870b10424bb404484cf004e11ea46ec58300421c4c387870b0e1a0174a0084cb0d221a949f993f91e2a3c9c07980d3010639d414a826911b94fe6385808927f211da9f9c7130e1e1c2c386808704be098c06981cb27e5500602e802125da0a9c9fa8583034a01f43858f5f01be12dc05f87730eee2264445882d101e5004a02c6910d2a1a5c2f99403896e037c21f84e10b3a10c2a00c07d0b063d7c06f81a5096e02fc3bb888b101e1dd444d87bf0f321dcc44c882d0eba017406580c7087e4e8c12293e902ea03dc008800327ff10ac03393fd8a6a051409e53e983121c44387826527d202840538055094d4fa67af84b70e221c3c38684ab1cea0234656859f09b54bb60d293e890433d7c25b93e6804305c40b988210042033416192ed1e9d0086386802127f70f5c7a753b58d2e0b6a010c70b0e1a0e249768f1b004a0084131482182de05c403e93b5104213549fd829b056e0b0c15e93a51e1e130479180d7007209a4992808ea7df009c069531589961c2c98a4821a76a01f4388870f0e164fbc04484cf08ee)))) (q (q (ReplayFast.packedGroup 6 0x34423d83ef07ca0acc153823b09821c4c387870d017e2da43b987770ef21dec3958899111621e442c882d101e1ff443d924507a20f349248883052a2cec340870d0e261c3c14a8b3b0e16336c3368cdd0c5a085c1108cdf0e960d8479046818d0210b4166843b1e4913be02f808909de035406e80df01a6131c10e8f2a89df0a9c02f823b0e16022426087130e1e1c3405f87730eee1de444c888b10f220b440787fd043a2da439583cd248a49244419235098e2c9c14a847701a6337459d84ef059a3c9421d8ca2a4933cac1ee82211e754916385870d19b60224260870f09aa1ab466e866d087e386e9fd843107ca16746f9d3c708f12da626082a7017e1de443c87fd0eee222c4078773113220b43b48f3316d2137c1e683dd04423d0a5b4c0890e164f7c7b68b0d84d2131c4a6d3cb283517e61c38f61004225342fc8b0d01ba035c06f93a5056a4922586c0211ec20e1c4a685f91ea2022438580d108f60fbc1f2829b0982069403e80bf0ee622643ae940d0bf64edc77e45f981121c2c068847b07de0f9414d86c50d9a183411d84c1034a01f438683b507120b142fc80bf01ae037c9ef872b19aa17ec5b445f985361b14366860d034a1c2c38685f90e56335466d866d05c233722fcc77910f21ff43bb888b101e13047848f5d0bf210ec2d2842a929b3d844a68b0d01ba035c06f93a5256e4922586c387004225347a882a90e163d8404484c1034a01f405f87730eee2264445882d0f6a49146f98e1b161a131c23d80272781386e260807d034a3d4415480bf0eee222c4078773113220b470d85fb0d32500a70dc70f09aa1ab47a882a900fa1c2c77a869d1c3638726f9c7b5101e0aa4044870b0b3e137c5869235098e2c9c23b847b004e0f94069940909e619d43388df2a48b0084260807d034a0e1c4a68f51055202fc3bb888b0f6a203c3b98899105a3d845858b0d09be49129d1c5fb269d491603e81a5055202fc922934fa56e3bea922c77b10b221ec15485fb28392c2e044870b16152c36154870d1e023d240e285fb07b60c9c102494d80421b143858f610d9a18341c381a500fa1c341c482a7161a1cac66a8cdb0cda3374593894d01be49124a6c72b0e1a1c2c66d86c50d9a183466a866d19ba1c3c59386ad098202fc3b98899105a2532593c4c727452536395870d0e16336c36286cd0c1a33543368cdd129a0224388870f164e11dc23d80d327464ca61f780e7095d2c9e395870d0d8a1b343068cd50982131c2fd8f010e161c3466d866d087e13842ce8b2719792c3658680d701be4f7a586cf09038a0a9c3858089098202fc3b987750eee1de444c889b111621e43ae882d0f7e203c3fe8245161a3ccc2fa826907de39fc24a8478961b1c2c04484c10bf2137c7b68b0b898e03d49f7847a89bf10fc26f45f987a20ca41198f4289bf022438585a50b3e10ac26d83e508fa11e21c3c38709be16069af92e11e1d137e01083871ea23d8404484c1034a01f4385858109be034414d82bb056211ec77d8f2307de17ec06e94051e89137e2c08021070e3d447b0870d282e137c1eb939889bf1c2c044870d04c600cc23c847d08f6131c12f82650d8a1b3430684c1034a01f438780bf0ee622643b4882d28364d3c24a9367013e1ab42fc859f16162c3426f92458bf63c02585c70b0cde19c4997816f16153d460bd8f508b030e1c7b080210982069403e8f1d1de63c3c1569245282e4ca42c0524580423c7477982ad1ec2022438580d108ee11ec23e83e507de4faca0045818f6a0ab438683db064e3b5a1c3cf61011213040d2807d0e160e1c068829b08f60fbc2c0935f05663c4c785803f087603749e845819ec20224385838701a211ec019829b0e1a16041588261248a4bb606e80df2493502c4418f2aa48b099401086c50e163d84366860d011211ec1f784770982069403e870d0d9e02fc3b988990eba17d439585f91106491466d8cd50cda33742788ccb0b3a151465e524580fa02fc3b988990ed21c2c044847708fa05bc04a8e651cd217ec97645f98e221c3c385870d095e1ab404f85f902de336c66a866d19b917e638593f88beb4edc7ae45819ec20224385838701a211ec1f2847708fa0a6c0108f1d27d6492406b93dc870f3d8401084c1034a01f4a0b924526be4e0405f8387246a4ee478943878b02160c9af8f171e3a1cac387870d070e087435694191e150e1e9af8f17098201f40d29381017e1dec42c887b1e3a1cac387870b070e50742fa85f90d72221443e8871043a1ab4785869d0c7e3872a0ec6990d01505e044870b0e1a035406e80d701be4f74131802501a6131c79593671ced491601083b527321b143858f610d9a183404484c1034a01f4387870d017e1dcc44c8769248a1cac924825f04c60994019847b08f2131c23e941702de336c66a866d19ba1ab49b3934f283700e4049541788fa099405f877311321da436286cd0c1a1c3c3858095269e4d9c04f86ad27f32c4c588866d161d4d3e73b8e65087e4d0e2fd9320a4931cac01084c100fa06941da9399017e1dec42c887b0ee622643b486c50e163d84366860d01121c3477985fb19aa1a040b786991e2e4f74263803927960242922c08900fa1c2c3868f1d04be098c1328033039611e4778847d248a00f40498e7e9ec3160c924941b0b064d0c78a92490536) (q (ReplayFast.packedGroup 6 0xf9c1258f530e4e19b465184e1089a3d7a98cc74f058a4ec498c866b07120084387870d09923d7c10e8f270d5a1a743938cdca717001c03453658b82138298cc2c50e9e0a9c03e81a327623bfc958c23d27390b16010870b058a4ac47b284d125d94ac63a782a700fa068c05f87771116203c3ba889b0f7e1e6401093af2776034416093b90b7d0b169b2874f054e01f40d180bf0eee222c3da877311321f44010870b058a3d9477f8f2709a24aec2f993190d150b163a782a700fa068c05f87771116203c3ba889b0f7e1e643b98899105a0e2411d83b500421c2c9d7938b1eba4ac42df82c50a6a10ac21984410be61a2c3508f68a6cb1d3c153807d034602fc3b98899105a0084385936505664eec7b284d10d224c542dd86971ebe17049cd53bb8e9e0a9c03e81a3017e1ddc445880f0eea226c3df87990ee62264416875d07120084385870d275e4ac421f8b69085611f422d84810a6a4f0c4a282490b7e099406384d1014a39fa9b2c0210e164eec7b284d126c94eee3a782a700fa068c05f87771116203c3ba889b0f7e1e643b98899105a0e2401093af27163d7495885bf056e4ee629a936708554e2e21f8b690856116c29a824b0b7e07142688f08a5631c2c7ae85bf0a6a10ac21984410be61a547ba4f5d899213447b64b69887e10ac9c584da8e9f068c010807d0e161c345b48089099a11dc23d847d00660fbc3a78efd27e2098413284c3096a3d749ef85f5007e4d640494efd896a48ec78b474f899a16fc29a80890e1611ec1f783e5076a1d3c5c293f1273202fc3b987771132222c3ae880f0bea10ac219843b0bf63bf23a7c4cd0b761704044870b08f60fbc1f2847708fa3c4c3a7843b1016203c44c888b105a1ddc26d80bf1e2e0a6c9dd938096d300849588b69097212fc9dbd23b1ebd2da695882af0346008403e80bf0ee61ddc44c888b105a203c5b4935f1e2a4d7c1f5874f0992087478b8f0b0d3a10fc270938b08551d3e2df85350e9e10aa5b4d2b100424edc04382af00fa068c05f877711161ed4407877311321d74385870d1cc63bfc11e81ff040606fc0098005064e0cbc131843300ca3abc066853516d1398e03e80bf0eee222c40783eb1cc64f0406885bf0a6a4ee421553c1810e1dcc44c875d0e161c3413181cb1daa00f403493b988823c12731c3eb010e02fc3bb888b101e1c2c38685fb086614d42df80d104c606fc95643cd810e1c2c38682b126ba1a6c12f826304ca06fc1e6445981e2034a1e6c07d017e1dd444d87450ee622643b48459007a2c3477f8e6507d60f3222cc77511361d143b988990ed201f477284591cc50f361e6808ea76f0abc03e81a3017e1ddc445880f1e2a3bcc1f585fb0866504c29a8f17274b13242df52b180423d847b292b11e3a021c5c283b52732068c03e80bf0ee61ddc44c888b0eba203c6da53858a6a11926dac3eb1b6a4d9e2208f749b6b021c385870d085601a429a8039007a16fc73f8ef101a236d2990c77711161ed43b988990eba3c740438b851e120ed49cc870b0e1a4e1415881c12712098c0fe8145004a00bc193832f02763ae27b0c70b09a23d84976c2c126f93d86593924524923d8296ac32f2601492625d84b51e2a4fb47af524585420aac77a4f61834601f405f87771116203c26885bf0a6a1c2c7ad83eb086610ac2f984410d2a0af478c4f5b9e2a4fb49f34b2789a217e6385936489df03f41c3c32f08c90086010838709de2c9c4a085f91e9d2c362fd92ac92832c3403e81a307122502586c0d701be4f824a0cf7705522c3438584c3011202fc3b988990ed2250479893211c363dac44184c70cfe39f270dc70f0e161c3426a869d0d5a337433a8cd692832c347bb84c3055202fc3b988990eba1ddc445880f0f6a08747bb82a909861b34362870d1e0e18340e285fb040a25042168431064e0cbc00385351d6e019c5b4c14502812c9e01083871eee13bc261808900fa3c6c5c28f07055a17ec5b492d51e9e068c5934b69870e3c6c27780dd282e0ac47984b27a6422c3621d843f1eb648d47b544ef80420e1c7bb807d1ec613bc06e80d71e6239f495b8f4f0d363c6c31b8389043a1c2c3868cdb01ba3cc406b8e7d0d363c6c06f8f6b015e3ddc78381c504961f0444587b5161a19c43558cd6961b02bc95d494d8c1a17ec668469b85624d9a277c3871ec613bc7a780210bf34adc0b444ef80420e1c7bb84ef26be4ec478d44ef80420e1c7bb84bf00fa068c15780bf0eea226c3df8f0709de3c6c31b8389038a092a277c38700423ddc25f807d03460abc05f84ef1e621a6c15780bf0ee62264a0a44ef810e1dd444d87450ee622643b4838700fa1c2c38682b126ce097c1318e7d04ca06fc22cc0392836023c22c83cd82da00521c3c0211ec20e1c2fc83cd09de035c06f92e1274913be1c380211ec217e41e68f510552022426081a500fa1c2c05f87730eee1dec44c888b10b21da4416880f10f613bc9708f2309be3d2458693a48cff09a44a644df89be1a741e8867e89df008426083871ec217e41e684ef1ea10f46044870b087e1ff433683d08ffb10fc044870b1c3513be1598b0b00fa069415484ef0d034adc7a444ef817e1dcc44c882d0eee222c40780890e1610fc34c83d189c213742ce847d08560f9423c43cd834a01f41c484ef05664bb4044870b09de) (ReplayFast.packedGroup 6 0x4eee9de84811de61a6c7324f759eee14dc7ba53a387d610a47b18f6526371cac6f04e83885610c41f283eb264608f47b24815887e12d4010807d0d9a1b1438588151e9e3bec0d28e831ea24e6430685fb017e37846ee87730eee19bc44c888b105a203c27085a108613a0e06884b5004201f438584cf1e8e0fac74183cd28253a0e406880f1136222c40e877708c202fc24082a51be739bc34d8f0e902b10fc25a84d500fa068c40a939909a602fc3b987771132222c3ae882d101e4c6c29a93a31be60514033800700764fec74d85fb1d0937ce06780cb0e1604f474180310b8237ca9d1c07d034602fc3bc887910aa1dd444d879901a2032c01081670e161c345a493e51ce6098c29f81bf161a3a8a98dc7771116203c3ba889b0f321dcc44c882d0eba068c06380cb087e12d4010807d0e1610ac1f28007002211e4033817708fa05140c484db0b8206da40ac1a3096a01f440a931b017e0aac7838f058a6e3c12741c0c70379205626781a301a2032c21f84b500fa1c2c386938b017e0a9c1558f5b1de60fac34d825f08563994132881509023a0ca0d538b8eea1ddc44d888b0f32203c162842aa637133c06884b50e161dd43bb889b11161e6440782c527f60f362f99370858b068c010807d00220fac0be83891eb5008601082c5079a037406f8cad256e4ee22c0d31b1ea111c605f92f302550f362388581058a00841e681691959386e385829b0d221a84780829f1e550f3623883cd1c35490e05f87730eee2264445875d101e4e2c2154e1b858a008497e82c3195b48ec7a444718b0200841e685bb0b8216fc29a82c500fa12d421f847126be32b47a892e11e1e3c8c154869d09c220c4419888b1002203c3be8431017e05c470d4cad85823872238c43f096a160401083cd0b7617042df8535058a01f49cd8f51193e32b40b880bf194211c2656c6c50d9a18346569242a73710fc25a8e1d05360b0c15e8f0f1df607149b2842b07ca0fac9918f46a6cb1c2c40588131132216441687b909c207fc34b85f30d15160610e8580a69f0d0c1ed4e1d896a1c2c34886950d2e1a062f98e1c8b030b14010858124761a02669c4c30b7e14d466983e507d64c8c11e887708614c8e3859313811211ea669c4c30b7e14d42158433088217ec7824581858a0f342fc8f5127460f3401085bf0a6a16ec2e082c50bf23d4421f858108e2130c36286cd0c1a01f4669924389864cbc70ec43124861382238c4c30e161dcc3bb8899111620b440784db085610c423e83e508e208f22c0c43f058a0f342fc8f5109861b14366860d004216ec2e085bf0a6a01f41f5842b1016203c44c888b105a1ddc27084db08b61604669c171017e0ab49a745818d2e1c2c3868cdb0ce232aa1e6c2c50042134426483cd1e9205a4162802109921a041e6c2c5004213447a884cd099212c403e870f0e161c3421f83cd055216043568cd325c23d1c79186370d3a335c70e8171017e1dcc44c882d1cc71cc42704cd380421344264870f0b021ab41628f51079a0aa421f84cd096201f40b386cd0d8a1c2c386860d19a618dc65080bf02e232ac66d867119ad334e793823d262532863bb888b101e1dcc44c882d087e0faca09842b0bf614d477a85b90d3a4d922c0c2c5004213347318cd3058a00842688f51079a10fc385870d0c6e336c65093230b023342991c70d0e1610fc30f8ca099a7008426682c519a6398e95b8f4699a712c403e82c5004213447a883cd055205c405f87771116203c3b98899105a10fc1f5842b0a6a16e42e0869909c11606338862f19ad0f36162858100421344264870f079a1ab421f82c51ea2133425880d10196059c36686c50e161c343068b7304be09946548171195632b62fd8e1b1de932ae386932f19a532a664f807d1cc63c9c34e8e10993f0a8c1568ef496e701847858ef30bf64c8a1e6c2c5079a4d7c64f43cd858a00842688f51099a132406886cd0d8a18341e693e916e64e6c16292b71cdd2dce388870f01161204255870b0e1a32ac656867519510f361628021096201f40b8816f16e61d3c1e6939b8d36327e95b8f0e879b0b1401084d11ea213342588e67079a39925b9c2c5004213447a884cd09623c5477f83cd855a0f323a7c03907d61204048876d0ed6222c44d880f105e2da2162c021058a035c06f93bb010603749dc939b0712035403086cd0d8a1c2c3868b73278e17e43a793df0c1a220c23b8f01092a17ec7ac8455193d4f1e02f82b301a52dce01084cd16e54eee91d8e768e9f17e491d8f5f1eda18dc3a753b9a4763caa9cdd23b25db39dc34d8f1696e70b1406f80d701ba00842648f5d1ebe3cac73b869b27623c5a3a7c6cd0d8a1c2c386894d1e010b169cd8021058a13343a7870b098612d45b992ed1eab022438584cd08f60fbc1f2923b00fa3c047aa81c5007e10ec034875d11321d0400a80fb1d292dce5b98020a737008416284cd0b7e14d4044870b08f60fbc1f2874f054e068c03e80bf0eee222c407939aa76f111426d53af81121c2c23d83ef004e11dc38782b31616034c073924ea73710ac7acc44108763d62162c021058a12ec98cc4b5276d3d4e38592ec89df068c03e84ee858b1d3c153807d034602fc3bb888b101e1dd444d87bf0ee62264416838900421c3416293b1263216fc2dd85350b8221dc21584310026))) (q (ReplayFast.packedGroup 6 0x1e643b988990fa21d74010870b1de63c3c9f080690be6000c002868b02fa07f434b83b705b52dce40a8f231e164fc415e8f61266a3cc21c5c4d5102a0084387870b07164d7c5b992e10d5a36d465081a31ed23d4478784cd0d3a3d1c31b8de29943008440a838b26be2dcc97084d50e1e1ab46da93d5087e01f405f87730eea1ddc44c889b11161d744168799101e328473983891ea21a747318dea9ce7008403e93e89b6b1c2c38693611e66330c6638cc58cde3312650c4d50e1e1ab43858f0f1e163c7434e8deb1bc61cac33a8f1b2826133478a4b738716034438684d116e63da49a792ea96e7034438683d716e53276798853f1d4d2dce26784d1018e0344065843f102a008403e870b16e64e0c05f87730eea278444c889b0be61d7441687990d1a4f0c34b84e109ba11f464e8f631e9e12041c48e7d02f206240514c9d887e170c7418f4c96e7133c268838b26be10fc40a807d1e1e3c6c9c58f0a871710fc26a881500421b34362870f193a1ab43068b730716068c7a88ca90d3a32847914ca98e1637ac6f186751bbd328677a8e730bf64c121c5c815193a05a440a8c9d16e60e2c11d807d017e1b14366860d09aa1c3c356843f1b6a32a47838efb1e1213341c48ca1047a32aa6dac23b102a2dcc0108ca91df64dac7844ca980fa02fc3ba889b0f321dcc44c875d0042059c9f080690bf6000c7a8936d02f9327e791936b1e652dce9cc8c9f02f50e2e3878713102a1c2c06880cb0e1a059c26a843f193a2dcc12f826303960a64132803300fa02fc3b987771132222c3ae882d101e0e2c7a284d3195236d47b24f45887e1c2c23c847d092a137434e85f496e71b14366860d0e1e1ab45b98f1c87173bd41c58f3303822c3264ec0d10e1a134464e83d71ed1327638680d107ae32723f5c5f30fd539ce068870d07b60c9c06593071de9327626880d1019610fc010807d0e161c347a28f071e9e0aac73993e11e3617cc1c4868d0c5e32727a2c4cf01a2032c21f881500fa1c2c3868f4527ce098c0e593351df63c8c76f829f279d4cd621f881500fa1c2c92280bf0ee6278444c85f3105a1a3434b85c509c13d1626780c701a2032c21f881500fa1c2c9c180bf0ee6278444c85f3105a1a3434b84e109ba3a0c23e8f471e46120423f8e111cde4cd47a253e7899e205403e8f0b1e1e4e2e15080bf27164ef629b8f18a75f3dac7af93af0b754dae38683890e56331a9b3c4d109963daa990c54b0b7d2506010807d1eee3c6c4a08f6326230fac9de4cbf8e1a331c65f85a1196d205610e88149ed3068c0d28f4e9d070084386938b071216846634b6785c602924f0c7771116203c3ba889b0f32504c9fd82c51e8d205695b88148487090c05f49dd854a2daa4e7ccad1e9d205640a89dd1e9203d401089e1140a3d4477d86cd0d8a1c2c38685fb0c1a272c4e78ddd19823784069866f0562377c78782df04822d9a502c70b056e28124f0c81513ba3d2477d80210d9a1b1438584cb0c1a3d442fd8ddd1bc219bc3558dde93bb20544ee84b113c217e425885bb0042059c385870d09864ea47b6808908ee2c2c91a84eb05623d649b68c9c93c3278426084c31eed278625885f893bb277440a89e1034601f42fc9399017e1ddc445880f19a616fc29a93671d05278601086cd0d8a1c3426484d11eba3c0430685fb198237841dd8d2693bb2054010870d1ed217e49888f071e023c2439580f5198e27744f080d307124daa988c1a300fa3da42fc9399017e008436686c50e161c3430693210bf6272c6ee8cc11bc20e24395866f1e364f9c6ef4f699ed24e640d1807d017e1de443c885500421b34362860d26223c1c7848f059e0a16ca988c1a300fa02fc3bb888b0f6a034406580210e161c349fc85fb198237841c483c50e563c6c9888204a7f3068c03e80bf264300843868f7726424e8e1c48729198d3da606881a3102a01f426784cb1ebe3c041f582ab017e1ddc445880f16d210b42208f6896d31c2c1e64815896a2da477d881500424e8c2df85bb0bf214d42e08f510d9a1b14385843f268617ec306880b1bc2377444c866f105a13829d1c02100fa13442668f511e8e17ec1f59413274620349f5c89b10392da625a881516d217e49cc93eaa7df021c15880d2a7d716fc29a85f900fa068c05f87771116203c9a153bb811211da9a1c43f1d052da60d18815004201f426884cd273202fc3b987750eee226444d888b105a207440793431dfe3c241f593bb16d14d0e21f86c509a21b3430680cf00fa068c05f87771116203c3ba889b0f321dcc44c875d00421c349a1838902fa330407b8011000603f42fd842b00ce4ff475c534380fa068c05f934326414fa60be800300d14f9e15893dea7c302fc3b988990eba01a400292aca7bf1c2c386808704be4f7617280d2a7474ef42308f0f09021a6c7374f758b8a16ba2d9c72b0b652056010807d0d9a1b1438584b5087e20542fc93990c1a3dd47a78efb1ea206942fd80bf1bc237743b987770cde2264445882d101e13842d08e829eeb20542fc9399087e12d4010807d02ce1b44362870b034602fc3ba87770ef2226c44588790f32203c42a8e830a6a03c47ba808908f6009c01880d305622d240a1813d02be0d327bac7771116203c3ba889b103a1b14366860d096a008403e93a327f63dd411e85fb08c2) (q (ReplayFast.packedGroup 6 0x5e64a0817905824c520bcc2c502f605e426089ce82f3250491d8b73004219fc4a082c511ba0e240108f07017602f403e86d10d8a0c9c1a68b6b06ea1ee442c879f02f203cc0c481b496e713041624b498f7221640da879f031205e259bc2691669250633f82c509623d4c0bd84bb09823d7c7aa8f6a91bb4dec9c8467f858a19fc260874309864a9a40ec37506991d0e162817b09863db233fc2c50c2e130477e8f1a8c2f4fc492445819e563c2c15e88dc858b2054162816925320b1659b874302f6185c03e8581102a0b149af93a1017e1dd444d881d0ee622643b480210e1625047a48f5126223d1c0448883098e19fc7374941966e1d0c0bd861700fa160440a82c526be4e8405f87771116203c3ba889b103a1e64010870b0e1a0e246618cc702fa004407d8b4916e63a6c9b58675128210cc29a85be96e71c340108389198e13244a0872b1d352d263868cc70e16330c38786ad198a3db259bc74302f6185c03e8581102a0b149af93a1017e1dcc44c87d100423c7459b8f0f27421c2c78683dd1a5234bc33782da966f2cdc162935f02f63c5c78787431e3a185c03e8581102a4e8405f877910f221543ba889b103a1e6402f802102ce2dcc91d8b491282057c9fa85b296e74d7c03e832706764f8c75285bf01fa4e1259bc2c526be05ec78b8f0f0e863c7430b807d0b0220549d080bf0ef221e442a8775113620743b988990fa2008426489410e5616bc39f873b05b51d0e0bd861700fa160440a82c526be4e8405f877511361e6438582c1166e2dcc3a18f4896e70b040bd802100fa0e240be80fb262a3a5259bc2c126be1c2c78b874389964df2340c7431e1117d604380bf0ee622643e8870b0e1a090c9568327037e4dec130826505a50b160bd861700fa0b149cc80bf0eee222c3da877511361e642fa868107123bec9ca8f508d031b14366860d004201f4385870d1986331c0be8cc101f619d474d45f58d8a0b14366860d273205ec30b8581004201f4385870d0bea3bec7878f51010e17ec6ee92ad1bc206fc337826104ca38422fac02102f60b1430b807d273202fc3bc887910aa1ddc445880f0bea3c24779868119a63c14783468181a24f022fac021102a05ec1628b370d8a1b34306861700fa4e6405f877711161ed43b988990fa21604385870d16e6328404388dd018a17d434b8e1105b609949bd8261064e06fc0fe45f58d8a1b3430680210e1617d42fd8681195117d6010881502f62cdc03e80bf0eea226c40e877311321d742fa92351eca0fac2268e6299431c3478e8ed70bf633041e28de096e7008440a817b058a2cdc36286cd0c1a185c03e9399017e1dd444d881d0b021c2c38680cb01a213242638ca104c62dcc12f4ca19e3a25042fd9396966f1b14366860d0e1e1c2c78086ad1eda17ec3408dde858b05ec1628617834632b47b442c5858a185c40a93830b02008403e870d017e1dd444d87990f7e328477d8389127a05f40bc800f03120914132826904ce399459b8ed499431ddc44587b509961c2ca0892ba8c2f20549c1858102f6008436886c50e1a3c047a481c503460e2430b82671dd208b41a6937b19190b162c0817b102a008403e870b1b6a132c9f68e1b1e1e068c05f8ca10eea10d421d889b1e261e6440e86a1246a0b143488f5b018a398e230847d0a0136d62c0817b0e161c347808f171e920aac04382bd04c6097c0d18b73837e099430b4581902a2dcc0b48b73076a05ec40a8f2b0cd616025b9c8151e46068c03e8db51e660abc05f87771116203c0bd80211cc64d7c5b94e639e663cac6f184c919a536d640a8f23034605ec79593ed16e73c2c5b984411e5d05ee25a817a97030e241978c1093ab09949a5461780fa02fc3bb888b0f6a008495081fd064e4dea1c5c69d0e5637aa0bdc4d5102a008436686c50e1e1c2c30b86ad07164b840bd860d1d0632a477a85fb0d032e046ee438b89aa205438786170d5a0e2c21f80211cc64d7c6da89d503463da47a885bf0b761a7474185350b821a024eac6171cc64d7c9ea8021102a135438786ad1b6a0e2c21f807d0e1602fc3b987751132226c416881d1ce63d44787869d2622275426e93cb1e8d39ce30b8e6326be4f5403e80bf0eea226c3cc8773113220b43ae8021102a135438786ad1b6a0e2c21f8f45071239ca7a2cf1d0d3a37ac270872b0b8216ec78d4e6389aa205438786170d5a0e2c010807d0d9a1b149cc860d1cc602fc0d18f511d063c8a731c6c50d9a18349cc84d50e1e1ab421f87730eee2264445875d101e1ed49a185350b7e378c74193e500ba398a741c69d1951398e29a8f0927ca01a40368005028a07f419381409bc71b14366860d1e463bd47998f3113c31cac2fd8de08c2f0e2c21f80210e16278416186910d2a185c30a8d750e5a35ca4f0c38b1ea627840d18f690b7e16ec29a85c1273527861c5843f102a01f438589e1270602fc3b987750eee226444d888b0eba1e6440787b51ce60e2477d93e116d601a403685f3064e001c0a286950856033429a812702823ab25b9c07d102a4e0c05f87771116203c3ba889b0f321dcc44c875d047600843869361127605f407b8011000603f4215806727fa3a9a4f0c81516e62784922829f1df527865b9838b087e01f438580bf19424fc415e938713c1328603e80bf0eee222c3da87751136) (ReplayFast.packedGroup 6 0x37c9d480211da23af476485fb02f12d9e3868b7296a700849df4219843a0862585c07f08c91c96010810d1d963b445859302843308643928b0d81a2032c010810d0e161c342648f5d099a3b2c7af81870c6e00bc1318f168e4b1b140bd86cd0c1a086406880210d9e1c945858f6d1d963c047b585fb25461cac758854f140b14fc6e7472580420b140bd939901a2032c08686d10d8a1c2c38687252546061c1aa802f01ee098c1c380d708be205431b92cb1ce9117e36286cd0c1a3c6c3fe845e8e4b12c406880cb00420434385870d1da23af4764930301021a6c1318e61037e035c58643878962008408683cd00fe02fc3bb888b0f1e1a0431b8eff1d5e0e1c74946819d723a6c1c38f08879b12c406880cb00c21c947798ea501020cbc05f92f31c2908660bd83cd043a025638680d10e16032c0c3802f04c603dc9518021021a1b443628355012a133410c867b834e3ae475784d38c6e3a9210cd38101be12c4010810d04321ff403f80bf0eee222c3c786810bf63ae474d8387865e383a10cc6c50d9a183406f84b101a2032c0bc8f651dfe1c947578e93038a01fc1c34095a5461b4436283550d9a183438680d10e16032c0c3802f04c64e0407b80312556062421f80df09aa12c4010810d0d9e0b14269854f08f211f41e8821927c601fc05f877311321da441684dd09b6170465f8241012a19ec3368815a59639fa33dcde10b4237121e8c021058a1b14366860d27023ddc78d8f071d6e3a6403f85fb038a0e1e19781470cf631e210cd381087e037c010810d04321ff403f80bf0ee61ddc44c888b105a203c26d83d10b3a3ae41c38f088ffb2d4c78e42198d8a1b34306938101be117c03f821888bf3c747798ea50e560cbc63c43cd81be12c4010810d1da20abc1e6935f25ca4c0c26682c51d9e02fc39587730eee1de444c888b10f220b4407885507a23dd21e6c0211da20abc21f80df0962043436686c50c1a3af42fd83cd2606133476783c726350f36010869b25be39821e3c0211da23af42fd86c50d9a183415780df09aa12c416284d31d9e1cac4fe8219817e1dcc3bb8899111620b440787fc82f7008438682b70eae1d0c0bd8ec51e9202140c3802308b2008441b8e8f028e4cec25884cf09a23d1c7a783eb140905ee2fc845f0eae1d0c01086c50e1a1b3c06584b1099e1344162817b1d964d9c7af92a3030e0204758854f01ee14fc6e48cb7078e08620bdc02109a20b1426784b10196117c3ab8743056e1b1438686cf02f61c947648f6300fe0a9c95181871d5e153c07b853f1b9232dc10cc3c508c905ee1e6935f0042134416284b1019e032c3ab8743056e1c340bd92a3030e00bc07b82190be6504c0bc8811054e21e478d8ea51d0e1e4433bc53f2789086636886c5041e08641a7417b879a4d7c01084d1058a12c406380cb0eae1d0c15b870b1d7e0a9c0bd817908fa11fc24085f31d8e3984346805516cd0f3601084d1058a133c25880cb0eae1d0c15b870d079a3bfc3928ec91ec60aac03f8814879b008426882c50962032c15b870b0e1a19dc0c3802f04c60f3415382ab1de50f363ab8743056e1c2c1e646778042134416284b10eae1d0c15b870b1d7a0aac1e6c3cd02f1117e3ab8743056e008438686771d8a3d2404281870046116401088371d1e051c99d810d0962133c2688f4708be3d3a5b9c085030e008c22c46778eae1d0c33b85f88e87008406b80df1cee4b2c76546778042134416284cf0962032c3a182a700fe1d5c15b870d017e1ddc445878f0cee3b2c9b392a3030e3ac407b8b698a7e4f1474a467780421c3433b8ec91ec64a8c0c38eaf01ee14fc9e28e929693008426882c5099e12c4065870d0cee3b247b18eff102b4a8c0c38eaf01ee0cbc9d547438eae0adc01088150e864d7c78b8ebf096a02145a480f1278d2d260108ebf25463a940428e87028e00ec08684cf09a21c9478d845f88be281621f853f139f019c4a0c42b12774ae43ae47578996281233fc0210e161c347628f0f010a19fa3a1c5f9102a0adc01080cb099e13443a18725058a0aac3ab481581ae037c9764757810212c415b8021017e1ddc445880f0cee3b2c9b38b6925464c2c758474380421c2c3868ebd0cfe3bca392c0210e161c347648f150cff4c340c346778042043422d817a858b069c0d58eb725463b3a0bdc081087e1c2c0bc80bf0be61dcc34688990d2e501a0bcc0810eae504a010c02102f24a640b44179a56e00860bc80df01ba00840bd867f058a4ee464f8f30858b087433f802102f2037406b80df02f60b143858677195a39bc7a88f4f11061c9233fc02102f2037406f817b0cfe502c9dc8f0b01062e146f1467f82f2035c6f9821d0cef008436886c5268e2372162c6cd0d8a1c2c3868f2b1e923db4976838926d6330c6638f6b0c6e19d47af8cc1099a4ebc306417b82f20374010817b0996281479182c511b9160695f880c858b05ec2658a0502f2037c06e85811e460e24386802101aa502c041893b01a60b0477a80ad015e01f436886c5064e0d541a68b6b02be2d220bdc17901be035c06e80211e563d249768389043a3d2436886c50e1a3c04119834d1e760ca46084179902a05e40b482c502f21c2c25882c3259d05e616280210e161c3433f817909821d0c0bd83891986331c33b92a682f70b140bc84c31ea1))))) (q (q (q (ReplayFast.packedGroup 6 0x13e401880f708f611e425884c7099a11f42a783cd07a2134c05f807f00f6220a269c7730eee2264445882d0f1e117c7588b691ed5117e21f869d09b90f4678e8eb91d363db403f803b028e2c721e6c189004204347988ea7193a3a247858f331e561cac9d6803b028e01fc21f824126b62d9404f8e68847b00847608e9d25ca3b4406e84c3017e1dcc3bb877b1132222c42c882d101e21ec11e932307ca0fbc763843b085614d429f85bf1d9d0e2e01092a31d824b9476880dd098602fc3b987770ef6226444588590eba20b4407887b047a4c8c01883e507de3b1c01f843b27fd08f60108ed109863b0406e870f098e133476586ad1d9e137c1c54219899e3d4a04ac1790042025405680bb058a13342df9323113a14d41f283ef25463b1c7ac803f128201a204ac17b02f2491411e870b01121b44362870d0d9e0864951818706aa00c423d8095098e13347588f011eda3dac2a7832f0e5614fc6304219a48a08f40108ed11d823af46f384c301ba4e7c10c932307de3b1c21d93e1260a0f1e00581fe8433008476884c31bce3af436286cd0c1a131c26682191d960f1c4e6423d8e16008426793f1264600c41f78b5d1d8e3b0475e92e51d7e00fc21d80dd00d21d7444c87730f6202fc95d84b50be6503c765417982f205ec010810d047a4d7c5a992a309f219ec5a992a327024ea41e883cd1e2a3abc749807f0076051c05f877311321d7443b8066879b4a8c36286cf26424e0404080bf0ee622643ae8021021a4a8c955818909922c341e6874f0c6e20521e8cb530e1a02140c380f725464ea4010810d07a2020405f877711161e3c22f84d30c6e4f949e28e9a89a73a1c33b8f1a88bf134c75c43d19e2a3abc7498f6300fe051c29f8470870f3c9c78586371e6508f60bc817b00424e644fd92a3047a0b1444e8095161908f60bd8179273227ec3868085030e03dc01786c5254613e43678387264205e49cc817b13f6021495184f90e1a061c01780f7070e4ea411e80bf0eee222c3c7872502f205ec9cc89fb254608f43868085030e03dc36886c506aa13e49d483d108be4d041328680847b1b3c362854f0d9a18340408f651d5e3d8c11e853f13791a0636286cd0c1a2e149508e110bf64cbc1db824288bf3c9c9bb8ea7193a020423243d193f6021495184f90e1a061c01780f7070e4ea41e8845f0d0201fc95843878e161c340688263070d27ee36286cd0c1a4ea4010870f1da23b047648ebd0bf627ec162923b0d5a3b2c655869d0792385a4fdc5fb0102008476080dd255a090c0e083291d7608b47614219810e0084385870d01a2098c0df92ad03fe0b14982843f161905e60bc8f5302f20864951889d02f613e492292fd057a0f4477f8eaf1d260cbc0a39300913b008436286cf26420b1227cd2cb28150f461f584bb010249143868085030e03dc95180bf0ee61dd43bb88991136222c3ae87450f1e1ed41e884f90e4b3a8c7428d7b278913e63868085030e03dc95181c5002a00ec740832f16d50f469518e8707a23a9210cc17900423b247a983eb097605ec0108ec10542037475e92fd057a3afc0e282191d9a16ec2e085bf0a6a0084220842b26ca13e210cc0211d7a4bf415e8ebf038a12ec04082a101ba0434385870d058a02fc95687730eee17cc44c888b0d161f4441687b50d2e1a8416b82db03fa3b2c12083bf087e137422d8cc682f305ec38680d1019605e40c3802f2546033c10c86050e491d0e9c193a11e151c9636886c5041e08841a743cd8e863a1c7528f1700764f2210cc70d01a21c2c065817b02f2061c017826301ee4a8c01084d1058a132c3a184b1248a0f3403f80bf0ee622643ae82190e863ac474a83d1828e2de210cc17b248a008426882c509961d0c38680d10e16032c0bc8187005e098c95180f7079a01fc36886c506aa2d2446e41798042134416284cb0e8612c4068870b1d823b247658ecf054202040bc843f017e17cc3b9868d11321a5c41684e10b863b320bdc021021a1c2c386817b04323b1441b8f51010a061c99d80311d1e051c1e8807f055218dc7a3847b0962131c26687431e923d3c21f81a914a90f4610c867f05623c3a10cc17b0e221c3c385821907a24d7c1598b670e4a2d4c26a808908ee11ec99493c691074b2c733468180420b143868085030e03dc9518f1d1eee1a0403f84c10f2221e43bc8b73017d0f460bd939904320084385870d07a216fc29a8883011211ec019803107ca2d747688ebd1bce130c219881310b21ee494e802125763afa441c21907a216fc29a817b27321b1436788832546152a441d3a900423b4475e8ec916a617ec1f5935d08663aec40981c111390f46362817b0d9a18349cc821900421c2c16283d1011211ec01883e507de2d747638ed11d9e379c21d84c30e5610b44fe880f11161ddc05f80d70e86220c73043d18d8a05ec366860d27320864010810d0da21b3c9d483d113f64a8c5b383550a9e0ac422f807f170a18dc11e8f631d5e1cac5024b858e1a02140c380f7254600841628eb927ca3c24197846516e7035c40a49fb8d8a1b3430680211d963b4475e8ecf16a603d439585fb010e0ac44fd80d287a305ec9d48021058a4e6410c810d0da21b1438680df16e60214951818716ce0d5407b82b108be0f4403f80bf0eee222c407878f26861a0429f92e696e7) (q (ReplayFast.packedGroup 6 0x3cc03e8e6701b202fc3b987750ef2226444d88790ed21e6442a87c3036e17049de85ac8f87036403e818902ee08ac001874b011d1e0e1df8b3b04560a423bdc779017d1c963928f308cff0e2c92281a300fa1c4c387867f0ef63c047798ef5096603841c4878309a216ec3e1889d04ca0a441158ef90ffb0f7495047c39dea3bcc78087130e221c3c3868295095639942408269165d1e0e779838910ee3c1a3bdc38b0cfe49140d1807d0e261c3c34d84d10b761ff44108389038a227413282910f06091411587bf0f86226c42c877b0ff2250479d83dd06524e3a4a0c4b314452276026808301d6016c388870f266202940d784a708a201da3c1c1c50712491403e87130e1e0994148824504561f04790888b06521e0a410c4d10b7e14d492281a300fa3c2c78b8f1901c220823fec4d10b7e14d42dd85c1248a1c4c388870f0e161c3414a84ab113a0e243fe8f2b1cee09a459c8b3508b62cba3fec1a300fa12cc4a08e691cf603843fe494189660e24075805b034601f438680db090202fc2778b2f0ee609a413588991d4e3b64416815d009e136c21a8076913b13442df8535248a068c03e8f0b1cce3c5c78c80d9104312cc3fec0bf0eee222c1f5843d26dd1a6e92281a30d361ff41c481c510ee3dac259882090ef1c4436286cf0b0615142e68cbe904303ac03e8f3101c202fc3ba889b0f321efc122881584ca4cc40c48e99101703ec0ba47fd9e361c962c182370f151a6e38987110e1e1c3414a84ab0d360e243d887251e563dac134858316691ec6389870f052a1c347348e7d0b062cd43a5822b0f171b44362834d11b91c963868481165e329c13485831e611a6e389870f052a1b44362870d1e16399c78d8f170b0612045ac8ca71b1e1d2c1e2822b069a311233fd245034601f40108e371c9e38e471e80e109660e240e280bf0eea226c3cc87bf048a099413482671c4a38cc041805301ca38a405080fb031205d227cc70b0e1a305c608845b18150f4600a878b011d0f361e88f1a871700841c582351c5d0e2e010838b0e1a0f3438580870562098c012935d0d36097c13284f900fa068c11a93a90042392c33f87250f0f03d43a7c4c901a51c9636286cd0c1a008471b8e59247a278472a44f98e1a0f3438580870562098c34d80210e221b44362870f0d9e1d5c255874f09a213e47678ec51d9238bc75e8ecb1cc21c9424083551d3a153c197853f188513e61e6874f09a21c3c388869b0eae12ac386870b010e0ac4131823b00421b1436784f91c8a3d1c7a48df31e9e1c9424085831d5a153c29f8d888e9f1c3438580870562098c01293df0d2113e603e84f90eae1c2c1e6808705621c3412f826504c61a6c9ae823b164e49243a787250f0e3bfc7578f5f1cea3d8c155832f01fa14fc06d84648f0f2c9c36286d106aa01f434d87570e1a1c2c04382b104c606fc12f826526ba1e1c07e87b10b0623723d8cf6b1dda39f41f580430902036c04980150f174f5c3b647878e1e1c44255870d27b23ac472f8481194e363c1e28c448e9f008433f8e4a8e4b00bc01286d10d8a1b3c118834d0a8a050a33fc0211c6e393c7198e250556010c24080db0cf74c9404944f989f23b1459382c489f32c9c7b4447b8b064f641978f06879b0f3423d84f8879b11ec36886c5079a0d547878ef31d4a0cbc78e86cd0d8a18343fe872718f111ee36886c5079a0d5423d8ec51d7a3a7419786c50d9e2c9c2a78ecf0a7e1ca4630447b879a11ec36886c506aa1b3c593854f0cf619fc7a38efb1e9e3ab429f858318aa0cb41188f348cff1b3c3628b270a9e1c341c488dd27b219fc77f8f63065e14fc60746819d460ca4755467f8d9e1b142a7870d27b2160c783832f181e14ec7b8467b8da21b141aa80210e1a38dc7168e45247a2e0223dc6d10d8a0d547878f151de63a941978ea50d8a1b3c593854f1e3614fc2c18c54879b0f3423d84f989f24efa33bc2e101a517e678483291e8513e611a84d380421b34362870b0e1a38dc7228e4b1cb20e2431b894c88f717e401086c50d9e134423d84d31c5d11ee26880210d8a1b3c27c847b09a6395227cc0210d8a1b3c2698e4a89bf4cf43fd447b88f60f32269c54502ba017436886c5028208c41a6447b89a203c43ab871108be11de0ae882088bf160c010870d274639121e8cf1d0d9a1b1430687fd272d0f3601082351c710e2e11a8e44847b3bfc1948f3682f7091400781c502fa3bfc2c18f0682f321e43c34095857e0f5a010c02126564a6c010c0210e161c340bd80951d8a3c8c41b80852546061c27c802f006203dc0bc8f4708f611e406884b1099e131c266847d0cfe098c9ea8f511e9e01fc0d484d3017d05e60108095106e3b14747814702f613e499d810d010205e477d935f1e1e1d0c31b8f5109764b6c0d48f4f043313447a941798102008404a88371d8a3a3c0a392ab031205ec27c933b16f21d7c44d876b02f206a47a78cad259639bc240809082f305ec04a8f23004220dc762870d010a061c747814709f22de43ae88990f161dcc14f808101ee02fc09584b1097a14d42df8f4e812b05ec010870b02f2022404a805f26be1d0c10c823d015a02ec16284cd0b7e16ec9918477113a14d41f283ef08fa4a8c7608ed11eb217242158ecb1016490422f423d8e160224362870d0d9e0e2c11e92ab030e) (ReplayFast.packedGroup 6 0x1ab411e834d1d860f7416c43cd9d8248ec76580e109663af4762924509a216ec2df85c10a6a3b341f5843d1c3a10ac15e9365038a3afa122c17b1d7a3b24040838b1d8a3b0436886c51d9e0914768872b047a0d3476183dd09f1091676780211c5e03ac7608ebd1d8a1b4436286cf048a08f41a68ec30f160f741948c330b4a308c2298549265a496a122cecf1d8a0b149228ec11d9611ec3bb888b0f6a08f475e8ec50da21b141a68ec307ba0ca448f935716d60af475f423d804208dc717417b87160084387807d02f639147a38efb1e460a7c11e8f5126aa091491d8cad0d5a038434e83df1282060c3b987771e6a2264445882d0f1e0f340a2815d1d5a0cb49a943df9ea23bec36686c50c1a3a0c2fd8171195509160108e451df61c4c35e86d10d8a3d3c2c18183069a3cd41178edf063a3a3c1888b9517720cb41af8ead02ba28da11ecefb1e460084722823d195a3d34122822f1dbd091626885bf0a6a16ec2e080e109660a7c0e083eb087a4d94215423d9e463bec7b48f4f0b06060c79a823d048a4fb478742459e6a1b44362834d0b0612f477d807d0d7a071412287090d42318c69583611bd109162658efb053e0084722870b0d2e1a2c2f992ad01b20b447378c25009a0cb433f815d1d5908f67a78f6900423914075829f00fa3d2423d87750eee226c44587990f1e08f475680fd065a05dc0948189028a06d211ec0eb0e2211da0dbc051246d060e010818282f701f41c58021034649140bd81b7247609147258f271eca3d7c25c80e10d3a02fc3b987771132222c416878f079a05140ae81631d5e08f49a943cd81d6016c0da81bd0ea617041e6424582f60e2c38781b724761ab436886c5048a0f7c269834d07c20b662fa869d05b23c022fac70d192e355c1e28c2e85b30b6434e866f1e7613e61948c3289a70e2c0bd81b7247609141ef84bf248a068c03e802109a638dc5af8f0100b603ac0b1869d036a06f43a985c100ee10d4270883310021df44a044d380fa068c1c5924502f606dc91d824507be08dc25f923b25c602fc3bb888b101e008491d8e4f097e0fac2fd842d087a394a1efc6d10d8a3bd4269834d1e420ca41ef85f488bf13e41dd8c48848b49140d1807d0e161c347998f091eda12cc07080bf0eea1ddc44d888b0f321efc3da8245010e185c2fc8f4307ba2e1c4ea81fc879b01dc21a84e0848b008472c80eb034601f478e936d038a091413282691cfe4cc40c4880b1d350b2e010870b0e1a38e472783890c6e25ba0dbc17b0716008436886c5036e392c7938f651ec61cac11b834d1e6e08f41ee8c32836f05ec1c580210da21b1439381b705960f3472a8f07046e0d347a083dd065217d21e6c4bf248a068c36886c50b061cac3c588dd06aa057c11b807d00420f3407281b5037a06242e08e290b5e03ec42d817710021e821e6c45f19b2031405f81bd0ef2170443c88550b5d0b2e1c5817b036e1c9c385870d0f060f347838f1b0d360e2431b82cb0f610f361c5817b0e4e160c9b5878b079a3bca3c1c0211c7248f49b58e548e4f49140d1807d00421b443628e591e123ddc02d80eb0982160c3c588dd02c608ac19383551de2496c0e081bd031207f42e087b910b21e7c42b81770b5a03dc29a813c8c2f008411b8e5889a7008411b8e3c879b0e2c0bd86170e4e1e0c0bd838b0e161c341e684d3071218dc34d82cb8596330a3c1c38b0c2e05ec3d883cc8e4f0084389870f0e1a396478e936d1eee08ac2c182911de21c961338b348c2f008471e8ef51e161f0c34d45f58e4e30ca22fc0870e261c3c385870d16da097a0bdc38b248a068c03e80210e261c3c385870d02f608ec04382bd04be098c132802503960a64072861701a6117c2658e4b1e4e3d7c11b80e10ffa3cda22fc70f0e260e2c385817b010e0af4386825f04c6072c14c80e5004a099411d9245034601f430b80d3099613440db845f046e1e2c2c193671e8203843fe445f8e1a0af4385808704be09940108e37247a4b8c2fa87eb1c2106de01087251c7905ee1c59245034601f401087130da21b14387870d036e392c77f8f271e2a07141c4845f02f613442dd923b113a0a44115834d1e6e08f41ee8c0682f70084725804d07123c9c92281a300fa3d8c0bd889b0eea1e3423d8f5f0cfe05140ae81631d5e4dfc9a9467f81d6016c984447b81c212dc05f417b8042392c075807d0f321efc0bd8265266206244058e9288bf3c5479387130e1e1c3414a8e7504d2036459a824516761efc44d8775017e16a498c8f62836f0e2c33f923b01e606dc3e187b108be016c02682cb0f16058c98442cb809a1f0c1c480f3247649140d1807d0e261c3c38685831e0e205444d87750f661fe425d80bf08f60f741658f410f062daa23dc05b071203cc91d81a30e161c3464a938f08b611ec643815d25a601da40ac07d0f321efc40a817a88bf48ec010845f1ca91ec61c4838b248a068c03e87130e1e1c2c386829510421ec413480d9166a2ce42c1845d1e0e02fc0e2937290430084386923d166e38923e1c38901e648ec01087130e1e1c343678e3d1e62016c2c1878b127a058c11582911db22cd41358e69009a029403b9237252a3a247928f2f0a4232ba0dbc0f3247649140d180211c723c2c78d805b097a160c3c58163036e013498441b7804238e40b1923b1e36))) (q (ReplayFast.packedGroup 6 0x143e03d867a8a0b143c282481980fe4d322d9c0df276d131626285b289df0aac2774815897a4c2a407c07b26b5202e386926e901312d49fd480780f6506a339c2a50ce5200e010923c82eb01f40ba409380f6024a04bc07b012d091e03f824682ef01f40bb417d80fa05f2047c07b011d118e040846288c30204230409180f60242125c07f0495119e0408466849301fc124447b82be11ea400c89316ed1f9e44987e68fff224c431474991161d223d6c88b0f591e1644587848ffb22649d3474191321d023fdc899103503fe40180fe8feb200c3fa47e590061f923e7c8030f9d1ea640187a88f2f200c3cb47eb90ba213a3e5c85d10791f0e42e882a8f4f21743d347bf90fa21c23dcc87d10511ed643e88188f6321f44324755913e1d523d7c89f10d51eae400885a8f3f20044224799900220ca3c8c80110111e3e42c887a8f1721643d7478390f221523bfc87910851d1644d87448efb226c403477991361eaa35cc8890d711dde44386b88eeb221435c475590fe1ae207fc77f01fd00563aa80148e9b1d3400a47498e9200523a2c74500291d063a080148ee70e240d182a707951dbe07e92c683ab1bdc0ea476b874e4a1a288c0870a211d5e043927484fb021c13e475381e6492a239c08908e502a604180a8814b020c05243218dc20c82191c6e1064511d6044847488f3022423c464d8e161932107c05f041d098e043826284b7021c12d425d810e097212fc08704bd1d46043922c84c3021c130439f8e1a0e7a296c6df0a59194638586508277017409d414180ba05020a1c05d028501de02d80768147020c05140a181060282053c083014d04fe02e813e827b017409e45f18dba17c2299c6df0a6514be36f852e8a631b7c298464f8e16193a329c70b0ca5192e385864a863f1b8418f43258dc20c9218ec6e106391c2636d8708874b1c341d243a18e1a0e821cec70d073906060428180830b02140c2474b80be48723a1c0211ca51c9e0108e4e8e4b00847204711804238b2368c0211c511af60108e448d370a2c390468185864bc2295c52b048d185e02e815f027517e62ee80348beb196439044f98fc2137e43e87ca89a703745bc445d894648fa1e6c0e503690f2602e815d02750e1e333829086db062492d42f584d2099c82742d9a5f61efa165d2f50ff50b160798500843f21643ff421981ba053498042158556068c26f938e830f0cb4980417b834e4c02086c801104902fe0bd92a3043e086438680bf1d5e4dfc7938f471e6e0f740d380211c9602140c380f71d260db41178ee4817f05ec0b386d10d8a4a8c10f834f021a086404280210e1a020496592ab030e06240178023017e20dc7228f231cde3a3c07580d9008208549af8f0f0c6e09a47a8808f058212ec3b680d3041e222c26885f3101e4c2c7a7421582f64b2c05f8e6f25563a3c0208167106e0864791821f1e6a0084722870d010a061c017818901023bec19682151e1e4d0411792d6842b0a7c06c8b6b04d24e4a05fc17b259602040b386d10d8a4a8c10f834f021a0864389870f05ea237422e845b017e4d7c3a18295058a069c16582150e960b641958edd1d1a39b402380d90cf50b663868b2516460eec59542cb82f64a8c10c821f2596059c36886c5069e043446e845d08b602fc9af8743058a0bd4075870d010a061c01187110e1e3c841c3832b05820b6406984cb09550b16389870f26be0a54040870d1d563a9c7408e5f1d4a0f7402080d904d22d3c59683c90cf502fe0bd81670da21b14951821f069e043410c88dd08ba0bd43868085030e03dc95592cb01021c4435e870f0d9e0b2c92282d9095612b491d81b7089e0b143848549028a06bc26981290f2221e43bc80bf09f2036473683cd1cf513e67988f2f0a7230dc62f44d38d8a1af43848eab1d4e3ad41e6c3dd186e486a10fc21902f64a8c01083cd1c963d1c7938eaf043e08ac9228eff1dca0cbc0e081fd0f7221643b792cb255639d40c4847780f603641368043011d0f3611b83cc88bf00543a887b8879b008472282f581024aac0c492cb2546008471e8e2d19b2389471482a1034e010417a808f0ed6226c3ba8941017e393c25e923b1ca90bd6010826504d24d0471c421982f6059c10c82f5043608649af80211c9638e41e686371cb108c6018841c844f02143c3421982f64a8c0b3808500421c4c35e86d10d8a1c341aa92cb030e00bc22f8219106e391477d8e6f1d1e3c3c1188227267e3cd418f8edf25ae0cb423b4219810a1c340c3802f08be4b2c0b3810d254608d410c447786222c5a22fc70b0e1a4a7216cc2d911b90b2e16586808433237401087110e1e38dc7258e2d1c720cbc22d8637043239643ab84aa871703e41b642d988b60862165c32b065e3be210cc45f183d05ee010817b0432088c717421982f6008416c817b044611dc1c4838b02f64d7c010870d1c7a0b2c10c84d3042639041ee8c8c89a7008471e87130e1e1c3471982910e4911ee02f833b02750866010821924790b2e0108e3d1c961c3c72c878324761ab4165447782f64d7c01082231c710e2e0bd84770716086c0108e4b2762396223bc3cd02f50f7e019841c879b0acc385860526e10e2e0bd935f0042086c71c42d984463912122c133021508f6539824a82f71b44362870f071605ec7628ec91d82091491d83cd1da2) (q (ReplayFast.packedGroup 6 0xa6c06885c1036a062412488330456329c3e283d12342461c85e89cf20ad0f461e8887d038a1d7491192c3268a4aec1348c428f8b1c043e2863714fa485484b843f0072219253ec4410afe3a7403649cf888200ec432c269101d1f161e89053231200e41f584bb0882273a1e8c70107a2471486584411d46134a1e8c5fb155619bc3168aa6845720cc1158ea707a23df47ef8fc91fb61a742fd848114fa197c55343d1810218dc7c38fd31f420364020826907d6071407c83d084573f6480384b5045640247e78b85087a1f1473d48339d4a20cc4328f9890673a9475388331f1e18dc7d04833829620ca753cfa70c6e3ee2752c86b1d4a051c0aa912b0c6e4432752c899029e426431b90a69133432431b90f484932ab41248ea5007200ec422d02b029e4052124c8451066052c7bd8fa700820922422c8991ef23e3c7d08f9b1f1a001c25a80d904d217ec219884510193a967558ea5029e3a9a755c14702aa3aaa756c6530cb211ca755d03704924432753d01504924262752d02b04924322751c57f1d3b1e7c3b34df7828e0554887424981b209a40478df7049122667bc8f8f1f1a03640e2889890673e147e890131fba402406c804104d218dc4194e9b81e603948144c9f896a10fc64f84309d330a7c15190c09d2b00e4240809090431b5c2a54175834203f40ba4399873220842a547618ec21db2749d359011d3a3e1d581ba9d1b037c2598470910b01244424e89810e0aec0694e878a4215e2741c4470a423a0c0334e85856a0f62741d30f02393a0606283d89cff03e40c58e7d834205d49ba812a9cf707149a24e7780ae00d2739c151029e433411b8f909cdf0bec1ea4e6d818e031434842d9853a0b4c16c93449cd30a740e18267048d399634e82da9cc704040a14e6185f20ebc18f4e5f87361d5a1b9c6f906e61c2272cc0e701490dfe1bf831e9cab465419591089ca717442f34e4f8b1e1c82725c58f0a61391615d83d89c8319543904e3d8fbe0b226efc3170d6a17a220fcddf0915105620a801f083d38e607480a49c6f015424a83ef082d38ce3f283129c5f21343dc848a9c5b0bec9334e298f7a21842f286b30a453896202848a8b1b16942c64e1d8dfa153a70dc6fd069d14be289852e9c2b20e42914e0f8a2614b26f9c2f9064137a63d787c68be310442f84de7a5120b226f1c6fd026e0d3a31ec66f0c79378641c87ee9bbf1ebc41345498dfa04dc2a44ddd909620e42924db58efa20ba6c7c2df27b936261d487209af706c40694271859a09c20c8c119032134a63e7827299b31fa43d14cd384aa1932663c255073933163dc884c87270bbc1c94cc383960972660c08100fe27f62e9863e92d725ac39989fc997f142c2c543db85760e6c1ed43c790263cfc31183c7264d32de04193f6995f01540514cada7764c4c1f7924e995732b40d08caa995b32b487c81a922a132b60d381a3035643f2539c0f314e532ae0d281a3223d32a694f880c994f037c06b80dd20dd32862168c9f927601a2631cc631fc60abc7f44c9d81e61d3a643c53f102a498c09845db8bb6192a631c2a30542400262ac03f087610b449d8066989310ec22091d6988b4534871818b20fd310e2fd9090986f01340514c1782020f22608c6670959302e1958128970f1a8c174487f834e0cbc094483d81ba0a940e2883c8f8b1f043e28f3f0f3210c427085f30bf621fa419c2a5038a20ca2ecc6570bb12e1607080d92115211694f827f10891d6603e82ab03461d622a6c6a50a9917e62ef85f89703165c390486590ca3ec25bcd36908552dde03f82a7255d2dce1d7831c847b01fc153838904792db613f824a96d716442534b69831206ea250c4a1033a028a5b3c5130a612176144885c96bf142c2c24b5983824e2448181fc96a70be418e487b854a21ea5a4c5fb22ad2ce62e481bc966f4d640484b2f82be06d2593c6590ca12c7602e80d2842b0ca410a4b178ba217a2586c03900c929ce2e481ba94ab0e240d18174946f0f64180926694470ec43308296940b0ad43c349fb87ce10aa4f0c68501a527562288416939b04dc1ea49bd80ba1a024b7c3f10835253626882f492830b0c92b45d98bb2194249ec08f02361e143b648dd8caa194243fc69710fd227e177838c913b1214048489b864e0f4a44cc2691065224e09592610e990d4e35380e506a51a9e3538720911700cc20c48898db61c82443c53f02612216290811c90ff402c17ac2c30d2508ae13482f504563e0243dc1c510f521f606e84d300ca00e4813483d84d200e441e487ba586488c0fe824b10f30c9c42148778b2a1c82435c86b028e055489148718e8e01a2435d0a3029e43ba412c0dd08922092410c339104121960a5900890c70f9c216485d89460292149c36714710a3e149871d051d216e14e92cd048d216602980e50516215e0cd80a090ab0b0c1ec484f8586034a422c08f000a091a421c38507a520f612393f300c920de32d82949067023c6fb82468a5701fc13381c30a5520b616b873d05a520ae0cd819d0e411a6e2c881ba87e30fcc1f886d8851b0a3434d482980761dbe0328a270edd209634e84b909b9208695e810324ce0f521b6c0d9053e010c0e0826d03fa1ecc94f836d011d117639783ce86a7140c22e850086970d2c365835290374c74216452b853a14aa33dc07b25fd) (ReplayFast.packedGroup 6 0x514869902b113220f48644f5f81863d7a47ac0c300be42dc80d88f51ebf0ec40dd48f580be430485e80cd004a096c32790b504d218dc47a4e8f81863a3a7aec03925b53d6e00684328ec31d840484f598b2a383a790c1c11e4111861f58460970b06845c24f55887a248406785ba9ea71cfc4bb4f4983c617aa792c027002e197c2f684189943004c0028ca0995317442f2498f8c5a27024c6cca90121262e01380170bda106a4c2c7cb124f0454294492180b610fc80848b19e8622c4493805f00ba016c1c086311e9247e48089129234e0cb421f8f51124122c649388b107023d24384805d0a8e18c406780cd0dea18b434989851e9a3c94224898d131619c44c74985887a2612458c63111621bdc4c34f518df20de43844c5587ce3152729ce331ca53d3e02d85fb2025260e02e9125065e17ec9028855242922c645889871e9e260a458c8b7130e22bc7a785651161261e7a88987136e15cc4c249878aba15844c34f51916e22bc2ac88b49e9f0174289854a9307260c2b68569130d260e4d185731305249e49383811e853d3602e805b202214ec7db4f418df21c22493c9270e113c9602e92190a7644b2493cf49019e030c37a86f90c6218b42818f411e4a249a7a4c0cf12a216f27a3c20524ba04c27a2c0cf0186140c32f84fe9e87030c0de4f418be6033c06680c300be140c34991a50bf6485a792c05f00ba3c9279dc7dd06293cde1d7922e9e6b045416487e30f962602799c91f05913cc601f843b101d3cbe4db8f2b8e7e256a793c62708353c968d291f5065a449a75ac0cf01863ad2791c763102210fc215800700cd3c8614f92ac830f05340c34f1da60a07fa78dc6d30dae076a78cc26304ba3c5e1808f1587520e7a789c3e7087210aa787c1c11e1b0ab40ff487189b621c44184f0b809a038c03b4f09818e031434a4f07892a3c161f784729e030a8c06c93269047118c33e878f10453bfe05080a51dfb0eac917417d8b0605f277dc1ab055e4f4a77ac1a101fa04c2779c1a912853bc6072819501413bb628c8ee987ee1b62772c2a504093b7e0c4838502de4aa47df4edd899e190c1fb8474908f017409e802901a5063e423818e9db302340c94ed78a261bf436c4ed58df20ddc384492588021ac62e985e48d5f1abc35889249d9f0dc47304ecd87fe1792765c4011c513b1e2e885e5090e3b163e188669d87167c2c24ec18762199c04f82948327064c5ba85268463006c1184ebb9f9a10ec8c74eb9a30a464431b91989d6f174c2f38e339c6621a270ac3f91c293ad635085029d4f1b2438448cd8b2223322ecc089010e1764041802d003219647534eb1880a1dde3bb8eaf8f96148a755c5990955194e32886530caa1a4a466c65f11993a9e25684ab09d6106a752c7b10fc13a8e176810f06293a7617683149cf7163c7074c4584d6099c835490ba09a09a48b248cd8112020c27884aa9187174c2f348b38b3622a622d8584914b229446188a9023222ca461c111021e242a452c8a51186045446643318de60cc24c0c5090aae14924b0c5d3048224ae22d863e924b1494491c315123f1f9441f4117822e00a409d814302be247a2ffc5ff0db1247e4a8891d92f61ccc50848c787022542462c66105290f0e3df87f086671ec42f241179d3a03241e98117123a231c1e188c50b1e0cca462c0c10375045e08b83c28b5743940c5908087871ce44b041178052050c707891d118e04ec0a280c90106021c015808507a60ccc4628925123e05bc49583bb229e42a489e90410ad6045c491925b1f7a035c033875d2586187c4ee820f22690cce014813b028a0f0c19983b7078a2602199c1211cf605bc37482f30112020c03c8087010a31141c790a9227a41043f787f300821f9c3f587390666256492d82a50a1615ac7de85871302035c03384bd0b564b621e1ce7b005204ec0a28087010a05bc8a0914f24b60a9c1e18089010601e404290ad22aa41147e0804101ae01943ae84bb0ff93a7639c891e9cf71ce44654e738072019c9ac8806923b24744f6c739127f1cb44c0491d805204ec0a18617035e25444bd873f13d9231e014813b123a231c0d789310e7e24fa48ec91d1cf639cc4a54e7b8e7224c2739c029070204ea48ec029028624744a589518dee1c2248ec931123a0d84498891d01920f4c041808512a20efc8a290730316435a737d0dd228e062c83b4e2180aa02920ebc1d703b21b626fbce390762028a3a0c1c10e81329e25f83eb0bf610ca5c2c0fd08e1079e0e081e6955b0e6c0c24aa78396096a214c0fd03424d8c99384650e8a39242148204954b013c03b4a7d8e5a1ce46a649cf9066273c39787331aa9273e710873d1ab121f63968a8890cb370c3998d1090671cd439687391aad1f166b3872d1ac90f4602e85468733164c70742498ba617a2115c22b070639bc0da83af045a0c8a115c1b50dee0f5438483ab1c8a08ac36b83988457391437b83d50e1a06f40da85930db60eac39083850e121c042e0853524ce06540bf861707b2034415f82b50586152c2a386d30a3217243068ead262608dc11582491f523f547e58fe91f223f9c7f285fb029618dc55242498a6a329c1248aad07a200ec3e291df235e18dc8ec47c5888215fc74e806687a3434486a8637218509266fb909b1ce6434a115c1bd0b920f6416182b5057e)))) (q (q (ReplayFast.packedGroup 6 0x1742a38f590b3622c44d185650ad627aa1a9c05d116a151c2cd85c9116e22c42b888bc824b049404982d1086a016c1a9900d086e12d480285ed0d4a1a6c21481a7082e3ff2214c0f900b604a4977878d00f6020400088ff1f0a402424a89ee882f10d402d8353201a10dc80284291ee2033c0d481a112423f047e984170c1d1a9602d805f1fa20334193832f07b23ff2214c09306a617b416880f9024a016c80684b5019e030c0dd84290d361a9423885350a7e16dc7a646a580b60d4c80681a91ea917b602f805b1fa20a7c2f6469b80b603842f6c2331fcd10a603d807d1f0a06547e04353886a033c06182d1024a10a427f847d0a063d1402f805b1fa203e404981bb0d3606241a98f85008217b429a887f0f1a1e4c94f8623012203647f386a520263d3c1128f0f1f8d21fe02d8e5100be3f443a1887f02563ff40d08fc11fa61c822f6c05b05a2049421485ed274a40422f6c53f1e5d0d4e02d8e510e8610d4067819b06a510a607c80c300b6008c00b85c10b920f4480881a9098214fc6fb88b50f2a06bc3d588cf0b5a06047e0818b0b063e1480484910145049602d8e510e860b440618145024a401421b900d037a06d42e585c90a660f44808853f13420ff408a8401132224344f289b8824b051406181250379105e4c58e0f0b7d049621a8f7100b60b440498145082e403425a805f1fa2030c0138017036a0624214860f0466262c79285ed1fce14b47078419053e0384919847d094a3cdc7c2812500f6010499b4429831212d402f805b1fa203e406680250336065c1d883ab1f0a3f0412d807b0082036c0d08fdd054a07145bb842911363ff220bc05b1ca21d0c06192351eee40247a185c9247e0f44808853f036a065c7b18fc081270b4402d8093082e051c0a58ff2882f017402d8fab0882445a049cf6d00b63f7c04988071fe5024e168805b00ba3f7c7d580f900be3f3471f8725086a033c06184a11efe010420b847d091a126c7f784bb07d63f8c28180930f1a21fc7f48feb03423eec7e986a6812701ec02f805b1f9a033401293eb253e1d147ec846303823f5c31a8fc304ba099413a809301b23f827f4cfdf00b60b4402e8fab01f204ac29d8ff29fc73f7c02e805b0b923fcc0b283d11fc5105e7ef8435019e030c02e805b004e005c27f84171cf617247f981651fc73fd429b88b49fbf3db4220805d222e110402d805d02ca3d0c2e483d123f214fc45a4df7835214fc09549ef8186009c00b80a3082e06247ef47ad93de128606780c3002e12841a9849f1bed023e13681c1053e023c3b687ad1c92079c0fe830b064e0e0a047c26d011d1a6e06185990d353f7e28f811c9fb71ef42914fd980fe07143a24fd58dfa0d524d1c9a30ae226b27e9c023032e0e5c0c24f71804e005c2c78f709f971b4c2984fc98ab2157c45889ea9f7b09b40494fb98b5a1eac3ca4fa7864e090a7d0c3b103693e5e0e081fc9f23090490f4f8d80462d5c1d581809ec7160c4da4f618f2a1eac2d849bb8dae1b2c2a74807888210e47f646d18466476a168cf6100ba0b4422090a50da214fc21a8f6305a200844dd8807087611047c68f8f0b360f4406190d321d6228c7bb8145045a06d4859923f0762066c474826d20553e3602f90be93830e044ad87391385201e21a859b07a22704010843b1f1e201a451c4c1035214fc4518f8b81ba0a7c3fe84710eba000c03249c1886a261c4c785590abe0e044f549bb85a2110486e460f80b639443a1872085a33d8c368859b07a210d406780c300be017402d8f911f263e247c68f9d098206a429f829f08723e5c4ad898f0c1e14044e0847d093e0b441668f790a1e08b40218f8a8c1f016c02f8f8d004e005c27886a108323e8430789ba931f10d406780c30a0626dc34b8571131e270a7b1c05b1ec608cc7c94f63888208cc86e4f619ec2016c7b149bb8bf626ea7b6cf6d088210fc8f94f9f846647a27ccc1e306323a942f54f8f93de3d5a7c3c2a525753dde06780c3093a3c942804f75a3f208cc8ee4f718b22105a7b6c05b1fe610f47f847d38ef21f4a7b5c01108653d9633087209ea71f5c1694f379382256c16688e893df009c00b86df0dba106a4f2c6631e6d208e45889eb0e5a27ba368c9e5088210ec21a8f531ec2208c02d86d1100d3d86220843f21e13d4e4f28441087e43cc2e490f093cb3d4c02d8f9f1ec23d9421a8f6300b6017c7c6805d1d6a3e842fd89e50df61834369854a9ecb016c7b24f698e0a1d544464f658b923d8e7ce843d1f353d8602d8f9f00ba3e247a98f9d087a14ec7cd85c9136d3d7e4088f3f24c24c9c004812a9ea7170441e4e8f8da61b1c2a549838dc23cda41ec737107923d615592d4913307fc1938982907b22c47a94823804e005c36f86dd08363a42403c0cf018613fc28186ab1d6a3d1441e90ed219e0374403882321ce123c74786a69047017c85d85fb055a130c02e90a1019e030c27f847d0a061a5c7a280cd0046009404083eb104618d431b90c704ba09941d48e110e4206842cc81812155201e02f90bb21da17ec15684c308fa1a5c0668025100e439c1f588230c6a18dc13190c6900f017c85d86ab219e037487682ad08fa0334012848f09221a9c8128f5f04b6431c13492bb18fa201a41ec6ab091a127c24d86a71d1e23d48778e8f019a00947af825b1e86) (q (ReplayFast.packedGroup 6 0x1fc4c88195227d264623e80a5003a097413082bb08fa029c0528053135238844c885310dae06541cf49a980fa02040ca912e9323020403d807f0c3225ac2eb8991083e18fa144c8e3015602dc05a808100f601fc13286650cc20a2414189f5237e46b4660887305ae1f0c3ec848b09121e641ff84e10b8646f24d3c907130221d407288e308fa24444cac9b501492646317899113120ff44d3499183c62642488c8f711c6020403d86650cc227d466088730f86122426a89af13d2020403d86610cca27d466088730f8612242e2899491ef238c38d808100f601fc4ff88f70cba27cc0f182730f8e1f3493f87c3091612241fc840509aa26a44d788f10a62144c48849b780fa01fc1c949b5803e11e24d7c71b0b9921d64c0890700fa020403d807f0b3621d44ff88f70cba27cc0f182730f8e49fc2c489d0932f031412e801d010201ec4cb80210c321a7c621896a932f238c23e807d010202a40ca91370c321a7c5a4896a90eb241c4c0859b132a21d44cb49ad89a2237e15e80d290eb19742cd807d010201fc30c862d12d6175c31f887510e61f3c3f588df0b121ce44ec49a5899a4eea4d1c0e5014926862fd860d12d52676040807f0f7e18fc2eb89998c2625aa4cbca0b0e6625ca4cac07d0102199433089f5198221cc3f589938b12274a47bc9ff0cc223da4c8c40511c9237e03d807f11be24244b249818e5e1cf44bf4911810226fc62b89d09213078c13948f191c61c6c040807b00fe279c32d865711e2278c0f182730f8e1f3493f87c309160fe420289a50a6201f404085070b16271a471c8e30cba198c4cc872f1339238e47189950cbe27d439789f891c701ec03f89111212238c32f865913fe23ec66081e31a5221d2471c90900f601fc4cc88e30caa078c4cb82731bd23302484c6610cce26623e4c9090f91244e08a89809223244439789010cce2672488c07d010201ec03f81e304e61f243e387ff24fe1ebc2f38cc10d66162c4c9865913a1243e1fc8e4a920f241c4c8891492131ffc2f349078cba244432a8913198221bc3ff85d30cbe241c2f288730fd61c6c03e808107f21014484890f0a612646397891a921f141c2c5890e931f0e9c1ce485781ca215a4c5c32d1f2d261e756864c9293037448648e987ce00fc19688e90eba4ae4961842d017a080a49bc6d706a124861f3842e922f133c15e86470d1d24366508f1c91d3053403548d5838a3b92467c405049116ae2d5914e917b24644fb88d7133604642028e90916f0464517856b147522d62c7852c9163055c7c448a3a4ce09d4405489991322ec41b48a5a91330d9c1b58a2e8e4f00e4393487f817a02ec0fe883da4ba04ba411c1c1055607f23e9c0e3186d1eb60d78d7b0b6a04f2288c1d10a211eae155832904851c9e06b8e9300c91c4626685ba8da3040495e46a58cb21774236864a8d37164c1d88f648d1b0724107468b8d160344346460f84aa0a422f6c055014115767ce814d2149105e2218485008a036c25a83e7082e3c4c4068f3f0efa20c4203856909b5105e2218485008a036c2ab855d080e36d426d42d196661f4c169409380a2114403b408f8bf63c3200bc0cf0186017c02e805b086a0b4404980170e22105c220803b087610fc8849121224a1eb41199037221e035c04784ff1d6a11f489585fb045a440c7de8c7d1e1d023e02e801705a2024c20b8441087e449404785c92251023e21a84170882017421f9125087644847bb8eb300b61c442cd83d100be4424119910f0f5a40dc06b9235224600ec061923f045a440c13685ed036a06241d88197011e23a487d861d084e160c4e545ed80ba017c20b8441221210ec890843500b61c4421f91250466443c14f87ad206e035c91a9123097602040a284d30eba1ff40d28f8d21f5105e02e805b0e2210d40618e2b1f6a10f421c8fb31f5e48d47bb87ad04663ec47bd8fa9082e3dc42e483d11f6e14dc2f689c30e4208b47d2826d11d20e047d045ed80ba016c7da80230aee22d44da8583035e06047d14417882e263c29b8fc88b63165429844a1832a028a214c50b0a450d4e3d981fc84fb0e5413e4125864e0f6a010c07b0102415a00bc017087e110401082d101261b4402f91a3028e0374269829f0eba4b0c116918116b2070444c4021804204942e483d105a2005c0a3843b0882017c8cf920d1f3e228c624402185a204942e483d10b8210d400b844108763e3c0a3802101f248d4250835305a200ec220809300be469c84a92111eea01ec1f584d30eba1d04116918286a706a4260853f1bee256c3ca87ab0e6616c2092c353024a10a42cd853f07a23caa214c353107a04964f5812511610d4e39b8823024b166c29f83d1136d005e092853b002e105c4db857106a5105e067805d0b76151a1a9c093086a10a44c34017824a10e421e805b06a6400c168814b0a76024c21a84170bda005c1c088b4802f009c00b8e7b1e4d17b67b8805b0e4e393445e89c3035e39ec46a89ad1316275c3908edf023225241d38916882f10d40928439087a016c1a990031ee20b440a5853b0ad6105c73d872d135d105e061805b0046005c45a89a1136a06bc29688cf03023b7c7df89371cfe3e0c05080a3075248a21a9c2d1024a052c29d809306a6105c2e483d11381105e21a80cf018613fc20b89b70ae210a61c089c2882f) (ReplayFast.packedGroup 6 0x2c843988b1a97a32f5c3988bd097d72fdc3988bea9e03014c0514ec79d8e302e39c8c0a9dcb219c43487e50f963b9418b4eff898e1732772c6b70a4d3b7e3e585289daf1b9c6904ed1919e3b142454ec98c5a39326f4c4050bc90fde1fb85e0935f37a439b89ae9d8f2c543998ae69d8734043998d9e9757131c5d544d789ae21d271ed205086e4802666cccd07523b0c1d48e3c9d87125c7614a37830228da761c2e305293afe16186ac9d7b1cfc398897e9b131c346c44eb58dea1832756c2e30d593a862d28584895f4c4c26384ae9cfb1654209853090df21bc3ff86b0999b33342cc83b1013e39f46af8e9396ae067a73fcdfb135539f61d885990e1a1c8436d89cf0b320ec471ec70d0e421b6c4e3c9c71be137e66fc87330e5a34b26fccd2f0e7237b2666ce3d140638f46fc823b08ae270c73e873d0e5e34bc5748ccd193539f673e8733192e34ac6668ae49cfb2c4c6f58ccd19b93996732872f0e5a36fa732cdc10e6a370a726c99d0e66265a4cecd130e72370a4c7c99d131d37e61d4870d1c7a273c36d87210b2226aa69bcd370e7a1ce439f8df89a6f393439b87351a6d39366aa873b1a7138f66fd8e1d8b22271a1c8cea10e660e426fdc62d1be337c46fac7370e721cb469d4df19be21ccc39f8dfc9be335643988d389bd3354439f8df49b5f36bc6dac73911ed36be60287331789251e6d78737128d36be5f8873f1789357e017803104c603449894d4f8e72353a6abc027019e4c4a694c591111133360b78cbf25060e4a665c52719431f2c4334c9f899e0af413180332625321e44787dd0f7a0c5435b852498fb03cc2814c579dda4c4a624c119022a28722adc55b0ae2357a622c50b1d85310e28d86d8986f142c65f8523a502148a605c72d15d12fbe28d81391c392eae26786ac96ef1b6c4e74b49857635ea599cb330e661cfc6f84b339a8a1cc46984b058e661ce466f4a5b87264a2417b4a039406344c3978d0e94071ccc39e8dc093f327e4399873f1b5d27e668487311a2527ce5ee8733176919062eb86750c8127be400886f0c7d26ae4f7873d0e7e26aa4f7c9ef0e621cbc69b49ef9aae1cec69d49eb877633324f4cbf30e662eea4f3c8390a4d2796200927293c71cf439f8bee93b32eec39d8bc293af275c39992c893af2eac6a749cb93961ccc50149cb939634d24e9c4eb0b9927461ab870893971cc46a949c986ae38f24e3c4f10b99270e4e1872f0e7a2f1a4e1cc030e662f0a4e0c72d0e6a300a4dfcc050e5e30024dcc119031926d66658733191d26be39c8d34935737ec3998d36934315942b38d78933b1cfc68989978e5a34424cac72d1a89264e0e882b904c526462b285670aa235b24c7cdad0e5a36ba4c4c72d1609251e3968bf292231cb451e4691857a1a42485c5650ace2f32483cbc511ef1cb45e3487181be21c2478c70d1dfd23a60d18b76847b068c11e467b81b219ea471c43b11d1238606f8f2291bf3114485489d80f63c0243ac3ff1d8d21760708e64904f13242de481981be327a407c1a9190d086614f82188c1f196c30747cd81e206f20bec1a502f91f1e36f8ed683cf00f40f3475181b62272394c2b508b11c3e07e8e7c8d9b069c605458d8a1a163232bc2a7103113160d584c48bb300e440744898b221762144c0e910b909f603e80811d9201fc75f935f1d7a4fc476886cd0d8a268213dc2fb131d097e15d827c816f0ae43a840a78cc2195432f80a7018e2652053c6550cbe4eea010c0210caa260432b89f5120e01ec040807f0cb623ec0f182730f8e49fc31a807d014e166c4c940a7810201ec471807f11f609cc3e687c3091213543e3927f00fa26bc47889d30b8a1622010c981120e238c23e807d010201ec03f887511ee029c387908f20c2410c01080b70cd226743f889b7128e0e6c83f8729141502de03d807f0102418447180ab016e02d4132866504f627d48368cc105ae21cc3ec87c30f32122c24483ff09c2170c8464021814e01f403d80810e1e410c03f906110ea423c48386610cba0084068825d04be072c1cd904f20fe1a7c46f402190ea029c387807b01021974483898111ee238c470802109aa1224144882691c301ec03f808120c21984288899691bf424439589f903c62402010c07b0102422c03d807f0102418433085110042197448380ab001a02dc05980b511be413c0e5825d03f20af40278c431f020f1c40448df80421974330808100f623847c0805b11be310c30c896a91bf01ec040807f20c201e446f470f920e260443a88f711c611f438d807d010224443878669133a21344e98479197e0fbc1fa89908e1f1974483898110ea244405388e308fa02ac005800100f601fc4d5870f098e133c83190671312412c1178f7d087e01a43ae92c3011e085c829498980f601fc83188e11efa08dc82d83112039238621f88e08e1f029c03f807b0e36241c471847d10ea260448889ab0cba1c7438a870f08ea00cc00f83ef03f2417c82586a700f601fc4c4906293574eec068825d006611e24c4c43711c318bc4c481e311c126a621f89a78bf62432053c907130221d44d380e5014d0a2603e808100fe49fc3d78cc10c7e2724359858a814f23dc14488e308fa1c6c03e80811c42029c334899d109a274c2c58cbf0a0e264629889aa814f238c38e871b0cba11f4053807d0102))) (q (ReplayFast.packedGroup 6 0x274c8298523832a148a4e9c65f09e2495405384cd1959148e1d5880b1dd5147638683ab1cfe164c7fa89d721561c341d58e7f0b263fd485b850b0a3a1be44e98e1521761ccc26b8cec8a3b42dc2858e7f0e1a0eac2c98ff50db614740b390631c2a42ec3998d1d19da169420085230b0d42ee26b8d809c2b1cf439784d719e1274e2858593075613ac4e9859b1c8a16fc0b38195099a161c2548e151095418e2c984eb13a616fc0ca84cd20c6123a85bc70d075639fc2c98ff5140542d606385bea15739fc1d585930e1a3fd4853d0a121471ccc39e8deaa14334bc695c72f1a55426e2008d5ca133142c2868da6a123005c4a9508f89e6138c069508b8b2e14b2826d04d0625415e3749056a113488483fc40b0a6141ce35b8586a0df35641b28ab2a0db34b41ac8c649e9b07b40f9836f1e991626124845b10be49fc2c4506b83da07cc01a50678dfa0dd4949506387f212a2467c405119e417e6508428a0b707cc191486f90de3fba708c0e10d3a0a8c708505785da0d747b4500190c2400446150538cbe2f5a827c45713f93f5e7eb82489f473e8c3ed4d5b880a10046ad504d9d4a0922825cca10491402e31686688eb71d6c42f50078ef61e0c2d64f27875600bc7934f71875639125b1ca9116c63dc462e500183ba0c8a7fac65f11113fbe2e9863a96f719d45bd4fe983c609cc27c83189fc3078c1398fe111853f8e0f18f4904e63f863e788689fbf078c75b4fd98a4e3284358448788b6121a7b8c35b1e9f078c7a74c3788b610142148c371076059c3df8f7124cd147638688f124ce00bc28e4fd7a4fe217a28ec0330a3a075a7eac40508523f4665085ea9b2700744d14cf999f21ccc6c94fc98c5a26aa7e1c6ef0a121dda2b9c5731ac93ef626885b69f77041409f4fb78a321b627d7c45707f2129a7d4c8ff10193e8e93f85869e9b0eac17d8f89006a3d3406683d904f53e8641c84289f3f268c02a819e9c8b499c722839e8f2f04543cb4f8f899a11d27c6c50b0b0d268e4d1819e9c5304dc7ea4d778a164892634c367184115a62b48d689777159c2b5856f14e92e5e5dd8361172d15a62b4856d1aed2f66634856518792f2e7148d08979337642858dac9217242c5e68bf10aca2f6a485cbcb121615c45e44bcb979615ac5ec4e298ae23382625cc4b0ad630e244cc899179a29e41b28cee9ad32a6c53c8565150d28a67578a29145a0d8451d4be59a4233c45c8c4271a9926465ed8bb506c22e422adcbe51c5115666b489910ab615627bfc05f0a223dde77f839c9b4300940ed825701a535a66d08d691efd3d367bb8f4c9b4336846d6855f1ac135a62aa856b1ad13e26042802b11e13b4688b91951fe6472c86e91e502f70aac197814701ba05ea757cea11da23aba7bfcd770aa6372a2accda70ab235927bec6e30dd21b9463c4f77819a09727bac39f0742021c77f4f63810a021c1d04f4d87563bfc01a8f2782fe23c277fc307061200d277ec0850106067a746c0811d193bc637486e718453b461b3835906ca2932757cc3106b629b2750c35d06d20d9c52044af895e12b2714cc6906b234e2613c2b104b92fce1f7847497d7141c2984be586ba0d9c6134bd18dba198c5eb4b718a1a3a82599c6611b112c6e1708238814f18b40534b038b4a167c6e548f1a4ce0e7c15d825c814f23c49dd8b03014d23c605386df0cbe16546f88d8911e12c0e6f8858f1dfd23c62ca865f12263bfc47849cba4561c124e3c73f16051ebe681808d169d1cc64e38248814f18b40538e4c8cbb142c26b448f891e1ac22e2c50909af1004492848f9d5e219a23cc7370e7234c2053c48f0e36197c9dd84c70b9a272c247865f08f24eec2678df10c2a1984068803304ba007c32e81f907de029c22b84d70b8a1ccc3988b331a662d1467c867503c610148be45c58f5e217c3988beb16362f447a68405119e46ec135908889af197c23c93bb0c2a1984068803304ba007c32e81f907de131c22b84d71666197c3308b7103c617146c984051da245841348f628b8b1cfc68184050b89135e31584d68b8b45ec2e29176891f18b42474bd78e1a3bf23d7d27f0f5e2f9226bcbf317ee2f5c5fe84d7179d355e6c187311aed123e2478df1122633367638c458b2617325a4ce0d0e66350a489c4c7122523c66ab8089262632b400f80e510ae23c477880a10d86499c5a4839e946f1014714491389e24eea245c18b0915123e51b8c45091e244a622c62d18892dc65a7873f16e131166f885910b9928de62293bb08f20344019803104ba131c0688189146e18b438f85cd1be1311666693bb05c62eaa5f6c111147928de0c08a3697cb3c9c5f28c4517d928de51b83a09ee308ec4fe4923924614a27b6c1191dca09227b2c7391a053b7e76f88669ec71aa48b34f598e363cba7aac5d70de30bb437887549e9f0bb418949c79d4a0c62489c62d138d1e5e491891282b720fc3cb815a8cef0b9c33b4f4d97e619d45f64f4585da0d640f183129d8b122c76285e89e87014c0544f378e023932719c35d1c66233a774cac10e662af21fac3f51dd12ffe380839097832ffc3998bc09e5f13dc2e64f2b8fc61e9c0c64ed183c610147684ee38e5a3b8a793c5d70cea18e2792c08d091536f63968dbc93131cdc4c44f238fca0c5a78ec4050d613c3626780d2964338343988dee9637) (q (ReplayFast.packedGroup 6 0x23c453885751ac123c62b7856714e9168664c83c5186115ce2d08dc68ad315a46b485731b591eb63d688f09d631bf428d83050db139f62cb92210a5938ce37e92929c2b027c7554de5826e0d2a6e9c6d706992dee6e98b7b20de30126e9ca6f1ab20da45e34b7b86ce2dea607c3bb077e303a5eccbd918a12f2e5e58cef1a22159469c4bcb979615ac2b38ce69b27364c88e4dbf876e29626c9c1471ff936062ce8a949adb32241e28c2099c30efc1dd8c1898d334b42cf8d389877164c4444be58cb61c2c3904b9d8dc642ea5b1c59918212d0e0e2823c94f3196c1d8870b143f164c39049a587560c7a288c9a50a2215b42a98a94934b36a454485611acd23c650f8d108f5b29e42aa8a790ade2982288cd6f0aae29ea013ce7f0b260eac01383011f123c9c5a1865f09e2414c2e686bb036226940ca926711e20e7c2888257004a25043d68b9d0d592d46678855f1a412d0e0138ed5139d2abe557873d0e662ac2557ca6b0e5e29ba542c563150929e6682856314bd29de5a18a790ada155c6b648cf919e4952510cdbf155e155c6e94a1f9a3e155c53640279cfe164c1d580270cbe13c482985cd0d8639140ca89a58956233e656846916c121be634870106ba2642247c48f0ad615bc50f448f96a215dc510440b99c2157c6824027939e009c137c26f0e661cbc5a5426f97121cf45a740279cfe009c0ec89a51cf6275c73f83ab0b261c34444826f0dae0c1c1848e7d0a62102c24e925f101509be2e98e7f0756164c386888917ca3e2446785bf035e034426888b50a660f6436486d30a2a0fe4209839d0e123dfc11d83570c1a179443788690f9e1f944e181e31fbe09bc176848f16c630ec2b08a4a934b009c4d289d712a20d5c4e181e31fbe230c35b885f24fe429c1758e7f0b263c9c7b881670b0e166c85b85cc934b07643188a76891f0b34337866d1a99009e0ec8027091e269453b4d6b956615b46c14a779cfe06bc5018d6b14ee154c54a873314c129de53b872f14f535ae2b685571ad61cbc6b74b439b4e2a1c2b08d6494f329e42a98a92891f39fc275848f134b42ac4e7448f85f639fc2c983ab0646123c068880b8b7e1732247c3d9198609ea0ecc48f1cfe164c33c81d88b1304ec2a541d98b121c045a1848f0dbe0eac0ec90531b021cb439c83911bf22d3c68189a503c6116c8bf880b1a9e059c36f8e7f20a6340c2c98d210a1a14cc91283f91fad26964d280a69b0316243808b431b5d353e73d8e7e98f7174c7664be58b2610342994b7b978e0dac51e4a298e6a353a4e9c70114520dac1b18b8e8c7f08ec31f4589891e39fc2c98679091e39fc73d848f0dbe39fc0ec90530e1a164c1d5872116862dec1c88daf0ba6274c45a853318f6141c1fc81670bd2217c93f8df90b12161c2cd8f5896f718b40ec49a984da1c9a0ecc9cf091e39fc2c981d90cf31b5c29641d99daa39fc2478e7b1cfe123c1d585930e1a22243348f71119e166c0b38b430b7e034406384b109c613441ec839d035e08ec288825d116a14cc00e81cb03b2141c1fc840d00ee3ad44eb86b110de217c434927f0f9e270c33c8be50b0e428a33ccb7b0cf2078c137918122ba3f1c07089a88b1337e42c48d831b3e0ffc676cfd7244916266fc87330b11274e67681e313a533de3998c048c7f115c31f4ced978a078c5a64c7b9cfe164c1d58d92919f164c4674c379d5e30da31cc5d30c7130de5148bc506be2e822c4cd1f1a02356467785a50b112d0e1d582fb064608b418f4027875639fc36f85930e1a1c8433482fb07560c8c18f8f271f1239fc2c9905b1686009c7a64b4383da422483548cf8a6612742e64865911e1c12247c48f0e020e44432830105f61b0c175848f0ba633b439c883320a630dc5a1850b18f62c9460f81e3119d2d0e5a18c2519ee078c7194c3797722e3c5d9850b0dd23ac2432c48f0e020e442478739091e21943968b4e90cb21942478ced1b0239fc38083ab1b5e418c61b4d818e721b8482983ab186f1c043968df9186e340a676cf37091d31ee2e9905697070bb47ef48659066123a32ec7390e6a2d2a28ec7350e72343a247c48f0a3a219432e491f880a426a432c6c320a60c0417d88651b5e247c6fc90bd03c62cf42028ec2923f2e0c6ce8de518f63544202891e8cbb123c4e7851d9cfe0eac2c9870d1112402c361905313ae1b0c82982fb0d960bac3188a0313861474285865c923f3d1448f84288cbb33b432e8e150e662e22676c50b03c62cf42008e150a4736043998cec8a3b1474851865c8a3b078c28e840113a2413228ecd750e663392247cfe10a3a123c29190bd969a274e3998b8a8a47273c73f865f20a61c344c189d31b5e078c291504b9b063fd63998cee967b412c214448f891e0ddc4a8465d9686197459e448f9cfe1c341d585931fea123c4eb50b792a2185c254c5c90a8d123e85b8e7f1e4e1bdc4a8870d0756164c36d86171c8a06542a385b52476315c25483f90a96141c24750ab86fa254228ec51d1fc33f841d58e4d1bf20e4461b8ec29b27364c478458987fe16227f0ce7f0756164c386900b1111147628e8391075639fc38690ab139e197c4c189d3011637e484c8daf0e662d3468f81e30b4a3f840b3858710961ffc4614fe1a4ce08ec7f050bb8dd61bb462f50ab9cfe1c345c589cf0cbe260c602906383c6) (ReplayFast.packedGroup 6 0x4adc36f8a1302ae2a2436d86df0e5a2a1a0abc87d256e1b0c38c86db0dbe055c0a581550da2370c1b68f0b1c7e38ac575819506720e7c7a68e4286db1c5c38c86db0dc2067c1b6832715e91b4636f8a1886db1c5c38c819f06da08dc7158e23044208b411986d11c6a38c471d8e43055620b4411436d9d5238fc7358235045e088c78f8edb06da3bda57ac3831fbe3aa2575c6db0dc20e0c71f4a198aee1cb46b34a138c5e1b6c36f8e6490fb4adc36d86df10fa4b7c57a8577116e043c575862f1cc922de37086db1b5d21f695b86df0dc21b6c509887d116e28ca43ed2b714261b7c08c887d15e9284e36f86e10db6286450d8a130e5a3122971cb7d0bc922de45b92e18dc21b6c51d862f0e6a28e296fc6db0dc215bc08a8111157d4b660f18e52a5af0a7c0ff52d3893e1052967c77f259b15e439b857ca5934ae440252c7893e32ba4c6c0db229a12044c652bd834e3e22884c0df22112bf636d86e115f92646240887090df21bc4c88c5106b2344295dc7170b6a13a42e652b793421b6c0d78ec70db61b7c3708daf1bdf04647264b558e72102a57ecbe30db61b7c6d3811915f9268636d8df092171b8436d86df12161b745aa81e31b6626846f750d586ea4352958c6db0dc228ec2b68bcc95eb1b6c36f86e117b62a1c0878af4a55f2bd408a8abe914b1c5c38c86df0dc23bf445252a786ea435a951c6bb0d8201742a552a18e66375a546c56f151945060249140a53b1b7c1d88b809d6f0bb475b488b803a222a5b7cb6f0069438e26890e299272d1c6a382411925199636e882b094a1994710529b81ba0a743bd4025806600ac012801d07563dda915d22b27114a5628992898dfa04dc2a552878e361c7c14a40e3809a038a3adc45b0eb522a628688a8a5071a8c48b52758e7e1382416c26d01b239243ea882ca4e7165c2984b5386de2d4a5b5c4f116d549be34185daa4cf021c15e90e6a4bf1cb45374dd38d92374a92bd31d1f0d492e6a68c93078a30aa4d3c4c3134d492615e8262a48b165429949f781e617323e2c4390f8924664fb88fd03c62462920c4250ff948f60168418a46f1cd455840fd81fa04aa0ebc1d704b548ce2668f04a45f17bc8d2522d80ca48ae9c682d2a43f00e4033521d820a050a5f9c4c717e5486e00d921a871f0bcc1c742d98386099c16c521b806210623c8c7910ee148661d8865b1875485e3188f0aa42b2ad413c81daa3eb040409e51df81d606f28e2c00d237f004c95651bb87de3e3a8d6cf0b04713cee08a8f3a9d3b046474e479785da0d743cb43df80ae0f7c0fc51ab896613728d2c05703f146866b0831ea3130e9c1914f2f8b1e3cba8c3c4cd08e545f69108530a2f72eac342864aa2d31c7c29651678a36152a8b2c0571fad458e94185869eeb01747ba810100693efe06e80e11f7d252614f894898ef31dc6a5835917f5458604280f325ed1f6607082d709ba1e643ec515f865a27728aec1a90a723e228abc4c11e25455625a874f8a763c4a077c0ef00b61d3a8a8c0870572034a8a6c4bb07d610aa8a2c10103013a0e01d8e82910f06a4443514187ce10e429084068d23191c348513f81d2131c24880a3227b007c2395137865e479289ac0dd00d144be1d5839e9037130c0e0881aa25b0bbc3aa4741807a1d049e6512b85d61d52663c3a9198d334e32d8cd29e330af40eb8f1888bf070422f882291c312d4470485d8546217210cc32d04312d8e04f8b62993f0ebc19246638c8e327a2f8c6630be1183e1d4860e8abb0e9c2ae48bd8dba22f25c3c2b7170d22de08888b6a24f0ca4411481b8bf6206c0475109888a00fc0334b8580fa2e1287ec8610bd543e608c82c8a1db0eb439050e781e64bc25bac50b022214945ba9290a1c70adc22c4c2d8e7230b286bc07521ab04dc0b250d1829243747f98147222d431e041808909592dbe5b78c42a15742ac619835d178d2e565ca90c71771433e0998350a19b0d3c865c20b07ad152609b85490dae386a863c35d18492e561b383611729430636486cb021542ee6418d5906b23012071c0e3014942de5e58dae9d5f1cb45bd4bcb8e5a1ce41ae8c32972f156c5cb456792162f2c1ac8566986f30dc75789d2a1570d841b38ba290df21bc4c850a79a9a175c6a94a7794ee1cb4288460b8c161b6284dc50b0a4d28fe1dd8a3e97b30a9448645678ace2f62581c51716ad15ce58185731bb130e661c8d58a11300d40bf8f74a0df0c047194fb78dfa3eda831c6870c99102e20585550ad6338a82ec72d0e7229ba82dc70d0756287a829c4271bad41468f091eb0e5647b246fc8df23564174136915e9faf02247eb500ba01646bc838826b22d1402e805826704da4192805d05104d2458a591c3bf07762c8a3a8c0450ea13f860e582608abb0bec18f41498aba054c0a48fb49fbf040409d4fd787de00d27c4c0f902553dfe15d82629b8f4c8c05f4c4b827a0d422b3cc4b0ae2159a6c9c2c30d2913be06e84ee987b371c5c54c3999be0edc6414c3597564eea2b3cc351872159c61e4ce19b2643922d0cce10b4130261dd8c089ee300ec0334f59993609046a94f4d9a220eec6594f2786a23ad608286d89b8f387c1208cde98871bf46214d698ca21a1c12d4d6185fa0bfc01a4b6f860635825aacb5516de15945ad4d61860a00d253ac4c909fd23c694c80be8aeb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b0c93093690eba3bd4096812f202e004400180ad034e06a4042842b00ca408c8168c711ef20b0c0779028992319ac6488e99202a08d480f8ccf028a058c81091ab04070a8c26185fb065a080c3db87bb24c24da47b5812c999f03ac049902507ce49a433f8ccf205149a60758093204a32440279019246246aa91bc6351cd24072918c7570bf6204c3118f0e9d3340bc64880eb02ba024c8129231205208bc33f9019003608d411183c9203e406c74c83270eae4c747cb5231a46240bc075815d012640941f38cce992303ac29a8847202a0574648809307ce4092648c15d027a006c33f8c91205148c611a901ea3eb0fac25d914d085a1d6481785fb2357088c80d47598a6a46ac42387592029211e29d902a8eb303ac0ae813d23ea0504423801b202e0c9c15b82c3057a0b0433f901f2046407480d902901c207143ac51ab89a242c4816510181be01a2667cc91199d435e13382d6a16314dc8155061a7b64ab4086801308cd40d603f939ca06317ec2618f3f1c9210b47e5c013011d3d3678f8f29845e3de278fc0e1055a3b9e21f89a697e712345f9467384ce19ca76dc4bb096a409c814808901dd2db680a884525a920be23e8e5b105e408c0d181a7202e40548a2810117ae2d5a417c4cd015a02e44a68d9307ae1a5c31a8647070a137480e8b6d105d333e6678f7899ab407c667c2a301c210fc4d3901b0d3a12d410b9019007a01a43b287670fae1e6493a82da9923088c117901b2032206c638c43d2055305660a813b003640ac21e8441205219fc7bc4c15950205747bc4bd582c22eee7bc8a81888240aa115c61702be04040a090170346408c740822a8eaf17ec1f384c30865180e1ca83b10ead17fe4a085cc82eb3bd49ba81748aeb180c2ff45718ae2401421f920a8ae310dc21d900c8ad315a42ba8bbb0aee15c45404a3194622f541b483651a012f565d9836b17a9183633082e30c192c8623c8b2093d727ac6a14c13a49633541db8c78967731c46a283b7199d2cb65968c29078a3242596c3bf0776304a595d24b077e0eec60a4b2596462c9459683c5169d2c8e5918b2b076e2cea42dc0e110b536fe51f8dbf14dd28fe51f8a4e9873168461c4ea99d5209ac13390349d5340c413491009d3f34445738119178929fe5f68a88946329fc518836714b9268603f89a09ce71e3413f86569cd710fc7b34e6581ae39ca721c47f235528be517829689c3037c22484e12766019a71dd26909b938c61f7841a989311c47af8a41802210aa51fca3f14812fb66248bed158137762858ddd0b0929c6290843914e138b650b8733143930261df8c089c47314c65a83b71a2532f665e8c61076e34826e5cbcf0e662ec26d3c3972565341683583208927124c9194bcb803a00cc20d4b598112021c46e4af58a1215542924aeb8a1604442924945848202240418087010a0234830903d08b605bc4a24a238106021c5114a2f803200ac51749758e721cd44ba4a2f85c607e2503c6d30ca1268615392ee919709ac13490b0918b199c91843a38106021c4624301810e021418083a28ca7032c0648089010e194a45bc97b0e7a281a2f8c087010a0e9c7164581902a16040be44118b2a10447e585f08c1b0eb40f782908a9f1b7435f86bb0db618cc10e860c82a722dc2a786db0dbe26840a98a8706ca34420a9c9a1028a0c44517854f02a60d5c35d86c30db61b7c3708d1110de0d6446549a18a9e045408c86db10461b6c4d08aa5835e3b1a465d293026e085c11188ca945f153c36d86df0dc2369c5178be292b303ac552454f8a9e1ce437088f6919738c45758e3115ea3a7a2a7cb5906ae0d741b387350a9e18bc68e90d7185d153e1b3835d06222d640a283570d761b0c36f88cb1a0a30844ac9293026e378c15f82170446153c7188e9f01aa2bd2465c367179622941b3811911960c445ac83570d761b0c9498de3057e372c2a748cb8e2e1c6477e88ca9b9706b40758ad5042e38c421f8ee696b31b8436d8eae8a9f1aec36183572526017c09b81530e2a034c2a786ad0dba1b6c10686328a9f033c35d86c11282153a57ec60d0c652bd696280f9144e04b2517cafd022a2a4c0d78a2e914b1cb46904153914a054c57a831106ae1aec36186db0452087474f83511da628d41968c5e95eb0d5c35d86c30db61b845f18bb706c208741a88b9282a722940a9814501e2055c36d86e102ba3d9c72880df00762bd45f18bb706c208a410e80651dd63c0c3af8b590ef20ab40f38f7304ca2e1a57ac157062208a47754a3586ba0d9c61141538db61b841148a3502a62bd41888be306d62eda51ac6db0dc228d4549836714c122960ab8235045208746e588a501e23d9c9518f031ca23bac0a980df27120c443ae875f25861de489381e71e96099415a872905d24aec0de4dcb843a08a411a835702ae1b0c0a28e331ece3c0c7288eeb01be4e243ae92c3224e3a147a54af5846a38c2517ca2f1b952bae06f80dd1e5129ee07c812c838f07040e38312840307041004a2f8e7e347a50cc6b5062521f695c884086db1cb457b415782ae4adc1b6811510fa1cb40ab92b706da045443e856b14f618bc91b4a1380d626fe49d914c90fb1b6c411cab30e6629b2368c49101d2131c280436d8db61b841b692b10c5e26fa1b6c6e10ad615bc9708a2e867328e43978a3c82af) (q (ReplayFast.packedGroup 6 0x9740809017034601f4057877b096a05840809017034601f4057825d0ef600a401184b10b5d0976011802901aa4b9406984cb205105860809017016a406c0118029205e058406a92e501a640a426484c7205a409c2c190b1194e0f242624161a05e040480b81a3016a406c03e80af09864c9c79f81610a6a17ec8df843282c302d480d8101202e01f40d184c30bf605843d5902082c302d480d85fb0202405c03e80af03464c9c3a38f3f04ba05040a2816117aa4b847bc425d816a406c2fd8101202e01f405781a31f4d087e0d985bc8423098c78a825c816b02d41a190230272040480b80230052084406a92e501a640a426384cb0992409c817902d0b061cac8588dc88423040480b80b50686408c0d1833b2042040c0828e5d1cb60d2436c832700fa02bc1f6902f0c1240a425a8943043e0f2c1ee901f0422086c6389019279e3de21e5c1a3015e00bc3b983cb203a0e1432292488c13040480b80b5064e0d0c81183ed205e008c01490e687db068c03e80af004600a426189430ef6087c3c180bd07da16be74d80d287db40a426181a3015e131c2649027205a160c39583cf0e7e16ba05ec2230c123de205ace5b1cba0414081802f041e0e548178101202e02bc05e82231ef20fb405a81a5205a13248148609843a33521f6c0dd002903be233838507d902d672d8e5d072a088c7bc902f098601f405a8336817b03bc72d8e5d020a040c017820f072a02f481743378e524b6a05ec0290046034c74d845919a902d672d8e5d028a050437d86010db102be14d8609205e00bc05a80af0c0a083a057c305064e182481780bd016a02bc72e8e5b043a407c14e82a1203a408c3228343068a0cdc36c90152042042480b80ef029a1dbc394c03d0cfd182e01e8ab88c13182405a40bd816a02f481786098546005205ec0b5053603dc01780bd099613442679029205a409c304820f064e31c430590150a7e221c931914c8c1700bc05a829b0c12083c72e8e5b020204141a4834320463c6497746098c0a02d205ec0b50536008c014802f01a602f4131901d053a407c30282e70d1d02f6014829b004602d4018801b1cba396c77f80bd0d2a0e56304860a817b00c41c2829b01ee0414084851b202a4c4c80b90270d2a17cc2c085bf205902d680d82ab20460a7c80f8029016a008c39440b5a0360aac811829b07ae0ab481784cf204e0fac268902d00460a9480e829f203e0aac81180bd016a03dc018801b00520e1477f839b072a405c2c1817d0f361e8408684670c6a228c80c81c10e9200f411a8f78a5df0a9c80e52ed856e4bc296ad01b0be6000c7bc92d50882130c0ac92ed1e1e4b12976c7bb25864da43ae842d000e01aa0c3c187047b087480d4187846a3de42f984b525ca17ec81784d1056e1a3c4a686352046061c9f780d3203a02140e2823d202d061e155805d202a069c0c392d4a5d7191c7844f5f9ebe10aa974c62311a94b9e224902aa5cb037c64852e1a5d2019a96fc43713f54b561199020a58b08a480c52b7908a3de27a3c0dd1923000c7bc4c1781ba4e22490c22120411d6606e83dd054248ac1e5826504ce40741c280b68cff085c80c445d807a40621f4c92120490f263c1881085ab088480d42058446087410b86051ef2406474c820385821a4a025c4b307d2118a00ac21d203d000e00190230446012c80d4003a05608dc8108223046a08bc80d90190382005480f829f1f2e1eec9b48c91205e0b0c101875901d6000c7899015204a0574049404b845e406411b9021224e39243ea87b726f208d480f83dd06520aac648902f0096407415e808701d6016c93390291db6034a025c22f2032099c16a82d3015a117200ad019064e03ac80d9021065a405460b83c902ba405c00d80f7028201dc049867f00fa14d421a90252052012c25a83e716f20052007c1a7065e3d1c99384651c92003c1024f478012002c7a3526b8d3a038414d82bf0576406c80e8f4d20323e1c93590d69deb0a6c15982b52036408c0e2832f040a497477a52b1a02a0d0c8114eb58686050c0818eb49207240c0344c43853a099c421934490ff14d429f887e97df3a647bc412d857e397472d802f020e04b436c8c430df6083a096c0f7005e04840428535057e017c304820f064e0cdc81092b1025a1e549b48bef12823c243219027229a31c474d52b1a02a0544815412fa5ba4ab41938343066e4054810814d025d4ab6302874a95f34084109901887db18d413141ad9022204c93086230256003c0ff4193a05a04dc93a92b9028a3a6c0d681b3087e40ac2e1853715f22384789842b0efe0fb40c98578a54701fc1539326a4eb01740a28327096205747bc902b254612ec2619275204e40bc80d80890582034a951c4b51d3549d605880bd0962110425d84c3204e40bc04480d3057a40740e281fd120601b273bc3f11ced49a602f8e5d1cb64e240329019006e072401f803507e240928fac159205546ae1ee81a720420cec80a4f6b845e406276dc1c1053e038426884cf205a409c04084b518e247d44098f3f0c464c9c0fe81a9034a0c9c80a8c17202d3a66638901f01c200f4034875d2572335481784d1099e40b481390b12299333e0758e9b1ef231c401e910090ff050c80a420389823b6c81640ef84463de2001c151053e0cb410181c11f2e40bc43f87b70f76) (ReplayFast.packedGroup 6 0x9741e3847108ca0514193832f204603c41e9817f03690f1e01883c6848732447a380b5202a06a429f80af006205f42fd902f04860f1e03f8081203a409c26786472625090e05a9015015e06a429f822581ee2114238417d878e4714219410b821605f4817802300520adc12e845902fa40bc05a9015034201f405784b1099e134426593db204e40b4814936907d614fc638842a821702d480a810b2036090c1979023064e407c11283d88487407c11280230052090c80f8f470edd090e25884b50b5d08967a3817d205e042c80d80b502ce430480a80d10586408c197876f098240b48b385be82fb042c80d80b5202a068405785fb098605f4112901f1e8e090c1978575204508960be810b203617ec05a9015056240744238ef482fb042c80d85fb016a405407b8023005219f40be80d525ca146c0699029065e13242639023205a409c421858082fb130c085901b0bf602d480a81a100fa02bc4a193db0c464da41218225203e05f40478f7900260014219812725b5089605a90150216406c121832d2042130c0d080af00fa250c31185fb044a3c3c80c4243898602d480a81a1015e01f4085901b0bf6090a33ec4c30216406c2fd80b5202a068403e80af064e090c28dc0b5202a03dc011802901aa4b9406990290992131c816880f204d042e3b981670ef6042c05a90150a360afc81186090edd146e03e80b5202a068405781670ef6042c07b802f041e0c9c33e410b816a008c014802f0962130c260902f205a0b0410780d3060a042c28d90b48ef71dcc05a9015034201f40578605205e088c2618221042e3de43fe902120321d740a693888ee73d1c00a476f816a405403e81a101ee02bc33ec84708c9191605a90150c130cac4904575856a0aec80f901d1e8e40d2262c0b5202a008c0148a0501ea408c9e3832f20350f2e1cd901c82c3058403443c9a26a058600281fc820b000c95b4103a4ba2352080c32f03f902d605a8161205e0b0480d8105057a407415b901f0586408c4ee832920420c9c080901707123d1c08183a5045a4064147826716460b62082c0b502c240bc160901b0202405c1619023057a40741c481c5056e407c7a3810501a201f405780310f66392413f9327049612ec31a83c882c30f2c3d980b502c2407c159901b056240740e2808e8797040480b80b502c2407c15a9023056240741c482b32036071406880af006209fc12586350c6e0f26989902682c3058480d8101202e02d415f9023057240741c48f47018a03dc26188e903120f241ee8b2f20410f267a382d90cfd05f67a385fb1e423daa0b0c4c31e8e32440828101202e01f40579327150240c2082c0b5018a040480b80af004600a405681a5034640b4811894100060afc8178f79203603be54089a6816b04148178029004603bc06980b5203602bc06a80031d36043663889a71ef10416014802301de034c06a8161204602d480d8101202e01f40828103015e397472d83c90c6a1314813817d021a0f2c36c864507b2407419381c513ba1ecc724827f27d64c9c12581710ee504360b0810d204505f672d8e5d020604140b090230792131481385f302f91316321810d0db10f260778161204604140818e5d1cb615d46c9417d8052008c07780d301aa02d480d80af0976000c74d8c71121a3de2086c34707b103be1e49029016a406c08680ef203a12c40b090230202405c03e80af01ee131481784d1099e40b481381a50ef6250c3ce862302fa21e44ee44c5838a12c40809017015e023c2fd87bb206a4da40d284c5205a0fac266902687930434077901d0962031c0b09023016a406c0809017015e00a44de84c9205e40b42fd81a52069043605a901b0202405c972825d205240bc26484c7205a409c2fd858300063de406e901f205614dc22092d51b8a35c409a84e70f9903be25880b52036040480b80af01de069481684d10992000c81790291ef217ec638890c81df12c405a901b0202405c03e80af0ef6250c99393db0f3a188c79f810d01de40bc1e484c7205217ec7e584c5896231c421643c98202405c03e80af096202d480d877b0f3a4f6c08680ef205e4c9c79f80c701ee006c01790270792098c1c2817d205a132481485fb07d6504c2168f79086a305409980768793409c81784b100fa02bc9ed810d264e3cfc4a1878f0c6a0f242c1902d099240a42fd83eb0cfa10b426c8462879312c43b740ef896203dc01784d1099e40b4813858302fa0fac07741618202405c03e8103015e03dc01783b50346058412e83c90f3a131425884d1099e4f6c8169027021a1e6a262c16104ba040480b81a3076a02d480d807d020a040c057802f1cba396c26285f30f42407410886090c6a191c81690270982160c83047a1834602bc01881c5071240d47c384bb0f66409c13f93130c6a092a304c2110c8a1e8436c44c582c2182412e8101202e02d480d8103020a00a401180d307961a5472e8e5b0c6a1e8436c864509891e862a185be8c13058412e8101202e01f405781a3016a406c0188103020a00a401180d307964f6c08683c90f3a0ed407b802f205a1824813879b8b0605f41c4901d04221dce31a876f87d6119a304d017262618d432384c5968640721e5c3cb098240b21e5ce5d1cb612d481483cb07db12ec81343cb8d2613d427d8edd0db2150c2de43c982c2))) (q (ReplayFast.packedGroup 6 0x17ec21f8187205e44048168b870eba0a5c95c93ef2506017481390150a7e4532100c21d035a406a0f4c1c1007a44040f4878b0ec906b600b817f8bf640ba0b0c201007a240a098c4b5086e218a057d01b015e4064098902f1e3e3242057c29f25ca12c40078f4d205e133c2689027205a02041f58c71015e250c3fe93270c461d7479f842b10fe0c9c0b08f28815f003c0d49015000642c47bc914d10264da4311876700da05840a280ae82630b1c76d8bee825b06a40d592b0821706fc621901c81eb110410b901902061d7495c8441042e406408187650fae035406380c1001e042c29d80bb01ea4054811901f08f60a84810820307ba4ed2085c441042e406408187670f321d749118017205212d48a6842b204e0f9410e9019018e031480f810b0d1e245c91b410ba03e406406a80c70d2e137423e847525d648da081c03d01aa01a207ac2c100be14dc81684d108b102ee00785350a7640541a18142816b0a7c7a3800f0e8e392403683c9028a2114057c327027501ae80a81a716d9016e01e82a31e8e269c034901b0eba017c91182a31cd2269c80e91512035005e035901f00b640ac0798f470d42132c00b80bb203a1d7491180b520360b0405740bb80063de407986a10996003c72e8e5b088201b40348145108a00dc01f803d0c2e04f48129019067a0cd422685ef12de39ec28140b5801e4b0c7c389dd0be60c9c30b9015065e408c161868f0c6a21ea00bc0031ef203cc1ab86a10996021c15e9267163a005c80a902b108a14ec036893b229a409c48b86470be62fcc1f4405b80d6407c7a386a10996408402d843508a611347bc902b204a056403683e7025a1d7491192b9258603cc057901b016a40740439267163a03d480a80bb0e9d02d607984cb001e27748af8327202a050c58e8535016a10aa057c05f0c0a454410b868f203a406431a8e6880b701ac02d84d51d35016e810901f0d42132c815812d00b6034c043901d020602bc80d405ba056016c02e8f7902ca211422088ae82074084815812d1e8e1a84265810325861d74001810a825b3d1c14d82c3057a0b04811901d20360ca41ee89dd1c924b0c3ea875d05a6099c80c822f02173de40ac844100d903d602d805d1ef2086480a406b8d42132c07a810b0be608d43028f792036187c2808233204240ac2208159025a4094246902709760fac21693690ece01ac114845c825b00fc1f3815911c601ac80a875d00ba4ae405e80b50859048e28085910a05042e265854c82131d2c346901d203201fc153803d25b5005691180150212407200ac4bf002a074404382bf0102003c1638f470216085c3a58343202a1ff40d09017155a0e6c72f860304c6043632d829882170afc02f92b91cba396c2f986010c0e0fac219842d0a6a3ad480a8815205a31c40d641098c6e0054734867e82073e1c2f98692817b03d497640b581120fb2057c6050d25003e0078023898212d4816923b2051003e0118029020640b40078109205e13440698e9b001e042481783c7020640b40bf825d017a406c05a9015015e008c014800321c631c47bc901f2486042c40993690c461d9c1e4812300d9042e05e901b18e200a40118109205e040c81690e3203e000c7bc89490be602d480a80af04ba003c0bf83c72486069c811894d0d3e1344018914d0856409c009882f08e504260078103205a008c08590170212407c1139029017a406c0bf80af00060432084c0bd2036040c816800f004600a40018c9d1ef23c7c814400f84ba02f480d80b5202a02bc0968109205e17ec0079023056a0aec80f901d24d63e1c81487bb26d2329c3ab9027246a4092096c0d104ba02f480d8103205a02d480a80f7015a4b947a39029203e131415b82b1026240bc80e87930bf64ba2084c25d017a406c05a9015015e03dc16182bd204640740d3832f161502f605a9015108e000c7bc80bd0566407c7a380b5202a0afc81181a70572407403f80af044902f6081902d0216405c0848107016a405405780f7004600a40178e5d1cb605fc12e80bd205e0e541e384d1041e034c1938465034e408c09690b4817b02f4121425d816a211c80a4243820640b40118029035b3274814417f804600a406a92e501a6132481441038206406c3b9810b202e05fc0d68327005e040c80d82bf041e396c72e8109020e0e541ed901d00fe40bc2f980b5202a06a4057802327b602f49b49029102a458481341ad8206406c0bf82bf016a40540d4853f0216405c0848107015e03dc0178e5d1cb6221c3ca93690ee6119403f8081001a40748138433073617cc4c9820f0c920d1436c417f8206406c3b99023035a03dc05a901502fe221c3ca936925ea040c80d81a90a7e042c80b8107015e00bc23292a3001a407421982b90be60f1c107902f1c361cac4e241ad82060b520bfc1030c8a406a0bec5f31eb5040e121901f04ba40bc2fd8103016a40540bf817d0a360c9c19783d32045040e05a901501ee0ac415a901d20460cbc081888682ff09748178243203e042c80b80b5202a03dc1c2817f035a0ad4811832f1df60b2c44341ad8486407c078825d205e17ec05a9015035214fc0859017015e008c0be92e5205245848138815036a05140d6417d84ba40bc2fd80b5202a06a429f80af02f90976121901f016a40540d4853f0216405c05780f7056e) (q (ReplayFast.packedGroup 6 0x406c1099021029a1b3202dc01500063de402d8e9a80d3004c811801501aa000c7bc806900d6406a034d02300063de4009901500d2000c7bc8009002640540d3801501aa182430540b5999e0052034c14d124100fe74d8014807b072473b4017820a004e00a80f1203e00f480d829f019e14d400b875d25724b0c0b0803f035a07fc009842e807f033c29a80170eba4ae40b0901f007a406c14f80031ef2005406a89a7205e4b0c0079029096a10ac00981fd064e185c810832910aa408a00bc0031ef2005406a800f002e04ec0a28a8100d9005e0018f79203e00f480d80cf0a6a005406a80c30182003c72e8e5b064e1bf405a902d0a8240ac220810300d201b480c803f002e073473b9024816b0a7c0018f79002a130474d8c71030e0f240038b790f7500f6067801501aa03040018f79001e03bc09d86fd06760d04810803d0eba47d4934403da03e03bc007813b0682033c37e85351cba396c01e85f30c0202d436c8541205900f63fb800f02760cec81083432046085c80c902b00063de401e82a1064e00540ac80f50eb240bc059812d1d3503be0a2801501aa000c7bc80ef0eba4e2433f40efa572033c09b8145203e14d4077902d02120a8c14e902f255a4072084d01f244600540628109204602d42f982170e96083c0859018816b130495c801500063de405a84308213130495c801501aa03140018f7903561ff40be810881df033c29a8015018a397472d85410a86074c74d8c71041e12d42f98430819f005406a80c100063de40078143027a0514067901b06920d04934875d03260054063821e819f003c0a1813d028a005406a80c700063de406781ad205210fc0d9806d0eba16f40c940cf80ba407c14f80031ef2003c0a1813d24ea005406a890d016b10fc74d40af81e2407a02ec0f10029016e01f84452201005e0018f79001e05140ac813b066a408200ac05b2052005400b902e802b000c7bc80cf002a406c14f8f4701dd016e067801520360a7c0018f791e8e3c7c057843f096a40bc48685f300b6407404382bd01a6017480a80b5024e020445090270c5e245a093c7fd264e4f44921875d1c920014036812703f902d60d381992045016e00a901b00063de4067829f096a3d1c21f890d0be63c7c81780af038a016c81182c302fe066480a8b1d010a022480b902707d6364c05a86350f82207c125817108cd0666161800f1cba396c0d081a9202e40b4042894d01a61a7c7e98721033206020bfc0152036071403f84b500063de421f80cf053e3d1c00787fd264e490c3ae8e490a6a01b40fe8145024e05fa02dc0152036071403f84b500063de421f80cf053e3d1c007805b0ffa4c9c921875d1c9214d403681fd028a0cbc0bfc13d2029016e25a80031ef210fc067801520360a7c7a3800f034e405402d81fd0f764b0c3ae913500da001c0a2813d0a6a2de202dc1a7202a005480d8327065205fa00ac0cf058e000c7bc805b058240bc00a8cd5205104b60018f79087e12e47a3818727a21d948d587d710b900560968015246a409a096c05b057e408c15c901d0536033c0018f79204a00fc21d8f4700063de4110821700d2408480c876507ba099c7a9405b80be079c81492f9204e00560f3902900be005481684c922a2407400b902f0c6e005c81784c9019e000c7bc8a8100b619fa00ac0031ef22a0425d808103ce40a40678f4700063de400b902f0546005439493d0802b000c7bc800f025a06ac0d49023202a005409d875d028a01b2102c26505ad079e06782c7042e40640018f79007a061c3b287d719aa40bc7a382050d2e07a40f3901c83d30a7486b41e780be033c16380031ef23a648a840cf819e407a07fc61d139d033e11e80ff0d56033c0018f7903d2409c10190250876033c07f86ab03d2409c101902507ce005c0f3902e84071134100c48d0a0107a607f8017205e0fac0b081e790364b120b0c003177503fe06780031ef240a4972843f01fe407404393c72036079c0b0417f8456408207fc17f204e40a411e80ff00063de492b941282ff40a40f4817e82c303fc0018f7905624fbc174805d046609d480a902120320cb40b0417f819e02249e3901b01fe05fc81782010d224072100c4b500063de421f92e517b107a60678089278e406c81481e78d4640bc0bfc2ad02fd033e07f80ce82ff000c7bc92e51dcd033e06880cf0196000c7bc8229043a406480d803d02fe40bc78787bb25864da43ae818720521e1c263902d204e42c46534187887e44020bfc0031ef200f4007801709a240a481692e5103210fc43f832702c103fe0018f79001e087480d82330452408480c803d02fe17ec2fe85f7205e005c3518b8720520994972843f096a061c0f49101205a1d743af92b925861fec3bc912703ce408c1868201099e409c04083eb229a1d0429e853f10fe1dd435c83270f7e03fc4ee8202840317ec81782b70be6397472d868f0c6a196c43d872104ee40720bfc71f0e36000c7bc8229203200f41199021043a406c10080d1096206b481492e502fe0ba41328297047617ec2fe85f7087e061c817910103d240b4267875d0ebe409c95c87fb0ef202041f5914d03ce1d0429e853f061a1dd435c87bf01fe080e7f7858308cd080610e901b040205fe351817e84030804814871f0e36000c7bc8229203200f410e901b0be6) (ReplayFast.packedGroup 6 0x137485290e5215a0efc0ba45fd9c5a2c045698ae906ca17f473d8af68bfb2fb42f945f78e7215c22f9cf33250916be1d8871f0b0327dc0da45759e560b222b8c571255e04440878bda8ae32a1c50d81191475153627b89ce8a87043c53f453d87760edc564451b95aa159456e45038232297a26ec4dd159a045450a44dd8232043c52944c5853e07044168100897f2cb459d44ad8776044a250c6e90dc6318223dcb9d0de6320a23ac5731bd9119e079868082030aac0804203898e080a232c07f2535118632a917a804f178c01341d98bc6076222ec4bb08c1012e23f804a888b12d496f403f875a00fa219c59520fd10c632f8b6a885f1c2c90c442d81ae487a206c15d23bd101e267869087db052c8ae43e98a6e455a1e5c65524dd0f2607492c6878f163c29943c3860e36821cac6e111790dc61d59088869f0c1479342fb8caa35a2156c4b91c21081617d89a483f73a844e941879f723e22098c0e5195d03f65ca906d17cd038e07284a08087068407e40078382023c961875d0f764da42fd84c3026247a4021907701c610d42168007030e11447f940438382023c961875d055a010c0c38ff3105a08d48e540e38382023c3dd93690bf604c48f48e490faa0ab40ee81fb06e247c424a834f239608e4070869d040a038a1b8c1c1011e1eec9b485fb072a1ecc1f594131fe60dc478543958382023c3dd93690bf601ec040800d12d641dc8f8881b0c26186421a86d123e604c48f4837980aa0fbc24a841886e3057486e9117008e03e43a2434f8bf63c3c961875d06e2001c0c3834e86e317ec78787bb26d220241a7c2351fe50806263820086931b2449b43458ae2110421e843920050d0e2c785cc867f17442aa833e8683198494e433f85b249c2198c2f306610cf609e8f5102850cee16c89e4866f487429643238cce362218ec6df1c9d0b66199883a85ab101428481111db10b2e4fb85010b990ae620a841b00aa49520ccc5d105de1c7c50181990572394c0f1852d1c1e14cc28383f90bca217c3aa86ef15fe0ec45b242b986ae0d9415c419985de1cf4087871f03320b241ab82b986b61c2437c8c32833317443f087e50f6217941fc8b671c9634842838198856f37ac0b78b12853b37b40b78b1484eb09d45e18c0106c22e7a13ac275185e0d9c63f427586b20d746aa4267a15642ea12ec07b01ae3d72125cd1302322ba2121c3dd245508f6328864b04570af4349422780fe49420c9c1931d5240ca112c25903b5087e0b783b7252233641c74219863a084e365870883ff19645eb41fd85e62202022c045080e1e4404841f783c607a643087dd03cf28642f341d39a22297c0e8c37912a107366ad8d6307fe36120e4c7011a6d06b6087811515ad06662e886ef0d71064e0458ea921fe09b4885417f818a06d20bec05512dd02c6406875f085602c40334171876e0f14678416187120b620acc4c708e5054607d8e82829b10147ec414986f6163c29686d70a2a145c682412f8c760f0c1c6412d8df608349498137104104a66078c22824b2e5c09241278ae637f2092c55b17e10436019825b04c20af4352410b8cb609541d482968213197c91341058e163902081c68713c103d617c8371064103be17c83711bc5033e17c83711c65030e1d681ef16a502ee333828f05321c7c1d48663095502e6044805f05823c3205ac089099a034a059c03108e5003e868800f016642740aa8faa8167053c0a58f92815f1b2436b834e80db1984333850080d71b848764069881a4912031c785023901760b3839280b7196c12a8650807f07dc191403d894e008e25680e90141005e1d5870d0dbe2e0200ac6671c29004e36a86c70699003e0a4815102b222c2005ca3f1b7e0efc1e28a50801303e4197845e80071a2c34984cf0ca10006000801501e2407c1509023053a4074151902f053e406c05c80031ef200243ae812f017640aa004c0151d36000c7bc80f1203e10fc000829f2036004c80a80d500da333c0a68af88003008c000400585f64622000c0170002016c3b287d70eba4ae49118013202a068480b800b000a406c02e901f002a003c74d8009067e0d1401e9019007e40740e8839b155a397c4c98603021900fe00a80d51cd207a431a86970d3a39b4817403d802a3a6c0099015018603040078e5d1cb600f481291552055002600a800100b61d749118013202a068480b800b000a406c02e901f018a0f6c80e867f0386310a000c00b000a406c000801501aa000c19b8f788003004c80a801501aa03140018f7900fe01f405980010012407480b806507361d7496e889b0251001600980031ef2211402e901f0016004c80a8015018a000c7bc803f000a068480b8e9b00b61d749618f1f205e215419383d713ba0f2a02dc0151d3603540018f7925ce01b2002c05d203e004c80a801501aa000c7bc87fd264e4b6c7c5875d1c920014036842703fd00fe0099015002a03540018f7900fe01f4059901d202e0494980400b802a02bc00a80d500063de400990152046069c00593271c921ff43ae805b20360cbc47a83c9007e018c0c3405b80063de43948013202a408c0d380031ef2005406a800b0ffa1d7496d814d2042084c05a90188017408c0099015002a030c0018f79001e01fc04080090016407481380692032072c8b2902500b61d7496e92c30202)))) (q (q (ReplayFast.packedGroup 6 0xafe87d8fc122723efc98042b3a2860e248d7429da29e4814872911d05163ff2146c1d10e3a05b2145c0df1051090e38e82c1056605b210dc2c302db1ab44e7416b81aa02e41d48121826e1bf40b281210a9602bc15f834882430f5c1118de4822f035405c81d1075202541d892a9075a39ec08b82430c021cb45d681191965045e09b81450a6a42b485290f10086498408b92b507ae434c14d82c301c22e1425c90f4822f051429a90e511c23e740b190dd1bca0f7410d90d28173035438f8095036617342da859b07520ec495481450a6a0eb413283d50172045c4a8815f02c639ec0b58121051642b47ce90a502da43c2145c73304872ebc56981191969048629a81210e660a041db824285032e8c564811918a5048685690e502420eec1db816f18cd05ae954816b01fa0a045618b8f184a308408c85f285030f14121d14f240a3ff488e816d80864984470416ba5523224565892d12622e94646811901a642b47ce90a521e2377414d816d02d63a3208bc3d50e3e17342cd92a9022e2c140b0d24d0e5a326a08bc11702c20edc39c914f02eb1ccc14e4161822e05846338ba3159205bc8a7818d023239ec71141618e5a0eec5638c6502de453a08bc117186604d63968c30822f39ec07e83c50e5a3a7c87240fd9a5e2f1c689824b0be502e61d883ad075209941ab895101fa02e408b816f026a2b0c55e835d15cd04d609a873906b22afa09acabb06ce2b1a08bc117026a2e341b38c18826b1ce41ac8bac822f301c5d2835d249902e61d483d507624aa48a783ad06ae25440ba4095822e02e41d483b101aa4aa48a18135026e05841ab828104860f748a78a7313760254719428185360a841eb914e848704dc87d83270a6a099412180ad01b241141459131071642b2121c2d3028a1f5497a8a7b2159068e030816482c30ea41d880d5255202e409a8375228d04d606a83a907624aa405c914307aa453c09a91470a6a05140af8163215a43ec7e084d3144e4af209ac3a907624aa48a1914f054205141d683570346254409a80fd04ce453c1d8826514e6496c8ac8cab21f642b42d48161065641141c5828b2261058603d80d905a61f5c779413587520ec4954914722861c7c38c871304ca3f0406e8135053605841469045161a1d943eb82d303470f741ea914e82c30a6c8a18fc101ba451c11c9131057e48ac1ee914e826b0ea41d892a922863f0406e914704ca04d41e9828b229e44c41508242826b4aa41e99143228e41147e0914f01b200e415083dd245902e606a814507620eb438f85c913ee0f4405c8135095204dc0af815d12a2058408b91dd23a647648e58fe7035644fc97c80fd04ce41c414d84dc82c303542e484a902be254409b80b9075a045c8ee82c72395045e06a871f0b9212a40af8951026e0ea408b89f705ba2c7427489ce826b03542e483a9026902e606a85c9075202e409ac9cd0a8d02e606a85c9028a170429a83b1075a099405c913f05020a2c09a81a302c20b4423283e123860f948864465a306440c1f2c583097a3ee402143e1828a14d40e186570f821d1c97a8c1700863ed489481630b0625442a480fd222d0b468de917f2246070c739804282c314d409b815f02ba254416891f1201246f48bf83dd01ba0582168c2a103460f9406e83e123f243cc8e1918307ba070c16843e180fa160c25e9006826b481c90191b7034a160c25e85ad10a61e0c97a846500863ff492d911c817303542e4816704ca02e42a39081028a05742d587271ff902e606a871f0b9227dc0b381450a6a0ec41d683a904ca02e406c83e112a2152409a853d0a0605741f285a123f239bc2c18121159d168607e85830e4e062c879453d8542010c5c28793097a1f5c8fc83dd05a5140e88b82c722510f968088ff3058f160c07e413581aa0f844a880d90542068c163871f0b920f444fb807d02ce051429a83ad075209942548135022e05742819235098e4be42d086fb0a7a0f942d783dd04ce03f492582d30faa1f4479f8747161a40442d49241085516be7f991e91cde3cc229ec3d10a7a4c4a2d0c3d10e321c4c2a286d70a32315c29ec24f051e143e0f581f10069140e8f892112012099c07e84dd8b5209721f0c0d50b9208560af85468173051429a80b902be058c00090371f0a010c930876309a502e684a83d112a2152483b826701fa0f743958583212e423493380b920ca085482c41218a7a0484574417584ce1cb42d04121878a2b0a06ace7b07520ec40ad83a9076216bc95485b5075a05d40908265247606d406a80eb01ca03c42d5850f07c20eec26e810f0a0513765dc8a2d16ea2ed21f0c3e109ba28aa287d0ad21a643c47ce800103460a8401c852521de17f425a850e8bfb11f42428f0521d51496240852487c3043c0888ba6835b144c725417587520ec4954817502420eb40bf81b507ae039407883e11936296408781ac8a4b12cc287418d831a1e943d187df24fe41cc18a43e182fe0f5c95483e11a5e29bc0b7810f21590f8673d8543035b16ac1f090d282eb04841d683a917d228f45d78b751cf62f72090c3b1075a3ba41d883a90242056e95981b482430ea41d892a9075a17f471685350c0606b45678acb159a13740ba83650a161494090815a8c071c7c70746018e5a2b420d6c73315b62b5c76381ad12a20d5c2f941759596) (q (ReplayFast.packedGroup 6 0x21c4d6429da51e1c12146c6df10ed0a2e028841c8503232c00042778c62273a0e9c17f154d074607d818b127906660a591f283230eb40f78324800f47ec8b791f3000e46520bac36f1cc105ae2028edf1bd1058625585ed094d057e04f8667095d04d606a85d116f903562e88ecc80bf0ec402f815f02d605d44e3805f02be05d40b5813507521c7c0cc8cc91bb205bc06a83650ab62a6c94a8dad179204640b087ef0fe620e43d387eb0a4e064465f83f90906022c22b8c111b2105860b784ad1bf9035638f816101aa37620ccc73f02d5063606c847082eb017c1d888c7037105ae09a817502be017c1d8871f02d6348c56e8d391a66383c684850b023206343138d30831b17443188ce708020b64293416b876204d40ba815f0e3e05ac6968adb1a4e383c683818d1a4a06643188ce48333174408c856508020b64294418d82d6057c3138d2c82d705ac39d871f031a383c3168d0e831b04d40af83b10752099439d818d03322b9c3168ae483331cec08c9285107e1ea4948924d0c5a325a0c6c73b026a017c1d883a90aca06344a8835703320354642862b192d066628d862b15c9063609a815f00be0ec4132924d15ce05bc0c68f8d10a21ea44dc413580be0eb409a89d9075a04d402f89e2826b18b409a418d98d235620bac61d02d7017c6f841619c1e36b20afc05f1be902ee05d86ac826f3024651413580be0eb44a340cd8fde10047d040af803248f204ac0db0a49017e1d883ad00be025405787390199045e2678472819b39ec6d787331b86046458a40af815e017c06683b705e602541d883ad022e33dc1ac83150fb61fa40ba838e822f1ce402f40cd875202540af40af80be02bc04a87330e72320a04ac0af07620eb41d4818d012a306c4a8835718ce2b245d1816f0aea39ec1404095831a25441ab805f012a0ec41d6871f019a0e0430e862d0c4e04d42cd8117026e28745898b0f16120664318856d15dd04de1db813705921f6c3f4838f0e7a0ada09bce7b0a85045e51e8ac117d2087c0888160819b063402f83a90c5a074a05cc7330e722832057c1170c32045c0b586fd00be0ec41d6871f0e321c4c38e80af026e16042da85411cf609dc06284fb05ca1ab4066869501722544315862106ae0cd436c86430bba0ae41a287331ace2bbc5e780d51ae902e638f83b1015e04dc04a8581075a39ec0b5805f0e66074405c4277876202bc09b81b482c339ec0b041d1875a0ec409b8e7b0e3e16042cd81d102d5086e7ca814f213d07460e8821a815f045c37e85470a961724057424381060a3a057c6d707521c7410a8355044202ba10ac3d7056a3afa0e8ca7f17da058610a8bdc822f045c0e889ce822f045c4e740b98b362dec05c8a1d15ee15bc58a40b981722a645448161147902e605c856f1bda035460240b997ba02e46d5421b80be0ec41d685f6822f0ec438f83ad026a166c0b5805f031a1cf455882b71626300c08b8dea842b36ac57b816f022d05ae1d4871f012a05ac0e88e0f00be0854315873314b232d42b68ca2842b0ea402f818d03a71cf466e418d8e66017a0b5c3a902bf2c1402f40cd87624a9202fce7b07621c7c02f80cd026b25442a3815f0b010336726805f0e3e0ec42c088c7019903560b790f924fa26e2066c3a9075a0ec404a805f01aa09940b58547026a4aa409b89cd019a15ac6428bb1183a05c40b78119215105ae02f816a82db1a242ed40cd819a35620b5c71f0a9a173206ac71f0b9a160406a8d2d0ad6153467240d5842a254202fc09507620eb41d482650b36017c06a8a631a5e341c2b7856d1a5a33943158d2a81ab03546448bb515ae297c0b78e4d022f043c4a883570319035606a8a170ada3b1c3188ad481ab035408b8a510ade15b49268c850c561cbc64b41178a1605bc2c3884b10a21f7c3d481170e5a15c4948411792a20d5c87c8a2d0ada2ec4315872f178503562858a6f17da326c5e3856f02de35642c389511392212a02fc09500be03540e881171a2635642b5854d19e1045e06a81d11bf203540e881170a16393208bc0d503a2393408b80d503a2017c2cd83b1075a3b1c39689cf02de3a7c27b84f10b0e33bc680884b07fa279a09acae70ad62b5208bc0d503a204d206ac3a90b360ec41d680d5118e045a0b0c16f0a163e8c16440fd82de142c07e4117876204d47638997022e37e209ac2650e5a493208bc50b02de161c42887f5263e04d202fc59b07620eb41d4805f022e035606a835712a2099a08bc05f07620eb4132872d118e033207ed163071d03369268ae7178a34b46888c3102de26e466c931e80bf0ea42cd83b1075a09940e8805f06ae033439680d595d2326c5e38d2f049602e2066d24d15ce2f146968e9f017305bc0c6405f83a20ea402f81b30b6a033409b81d10e3a082c16e821b069502561d4826501aa02e40e8805f012a05841d483b101aa02e40e8805f012a05141d6929502d60d5c07e872d03a62f146968e9f0be50336069893f12f5017e09b86fd00be03342a583d70dae38a204ac0d50e3e02542e685b5036602e40e8811701a61ccc39c8a10822f02e406a809503a21c7408b8277057a05b208bc0d5012a02e40e8811707520ec40b5824305160b7c4e7428b8536032438f8163255204dc19381b3028a0a342ff829d07720acc15f8389219244347ee828b2381) (ReplayFast.packedGroup 6 0x223c3de873507161c043798e4d0a1218bc6a48a6b0bae12b40fe8c970f2200143f481f51a811e461d783a715951bce39a86f10a121bcc31787968de7299c7aa8a2c8de318bc68746818dc21bca1c5c70107220e2c3b9872d0e720d8c537438b871618fe38085ad8c4a273a1c5c7730fb61d64382888f10c2210c2d6838b02e21b3435883f90fb61d64382888f10da218439a873918f618fc6a4853d105918fe31f84271a3918fe29e8427168233d421884dd08ae1a04645438b8eb21c1444788610e720e2c1fc86b119d2345c2138d3c87171d6438285ad0b1e223c3ee87390c7e174c1c588390de22efc570882914cd1bc63788427176118fe69e883d17790e2e3ac87050b5a163c44787dd0e721c042e9838b03b21a3431f8bbf1e9e2d1a31fc88f0fda1bc421387908717218446181dd0ba621b431f838a8b5b1cdc39c87010b5a34542138d32908718bc419483d8bae1bc241cca61176e20a456c48378bee094478d482f85220a643a591ac8de322345f586f0905b33f426e84311926413a29ec66103de0b8c1d682990dbe163c18e8b3307aa02fc29e8d7e872b1b6c1ca45f18b3217c223dc6e708f520a61ad8ea28ab713c42ad482181e62ce21f2c07d07c910ce28a843290370a7c41643c380560f0a0a8c15502a1199607286648f1f1e3c63b48199ec63dd2324cf630c9120566868f3b14d1204e39c87351a8207dc32e463f895218fc5b1480f87f617542f248098c32273a3f4c5d30fd11fde39b8d348fd3142489590008f9b15dc3e647e18cc20c723efd20b23ae1a7490747db8c3220ca3e8c6d70a2e145430483208b5f16bc0b847bb88020ffc65245af8e021ce43968e4d0d9a1dcc5378d030ad61ba41b185ae87171cb43dd838b0e0205c439c86cd0722340c53785d30f5e3b323ddc72d0f751f362af8a608f7705c42bb855f15291ebe1b189ca8f5713dc2e685750b7d0dae1b5836106c629aa1b5cc2f06d6292a1e8c0c907a119161bd86448f5317dc45a47a783fa223a3d2cd1715ea342a3cbc79717851e8e4ff8cc113e91e5e3cb8d1c8f430a1472c479d86f615722aac5550a12415a15bc2b71b4a15bc548466f8cde380a3cdcaa314920efc53247939656304a3c8cbc1176e2ea458c8f9117251d6637287588f1f1e3c1ae8361177d1e3e615836717351e2e6198d2119360cc453747879eb22d3a3bdcc9f03e61dea3c1c6d705fe16223bdc3af0c891de600f80a08eeb1ce445247738e721dbe3968c328eb31b9c3748c5a8e8f02343a347578232248a146c667051914f629e860d27e202fa3a7c36106c629923a3c11100011d063998d6e8e7f1ccc6a0472986ba0d845de46fb8e72325a379c3af143d1bbe39c87af18151b462c784d10b9913d65ee83671a25139627a84e501a51a463488a8d1b451b3639c899489bb1c3426e46b9a4ee3ac2307c2e30c1d1a7e22d8cf4894f165429685950bee104c299417d894e05f4255412d86ea04b21b4d3391b8d0a4e1498a6b06d22f0a149c36b05251a462b1855515050c1618290ce8d1f2fdc1b38d44869f0d3c62540f583e603d2346d04b02e31cb439c8cf080d716440354137826e307409b8171190904de09b83b7181230fa344c2ed1ca5063e0c7858a8d0f17dc2964681848227f22bac0c7036912a61d8857481db03b403b40b9817212a233fc0b922f90ace05c82b2894302e4250438981720e22287c0b90a1d119e05c84668cef02e433b41498172052205ac0b90169040e05c81028cfb02e48b240bd817202f2331c0b9109d195e05c92668c9302e47bb46458172468231dc0b921c50dc605c83708c4702e47eb4617817239f2309c0b91ac1182e05c908e8c1302e4835460781723bfa302c0b927dd116605c84588c0702e474446018172363a2ffc0b9196d17f605c8d7a8bf302e44a040d38172034a01ac0b9006917de05c922089bb1b8426e45f384521ab2035c66700d517c619181ff004d17b637083af0209176e0ee8df28b5f28dc43245ad9aae1ce439b8ce68b4305842d080a08b531644278865f1c3a233c072885702c2168600f8b608b0f05bc5758de1071d160602a88568aeb199c04f82968ae3359448f8d788acb02e42fc455b8cbe493a2a6c56f022205aa19dc4010ba20cea2a4c6d71169150e25a842a8a831b5c298452987620a421aac355223d14961d8809f0cce0a6228dc53f221d02b605680668667174419944d38a76465205cc51b0172134a28dc62d09a61ccc269873d1411134e29289710a361874294896912a6134c4a8842712b514a6294863112ed14f6330806a8a4b1494294c72d12f91496316897689a7134c4be451b8e6a25da281c3552239134e397897106ae134c315909089bb0e9c08444d38e5a25da0ebc64b0ca20af40eb44ad82222bd2254c941016a192a250c08501a51196232907501c241a2232c0d901b64722204c40b1a3e154c688400d989200347af43e580f6020482143e192ea22da1e9cd430e7a38221e8c5f107ad0b6607c82d887730ea41ce438b8dce12821c4cfb716dd0d5629f853b240d0d2629080490811074606c804103a10cd639c873519fd0b963968e9e85bb34743998dd485b3069c4d0416d82da08f2169c05b099e334a168c4fb0d590b1e0e282a5048d0afe1d48255106d051e0a3825c856f15545424101834e0cbc41e81008567))) (q (ReplayFast.packedGroup 6 0x432192c1fb0a61000e20c921b0c46177400142059c7a10e421e91fe83df01bc11c40a9815208140548e7f0dc20c941ea83e303de042446680bf0ef60fbc2aa43e3864a18bc0548e7f0b261b84192810500d2254461c83d5035e07bc32f8109119a13c405f86bd0ef611a47858cac83df39fc24480a9063e07cc0f7859305fe0f8a244cc9f015111b66908d451a260cec6a6432584ee0c94109831e864b03fc31981f506490f8e5ab89a2847b03441ec410d821a11b2001c23d01a2000a1e2c0c5018e1a4a1dbc5dd05f504a665e8129078a303c645437f9a961ccc70c41918e5a3fd2054c55d015103f63a08ce2815302a40c880fc843308642c48db281530dfc316862506fe39fc1ea80fd0cde1b8405488cd021213c4244865f0c8a02fc0348469195a30e496886bc81530dfc31780a905b71b345a440a98d1a03f473f8549082a0dfc31b866f01521a5c1ea8145076e0c94726840120fa4784117821704523fdc8cd91d100720f8c16d43b78d1a1e4c1dd874f076e100482f8df88c6f18641bf408d987a3b1c3998b4d011a3402244c5490cde1e9424483250c8a07b42ee86368e7f1cfc70587798e7a351239fc72f0e7d0dfe07e89cf0e121b2c1bf474f987215ac1ddce231ada0eec1df8c0c8cdf07cc19246378cb22c9c3bc864a8b130ff42008d9684330ffc2008d8681fb03f40fec63106c507ee36986530bed03f640a855d01f904fe3978c2e81fb03f40f781fb043103f618f86cb0e120c7c19281f305fe1b2c36b81f503da1d3c0fe879700d2162409f8c39001e03f20fec325063e1d3c0fa868d07aa04fc007800b03fa29dc90091e50cde085c2008729148904fe17f81fd027d17d690191b70c6e48222f2c70b0be90ede2e885e501aa10043dd8c41076e33ca10cc219139d1d3e73f85498a920c7a0fdc1ef0c3207ea337caa10e9e292217dc65505f6192a12dc43b1ff9000e12d80028b0f37b464185871b850b566eb8d9f1c1a370c16a8b1481fb286c3f18a97149a2a1c07e8a568b0f2c542c38cde8b3b08bc22a45738ca60e22236c46d164d11d6336866e824f15cc09384750b3a375a416c59d1b150cbe88a91e3065e464a2b4d28b0ad21d0a3f4c82d08761fa2416d1ff087e3fda247c48f16b615b451248298062106a40ac9590649187e30f8a9e8fd310dc7fd47918f223f323f1ca93152e169455947a5811211b43224797882a106c1f786590d4a177432882bd0aba096a3c8c43f2325000e001864c8ef30af412d476f8c9a193c044856485b70a7c16d476ba2b6415413591848e531ca43b59137222d1dae196832922391ca672a919c85b7037416d938d00c91bc68fb91ef0c6e46ca34fc1c110364b5a31cc72f190516a62d491e88c3f1cbc55146018e5e293a2d4c43b1fe516162008fd113c9155670e93170861122e27584548817218443686b11f5e18e2034c0690ee50a5e2ca86df064501a65ff873900d107660438083052d053632f858480d3122c0ec8069029a102c3b78df50aaa20cc2d0c5910dc2197c2788e1d0b520f540d987210b6a233c3bc8dc68aab05346fa840b09ba20ca245c1d90322102e41986250916053432f81d90aaa102c2c2c59109e238740d985a1119d155624581d9035e102a245c62500d2017c0a6865f03b21c042458df509e238740d985b50c021ab4159829103ba1cb43668daf04ce3ada0a6c7390299122e3308087010616120a6c701139e07646fa85550c4a06bc39687011c9a35146058d031bf23c74202850b08b6217c433814d24fe1f0c2458d768b0b28bc14a45559bea39ec034447987aa02fa205c7010e6e11e44a38b45024a2e0a034c73900d106461bd819086bb19dc3564069906618943668701139e1cb40348d210b8a0e2a034cf3706ba37d437481d90b1e14b4299850707f201a420582f30f22259c0a4440b86ae1dac498814880d31b34374858f0a661cb41fc87010d62217c3d8927f112a1c145a889cf00d2163c29685071e5e166c6fc840b0d3e1612205cdf91152340a1aec7010f2e102c1ae872910de2edc2e28bb10c5e187a205c7970ede102c5de8adf1a161fa408c87e30f961e92205c7970dd21c042aa840b02e21c144478ecb1c9915563cb87350e0236bc2e986f10aaa18bc68e47e9977a2b7c74e8d0a8f2f37d42c786e90e0222d4299850707f21e5c3c886cc8f2f0bb46d747918ba64b8a3c1c5c51a291dbe0ec8759835e37d22e2c55f0b891bce38090b68c3f1cd413a41d9a0ba07642bb84ad908605c21b1c62f139d076639c876f17fe1c044e7862510661b340ec87390dd20d8c382888f10c224941c5c62f02e10dae3968d0283b33cdc39c81d906c70d8c92f41d983b226543748705111e218435883f9035a37d20fec6cb0f0507ee1718661105d07661b58c2d06d607ec0ec836b0e721f6c6a384270c5233aa0fdc7391a3507663ed875906d6187c1c581fb1b7a1ce430f8705111e1ef46a38a691a3634fc2e884ad0a122b8c0fe81d91929187e1b0836314d107ee0fd81ef0fb61d641b5838b0e0a1ce444787591a1a351c68d8d3f0ba214240fe8005192907ee1b5838b185a2f040fd86e905da1c14447873910290dae39c836a8baf08441d2436b8e5a34841b5838b0e02273c72685090c4a05c426b86cc86d71dcc39a85d70c5e0daa2ebc61f0e5a34847788705111a) (q (ReplayFast.packedGroup 6 0x20cc009834b05c20014066812f0273085c09c412f85c207cc0f68005019a0cc400982e1000a1c04419862f0dc207cc17c870b07c615546f84013825e20cc32a870b000a03340098e6103a60e9c18e81b883a70b840f681f300260014066883310860c841794013819a1574009413983e607b438582f90dc21bf42b98351069a177409c83d10c11004e17082fd025e001441981ed0c5e07cc118822f058220cc0668e610caa074c3268e6102b6004a179d28d0e3e0c92097c0cd0e020bcc0978df085e70bcc00282e110660334380833b069713746f8433b83e607b417fc2171d9e1954946871f043e0434099830521820d2c3638da71cbe040c32642f3800a0bfc17081f303da0334179833183f60742190c4192436188c1db42ff81de033c105879d07ad0b0635082c0846308c420e867d076d0bf610b82e085e720cc170862f03ba2d5439687010d9a1ce46fc8e4d1faa340a170c00505ab03346f942c1868a05c2120c4f11be1087e01680890182431c0b084ed083504362b2810d006907468b4928c830729bc2b78d12825f15240a4871d010e022450388b482231cd437d40cd86de001616a8625019a0014054837d18721ce40548005019a0df461c872d1866001464d82c1019a12fc16a82e101520df461c86190f2617447be837b06ae34bc61c800b0222393473d81d102521c1428687a6822315bc2858f68819b0b8400283d505aa02a41bd837d019a04bc08886610a7a18bc0c1873305fa35ac6e14111825e033416a82e1000a0f54054837d0482337c7068b8b0222164c0c185ed0cbe0cec70f8d9f0fe21efc4b08dec822302a41bd837d15662c54641800519be0d5c6fc821f02de04441c78e4d0fde39ec3f383311bad060e0c1868084831ccc066412f8e720336170800505aa02a41bd837d05fe29b46a18c3119320bcc097860d0a7a18bc11d8d2d1a221a341c6856d019904be17082d5025e1c2c32a8681064104be054837d05fe350c5a68c31000a32641798d5905aa35442e98241025e19d430c8d4a86430bfc054837d15ce350c0028c9918620dec53682d505c218646a585d11bf20bcc6ac86ed06ae05bc1c787ef0fce2004198850b1a3e0c6e73d8e4c85ff0b8400282d501520dec1be835700d21c2c32a86810e5a35146198ae9193618646a682ff0fde0e3c0b78df885ff30cc3748a6f11221ffc3f3870519521e2c2b783f9035b06b472642fd8b0e2aca168cf0905a10016054822d00090b86054837d1be10b56054837d139d0b0664d82f318650ade2028ccb1bd1075e7ef8e4483a330e400585630251073e15b8a2081ff2acc16a8b8a815303fc31780ff0c4a02a407f81cf09121c7438f83af075a123c0eb92d100de01cc0e8820589e2493c718816083a3123c20a81d7046a08bc0e780a9075a0ebc96880ff0c5a08141d382fd028a0f54185832105fe06140e8868d04320b0439c840885830f542d58ec683af03fc0e784890c5a11b4054871f074e0ebc1d6848f05fa1a341ea871d0a8213c40eb858905c21ab4784816117560fbc34a841b058207cc58d42e1815203fc244871f075e0eb42a084f10e3a0b841738161016a17320ebc3ad074e1c4c38e86e10fd2075c0f9831b07c5150605483a707aa03fc247862d05fa1502102c0a9075e0e9c1ea83ad0e3a03fc0e784890b02123c31682fd0a8208bc20a868d07aa081419086d70d9629cc2a241d1a0fa45cc8e8914b21c209b40e845818b4223342bbc4f11c3a06cc2da835d82060d722a0c68d082a096a17ec68d077630e43a784bf0e5a10043b987390c321ba464d879305e617443bb850b1bf1075e37083210dae1b2c36a82fd05fe04345ac81d7006a11ac037867704721d2c831820e891f073c07f848f0c5a14c66f888cd0291123e07f862501521c7c29980af0a61073e07f862f01fe18b40e780ff0c4a150424780a9075a0ebc38e8df109e215dc96880511c6249522bbc0ff0c4a15046f884f1119a02a41d6846d039e123c1d7871d02fe15d42c0925507de106c00e81f3041e19dc11c41cf81fe18b424780ff0c4a1504209843308da02a438f87130e3a1b846f88e7b119a13c437f87d10c261b6419081cf0bc217cc32188590955150607f862f091e03fc054871f0c4a02bc20a85318fa214b2247c0ff0c5e03fc312862d0a8211b407f80a9074e0f541d683af0d1a37c4298848f09e20812247c68d0a6216bc968868d07aa08bc11a8577240241f48b991d104da123a2d7c68d0a620f5412d458989e21fa22bbc68d0b5e0862298c3bb097e1004298454181521c7c29945318f2630e400584bf19523df42bb87af0ee512266fd80fe88db186407f427780a201da07fc27701fd11a6234853103da07cc0fd433b80d22e2c0348e1f19be35647c88c8281ff03fc16ec52304271cbc39e8cf081ff03fc05483a707aa0eb410981ed03ea07cc23685410d16098431989510676122420d83ef13ae0b742fa448981520e9c07f821303ea11b4319895106760f54244454188da02a4109831b03e607d407f83a707aa0eb438986e107c6273c4a8833b091308bc12dc4890872096a1f1c96f07c61052236c21303ea03fc4d586331d4e22d2109c213139d0b7616e873d0e5e11b216ec2dd0aa6280a244cff708824802109c21306410cee25f879307760cec09444698a820c821f1c41b0d8e) (ReplayFast.packedGroup 6 0x1bcc39688f7026a07743808773139e0bb472982738c32353212dc88b234908961838224826b18fc36682730e5a04d412d82c7252a1c044e7862f0e02273c39c82c084b71ce4396825b0e021c0c40480030e020b3e7268d4d0ba207b40b542c78e5a096c380800316f50a4e202852684b709cc001825b0e021cb40e786df1b6a1ce44e78df11816163c5998b4f0dde0a4c7a48fe310ce08ec3e188b51e4a1b4c6fc845711ba116c1c842938e020ffc1b18170839f1cb439c81ce84b71ce412d8db505261c0439689cf1be218bc0b886191cf60ada149c7390e5a326c5748d131aa63c7475290f884b71ce4385825b0cb60a4c3968701139e37c418e862f00be0b0630c8171056f2e4469042938e5a073e3808d13139e073c317856b02e1096e39683b305260adc3808bc705de202412d42b78e161cdc0888c8f0caa0c72149c72d178e2d3c68981ed080a3e6209acdf5026a20ca12fca35176e0d845c941358e02000c85b825f026909ce3968f6484bf186439680690c1e000c125425b9a9a4b645a7424b8e021ce43b98daf1a9a085c5a741358e5a3d9431781710c32000c6da8f7d04b61ce41778d4d01aa04d443485070fca0b2445a824a84b71c045828c9a848b000c6da42258bbe0892118c53508f500260238008843f10ec7ab41378ad604da10bc1e30d11016e02d82d308e508167528f4883f71cd439c851d24e234720fac00303a107ce286912c83db092c5e341d58e6a0a4a0e8c7011d5d073e3808daf1c9a04dc605418786ea41bc11190d482fb165c00d8e9282eb059c7cf413782321abc6438704825304a409b84270f25040e0d9810282bf050c0b241398382206c047412f8ad610a2086c1a9030d039e36c81db0bed033e4ee82cf058d030e3d6873d039d02a602987a0811b1cd466b403d8fd64892002c59902bd000e001861d1012000e0028ed5139e000c1a5808d00061b8400280c305f2273c05480cf01ce189417081ed03e600f400282f906de0c7a01ec65f0e261c7c35c821f0079039e00280cf06de04e46f940cf819e02a400189cf000a030c1b7928d1be618940f98df10e3e197c07340cf8e1602a400189cf000a0be41b780c30dc237cc31281ed03e618bc1f182ff0aaa06e2054c0a9000a0dbc09740a9939e000c298800505c2033c1b7928d042e000c0f680a90866178438982f90dc20d3c36481d0819f00141b78df303da07cc19840cda0a6360a054c1f5082100f638f871d071200d408683f707e600f2001c003011b03340ba80a88007000c066855c8027133433b4003800618c41b18003819a000c4a880cd0152030c6f98003251a1c7406781590026273c09c808c82b3189c2d6412f8a260742067c003019a07540c18003819a02a41b98003019a02a40618df303ea4a3438e8013139e033c317808d9fc23d0c20a80ff1be2023448993bb099e17ca07fc2190ae102361c88df91d86116c841808d2371033e06680a90006004c0618205025d02ce3508344800707ec3178013019a02a406182f9251a37cc0f980b30006033c48e8f4301fe0564363856502664334182415983f603340548df303da4a3438e870b05f2030c37082fb02fa0fd423981590d0a17ca0bec0cd0152030c6f98013019e000c7a182f9251a07cc05980ff0d9205f4954824482fb033405480c31be607b40fd82fb0ca6004c067800305f24a340f980b30e3e182423782fb08ae08c47a180ff045e05942df83471be2173426a837f1d86412c12d887504e503fe0be873301fd07ee06680a905f24a346f981f3139e02ce38e86f9042e0d3412f83d701a20b0c3b780b30c9d000e00180cd015237cc0f681f30c6207ec45a8df084e727ac7064003819a02a406180cf251a37cc38e871f03da07cc23483210005081650088d7129623f44cd894513b505f60be8a6c83a71014676417d969a2b9c68087471a2105262e8850b056d03d6326864f0bba11ca009c01301860012009c63f0025033e0fa82d48197425c8388f8521263c7c82c4023850242ba009c8330c3203342ae8013000a0be406680cf01ea008c0a4802b005a032c2f083690f8d052621981d28047001407a80cf002620cc06681490dfa197c17c84f100462dcc34085f325324d42011c8cd0b22197c31780228293001407a8833019e197c17c80cd0e0205247678b730c5e260c1178568829303d441980cf0cbe004c00280cd0c5e05f40a4802282fb1c7c94640238dfa0be4370928d1be6074c0be871303e63bb41f8802282fb1bf417c86e1251a074c3898eed02f9074e370928d1be61c4c35c86088293006410f40f59066033c00280cd01ea398432f80131bea23340a481d3036904be3e881d081eb20cc067865f0026001407a812f03a605d40da412f9086004c09740f59066033c32f8013000a3b3c07a8df50b22039e31780e7040a074e17382d081cf028407382d0825f1c0439b8739131e26bc590878302e1033e38080cf025e060e73d8df0825f004c00280cd019e39844198701025e37c4366872d0e721bbc2c787ab0f0e429c6818b4f19e23b3443487cf0bb609ca097c0cf0e0237c44f68148819f00140ba80ce81df1cb439c8182819f00140978013019e1c0476386cd0e5a1ce472690a71a06153453740cf81de432c067412f80261c0442181710d9a1cb439c8e4d0722171469040138e02))))) (q (q (q (ReplayFast.packedGroup 6 0x46520e5c5ef03950cfe072905486773f3401c80f3232612dc4c8831781e6464c8ca844901d63f3214ac1cb2309067e1cd918480bb067c11d805c849b093414a41498fa606bc78540b3800602cc1c581488167173431785931c3a052409a8343016617bc20a40b39c3a17342c98149026a08bc05942cf817221ba0a4c62d0292077431785cd0b260d0c70e82cf0bc603fc6d7831713362bc46c68d870a1604642938f6d107e36743f2810314620c6218bcdaf0686387431782cf0bc603fc0a481dd0b9a164c18b8def1d8d0cd6563811918a10c5e19a831705261acc77285e8862f359419d88690fca0c6418b80b905da314219dc24901aa36ec3418db6866b20ec41f87b10fca377a167cdaf068605240ee862f0b9a164c70e862501fe2c1c6ed8db30a160464293883f0fca0c6418b80b905da31ba0c8c2cf0a05052631286a30c5e38741a184150b9a164c38f871b0c5a186407f8149066a0cec8bc83450fa60a64843819121d50cd63168619029203fc20a80b323aa45dc3e9823705324214874833523cd0cee70e83430b9a164c317862d0c3210f40a4433584da0c4458f4149979a35e46ae8aed1aca35cc6be811902910cc651c835914d5097e05c825f17c6317c1ac8d1e864b19842944023800636ba000c001004506460c88b1e8643020425d9326863f0a7c7cb431d81060224255430d817230da183c0b90f1d072e0e5800303f10bf60f182fc858f13c42c8865f058e1ab217fc1e3162d0bf60018ba085f712cc23f85b285f34b7495c853f098229046fb42f39b32311c1df8cfa85cf477416ac53b0a6e4442169c3c503790b4654a872f15210b3e29b835485831ccc5b242b78a763eca10dcce1043605540a58fac8503006c414425b900e16a2125d1cb22de089e14f82268483132c349422790363e5a038c6df00e21a1c104852d02431b24090420da5824ad414a41c5838a0a94113420b9a861ccc3478e0c81730834312820b01721b32105c20b0c4a08361ab8f41139d082e05c820b0c5a2d22105c0b906ae3d041e941fb89ca12aa0f8c72d0d1d07563388e068367188c255419196b6046455b41878e663732000c001050209b4861412d881e49ca090c6d30dae0d3a05cc0b90df2274205cc12d017206444e786190c5e000c0c38b7b024222642008daf0e6632a453688670ada26120c8cdf11cf602e40968809000606440c389cf0c5e109c44c419197c62a4c1b28d1e830f2aa46a5836517f504865438d1106ca2f6a05cc0b9025a3d4448e40b99ea20d8c0908187017104860908f5106c5048605c8357024102e60968f51209604b405c81b303e23d44001840106fe36bc0e881910ba20c342a98fc2836718640ea419183a206cc2c2819083e33d4472641ef8a12154c26b41d1a542347a0d9cd830b0a375a0b8cf7f1bc905866cf84051b8502e60e8835703aa06bc05c84a7003a05f40b08171116902e61ab81d103aa18bc2c792950172198417181ef0366082c0f841ef89d21b4435641b385c618bc2f188b50a2e07ba05cc1d103aa04b41ab80b9041a082c7a88223043a06ca0f8c5bf13ee034a0d9c58f116a14cc0b285070da60fe40d98b1d1d860dfc6fc8ca909d2118442f85cd072249fc45940b98bc63d44001858f116a14cc28386d30a2a374c1fc825b083201bc11c8b1b0d561aa417386190b9a166c05c8ec306fe0e446fc875b195107be2c788b50a66145428781ef083107567a889ce82e307ac104883702e103360668e1883a33d446f8417184123c6c9608dd2825b27b400181d100061c0c0ea81711bea4a540d7812d0e02273c120824b029905f618182091c6505c6001870303e205f40ea8df5056e05c403a862f09160fe40fd42b7859e1f6c39c872d08020b0415b42cf8e5a07c427a429d8dc63b5a0f8c17d03aa1c046fa81af139e058632f859509e238740d9931702c105f600181f103aa1c0c0be862f0a3a0cd420281fa82fb07c40b887db0e720a74396870102fa3934160c33f1a4107ee4e0865d03f632847a441f18006210c0ea8df5035e04d42c785e304b614ca0bec72d056d026e04d817c83ab07c46fa81d503ea0b8c330805f036606bc160813505220b841598e1c858308bc86a41d58bc61c04421863303e2000c09681d4856f2ff41b38d4c853b10041ff8cf284870064016841b218d0906380872d0e720b3c68141f18fb6210c15b40ef810e090a02cc09b03e201c42078058802b20cc380824101de20cc0e7806905c614947608659002a191c2f940ef906603bc2788df481df20cc6fa80690cb21c2c0e780ef063a06c416a40ef80060bcc38081cf00d237d41c180ef0cb20a7479e905a853b01a4380883300060bcc1c1862f02e20f5416886970c6a1c1444782d30fda1ef40fb82c1164a0a7444f91e303c2216c21f91c7046a3faa179cdf5035e073a177c05108350b5632c819b1d560224235835c834b069487b81a9229106960d081a522310b06598812f1669096612c8370839f073c396828d8e02000c133424b8cb215da0e7c00310661c046f8824b058201a438582d5039e0a3402f862f056f05c43968739056d0b862788eac85ab13c432c86831d590b4e44787bd05a627cc0978dca85a72fa43998bb884b3096432442d18dd21dca125c72d0c32092a163c66b08150b0600182c0825f100409742c18e72) (q (ReplayFast.packedGroup 6 0x166c85c87d3092a125c8c792450a42173457940ab801a415422b80d72326036c8ca85c3096e06243e9847d092a463c22180ab09b620c479f83e88157035c8c99195001a41540c4845701b61f4c24a918f088642e4024847d25a2170c25b816700e202ac070918b228a09e455a9107230a456c29c81c3021a14140c740db9f9a037c02240d7801a41540ca913e801b465485c80db1f9a035c0069133031605440089235231d003606d8fcd00e24654220842d0ec61dfc22b8203232e42e40069235274a463c29a85212599003622b80db0406465c7e691950882133406b9193002206248a285bb001a441a06dd19504d2463c91a9193087a036a134d195052a0b5c883853b217201c421c825d04d2036c8cb8f130ea6130c350919885af465485c80710072057403b801b00a204f48c7852f14e10a5621a845301b509a629092cf102109761f6926307d1036e8ca90b900e2464c00880db0312062c8999145220e003438891970b860972006c53b096a42e403880391dee170412e9197016a06042e392a9053600c4006918716c2069c2f283972319097629d84b503520be41ae88410e5a15fa101cfcd01ae011208ecfcd01fb08d48c54045a32a464485c8fcd007601c402291930892170c25b806709c21d7495c8203023a03f2101d191099e1a648cc411da32a01148c985c31f9a112425b8071217200ec03387670f32136c23e8f04808b465485c8fcd007601c401c84c7008a047427f843500ce1d7495c844d01fa465208ed0b9007601c401c847d0922123482a918f088e2da419d4045a32a42e47e6803b00e201943ae92b9008a03f61f4918e808b011401c820280c726fc03340459f9a01148ad807100721a5c35584f10d42462c8cc80dd0546305c3b287d726660b5c82a82651c410116226803900ae17bc03184e909e2011420a80af11161a1a031c5ef00ae113407e8415015e018a07ec0390406464422690b900e23bdc77c847d093e1274271905501fa06240c59133247e1d4c25092a9072e465c14d918d097a06ac12e40fd81ae42e401d80710ec1018e44587a8808b126c27f858f0829004607e918b00c63f34022801100ae01c42f787910bb20994134829481fb08a4008c01100c742e403180f9220e0cfc022401180223f34038872680230dbc7e690b900c60044022919301b60104045807100721dac30280650eba1d7c95c929f1d2a46441b884cd232e0d1c2a14063808a018c8c990b90082022c0388039232a10f407e8fcd067610b42ec847d0ebe099447f811d0236147c185831706de1dac15882e8862f17bc1ef40fda32601148ca8317087a42e4020807101fa11f41b3811d0f121e7c91991970a6e170c2bc436781fa11f40228051062e0fbc28f89d481fb464c25a8045232a0c5c21e80db2172010403880910eda1dc43c28799023a136c28f855108a20d9c07e4317a32a464c06d90b9008201c48c8848101221db43c2811d087a42e40209193232a464424080db01221dc43cc84b309b615444c64045a326463c21b9193231e01c485c91950ea21db43c280db0a422214008804480c7464c06d90b9008201c48ca8317231e110c2908751008a1db40088062862f465434b91932172010421e84b5062e11f4240919106e648cc8c984b5232a10f434b8071232e14dc2e180fd09c211447e64373a3261a5c8ca84b5217201040388373232e151c2e184e11f9a0cfe0ae833e86e71a5c8ca84b52172010421e83170902464423e923286e310d401c87910d5608021b7cfcd22b601c44d4918a86d3125401c8caf251600e41b48055092a0fbc314841c86d31254657928b1c6d0d9e71b905501b60d841f784b50072014403b815d0a6a02240388039220e151c74784cd016a0a6c00681a7231a2d843018663130d0d8621e919486bb03e429f8f611bed0d5685c80fb00e248d48c7835187d23ea4442434f9e0204d217dd10927660bea1a6c45101f90d2e220919486934664151918a867710b406b8b3683971344069412ba5724b742158011025506de43e857c81871104061411f888214ec061c9bf085901c619d8071232605140db918f018642e41e3811f007246540a5910700ee006c09e8951232a14843e2411f80e2114c8c940c3a17246540a5840d220d01c60388145018300e40da4071a172030485c8071220e052c8ca40718396051478584352172065489980fb00fa06248ca80710a6a024e01c8093045e463c8ad83e700921484222880d0efa23fc3a2834903c2047a038d195039605147858631033a020c77c814100e218bc061428b833606743908665094a0a2a19fc039012503060608fcc8397072c8c781450072024c19d431781b638ec04841cba0aa105c8ca4045890a0112060c155232900e619f919501e6464c0e5918f082e072c8c780390182031c0628459231603ac7e69195062e03cc8c9842d1cca1d743b3826504da09a43fd879922b646144128cc3233218d4323804b2321072e01c80c1018e031422c918b01d63f3418b834b1cca0994136826922b6461402b81ca869703ac19dcfcd232a055485c403988fa00e40799193090246442429233231d039694b918c807303cc8c991970072170c8ca4039a32e039482a80eb00720cec8c8403981d63f3401c80f3232612dc18b887101e6464c063847d090a3c148c743478a6e) (ReplayFast.packedGroup 6 0x45349b487671ee23f340ae80390312004482a8195226603ec8c980810126465201cc041003e00348c890b900e201148c9803924a63f343c8803b01be018a01cc01f0072170492c8045232600348c884bb1f9a1e4402140458082007c0069191217201c402285c1232a03040ae8fcd0186110482a914d079220448c7877f1d0d0116020801f001a46441f590b900e200e49298fcd00764654061844120aa453405883c910221df48c7877f2282148423e834f0af901060208045007206ea022d1950a6e465c020801f001a464425d85c10b92464c21e80431f9a05740604043801a464485c80710076037c17d8067231e1d9c3cc84db08fa12040989054808301047e681890a6a007c8ca84410a6e465c021801b027a06bc024882720aa464c02a804b231d010e8ca8537232e14d400f8ef71df2010c2dc81af028204847a0908b14ed010e29a8041232a14dc8cb8043008901264138010808b465429b91970a6a16e2021c189003e3bdc77c81af0b2617240a0813d00221154090803120aa14b4332882b094a1072020c1890a6a007c01c8ef71df205740a0813d0242398400d803100ee103431888b5232a14dc8cb88210082004414590548083465400f813d01ee00348c883eb010242e4038918f0092221429081790b3a2a1c519874d0c52456c0f08690803f441c269804d003e42e488380f9001a46441f584bb010202a48a680430f1a4fac94f845d08c618d402991970b0644cc0228189032a4154020809101b2025c3a2918b04ca06fc11f8c27230901160d490b901f200348c884bb010201c4954919504ba10f48c79193046a0f24022918b031a4152029c00d2322441c00f80a900861e3494f92bf229a014c05a818901ae02ac89940d7831242e404281950c7641548c5804101b20242055c0390566461485c80f900e21c3c52a838501c9014e006919107d612ec883801f0152010c3c693eb08c618d447f929f229a013485c80f9010201c477b8ef91d7208bc8ad80470e8a06fc0299133016a062408d870f03be0e1404b826101564152029c00d2322020485c80f907d6011c3a28053016b29cc056c3612325014e85c804711fe4a7c0388189032a046c82a81df012d010e0069191220e007c1f584bb009a42e407c808100e229ec6fb8043257a0c9c8cb9133231a08bc8ad804700a6118c40f874903860f6c8c240ab850620aa029c039010a17e40068052815342e407c800d23220fac25d80710072203440893eb24c2118c53d8df700864af419391972266463404285f900a70f6c75c404da20e00348c890b900e23f3401d804d00a602ac8a6405386963f32026c4d3220d012e0069191097601c488480df0eba1d9c62a87fb0f32012c721866d1f7a466200fd0b9220e03e40069191097601c423e80a92326014c8c7848320aa01347e68ebb003e465c26485c9015a14d42db40ad809227ec055c81126d249843b380ad1f11013685c80f9001a464425d8071009a1f4c0718189226646540d084390a762214095878080a7441c054919308fa00e40559055016a3f3422780d7232e06a402980d901f9035e2e48a7480a702d47e691950a76113c85c80f9001a464425d808100e200e47c4847125ea08d4029918b0a0222742659198816b00348c88071023e4652055d1070152464c23e800d232212ec85c80711dee3be41e4819522660684055918b016a3f3401d80dd232a110429d806702561d7205ac3c90336067422781490d4e13f2055c3c900aa0a2441540a988fa42e407c800d23220fac04080710072120423f9055231e01540988e2101c6062489981a1015203848c58279050a46548c2915b0a7649940e188928153068485c80f9001a4644054878d25ea4afc19081770536160c8cb85ff09a2466415182a9231609e48c240a9834242e403884d31f110296251806d1c71014e35586a10691011604280390536034c2659199055e0aa40cf918c803f37dc29f879526d227ea006c00d20aa0114026801f232e465485c80390a6e014c051847d092212548c9918f088a4b248a04053803e465c8ca8537008a42e4055913301f6003482a807103120d448c78369246a464c21e834c808b007c8cb80ab2266003482a919508ae3f3402280db01ba464c8c5849101521104029818906a9014e29b90b900e20f2409a918f0a4206dc1f4401fa172003482a919500e2007c23e8491092a464c8c78053003e003482a80a5013e12548c78491232611f48ca90b92282201495c915524b6441a052c00d20aa007c24a918f0922464c24c847d00723bdc77c80a510560282052d0b9232a01c402680539f9a44243af877d2281007e266800d20aa00e400f913d0149007e85c80d7231e0124055913301f601f4006905500720994083801f00a63e3c8ad8635016a0a6c12791850386091c3e083e70e91041e266800d20aa00e4051819d27760ec477b8be481af003482a80391dee388424991bb195e0ec45f240ab801a41548ca80890072035c8c980ab232e13340698f070536463c221810d03120604954801b0062041c05180a116c2331c23e82650bf20ad48cc918b09721a743ec410d81ae464c8ca800d20aa02ac8cb84cd1e0e463c85c8071021a441c07c88850f024ae48aa410d801a41540ca91448157003482a81950156003482a845701ae464c06d91950b86))) (q (ReplayFast.packedGroup 6 0x22407f81ef1ce103fe0f886df0dba1c5438b8243037e1b6c07f872d13660ff44cf41ef9dc209ac788408983b21b7c0f886dd0e2a021c35f80890ca206fc00988f311f223b40f788e683b31c5438c822903b107d639680b283e307b4119807e83db18bc37086db00721cbc06041278db637d409341e18dc2011436d81f51045004e009861916ed004e0098b768387070c33a866d1c1507566ff84751c01070e0ea8e04802708d436d80130082012e1198e3f0d5618bc79c81bf08923cf2009c21d04521a8c36d801306fe012c76985fb1ddd012e36d81c300260b8c10e82330c5e1b743708919009619dc74292bb12163d2c79e83291e05077e71a85fb1cad004e0e186a30d7e1c5403486530c961aec36080130a89070e10e86c320cd01c62c98070837f1a34109862d0a45040e08182e083772b0c08c8b8e837315ac4fc41b78b263bf20d0c591048613ac18e411d8e6e04720cfc4cb0589029e38880a6833b0eac12c419b9d92280a0cbc8131381064e3968cb4831f1cb439c87371a7602e40c78739053a038c382418f8e721cb40c98e7b031e344a0c9c83301721cb439c87050dca09ca0c7c56b095906360a8835282fb1afc36e8afc804300844494009804200220bcc02125b505de010845e82db0084156416b804211c20a8c0210e89053601087fc80ff01fc79e4149882617da09fc3c50d160904265820102d902de38e864a807f00fc2fb40819bf218b4851407f82ae3a2a03ec2e503d901ee0988401059d01e600186190c5a0c1a035ccc524490086010873900421cb44bf4021804201e431680b680430084035873d11f618b403c402180f201f4010873d010205dc03d807f121213e47a24081810218b449440818c5a3d4445d402180fa000c010807900f601fc022810f0e7a3fa40bb407d800605ac03c4021804201f400188c080fb0084464807d00d6008445f807900f601fc312861511a225ac48481e30ba21f2203ec73d11a501ae010807d010201ec03589df11b204fc4d8850b031d04fe75e806b13e2008446c89df00fa020403d858f1c1e2714286818e80d73af4035873312c501ae03586250e6602de4c0897280d7052409f8ebd00d60534399807d010201ec4b280b702a1053603c86db00fa020403d858d109a1ee40a68be50b1e1ccc4b28e2512ad053603e80810b1a21443fa83ad07521ccc48289b7125d01ae32d80790042053403e80810e66255469483a900be01ac4ae87f30fd6163209fc07d010204fc43987eb029232fc2c6873302a3255c73d895c82931ccc4af413f80f2020403f8149027e18f432087a30c2a25aa0a4c625029225b439e89fe8293020403f8641133104fe399896c80d700840a6892f12aa258c4db806b12090086010807992f21ccc507402180423af403c40b7997e1014717407992c61ccc4f8402180420ec421780790006052203cc08100f601fc386827d00f2399c0a88e7480f34b2c13e402180f601fc010827d2682220a010c003004204fc30d80b709ce01e43158c3b0db601f403d807f0b9220ac0cb85fd208e40f41f282bb0562101c820903f20921cac4808a0b059a25fa05bcc3b075625ac2c986db00fa01ec03f85cd036220ac0cb903d056602dc82485fb207504fe09f890502d71cf43168914827f05240d783ab027e0eac0b5804500fa01ec03f81790732255c4728935136e296c3f881e309be09c40bb4179875605ac022817900fa020447588db136e1fcc3f588ef0b1a24020bcc1790c3a0eac4998939084e25aa0bcc07d00f601fc4db8a5b0fe2078c26f817704e2189c4b241778c5a189c4fa413f827e2414399891a827f05ac0228115027e24bc399894e82d701ec03f88ad114e22ac4db87f109be242413888b90c4a22ea0a8cd5f16b90536955827c8293008461d413f9bce26da04dc72f1a91016e36985170a2a049402d809b0069012638080030e6e0292022c357008a0d6c024895106be18b431882dd027e109c5db413f808a0d6c024861d06be2efa022c049008a04fc1b280b9186504fe3168365017204fa09ec65f2691011605c814500822e3c316873d0089037e06f89e8826f1c3423c413183e2082a092c0330cb6177c092412b810e045a092c253022d048673d9295251606e208bc64d022e194208fc65b0e164a7208ec31313d1046e06e829f24da0c7a086c53300a21a1a085cb9d0462375a083c53b20710006000900b0296064a051c2051e9d028605080a300be0e1a061c0c3243503f658781191b7103de5cc8119158903a67da853f202103966e787331a31038e3ba855f0959037e16489b481b702e41ea40d791862f02061c02f0052129c140409b8762026a060c0b904cd02463808090816b0dd40be40b381720a32058c0b90acd02b60d7814c81570afc114810a815304dc4fc40a58172049204bc3a905be0932049c11502d5012e0258b288123010400a406780ce0ce2038c70d07562222033c9110c5a28ea031c591064501761c88ec308b637e2029c335174101362e380b30d59012e17e8c6e80930514020404580062e7a021c0e901490106001830c80770cc45254039817209d200fc5990762027c02e84a880231cf4640400d803e0044006845305ad00367e6834b217200ec020800d232201c45094011815a464c00880df01c20472008c01f00e242e400691910082) (q (ReplayFast.packedGroup 6 0x63c44780530e6a082439b8cbb242a0b1c4da40538a0e09141858015031e223c3ee888d00821b9c3aa830f0e6e037c91481e70221014600a818f111e02ec43088c3009f1cb466d40298e8602ca00fc015031e223c3de8843037e00e40978192800b02ec42180410cce178c00f802f003600c4014841b000a3c2c0768077095e03141319286800b00a400a88430176007c01880410bc6006c20d800506ea04cc111830525524302014c01f005200bc2ca810c803f018401c8843002a063c44788610bc6013c1fc80510d6243f404c80330836048412281e50176210c0df80150082007c65c842719a21864046401f84120c0c0ee818f111e1fb43ee888d003e0b2404f81db0b9e1b1c0f08afb021e05bc54780530225027e104832704760e4c44f80fb02de2bec2108177046e003204cc015031e223c43086b10f7a210c0df8039025e02ec0208dbd031e22543da86670242165421980e3006a112c26a831c809f00540c7888f0f7a210c0df8039025e02ec12287dd10c20104333809903ba013c0f588c305ee03bc65840998082040c04f8185002a0c9c0c7888f0fba091442181bf01763c2c1ba8235007202644c9800d038e02d407180a1062a0bc406740a186ea00340df832723d2451c07d80a0816b264c1ba80b502e1033e8f480a187f6100c0c6829f2395026600a88431e160dd40208099013e02740c7888f037e09143ee8861064e099405080e3044600340e380cf236243148d4913b07f6100c14f80fb0319033e06782a513ba1ac43d9880f080609fc0a8934502e6451a081c2450616210c0df81030b3216442ca80828207010442180bb0cce00540c7888f0f7a06fc01c812f0e0212bc2198e4c817700540c7888f048a02ec0ee81e881df1654863867e81771c044e780410cce0b8c07780bb020637d205dc04105c614946fa84f1079a199c05d41e78ab60a1c1634041808220ca0f0c6e703e501060f08ee30006079c02080b903ee36d2020c1e70e0201a46fa81af0e16195402086811b6a07dc77141e78bc6223c0c7862f010107860f0824503c63b8a0f0c003039e063c44787dd10c202e438085e70d6a0c4c6d741d983ce035a00cc72d0032063c44787bd0e72076494a81bf007235140efc12f0335076695380198eb200620dcc3fd037d06de2c980a9139d06ce2a981be83430c2c0d7830c805b00b46f8419783c60c620bec34508aa06fa0a9c41500ae0a042c88667036504c60a981310c5a34720abc2f703ba007a0a9c8a51a3d04c63978d208027004c53c412780262f92073c01301cd0426009869a820b004c0ff40ff8026042206ac013020902ce00988c48163004c41540af8026416a054c013166502960098bd6812f004c91f409180261c82041c701128e02a44c440818e7206fc36680390102066c2b5812f0f96225c39680b318661ba438240818d9a37d40e781af0006004c0df86cd1bea073c0348a791bea39ec778870100821f34382888f0fba2184048808101aa065c30c8a7c8103307c5d98f4f167d01fe330809f012e166418081fa80f7004c2f8407587fe03fa039c4d9037d018e20081be80a70ed440e40399bf2020431690a0805b004c0314019839e1b32009c083002601d40f0823700fd004e029803900261c5400c86ad0149006603f81bf015e020c11780730dba1b7c20a802d0072004c38c8715053201ec00c813d014901ee0df802d0072020c00986db0dbe3bbc05282230c3204f476981b9024d00b6041802d046e3cf40ae81e0805b01ec01680a480f700b40df80391ee6004c79682a31d66020c38a86970d5a08bc775823704463cf4781898b1c921f549998e7900e601ea016c083046e01d401640a58072020c35d86db014901ee03d8f56814b088c0be40398072014e11b8082807301fc0fa807f03c200e40d7805280e71b7436f92d280a704c401c86db0dc201fc36f81e1059e02940418073037e02e435d86c102ba152c12f85531d2e3acc029853f06563dbc2fc8f4a815f01ec0ab40a58dba1c6436f8715034206dc0578394807304c403f86db0dbe1b840588df500fe04c40ec81bf0dba1b6c36f86e100f602947ab873b082a00e424f8e970c32054c213837e83b3004c04187190e2a39e40ec822f053107660098f2d00fe1b6c37081d91dd609b458f83111d2d07661178082826307b403f408383b2077c72881bf0dba1b7c041841503e1020e0df843f01062ddc7b384f12471049e2fd837e81072ddc36e86bb0dbe1b04098808303b206fc0f7854503e21054278812683e3110410f41ef9ede07640efc1bf0882020a0abcf5702ae3a4203dc6dd0db61b7c370807a83b318bc5bb40838106389a098cb77026239443178e6b037d04c65bb87170b9a1aec36d86df0d8218bc2a2855881ff18bc0df40bd81ee3132044cab1022a3702041c1571ca101e682e8822809703cc3014019837e1b7c0dc890a80270874009804b03e21b7436d86a30c65004e00c8233046a186471f8e35017200640f881bf0dba1b6c36f86e1007204c416784011c8e0a0439a863901720064009832d028638aa025c21d046a020c00c81f10dba1b6c0ef863300f2012a041c1f10d761b6c10e861902f900660f881bf087e11047b381f100321aac05e854e805b1b6c0208f3c803307c436e86df0dc200ac0438019005a020c20d81d903f2) (ReplayFast.packedGroup 6 0x1840138196805337c4014805b1e6a43e45528078804700f4001819b007e241c01180490052016c28486eb0c4a0b6c016883524fe44b42e885d301020e441e5845716e200e2016cdf10052016c0169271006a3b1a011c19b000a013409885090082000c483803d0c4a0b6c00a81e300fa3b940118526807b393431282db0c5e018a01ac557012d00b608c80d6800b00e4041816700d20e444e7804b0b5a0b6c1d4870d006a09ec11d802d00b2174c4958df1000a21cc3f08051007900d604181670b5a0b6c0348391139e036c03a8035005a00a40288e4d00b20a4c940922480eb273c1d4870d00e900d603e87330069020e4e7804b07520e8411d839f05d63c5c2d682db00d20e442e9870d1be2001401687e10106014402c845b13dd01a64e7804b01b601a203ac7e11be101a612a83b906120ea40c083a0809b00a44e74035804e2672014c0050099007e053809d1f0500566f880290b260eac057801f002a0232014c003015e007c16d80290342273c06f81e3006a164c06d83ab01aa0e4403a899d00d21cc408a809680eb164c06a839100ea413401c86b7078e05d4676408d8072016404682db000a016a046c39108b60b6c06d859301be0eac3868b7110961ffc0488669011a01d4124401f81b6196400f40df80c2036e0db8df081af142429340278052046401340cfa0ea4724136916c819b1ccc09840c5832e3a9417f40bf804a06741288668817717ec8fe40b5889606fa058c423037d02b621281be815310dc0df40a7887a06fa050c43b037d027e21f81be813b11040df409987f606fa045c56d037d017e21c81be80af15840df4053884e06fa01dc0b9008a00ea026c62505b5004e904920122ea48c48ce4005939e37c402683910072017c02c80050636014c009824910ce1f0c24384d50ba63b143e5885f24fe37c45af909b00ae166c0c58ccc80bf01341c8803900a6004c124885f24fe37c41b181bf0bc6197c2c884f10b9a166c73d8e4d16be2cf422b856d08620ae403c8519251202b409b805f01fd013602680539be20d8c0df83f9080206b2026c04d03063932026c0390caa004c6f880031b5e013408c8ec7034202bc2f588690fca0bdc5828048809b3b9484d80238bd220fc35a8f22802737c41b181bf0bc6013438589cf011a018402f8e7b002603fc7268ec70072014c01181192136186441d8333010101364e7839103ba37c41b181bf011a0184330805f00720b8c14882990476022c026805901fe04f49f888f0812f06bc03c408d83c6008a02bc50b03a501362e9845b12560ffc20f404b85c601341ea8057009a012c1ba815a80af013402b83b10746119c046804b02c60134330803907624b04391820d24763b0407a93bb032a200c058408d809a015c07981bd26720422026c04d1be1012e6f8804b009a015e3308214809b1c34026404b80ae13a4278804b045e0a3c19287d280af18940468109009a036c04b84f709d213ec278804b0b9606fc1eb80c904b610544458caf051e015c34340978cc2023410a804d8cc20ea405480970099023638680db0e49017630c8080800b001402e4083800a042a040c00506fd01fe00280cc80d300140b04061800a42f202dc00503a101660028ec280a7001410c4051800a4262027c0050af501260028c98808300145a6403f800a356201ac0051b3d00a60028c04804f001458a401f800a009c5e88b48800b20cc31280048033070c0ea401581aa273a002c6cd0082001405c8049003e01a2002c0410e02001400a80290da61b5c28a804f031e223c43087dd003204d40ee85eb0bce0fe435a80350cb6049408b8087007e0c4c1e38946806b013c0c7888f10c2001400c813503ba179c35a87dd00060c4c06b4019809e063c4478861002a00a40028041006a006446185eb07f2014200cc0410032014c33089748033077402d804f031e223c4368861002a00a401c86d70da61b3c36480190082174c63d892b037e08ec02c85f70412039a02dc029002a01040298661000a00d45144053808200a4367929d0029014639c83c70fed00d628a86d30069013e00a80290a2a1b4c002804100d2073c01ac65b0256016a014c04f006a01040028029026a00542f1808100d204b40928616809f00540028029026a165c02083b1031e223c4308127009e19841718341186a02fc4788168809f005451481c9121e1ac201ac041000a00a409a870114460f82014c1dd0052010400a811f03ba00540e7818f111e21842f583f91c96073c0c7888f10c2179c35a87dd00060472014c00300d2063c44788610fba076200ac041002a01a46fa801f8026073a00ac0151065006639c800506d500560c7888f0f7a18bc0df81df007100160208015048a0c2c42181bf0176001438683a9003220cc07f80a700fe020a00cc041052e001605d8245002a063c44788490fda1f74446832708fa010401c800502ae00640f0850d0ba617543968739162205bc93c83930226162c2d181ab054e0f3c23193eb0ff1006600c801502421dd200cc015031e223c3ee8245000a0b243f6804102ae1ef442181bf007204bc2f1836d021e1cb454480191b51001600a818f111e02ec430800507f21ac4027400580a2007c2198041002a02ec002812101c600a42ca86670b62431c2578517013a00d402785d30dae1b4c00a80410242)))) (q (q (ReplayFast.packedGroup 6 0x394001802302b207f404b80070336011c031800b007e0084030801102ca08bc0098415009a43ac188917880c3002c001802d02b207f4003819b0a12011c031803f09aa3f6c40b81a3016900860ae8143018605f463e8753035e00e401090eb001e483402985a501fa2ff2010c0210336018c029804780e234f2010c061004100fe0038097001607f40118003007e06cc0cd89ab0083012c36488b4807f016c007402b8366066a007c1310e7a003a010c13118b20d645ef400f826201b462e4007801607f40ac8023000e03cc63e82c50246003c012816502b207f4007802500961b1c36481af00ba008c3a98145005a08bc11a8223116a003401080c3093a127c121813f0c16060414d81a5005641e48e680bb0d3e45c2015c537098203942fd90df239e446c83d80f901b205aa010c05f21b245ac88991eb01f2070402385390352008405880e4804b06bc02e925b0142030c02f809d1fd9003e0d7805d03fa008c3a9815923f2003c92d80a101860052007c1fd005a445c0d4853f01ca02c488b814502ca4374117822301f23e248b7800d0f1a07040238150800f002c0a281fd0022003c0ae8235045e088c01291cb21ba038488b8011005a008c00382f5045612d48f2872905b246d2012c1fd0033029c00840138b22202a005c05d0015003e053809f1fe5002e00580130b7a07f48ef8027012e050400780350071004e00580130b26202a009c02d03fa004c00580a5005605fc1078159000606d42ff80f101d608e40be8153245d004e012800b83fa008c079812300961b2429681fd00460b14079802d0016004c0da81fd02b200b40118003007e01ec082849d0032187c02291ed00be47ea009c68b048204140bf400b8082008c0fe80f3014a05043a9802d07aa002c117809b046a088c00981290cae064446f82c10261002e1ea800a802702941ea81fd005a08bc13b81290322004c0668510808307f4011804b0d8a03cc16280b30369002e001800f00ce002c0c8804102620d645234043814e4792015c02b008501de03f80a700ed01fe7fd809d240901de04f8ffc808705f41178237044601dc11283d500860174094407782fa08dc0088223004608d4001868b0152029c00387df241e467c2fd8c751a920d645fc406d86b22f82021c043240a02a49004043814e017c8ff40338286016c09d402b82b22f2a013c027013e029c808401d81e6031c00e8d4f004b39fc2df8342803b03cc0758159179605f2000c15917960074000807f0102020c01283d5025201240d781b100ed00960ac8bcb005e00ac00e8025036217f40d7807702fa008c05f40258002020c0408593005e034412b802500b2008c165808d0b9900060ac8bcb006600bc015801d0096008c116808f012208dc119817d017e02b405783ab0c0e010c0eb81b10bfa0b14036825700f6187c000927a815b00b40258221046608dc048808f02b22f2c01783d5009204a43c983bb001602e429a808b02762d5c8eb919f200a454c89080ad09dd023604680810d8e056406784f3017e00ac06980a1040e035403d83c3045e06bc007861e81ab02040168159012e2f2c00e83d5025201240d78076819f056463e80bf805a132406380d1006600ac00e8bcb019e13f40d78097027601dc1ec8547009204a405f80ae819f138c4d540c1813a460205cc3bb00c612fa002c621000902967a0800481430cf4002409ba42e001204bced5000902461bb8004811f0e04002408d8e0e0012041c6f90009020637b800480ff1bd4002407d8c22001203cc7331c2d01d60088237000a3e6c318809d21e101ce90291db234643c4806817b224901a60aa8fb280b308f42df4011800a01a4008800300b20d6431689c2802300140348059017201cc316801080e71ccc0344071817231ac1ac8bf480d3001430e800512a201a40fe80230262014c04d406983fa353402e805302610186031819a80bb25440024059800a18c4002861d00b1016e463800480b300148f9805b013a017c7f891e7046a472402e8627044608bc1bc800d22da47bc02c806123c60b0c15d91f723661bc42fd867280b347cc04e8ff100b60164193815d07b20cba02cd1f3013a3fc411a91c9001a016c18f87b724c201640ae911521b614ec53d406187d6057488a800921b5017600291f3013a3fc4316823508ca41d48e4805b045e45b40678223001a0a7c0e0869f10363e5c04780ad23ee1a2c31a805d057a0b0c8d991e3038a0ef4295405d864e1a4c11e815d065d016e00291f3005a027402f8ff123ce3c2c13b823520ea18b4111822f078a4724006916d027247da02cc0050006011402c8ff1028a254402d9115029e47ca02dc0051daa050202cc00500b20c9c0018045028a18c44ac8f0b044608d48b69075001a089c8e44059800a000c022814512a2050488a819921b5014601189c2809b2f4c0398bf880971c240024035806a360454e40358b4a00d2024c04900be02847fe4049a40202747fb40419fd602748f2403f800a01c405284fc807b00a47dd852c806b167c545402d8c3a0012014c0050b1e3f22013d213013a403a011c62d000b273c0028d4f004e04c43178022804f273c0028d4f0e6618bc30c807e8047014c02e40159fe602848f44005939e008c01e80031b5e3934399802d0c4a030441f82db0fca00a45828005002a) (q (ReplayFast.packedGroup 5 0x1ac243404b80060142006c00f0369000604b8000801700347e340018002170473f400183fa00b40008d4f025100061ea804b03fa016c28f858f0016011c07985c9007214cc45a923516060174000821b009d017690192070b06453a027c04f10824b7404e8fff1f5a0fb47ca405b9a9e012c0c381308097012c6a7805b07aa003c01e88270321016e1ea804d8b92002c0c8404b87aa011a000c00104ed012604f80c0808f07f40198076808b021c01683c5057a08ac16981cb048231142ba400980120312021c009014501060048216807f0024491403b80121d5a000c163000100ce11b8000806308b4000402f9fca3f147fc8fcf1f0213147d8402ba30644a48ee9207212a13148d3402584660002010c2210001007e7da8fe72026069c0b6401b803e032a00cc0a71fce09b47e34015856e4032009c2e705aa146a008ccf90b3e20b2007c08f0001003629d80a11f4900261ab8000800f1cbc6a64001812e39fc003823d0026031c06881fd02b200b4011805d00961b1400780090aea0504000820f001a00448f4841504ee02cc9238ed08023001c02e801303fa0564011851100321d4c26584e3082a4142006c1fd00be003c00380d1005a07f400980090aea0004107800d00ba050402586cb047a056425891e5222e1ca405c82ab034e44bc0ca90dd20ee051c7f98235045e092a004c00f000e08f400981fd02b2000c0d7801502ca00441178223001a006c8f290dd222e45bc39480090336026407b401b83fa017a00ac00f00ba07f40ac815d0286030c0128014802306bc0a2800f000e08f400981fd02ca08bc111800d002247a4889916b23c2070401581008023003c02586cb00ba001c11e801301a207f40ac802d05022f2c20a82ef0b22138c00885cd0302010c26881290d4a175a007c04b0d960174003823d002603440fe8159005a008c001800f005600840d7801b01862f2c20a803302be083c2c884e300de0bbc39485cd0302188c26886a50422175c09480530bea31ca00dc021035e000c011815903fa004c02e800f0056066c003823d0036018c0dc802f046a088c0ae8729017a30a486983dd21c900be003823d03fa05640be804909c60bca00dc021035e000c011802d03fa004c02e800f0056066c02586c70d96001c11e80d1240200ec0ae8e63028600bc00d803102fa04a440c84cb098e02dc2eb403ba1d6000c0b29121046a0cac8eb83dd037500860018023005a07f4009805d001e00ac0228007047a03442ba81410076000410787290c01001e0038013808239fa005c0291a9e0cda003c00b00b6004c001802303fa025c0038053001d004e01189ab005a) (ReplayFast.packedGroup 4 0x4402780530902006a006c02309fa00cc013800f1a9e00d2005c00f037a000400683ab002e0624014852d0a2a145c36b85330072353c0078097007a00c4010802500460564019801f002a0d0c24e8501033e391420c84b1047a065401b82d1009a004c00582a101ba01940bc875f0b4e069c94f802b020e11dc882400b98c603a400581070a723dea005c013001609b406c867b08ee1da40a683bd0782293a00acd4f0006003c033800107560624014852d0a2a1b5c2998097007a00c40108025004605640198059073e0e740ca9317008a1d4c00d80470f3601ec20c8037005e006400a82d0805f01240f18726803300bc00c8c630902025452e83bd1485007e000800d0756005c014852d0dae353c0078097007a00cc0188021004a39140b38195009601041a180590b7e134410d801b009e027c00c80a7003d014e435802e809f01d4039814b00d1010601485330072353c0078097007a00c40108025004600cc26a849d0ea6140411e821b0082013c09883bf0e5e3172027c0570b4a00aa020c02d1a9e01046c580531b350106014852d0a0e14cc1fc8039005a353c0078097007a009401181590002013c02d80ab0082382c5c480431901010602e80410e7d01760728b7f1a9a0b3400940418e7a09bc0208c3280b737440298e12809f))) (q (q (ReplayFast.packedGroup 3 0x5e031803e802b000402882ed0016004c008802303fa056400a8db11b2a04540dc803e802b000400580130022008c02885d1002a066c0498cfe802b0004028802303fa004c0e682ed0022003c3998dc1011200fa005c0230015004e3978011004607f4028801302b21de2009c0010336018c65488670f96249c0054011804607f4006808b00150036000819a8017003c557400183fa025c00580c9010e0214014800107b219e41d2400b8052353c299852d0016031c00e8687029200342df89f6801b00e406380290a5a1454239853300aa00b46a7800f012e00f40188021004a008c01985b709fa009c0068e81078a) (ReplayFast.packedGroup 2 0x1a006c009004600b46a4400b822a022c1768016801300040ac809700a207f40118033004a008401880110026002c0068c6d189e0454031800921a642cc7ce811b217d0036000800b002600cc0088743004607f40ac805105da0054006819b1a82018c021803b169602cc572400d85da1ccc705800d022a)) (q (ReplayFast.packedGroup 1 0x3522003c00100fa002439e8006800300b4006800900161ccc000400b812e0034399800f00a200247018c7900162aaa000c0011b710036016800d0012) (ReplayFast.packedGroup 0 0x7f400180090002001403e800700f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41458 : (runProg 6 (evenMask 217) (s41458,get4 s41458 0) p41458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h35 h64 h74 h79 h80 h84 h96 h99 h108 h109 h116 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s41458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z6855,(R u1 Z4 1)⟩,⟨(R (R Z941 u3 3) u20 20),Z4716,(R Z7772 u108 108),(R (R Z941 u3 3) u20 20)⟩,⟨Z1726,Z5415,Z1726,Z1726⟩,⟨(R u116 Z2643 116),Z5854,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R Z7005 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z4861,Z1110,Z1110⟩,⟨Z1928,(R Z5507 u127 127),Z1928,Z1928⟩,⟨Z2850,(R Z6104 u74 74),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),(R Z4251 u127 127),Z7204,(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R (R Z5035 u109 109) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2079,(R Z5606 u96 96),Z2079,Z2079⟩,⟨Z3071,Z6432,Z3071,Z3071⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4468 u96 96) u127 127),(R Z7557 u108 108),(R (R Z647 u79 79) u109 109)⟩,⟨(R u84 Z1440 84),Z5307,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2308,(R Z5706 u127 127),Z2308,Z2308⟩,⟨Z3412,Z6725,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3666,(R Z6891 u74 74),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4774,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u35 Z1767 35),(R Z5433 u96 96),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u116 Z2703 116),(R Z5872 u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z294,Z3927,(R Z7045 u74 74),Z294⟩,⟨(R u7 Z1137 7),Z4892,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1965,Z5528,Z1965,Z1965⟩,⟨(R u116 Z2910 116),Z6180,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z493,Z4322,(R Z7268 u108 108),Z493⟩,⟨(R Z1338 u74 74),(R Z5207 u127 127),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2151,(R (R Z5624 u96 96) u127 127),Z2151,Z2151⟩,⟨(R (R u126 Z3210 126) u128 128),Z6496,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4554,(R Z7619 u108 108),(R u7 Z716 7)⟩,⟨Z1497,Z5325,Z1497,Z1497⟩,⟨Z2407,Z5754,Z2407,Z2407⟩,⟨Z3449,(R Z6747 u74 74),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z6923,(R u1 Z40 1)⟩,⟨Z1032,(R Z4800 u96 96),Z1032,Z1032⟩,⟨(R u35 Z1827 35),Z5454,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R Z2745 u61 61),Z5992,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4059,(R Z7106 u74 74),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z4951 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u35 (R u7 Z1995 7) 35),(R Z5561 u109 109),(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z2952 121),Z6252,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4402,(R Z7339 u108 108),(R Z544 u79 79)⟩,⟨Z1381,(R Z5238 u96 96),Z1381,Z1381⟩,⟨Z2228,(R Z5640 u96 96),Z2228,Z2228⟩,⟨Z3317,Z6560,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4610,(R Z7678 u108 108),(R u1 Z814 1)⟩,⟨Z1563,(R Z5348 u96 96),Z1563,Z1563⟩,⟨Z2454,(R Z5787 u127 127),Z2454,Z2454⟩,⟨Z3521,(R Z6775 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z6976,Z141⟩,⟨Z1074,(R Z4829 u96 96),Z1074,Z1074⟩,⟨Z1893,(R Z5480 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2813 126),Z6040,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4207,(R Z7137 u74 74),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),(R Z4986 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2055,(R Z5588 u96 96),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6370,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z580,(R (R Z4440 u96 96) u109 109),Z7504,Z580⟩,⟨Z1401,Z5281,Z1401,Z1401⟩,⟨Z2251,Z5665,Z2251,Z2251⟩,⟨Z3353,(R Z6660 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z873,(R (R Z4648 u109 109) u127 127),Z7733,Z873⟩,⟨(R u64 Z1615 64),Z5387,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2556,(R (R Z5831 u109 109) u127 127),Z2556,Z2556⟩,⟨Z3568,Z6829,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z6870 u108 108),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),(R Z4726 u127 127),(R Z7793 u108 108),(R u84 Z945 84)⟩,⟨Z1736,Z5419,Z1736,Z1736⟩,⟨Z2652,Z5860,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,Z7015,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z4867 u127 127),Z1118,Z1118⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5511 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2864,(R Z6128 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z431 65),Z4275,(R Z7223 u108 108),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5046 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R Z5610 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6448,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z652,Z4491,(R Z7574 u108 108),Z652⟩,⟨Z1461,(R Z5311 u127 127),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5717 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3420,(R Z6731 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z6896 u74 74),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4784,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u35 Z1779 35),(R Z5437 u96 96),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5960 u74 74),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z298,Z3988,(R Z7059 u74 74),Z298⟩,⟨(R u7 Z1145 7),Z4896,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1972,Z5537,Z1972,Z1972⟩,⟨(R u116 Z2917 116),Z6194,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z514 u3 3),Z4359,(R Z7287 u108 108),(R Z514 u3 3)⟩,⟨Z1346,Z5220,Z1346,Z1346⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5628 u96 96) u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z6514,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4575,Z7633,(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z5331,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,(R Z5760 u127 127),Z2415,Z2415⟩,⟨Z3458,Z6753,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z6931,(R u1 Z44 1)⟩,⟨Z1047,Z4807,Z1047,Z1047⟩,⟨Z1836,(R Z5463 u127 127),Z1836,Z1836⟩,⟨Z2764,Z6000,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z325 71),(R Z4071 u96 96),(R (R Z7114 u74 74) u108 108),(R u71 Z325 71)⟩,⟨Z1184,(R Z4965 u127 127),Z1184,Z1184⟩,⟨(R u71 Z2012 71),Z5570,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6272,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z549,Z4414,Z7359,Z549⟩,⟨Z1387,(R Z5243 u96 96),Z1387,Z1387⟩,⟨(R Z2238 u108 108),(R Z5644 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3321,Z6584,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R Z4627 u109 109),Z7692,(R u65 Z840 65)⟩,⟨Z1569,Z5353,Z1569,Z1569⟩,⟨(R u80 Z2489 80),(R (R Z5795 u109 109) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3530,Z6806,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3783,Z6982,(R (R Z164 u3 3) u20 20)⟩,⟨Z1079,(R Z4834 u96 96),Z1079,Z1079⟩,⟨Z1898,Z5492,Z1898,Z1898⟩,⟨Z2821,Z6060,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z364 71),Z4218,(R Z7147 u74 74),(R u71 Z364 71)⟩,⟨(R Z1232 u96 96),(R (R Z4990 u96 96) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2064,(R Z5592 u96 96),Z2064,Z2064⟩,⟨(R u57 Z3022 57),Z6384,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z602,(R Z4450 u96 96),(R Z7518 u108 108),Z602⟩,⟨Z1410,(R Z5288 u109 109),Z1410,Z1410⟩,⟨Z2255,Z5673,Z2255,Z2255⟩,⟨Z3372,(R Z6676 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z887 u20 20),Z4663,(R Z7744 u108 108),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5396 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5835 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3581,Z6838,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R Z6878 u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R Z4732 u127 127),(R Z7837 u108 108),(R u84 Z997 84)⟩,⟨Z1755,(R Z5423 u109 109),Z1755,Z1755⟩,⟨(R u116 Z2694 116),Z5864,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z269,Z3860,Z7026,Z269⟩,⟨Z1124,Z4873,Z1124,Z1124⟩,⟨Z1954,(R Z5515 u96 96),Z1954,Z1954⟩,⟨(R Z2875 u127 127),(R Z6138 u74 74),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z453,Z4291,Z7245,Z453⟩,⟨Z1302,(R Z5053 u127 127),Z1302,Z1302⟩,⟨(R u57 Z2102 57),(R Z5615 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),Z6462,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4518,Z7591,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5317,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R Z6737 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,Z6903,(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),Z4788,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5441 u96 96),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z5974,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4010,(R Z7084 u74 74),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z4902 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z5547,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6216,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4372 u96 96),(R Z7316 u108 108),(R Z519 u3 3)⟩,⟨Z1364,Z5225,Z1364,Z1364⟩,⟨(R Z2187 u74 74),(R Z5632 u96 96),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6524,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u80 Z799 80),(R Z4587 u127 127),Z7644,(R u80 Z799 80)⟩,⟨(R u126 Z1546 126),(R Z5340 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2426,Z5776,Z2426,Z2426⟩,⟨Z3498,Z6758,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z6955 u108 108),(R u65 Z65 65)⟩,⟨Z1054,(R Z4813 u96 96),Z1054,Z1054⟩,⟨(R u116 Z1860 116),Z5471,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2770,(R Z6014 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z332 71),Z4099,(R Z7122 u74 74),(R u71 Z332 71)⟩,⟨Z1202,Z4977,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z5577,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6292,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z556,(R Z4420 u127 127),Z7367,Z556⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2243,(R Z5648 u96 96),Z2243,Z2243⟩,⟨Z3325,Z6600,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z849 65),(R Z4635 u109 109),Z7697,(R u65 Z849 65)⟩,⟨Z1579,Z5366,Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R Z5813 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z6814 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3806,(R Z6988 u108 108),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4839,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1918 u109 109),(R Z5498 u127 127),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2830,Z6070,Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4227,(R (R Z7163 u74 74) u108 108),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1245 57),Z5010,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2070,(R (R Z5597 u96 96) u127 127),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6400,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R Z4458 u96 96),Z7528,Z615⟩,⟨Z1423,(R Z5297 u127 127),Z1423,Z1423⟩,⟨Z2259,(R Z5682 u109 109),Z2259,Z2259⟩,⟨Z3380,(R Z6692 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u84 Z902 84),(R Z4671 u127 127),(R Z7755 u108 108),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),Z5401,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z5842 u127 127),Z2611,Z2611⟩,⟨Z3594,Z6843,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z6887 u74 74),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),Z4741,(R Z7850 u108 108),(R u84 Z1001 84)⟩,⟨Z1761,Z5429,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5868 u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z289,Z3866,(R Z7041 u74 74),Z289⟩,⟨Z1128,(R (R Z4882 u109 109) u127 127),Z1128,Z1128⟩,⟨Z1960,(R Z5519 u96 96),Z1960,Z1960⟩,⟨(R u64 Z2886 64),(R Z6160 u74 74),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z459,Z4308,Z7254,Z459⟩,⟨(R (R Z1314 u30 30) u58 58),Z5199,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),(R Z5620 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3206 126),(R Z6480 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z682 80),Z4543,Z7596,(R u80 Z682 80)⟩,⟨Z1485,Z5321,Z1485,Z1485⟩,⟨(R u126 Z2394 126),(R Z5742 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,(R Z6742 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z6914,(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),Z4796,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u35 Z1820 35),Z5447,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5984,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4027,(R Z7097 u74 74),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z4936 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z5555,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6232,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z535,Z4387,(R Z7328 u108 108),Z535⟩,⟨Z1373,Z5231,Z1373,Z1373⟩,⟨Z2196,(R Z5636 u96 96),Z2196,Z2196⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6550,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R u80 (R Z807 u79 79) 80) u96 96),Z4598,Z7661,(R (R u80 (R Z807 u79 79) 80) u96 96)⟩,⟨Z1556,(R (R Z5344 u96 96) u109 109),Z1556,Z1556⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5782 u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3505,Z6763,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3756,(R Z6967 u108 108),(R Z87 u74 74)⟩,⟨Z1067,(R Z4825 u127 127),Z1067,Z1067⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨(R u126 Z2806 126),Z6028,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4119 u127 127),(R Z7129 u74 74),(R u7 Z337 7)⟩,⟨Z1206,(R Z4982 u96 96),Z1206,Z1206⟩,⟨Z2042,Z5582,Z2042,Z2042⟩,⟨(R u121 Z2964 121),Z6360,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z566,(R Z4432 u96 96),(R Z7392 u108 108),Z566⟩,⟨Z1395,(R Z5260 u109 109),Z1395,Z1395⟩,⟨Z2247,(R (R Z5652 u96 96) u127 127),Z2247,Z2247⟩,⟨Z3333,(R Z6616 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z856 65),(R Z4643 u109 109),(R Z7719 u108 108),(R u65 Z856 65)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5375,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2538 121),(R Z5821 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3551,Z6823,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z6998,Z194⟩,⟨Z1105,Z4847,Z1105,Z1105⟩,⟨(R Z1922 u109 109),(R Z5502 u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2840,(R Z6086 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z389 1),Z4240,Z7179,(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5022,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2074,(R Z5601 u96 96),Z2074,Z2074⟩,⟨(R u121 Z3048 121),Z6412,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,(R Z4463 u96 96),(R Z7542 u108 108),Z623⟩,⟨Z1430,Z5303,Z1430,Z1430⟩,⟨Z2264,Z5696,Z2264,Z2264⟩,⟨Z3386,(R Z6713 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z915,(R Z4691 u127 127),(R Z7763 u108 108),Z915⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨(R u35 Z2630 35),Z5850,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3608,Z6850,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z6858,(R u1 Z5 1)⟩,⟨(R (R Z942 u3 3) u20 20),(R Z4719 u127 127),(R Z7783 u108 108),(R (R Z942 u3 3) u20 20)⟩,⟨Z1728,(R Z5416 u127 127),Z1728,Z1728⟩,⟨(R u116 Z2644 116),(R Z5856 u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,Z7010,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,Z4862,Z1112,Z1112⟩,⟨Z1931,(R Z5508 u127 127),Z1931,Z1931⟩,⟨Z2852,(R Z6108 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z427 65),(R Z4252 u127 127),(R Z7211 u108 108),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5040,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2081,(R (R Z5607 u96 96) u127 127),Z2081,Z2081⟩,⟨(R u64 Z3090 64),(R Z6434 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4474,(R Z7561 u108 108),(R (R Z649 u79 79) u109 109)⟩,⟨(R Z1443 u96 96),Z5308,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2310,(R Z5707 u127 127),Z2310,Z2310⟩,⟨Z3413,Z6726,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,(R Z6892 u74 74),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4776 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u35 Z1768 35),(R Z5434 u96 96),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R u116 Z2704 116),Z5954,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z295,Z3939,(R Z7047 u74 74),Z295⟩,⟨(R u7 Z1139 7),(R Z4893 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1966,(R Z5531 u127 127),Z1966,Z1966⟩,⟨(R u116 Z2911 116),Z6184,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z499,Z4324,(R Z7279 u108 108),Z499⟩,⟨(R Z1339 u74 74),Z5208,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5625 u96 96) u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3217 64),Z6500,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4562,(R Z7623 u108 108),(R u7 Z719 7)⟩,⟨Z1498,(R Z5326 u127 127),Z1498,Z1498⟩,⟨Z2412,Z5755,Z2412,Z2412⟩,⟨Z3451,Z6748,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z6926,(R u1 Z41 1)⟩,⟨Z1041,Z4802,Z1041,Z1041⟩,⟨Z1829,Z5455,Z1829,Z1829⟩,⟨Z2757,Z5994,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),Z4060,(R Z7107 u74 74),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z4953 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u35 (R u7 Z1996 7) 35),(R Z5562 u109 109),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z2953 121),Z6256,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4407,(R Z7349 u108 108),(R Z545 u79 79)⟩,⟨Z1384,(R (R Z5239 u96 96) u109 109),Z1384,Z1384⟩,⟨Z2234,(R Z5641 u96 96),Z2234,Z2234⟩,⟨Z3318,Z6568,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4614,(R Z7682 u108 108),(R u1 Z817 1)⟩,⟨Z1565,(R Z5349 u96 96),Z1565,Z1565⟩,⟨Z2459,(R Z5788 u127 127),Z2459,Z2459⟩,⟨Z3524,Z6796,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z156,Z3778,Z6977,Z156⟩,⟨Z1075,(R (R Z4830 u96 96) u109 109),Z1075,Z1075⟩,⟨Z1894,(R Z5485 u109 109),Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z6048,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4211,(R Z7139 u74 74),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),(R Z4987 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2058,(R Z5589 u96 96),Z2058,Z2058⟩,⟨(R u57 Z3019 57),Z6372,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4443 u96 96),(R Z7508 u108 108),(R u80 Z589 80)⟩,⟨Z1404,Z5282,Z1404,Z1404⟩,⟨Z2252,Z5669,Z2252,Z2252⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩,⟨⟨Z882,Z4651,Z7736,Z882⟩,⟨(R u64 Z1624 64),Z5388,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2560,(R Z5832 u109 109),Z2560,Z2560⟩,⟨Z3569,Z6830,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z6873,(R u1 Z13 1)⟩,⟨(R u84 Z948 84),(R Z4727 u127 127),(R Z7808 u108 108),(R u84 Z948 84)⟩,⟨Z1743,Z5420,Z1743,Z1743⟩,⟨Z2657,(R Z5861 u127 127),Z2657,Z2657⟩⟩,⟨⟨Z247,Z3854,Z7022,Z247⟩,⟨Z1119,Z4869,Z1119,Z1119⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5512 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2872 u127 127),(R Z6130 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z436 u74 74),Z4276,Z7227,(R Z436 u74 74)⟩,⟨Z1288,Z5047,Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z5611 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6452,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z657,Z4494,Z7578,Z657⟩,⟨Z1464,(R Z5312 u127 127),Z1464,Z1464⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5724 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R Z6734 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R (R Z6897 u74 74) u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),Z4785,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5438 u96 96),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u116 Z2709 116),Z5962,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3995,(R Z7060 u74 74),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z4897 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1974,Z5538,Z1974,Z1974⟩,⟨(R u116 Z2923 116),Z6196,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4368 u127 127),(R Z7289 u108 108),(R Z515 u3 3)⟩,⟨Z1347,(R Z5221 u127 127),Z1347,Z1347⟩,⟨(R Z2183 u108 108),(R (R Z5629 u96 96) u109 109),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3231,Z6516,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z725 7),Z4579,Z7634,(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z5336,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2417,(R (R Z5767 u109 109) u127 127),Z2417,Z2417⟩,⟨Z3489,Z6754,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,Z6947,(R u1 Z45 1)⟩,⟨Z1049,Z4810,Z1049,Z1049⟩,⟨(R Z1844 u52 52),Z5466,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2766,Z6008,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z326 71),(R Z4072 u96 96),(R Z7117 u74 74),(R u71 Z326 71)⟩,⟨Z1196,(R Z4966 u96 96),Z1196,Z1196⟩,⟨(R u71 Z2013 71),(R Z5571 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6276,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z550,Z4416,Z7362,Z550⟩,⟨Z1388,(R Z5244 u96 96),Z1388,Z1388⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5645 u96 96),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3322,(R Z6586 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z843 65),(R Z4630 u109 109),(R Z7693 u108 108),(R u65 Z843 65)⟩,⟨Z1574,Z5356,Z1574,Z1574⟩,⟨(R u80 Z2495 80),Z5800,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3531,Z6807,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3801,Z6983,(R (R Z165 u3 3) u20 20)⟩,⟨Z1082,(R Z4835 u96 96),Z1082,Z1082⟩,⟨Z1900,Z5494,Z1900,Z1900⟩,⟨Z2825,Z6062,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4219,(R (R Z7148 u74 74) u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,Z4992,Z1235,Z1235⟩,⟨Z2067,(R Z5594 u96 96),Z2067,Z2067⟩,⟨(R u57 Z3030 57),(R Z6386 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z603,(R Z4451 u96 96),Z7523,Z603⟩,⟨Z1413,(R Z5290 u109 109),Z1413,Z1413⟩,⟨Z2256,Z5677,Z2256,Z2256⟩,⟨Z3373,Z6680,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z891 84),Z4666,Z7745,(R u84 Z891 84)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5397,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5836 u109 109) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3589,Z6839,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R Z6880 u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),Z4735,(R Z7843 u108 108),(R u84 Z998 84)⟩,⟨Z1756,Z5425,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5865 u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z270,Z3861,(R Z7027 u108 108),Z270⟩,⟨Z1125,Z4874,Z1125,Z1125⟩,⟨Z1955,(R Z5516 u96 96),Z1955,Z1955⟩,⟨(R Z2876 u127 127),(R Z6148 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z454,Z4299,Z7249,Z454⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5055 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R (R Z5616 u96 96) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3199 126),Z6464,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4523 u109 109),Z7592,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5318,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z5737 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,(R Z6738 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z6905,(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4789,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5442 u96 96) u127 127),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u116 Z2713 116),Z5976,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4012,(R (R Z7091 u74 74) u108 108),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),(R Z4903 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z5549,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6218 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z522,Z4375,Z7322,Z522⟩,⟨Z1367,Z5226,Z1367,Z1367⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5633 u96 96),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6532,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u80 Z802 80),(R Z4588 u127 127),Z7647,(R u80 Z802 80)⟩,⟨(R Z1547 u96 96),(R Z5341 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2427,Z5777,Z2427,Z2427⟩,⟨Z3500,Z6759,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,Z6959,(R u65 Z67 65)⟩,⟨Z1056,Z4816,Z1056,Z1056⟩,⟨(R u116 Z1863 116),(R Z5472 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2771,(R Z6016 u108 108),Z2771,Z2771⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4111,(R (R Z7124 u74 74) u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1203 u20 20),(R Z4978 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2024 u99 99),Z5578,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2961 121),Z6350,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z560,(R Z4422 u96 96),(R Z7373 u108 108),Z560⟩,⟨Z1392,Z5253,Z1392,Z1392⟩,⟨Z2244,(R (R Z5649 u96 96) u127 127),Z2244,Z2244⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z851 65),(R Z4639 u109 109),(R Z7701 u108 108),(R u65 Z851 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5368,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2512 57),Z5814,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6817,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3808,Z6992,(R u84 Z184 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4841 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1919 u109 109),Z5499,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2833,Z6072,Z2833,Z2833⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4232,(R (R Z7167 u74 74) u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1248 57),Z5014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,(R Z5598 u96 96),Z2071,Z2071⟩,⟨(R u57 Z3034 57),Z6404,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z618,(R Z4459 u96 96),Z7531,Z618⟩,⟨Z1424,Z5300,Z1424,Z1424⟩,⟨Z2260,(R Z5685 u109 109),Z2260,Z2260⟩,⟨Z3382,(R Z6698 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z904 84),Z4679,(R Z7759 u108 108),(R u84 Z904 84)⟩,⟨(R u65 Z1695 65),(R Z5402 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5847,Z2613,Z2613⟩,⟨Z3595,(R Z6844 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z6888 u74 74),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),Z4749,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1762,(R Z5430 u127 127),Z1762,Z1762⟩,⟨(R u116 Z2700 116),Z5869,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z290,Z3868,(R Z7042 u74 74),Z290⟩,⟨Z1129,Z4887,Z1129,Z1129⟩,⟨Z1961,(R (R Z5520 u96 96) u127 127),Z1961,Z1961⟩,⟨(R u64 Z2887 64),(R Z6168 u74 74),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z461,(R Z4311 u127 127),Z7256,Z461⟩,⟨Z1319,Z5201,Z1319,Z1319⟩,⟨(R u121 Z2125 121),(R Z5621 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z6484,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z692 80),Z4548,Z7597,(R u80 Z692 80)⟩,⟨Z1487,Z5322,Z1487,Z1487⟩,⟨Z2401,(R Z5746 u127 127),Z2401,Z2401⟩,⟨Z3445,(R Z6743 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z6919,(R u1 Z37 1)⟩,⟨Z1023,Z4797,Z1023,Z1023⟩,⟨(R u35 Z1822 35),Z5451,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5986,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4039,(R Z7099 u74 74),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z4937,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z5556,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2949 121),Z6240,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4390 u109 109),Z7333,(R Z540 u79 79)⟩,⟨Z1375,(R Z5234 u127 127),Z1375,Z1375⟩,⟨(R u35 Z2198 35),(R (R Z5637 u96 96) u127 127),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6552,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R (R u80 (R Z808 u79 79) 80) u96 96),Z4602,Z7666,(R (R u80 (R Z808 u79 79) 80) u96 96)⟩,⟨Z1557,(R Z5345 u96 96),Z1557,Z1557⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5784,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3506,Z6769,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,Z6972,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,(R Z4826 u96 96),Z1070,Z1070⟩,⟨Z1879,Z5476,Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R Z6030 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4199,(R Z7132 u74 74),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R (R Z4983 u96 96) u109 109),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,(R Z5583 u127 127),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6362,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z569 u16 16),(R Z4434 u96 96),Z7491,(R Z569 u16 16)⟩,⟨Z1397,Z5275,Z1397,Z1397⟩,⟨Z2248,Z5660,Z2248,Z2248⟩,⟨Z3341,Z6620,Z3341,Z3341⟩⟩,⟨⟨Z859,(R Z4644 u109 109),(R Z7723 u108 108),Z859⟩,⟨(R (R Z1605 u79 79) u127 127),Z5380,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),(R Z5826 u109 109),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,Z6824,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,Z7000,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R Z4848 u127 127),Z1106,Z1106⟩,⟨(R Z1923 u109 109),Z5504,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2842,(R Z6088 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z392 1),Z4243,(R Z7184 u108 108),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5025,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2076,(R Z5602 u96 96),Z2076,Z2076⟩,⟨(R u121 Z3058 121),Z6416,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z624,(R Z4464 u96 96),Z7543,Z624⟩,⟨(R u84 Z1434 84),Z5304,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2265,Z5699,Z2265,Z2265⟩,⟨Z3388,Z6714,Z3388,Z3388⟩⟩,⟨⟨Z917,(R Z4706 u127 127),(R Z7765 u108 108),Z917⟩,⟨Z1715,Z5410,Z1715,Z1715⟩,⟨(R u35 Z2632 35),(R Z5851 u127 127),(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3609,Z6851,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R Z6859 u108 108),(R u1 Z6 1)⟩,⟨(R Z943 u3 3),(R Z4720 u127 127),(R Z7787 u108 108),(R Z943 u3 3)⟩,⟨Z1729,(R Z5417 u127 127),Z1729,Z1729⟩,⟨(R u116 Z2646 116),Z5857,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,Z7011,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z4865,Z1114,Z1114⟩,⟨Z1937,(R Z5509 u96 96),Z1937,Z1937⟩,⟨Z2854,(R Z6120 u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),(R Z4263 u96 96),Z7212,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5041 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2082,(R Z5608 u96 96),Z2082,Z2082⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6436 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z650 u109 109),Z4478,Z7568,(R Z650 u109 109)⟩,⟨Z1447,(R Z5309 u127 127),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z6727 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z6893 u74 74),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),Z4782,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u35 Z1771 35),(R (R Z5435 u96 96) u109 109),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5956,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z296,Z3976,(R (R Z7049 u74 74) u108 108),Z296⟩,⟨(R u7 Z1141 7),Z4894,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,Z5532,Z1969,Z1969⟩,⟨Z2914,Z6188,Z2914,Z2914⟩⟩,⟨⟨Z500,Z4332,(R Z7283 u108 108),Z500⟩,⟨(R Z1340 u74 74),(R Z5209 u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5626 u96 96) u109 109),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3219 64),Z6504,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4563,Z7624,(R u7 Z720 7)⟩,⟨Z1499,(R Z5327 u96 96),Z1499,Z1499⟩,⟨Z2413,Z5758,Z2413,Z2413⟩,⟨Z3454,Z6750,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R Z6928 u108 108),(R u1 Z42 1)⟩,⟨Z1044,Z4803,Z1044,Z1044⟩,⟨Z1831,(R Z5456 u109 109),Z1831,Z1831⟩,⟨Z2758,Z5996,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),Z4064,(R Z7108 u74 74),(R u71 Z321 71)⟩,⟨Z1177,Z4960,Z1177,Z1177⟩,⟨(R u7 Z1997 7),(R Z5563 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6260,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z546,Z4408,Z7353,Z546⟩,⟨Z1385,(R Z5240 u96 96),Z1385,Z1385⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5642 u96 96) u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),(R Z4619 u127 127),(R Z7684 u108 108),(R u1 Z823 1)⟩,⟨Z1566,(R Z5350 u96 96),Z1566,Z1566⟩,⟨(R u64 Z2462 64),(R Z5791 u109 109),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3525,Z6800,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3780,(R Z6978 u108 108),(R (R Z162 u3 3) u20 20)⟩,⟨Z1076,(R Z4832 u96 96),Z1076,Z1076⟩,⟨Z1895,(R Z5486 u109 109),Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z6052,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4215,(R (R Z7141 u74 74) u108 108),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1224,(R Z4988 u96 96),Z1224,Z1224⟩,⟨Z2059,(R (R Z5590 u96 96) u109 109),Z2059,Z2059⟩,⟨(R u57 Z3020 57),Z6380,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4447 u96 96),Z7513,(R (R Z596 u74 74) u108 108)⟩,⟨Z1406,(R Z5284 u127 127),Z1406,Z1406⟩,⟨Z2253,Z5670,Z2253,Z2253⟩,⟨Z3357,Z6672,Z3357,Z3357⟩⟩,⟨⟨Z884,Z4654,(R Z7737 u108 108),Z884⟩,⟨Z1659,(R Z5392 u109 109),Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5833 u109 109),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3570,Z6833,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z6874 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z952 84),(R Z4730 u127 127),(R Z7812 u108 108),(R u84 Z952 84)⟩,⟨Z1749,Z5421,Z1749,Z1749⟩,⟨(R Z2665 u99 99),(R Z5862 u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z267,Z3858,(R Z7023 u108 108),Z267⟩,⟨Z1121,Z4870,Z1121,Z1121⟩,⟨Z1951,(R (R Z5513 u96 96) u109 109),Z1951,Z1951⟩,⟨(R Z2873 u127 127),(R Z6132 u74 74),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z443,Z4278,(R Z7234 u108 108),Z443⟩,⟨Z1290,Z5048,Z1290,Z1290⟩,⟨(R u57 Z2095 57),(R Z5613 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6456,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4502,Z7588,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5313,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z5730 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R Z6735 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z6898 u74 74),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4786 u96 96),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5439 u96 96),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5964,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3999 u96 96),(R (R Z7064 u74 74) u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z4900 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1975,(R Z5541 u127 127),Z1975,Z1975⟩,⟨(R Z2928 u128 128),Z6200,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z517 u3 3),(R Z4370 u96 96),Z7291,(R Z517 u3 3)⟩,⟨Z1349,(R Z5222 u96 96),Z1349,Z1349⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5630 u96 96) u109 109),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6518 u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u80 Z795 80),Z4582,Z7637,(R u80 Z795 80)⟩,⟨(R u126 Z1544 126),Z5338,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2423,Z5772,Z2423,Z2423⟩,⟨Z3491,Z6755,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z6950,(R u65 Z62 65)⟩,⟨Z1051,Z4811,Z1051,Z1051⟩,⟨(R u116 Z1856 116),Z5467,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2767,Z6010,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z328 71),Z4084,(R Z7118 u74 74),(R u71 Z328 71)⟩,⟨Z1197,Z4969,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5575,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R Z6280 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z554,(R Z4418 u127 127),Z7364,Z554⟩,⟨Z1389,(R Z5245 u96 96),Z1389,Z1389⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5646 u96 96) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3323,(R Z6588 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),(R Z4631 u109 109),Z7694,(R u65 Z845 65)⟩,⟨Z1577,Z5361,Z1577,Z1577⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z5801 u127 127),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3533,Z6808,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),Z3803,Z6986,(R (R Z166 u3 3) u20 20)⟩,⟨Z1088,(R Z4836 u96 96),Z1088,Z1088⟩,⟨Z1903,Z5496,Z1903,Z1903⟩,⟨Z2826,Z6064,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z366 71),Z4220,(R Z7151 u74 74),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),Z5000,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,(R Z5595 u96 96),Z2068,Z2068⟩,⟨(R u57 Z3031 57),Z6392,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z606,(R Z4455 u96 96),Z7526,Z606⟩,⟨(R Z1415 u20 20),(R (R Z5291 u109 109) u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2257,Z5678,Z2257,Z2257⟩,⟨Z3375,Z6688,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z892 84),Z4668,Z7747,(R u84 Z892 84)⟩,⟨(R u35 (R u1 Z1674 1) 35),Z5398,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u116 Z2598 116),(R (R Z5837 u109 109) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3591,Z6840,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3651,(R Z6884 u74 74),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z999 84),Z4737,(R Z7845 u108 108),(R u84 Z999 84)⟩,⟨Z1759,Z5426,Z1759,Z1759⟩,⟨(R u116 Z2697 116),Z5866,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z271,Z3862,(R Z7031 u108 108),Z271⟩,⟨Z1126,(R Z4875 u127 127),Z1126,Z1126⟩,⟨Z1957,(R Z5517 u96 96),Z1957,Z1957⟩,⟨(R Z2877 u127 127),(R Z6152 u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z456,Z4303,Z7252,Z456⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5056 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R Z5618 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z6472,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4531,(R Z7593 u108 108),(R u80 Z680 80)⟩,⟨Z1475,(R Z5319 u109 109),Z1475,Z1475⟩,⟨(R u126 Z2391 126),Z5740,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,(R Z6739 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z6906,(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4790,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨Z2719,Z5978,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),Z4014,(R Z7095 u74 74),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z4932,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z5550 u127 127),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z2946 57),(R Z6220 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z523,Z4383,Z7323,Z523⟩,⟨Z1370,(R Z5227 u109 109),Z1370,Z1370⟩,⟨Z2189,(R Z5634 u96 96),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6536,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R u80 (R Z805 u79 79) 80) u96 96),(R Z4590 u109 109),(R Z7648 u108 108),(R (R u80 (R Z805 u79 79) 80) u96 96)⟩,⟨Z1553,(R Z5342 u96 96),Z1553,Z1553⟩,⟨Z2432,Z5780,Z2432,Z2432⟩,⟨Z3501,(R Z6760 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,Z6961,(R u65 Z68 65)⟩,⟨Z1058,Z4822,Z1058,Z1058⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5473 u109 109),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z2800 126),Z6020,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,Z4114,(R Z7127 u74 74),Z334⟩,⟨(R Z1204 u20 20),(R Z4979 u96 96),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2030,(R Z5580 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6352,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z561,(R Z4427 u96 96),(R Z7384 u108 108),Z561⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨Z2245,(R Z5650 u96 96),Z2245,Z2245⟩,⟨Z3327,Z6612,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z853 65),(R Z4640 u109 109),Z7707,(R u65 Z853 65)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5371,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2515 57),(R Z5815 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,Z6818,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3809,Z6996,(R u84 Z187 84)⟩,⟨Z1103,Z4842,Z1103,Z1103⟩,⟨Z1920,Z5500,Z1920,Z1920⟩,⟨Z2836,Z6080,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z370 71),Z4238,(R (R Z7169 u74 74) u108 108),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),Z5019,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2072,(R Z5599 u96 96),Z2072,Z2072⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,(R Z4460 u96 96),(R Z7535 u108 108),Z620⟩,⟨(R u84 Z1428 84),Z5301,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,(R (R Z5686 u109 109) u127 127),Z2261,Z2261⟩,⟨Z3384,(R Z6700 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u84 Z905 84),Z4683,Z7760,(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),Z5403,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u35 Z2625 35),Z5848,(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3596,Z6845,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R Z6889 u74 74),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4750 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1763,(R Z5431 u96 96),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5870 u127 127),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z292,Z3875,(R Z7043 u74 74),Z292⟩,⟨(R u7 Z1132 7),(R Z4888 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1962,(R Z5524 u109 109),Z1962,Z1962⟩,⟨Z2888,Z6172,Z2888,Z2888⟩⟩,⟨⟨Z462,Z4316,(R Z7261 u108 108),Z462⟩,⟨Z1336,Z5204,Z1336,Z1336⟩,⟨(R Z2131 u109 109),(R Z5622 u96 96),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3208 126),Z6492,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4551 u127 127),(R Z7601 u108 108),(R u80 Z693 80)⟩,⟨Z1495,Z5323,Z1495,Z1495⟩,⟨Z2402,Z5748,Z2402,Z2402⟩,⟨Z3446,(R (R Z6744 u74 74) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,Z6920,(R u1 Z38 1)⟩,⟨Z1028,(R Z4798 u127 127),Z1028,Z1028⟩,⟨(R u35 Z1823 35),Z5452,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5988,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4042,(R Z7101 u74 74),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z4939 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R Z5558 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6244,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4392 u109 109),Z7334,(R Z541 u79 79)⟩,⟨Z1377,(R Z5235 u96 96),Z1377,Z1377⟩,⟨(R u35 Z2200 35),(R Z5638 u96 96),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6554 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R (R u80 (R Z809 u79 79) 80) u96 96),Z4603,(R Z7674 u108 108),(R (R u80 (R Z809 u79 79) 80) u96 96)⟩,⟨Z1559,(R Z5346 u96 96),Z1559,Z1559⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5785 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3517,Z6770,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,Z6973,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,(R Z4827 u96 96),Z1072,Z1072⟩,⟨Z1885,Z5478,Z1885,Z1885⟩,⟨(R u126 Z2809 126),(R Z6032 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4200,(R (R Z7133 u74 74) u108 108),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z4984 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2053,(R Z5585 u127 127),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6364,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4435 u96 96),(R Z7497 u108 108),(R u80 Z577 80)⟩,⟨Z1398,(R Z5276 u127 127),Z1398,Z1398⟩,⟨Z2249,Z5661,Z2249,Z2249⟩,⟨Z3351,Z6628,Z3351,Z3351⟩⟩,⟨⟨Z864,(R (R Z4646 u109 109) u127 127),(R Z7727 u108 108),Z864⟩,⟨Z1611,(R Z5381 u127 127),Z1611,Z1611⟩,⟨(R u121 Z2550 121),(R Z5828 u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,(R Z6825 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,Z7001,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z4854,Z1107,Z1107⟩,⟨Z1924,(R Z5505 u127 127),Z1924,Z1924⟩,⟨Z2848,Z6092,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),Z4248,Z7185,(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5027,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2077,(R Z5603 u96 96),Z2077,Z2077⟩,⟨(R u121 Z3060 121),Z6420,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,(R (R Z4466 u96 96) u127 127),Z7545,Z625⟩,⟨(R u84 Z1435 84),Z5305,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2266,Z5700,Z2266,Z2266⟩,⟨Z3390,Z6719,Z3390,Z3390⟩⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z4707 u127 127),Z7767,(R (R Z938 u3 3) u20 20)⟩,⟨Z1723,(R Z5411 u127 127),Z1723,Z1723⟩,⟨(R u35 Z2633 35),(R Z5852 u127 127),(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3610,(R Z6852 u108 108),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,Z6869,(R u1 Z7 1)⟩,⟨(R u84 Z944 84),Z4724,(R Z7791 u108 108),(R u84 Z944 84)⟩,⟨Z1734,(R Z5418 u96 96),Z1734,Z1734⟩,⟨(R u116 Z2648 116),(R Z5859 u127 127),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R Z7012 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z4866,Z1116,Z1116⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5510 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2855,(R Z6124 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),Z4271,Z7217,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5045,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R (R Z5609 u96 96) u109 109),Z2083,Z2083⟩,⟨(R u116 Z3106 116),Z6440,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4486,Z7572,(R (R Z651 u79 79) u109 109)⟩,⟨Z1459,Z5310,Z1459,Z1459⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3417,Z6730,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R Z6895 u74 74),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),(R Z4783 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u35 Z1773 35),(R Z5436 u96 96),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5958 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z297,Z3983,(R Z7052 u74 74),Z297⟩,⟨(R u7 Z1143 7),Z4895,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1971,(R Z5534 u109 109),Z1971,Z1971⟩,⟨(R u116 Z2916 116),Z6192,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z503,Z4350,Z7284,Z503⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5627 u96 96) u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z6512,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4567,(R Z7627 u108 108),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),Z5330,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2414,Z5759,Z2414,Z2414⟩,⟨Z3456,Z6752,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z6929,(R u1 Z43 1)⟩,⟨Z1046,Z4804,Z1046,Z1046⟩,⟨Z1833,Z5458,Z1833,Z1833⟩,⟨Z2761,Z5998,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),Z4068,(R Z7110 u74 74),(R u71 Z322 71)⟩,⟨Z1182,Z4964,Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R (R Z5565 u109 109) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6264,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4411,(R Z7358 u108 108),Z548⟩,⟨Z1386,(R Z5242 u96 96),Z1386,Z1386⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5643 u96 96),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3320,Z6580,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z825 1),(R Z4623 u109 109),Z7688,(R u1 Z825 1)⟩,⟨Z1568,(R (R Z5351 u96 96) u127 127),Z1568,Z1568⟩,⟨(R u80 Z2484 80),(R Z5794 u109 109),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3527,(R Z6802 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3782,Z6981,(R Z163 u3 3)⟩,⟨Z1077,(R Z4833 u96 96),Z1077,Z1077⟩,⟨Z1897,(R (R Z5487 u109 109) u127 127),Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6056,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R Z7146 u74 74),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R Z4989 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2061,(R Z5591 u96 96),Z2061,Z2061⟩,⟨(R u57 Z3021 57),Z6382,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R Z4448 u96 96),Z7514,Z599⟩,⟨Z1407,(R Z5287 u109 109),Z1407,Z1407⟩,⟨Z2254,(R Z5671 u127 127),Z2254,Z2254⟩,⟨Z3359,(R Z6674 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z885 u20 20),Z4659,Z7743,(R Z885 u20 20)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5395 u109 109),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5834 u109 109) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R Z6835 u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z6875,(R u1 Z15 1)⟩,⟨Z969,(R Z4731 u127 127),(R Z7814 u108 108),Z969⟩,⟨Z1753,Z5422,Z1753,Z1753⟩,⟨(R u116 Z2693 116),Z5863,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z268,Z3859,Z7024,Z268⟩,⟨Z1123,Z4872,Z1123,Z1123⟩,⟨Z1952,(R Z5514 u96 96),Z1952,Z1952⟩,⟨Z2874,(R Z6136 u74 74),Z2874,Z2874⟩⟩,⟨⟨Z452,(R Z4283 u109 109),(R Z7244 u108 108),Z452⟩,⟨Z1296,(R Z5050 u127 127),Z1296,Z1296⟩,⟨(R u57 Z2100 57),(R Z5614 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),Z6460,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4510 u127 127),Z7589,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5314 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R (R Z5731 u109 109) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z6736 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z6900 u74 74),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4787,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u35 (R Z1789 u3 3) 35),(R Z5440 u96 96),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5968,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4002,(R Z7083 u74 74),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z4901,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1976,(R Z5543 u109 109),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6212,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4371 u96 96),Z7314,(R Z518 u3 3)⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R (R Z5631 u96 96) u109 109) u127 127),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6520 u108 108),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u80 Z797 80),(R Z4586 u127 127),(R Z7639 u108 108),(R u80 Z797 80)⟩,⟨(R u126 Z1545 126),(R Z5339 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2425,(R Z5773 u127 127),Z2425,Z2425⟩,⟨Z3495,Z6756,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z6953,(R u65 Z64 65)⟩,⟨Z1053,(R Z4812 u127 127),Z1053,Z1053⟩,⟨Z1857,Z5470,Z1857,Z1857⟩,⟨Z2769,Z6012,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z329 71),Z4086,(R Z7120 u74 74),(R u71 Z329 71)⟩,⟨Z1198,(R Z4971 u109 109),Z1198,Z1198⟩,⟨(R u71 Z2019 71),(R Z5576 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6284,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z555,(R Z4419 u127 127),(R Z7366 u108 108),Z555⟩,⟨Z1390,(R (R Z5246 u96 96) u127 127),Z1390,Z1390⟩,⟨(R Z2241 u99 99),(R Z5647 u96 96),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3324,Z6592,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z847 65),(R Z4632 u109 109),Z7696,(R u65 Z847 65)⟩,⟨Z1578,(R Z5362 u127 127),Z1578,Z1578⟩,⟨Z2507,(R Z5810 u127 127),Z2507,Z2507⟩,⟨Z3534,Z6812,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3805,Z6987,(R u84 Z181 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4837 u96 96) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1909,Z5497,Z1909,Z1909⟩,⟨Z2827,Z6068,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),(R Z4223 u109 109),(R (R Z7159 u74 74) u108 108),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),(R Z5001 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2069,(R Z5596 u96 96),Z2069,Z2069⟩,⟨(R u57 Z3032 57),Z6398,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z4456 u96 96),(R Z7527 u108 108),Z609⟩,⟨(R u84 Z1422 84),Z5296,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2258,(R Z5679 u127 127),Z2258,Z2258⟩,⟨Z3378,(R Z6690 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u84 Z901 84),(R Z4670 u127 127),Z7754,(R u84 Z901 84)⟩,⟨(R u65 Z1692 65),Z5400,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),Z5841,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3593,Z6842,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R Z6885 u74 74),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4738 u96 96),Z7847,(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1760,Z5427,Z1760,Z1760⟩,⟨(R u116 Z2698 116),(R Z5867 u127 127),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z272,Z3863,(R Z7033 u108 108),Z272⟩,⟨Z1127,(R Z4881 u109 109),Z1127,Z1127⟩,⟨Z1959,(R Z5518 u96 96),Z1959,Z1959⟩,⟨Z2878,(R (R Z6154 u74 74) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z458,Z4306,(R Z7253 u108 108),Z458⟩,⟨(R (R Z1313 u30 30) u58 58),Z5193,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R Z5619 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z6476,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z681 80),Z4539,Z7594,(R u80 Z681 80)⟩,⟨Z1476,Z5320,Z1476,Z1476⟩,⟨(R u126 Z2393 126),Z5741,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3439,(R Z6740 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z6913 u108 108),Z35⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4791 u109 109),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u35 Z1819 35),Z5445,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2735,Z5980,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),Z4022,(R Z7096 u74 74),(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z4935,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z5551 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6224,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z529,Z4386,Z7326,Z529⟩,⟨Z1372,Z5230,Z1372,Z1372⟩,⟨(R u35 Z2194 35),(R Z5635 u96 96),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6548,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4594,(R Z7656 u108 108),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1554,(R Z5343 u96 96),Z1554,Z1554⟩,⟨(R (R Z2449 u79 79) u109 109),Z5781,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3503,Z6761,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,Z6965,(R u65 Z71 65)⟩,⟨Z1060,Z4824,Z1060,Z1060⟩,⟨Z1871,Z5474,Z1871,Z1871⟩,⟨(R u126 Z2803 126),Z6026,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,(R Z7128 u74 74),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R Z4981 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2041,Z5581,Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z6356,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z562,(R Z4431 u96 96),Z7387,Z562⟩,⟨Z1394,(R Z5257 u127 127),Z1394,Z1394⟩,⟨Z2246,(R (R Z5651 u96 96) u127 127),Z2246,Z2246⟩,⟨Z3328,(R Z6614 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z854 65),(R Z4642 u109 109),(R Z7708 u108 108),(R u65 Z854 65)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5372 u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5816 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z6819,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z189,Z3818,(R Z6997 u108 108),Z189⟩,⟨Z1104,Z4846,Z1104,Z1104⟩,⟨(R Z1921 u109 109),Z5501,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2839,Z6084,Z2839,Z2839⟩⟩,⟨⟨Z387,Z4239,Z7178,Z387⟩,⟨(R u57 Z1254 57),(R Z5020 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2073,(R (R Z5600 u96 96) u109 109),Z2073,Z2073⟩,⟨(R u121 Z3047 121),Z6410,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,(R Z4462 u96 96),Z7541,Z621⟩,⟨(R u84 Z1429 84),(R Z5302 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2262,Z5691,Z2262,Z2262⟩,⟨Z3385,Z6708,Z3385,Z3385⟩⟩,⟨⟨Z907,Z4688,Z7762,Z907⟩,⟨(R u65 Z1704 65),(R Z5407 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u35 Z2629 35),(R Z5849 u127 127),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3606,Z6848,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z6890 u74 74),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),Z4772,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1764,(R Z5432 u96 96),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5871 u127 127),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z293,Z3881,(R Z7044 u74 74),Z293⟩,⟨(R u7 Z1135 7),Z4891,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨(R u116 Z2905 116),Z6178,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z465,(R Z4320 u96 96),Z7262,Z465⟩,⟨(R Z1337 u74 74),Z5206,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2136,(R Z5623 u96 96),Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z6494,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z703 u74 74),(R Z4552 u127 127),(R Z7608 u108 108),(R Z703 u74 74)⟩,⟨Z1496,Z5324,Z1496,Z1496⟩,⟨Z2404,(R Z5752 u127 127),Z2404,Z2404⟩,⟨Z3447,(R Z6745 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,Z6921,(R u1 Z39 1)⟩,⟨Z1030,Z4799,Z1030,Z1030⟩,⟨(R u35 Z1825 35),(R Z5453 u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5990,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4055,(R (R Z7103 u74 74) u108 108),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1172 71),Z4950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z5559 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6248,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z543,Z4396,Z7337,Z543⟩,⟨Z1378,(R Z5236 u96 96),Z1378,Z1378⟩,⟨(R u35 Z2207 35),(R Z5639 u96 96),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6556 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z811,Z4607,Z7675,Z811⟩,⟨Z1560,(R Z5347 u96 96),Z1560,Z1560⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5786,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3519,Z6774,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,Z6974,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1073,(R Z4828 u96 96),Z1073,Z1073⟩,⟨Z1888,Z5479,Z1888,Z1888⟩,⟨(R u126 Z2812 126),Z6036,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4203 u96 96),(R Z7136 u74 74),(R u7 Z341 7)⟩,⟨Z1212,(R Z4985 u96 96),Z1212,Z1212⟩,⟨Z2054,(R Z5586 u127 127),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6368,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4439 u96 96) u109 109),Z7503,(R u80 Z578 80)⟩,⟨Z1400,Z5280,Z1400,Z1400⟩,⟨Z2250,Z5663,Z2250,Z2250⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩,⟨⟨Z869,(R (R Z4647 u109 109) u127 127),(R Z7729 u108 108),Z869⟩,⟨(R u64 Z1613 64),Z5384,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 Z2551 121),(R Z5829 u109 109),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,Z6828,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,Z7003,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z4857,Z1108,Z1108⟩,⟨Z1925,Z5506,Z1925,Z1925⟩,⟨Z2849,Z6100,Z2849,Z2849⟩⟩,⟨⟨Z410,(R Z4250 u127 127),Z7203,Z410⟩,⟨(R u121 Z1271 121),(R Z5028 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2078,(R Z5605 u96 96),Z2078,Z2078⟩,⟨(R Z3069 u127 127),Z6428,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z631,(R (R Z4467 u96 96) u127 127),(R Z7553 u108 108),Z631⟩,⟨Z1436,(R Z5306 u127 127),Z1436,Z1436⟩,⟨Z2267,Z5702,Z2267,Z2267⟩,⟨Z3410,Z6721,Z3410,Z3410⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z4711,Z7771,(R (R Z940 u3 3) u20 20)⟩,⟨Z1724,(R Z5414 u127 127),Z1724,Z1724⟩,⟨(R u116 Z2640 116),Z5853,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3611,Z6853,Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41458 ok41458)
