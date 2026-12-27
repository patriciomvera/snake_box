import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s40735 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211583) (lf 6494001593950499291158) (lf 90117)) (node (lf 88521290481808) (lf 1144040758518464614) (lf 88521290481808) (lf 88521290481808)) (node (lf 99740291233317385788735498) (lf 116553870213178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 12349038696) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3424615) (lf 7453223284083444187168) (lf 614411)) (node (lf 1053937981793255562) (lf 9371900836136794882072) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396716473473078755344) (lf 1026937269984591936) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 61030076833839) (lf 8191075019440519381000) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 12214255627) (lf 936838889426518052) (lf 10134659219)) (node (lf 101717107957911) (lf 15301640256) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101255893) (lf 8855473095452583051340) (lf 15101255893) (lf 15101255893)) (node (lf 135255098540210) (lf 6272559594774731063308) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10268876937) (lf 112159514787904) (lf 108864000032838) (lf 10268876937)) (node (lf 5570617411) (lf 981884780365168694) (lf 5570617411) (lf 5570617411)) (node (lf 105785658223678075989245982) (lf 9371972930014716657754) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 675621314945531924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3260743) (lf 7453340372176197894166) (lf 1204359)) (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162635) (lf 1144026463994478650) (lf 59928820162635) (lf 59928820162635)) (node (lf 1108016365720846534) (lf 8190984947447971807240) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385041) (lf 3482023) (lf 7453277327278972731424) (lf 385041)) (node (lf 11745452199) (lf 8486511163792654336024) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1035951066443415616) (lf 1728595) (lf 1728595)) (node (lf 140203773485287) (lf 7305658325498614562824) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10268876933) (lf 15033524320) (lf 936849888703545382) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 117661971955796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843353) (lf 8412724220483030745172) (lf 1843353) (lf 1843353)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791))) (node (node (lf 119857170497674) (lf 1026932871938015239) (lf 909834883848290372) (lf 119857170497674)) (node (lf 11953940561512599404548) (lf 1116992771199598646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8265145767599913156766) (lf 9371999954911015813216) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211535) (lf 7453205263087864905748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 6493974574551758274586) (lf 4630814725)) (node (lf 127005875298467) (lf 963853888912834584) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 1117012562409111610) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 3187075) (lf 7674755349754201849888) (lf 1433759)) (node (lf 131953275027600) (lf 9371999915328597213208) (lf 131953275027600) (lf 131953275027600)) (node (lf 1744981) (lf 1117024657037197376) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 8781442887394336833544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985504407) (lf 100064618348598) (lf 936839988938145830) (lf 100615985504407)) (node (lf 35738356244527) (lf 123159932829786) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066907) (lf 9150666041026793046100) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712122552) (lf 7674566187574735667212) (lf 16712122552) (lf 16712122552))) (node (node (lf 2214846487) (lf 1008923973604081750) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 8265105215404137693238) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709957996704) (lf 9372063008604333998182) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277083) (lf 909828289731313684) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3244383) (lf 792718203792261146) (lf 1122439)) (node (lf 7046832137) (lf 1080947480969347096) (lf 7046832137) (lf 7046832137)) (node (lf 14027448519) (lf 1080992560946430010) (lf 14027448519) (lf 14027448519)) (node (lf 129207784521898) (lf 828747002958528520) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715085) (lf 9328607239) (lf 7453250307880231714852) (lf 10805715085)) (node (lf 12013838485) (lf 524346) (lf 12013838485) (lf 12013838485)) (node (lf 65426780905495) (lf 8412697194487219961932) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007735) (lf 7674737322161552801800) (lf 1007735) (lf 1007735))) (node (node (lf 1261025489527685128) (lf 1144014369970962486) (lf 7674701315354766327856) (lf 1261025489527685128)) (node (lf 139650796011694) (lf 136354743648356) (lf 139650796011694) (lf 139650796011694)) (node (lf 761941) (lf 9150621006130030886998) (lf 761941) (lf 761941)) (node (lf 140204310388959) (lf 855785093665898508) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 14027382981) (lf 9150593966940080570422) (lf 14027382981) (lf 14027382981)) (node (lf 1876069) (lf 87969185464352) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 999880488116797460) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 8191102048734865047574) (lf 286731)) (node (lf 1008894837821472912) (lf 1144050654123114616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129206375243971) (lf 125351036977210) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029808136231) (lf 999903578733396030) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3441003) (lf 6494001599448057430048) (lf 1663115)) (node (lf 4228259887) (lf 8486466127796380549144) (lf 4228259887) (lf 4228259887)) (node (lf 15101206735) (lf 1144030862041055296) (lf 15101206735) (lf 15101206735)) (node (lf 110621361578709332567638062) (lf 828752500516749320) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 1138746) (lf 7453250308979743342630) (lf 10403111059)) (node (lf 135802102669479) (lf 16643981376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 9150666036628746534988) (lf 1843415) (lf 1843415)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 119856096297024) (lf 111063023288394) (lf 12416458905)) (node (lf 15235326147) (lf 1080963973643714614) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 9150666044325327929434) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 828747003763834900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3195211) (lf 7453367393773962166294) (lf 1597579)) (node (lf 8338730055520019054755) (lf 7527091320773662916632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710733) (lf 1035944469373550650) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108016365720617126) (lf 5903624711100845686792) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 8781442900588476366880) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 9371954879332323426328) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1144037459110920256) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452495) (lf 747672311913824264) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 15436177510) (lf 7231979452087373643814) (lf 1237015)) (node (lf 136901614297241) (lf 126458065109076) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 7010456379322219577356) (lf 17114783959) (lf 17114783959))) (node (node (lf 6241394715) (lf 1144026464867303500) (lf 8781560015069509140550) (lf 6241394715)) (node (lf 15369543875) (lf 8412634131997808754742) (lf 15369543875) (lf 15369543875)) (node (lf 9371950412022486253726) (lf 8855473108646722584676) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326223) (lf 7453223277486374420500) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3539285) (lf 7453205266386399789082) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1053925882802421784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1080987063388209210) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 7010438362724686807048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 3416479) (lf 936836690403262496) (lf 1187857)) (node (lf 3691405331) (lf 12214337590) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879364) (lf 8265096220299510841420) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577312605488510992432) (lf 936849886690279432) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6715326495144419672198) (lf 1008906381149601846) (lf 909828291207708714) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 131956025983066) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489244826) (lf 8855419057754612645974) (lf 122060489244826) (lf 122060489244826)) (node (lf 1007675) (lf 7674584201973245181964) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 1080981567642140758) (lf 4228112411) (lf 4228112411)) (node (lf 56630151012419) (lf 8855401025763917086774) (lf 56630151012419) (lf 56630151012419)) (node (lf 7181492323) (lf 675614718748180488) (lf 7181492323) (lf 7181492323)) (node (lf 3391773) (lf 1071957876316946452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3408225) (lf 101165405372442) (lf 1122313)) (node (lf 1400875) (lf 8412634115505134338072) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1144046255204073530) (lf 14966972619) (lf 14966972619)) (node (lf 7315742797) (lf 7674539163777948139528) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456905) (lf 83571943882776) (lf 792723701350400036) (lf 11879456905)) (node (lf 1351829) (lf 14630469690) (lf 1351829) (lf 1351829)) (node (lf 14430134471) (lf 9371927886321861476428) (lf 14430134471) (lf 14430134471)) (node (lf 1007715) (lf 8191264170624869285896) (lf 1007715) (lf 1007715))) (node (node (lf 101715094462613) (lf 119856096297018) (lf 909823888732012592) (lf 101715094462613)) (node (lf 1144019320927797406) (lf 136354877866086) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701915) (lf 9150666042126304673878) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204243271870) (lf 7453340366678639755276) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1318945) (lf 1035953267949748324) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 9150611981338590085174) (lf 14027382921) (lf 14027382921)) (node (lf 59930430971973) (lf 91267720347686) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326251) (lf 7453178242589612261398) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 792716004769005590) (lf 548899)) (node (lf 2885984291) (lf 112160387203096) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 136347495432250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214755541699262988326) (lf 5682227753418909384712) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9887797105876965343236) (lf 3244399) (lf 7674593220167616217120) (lf 9887797105876965343236)) (node (lf 7449468971) (lf 9371909843336049639448) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 1117010363385823296) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 7674584199774221926408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 13691314252) (lf 7453277330577507614758) (lf 14161240211)) (node (lf 105015642742935) (lf 119860458373196) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761433) (lf 8855401042256591503444) (lf 1761433) (lf 1761433)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959676955) (lf 131948912050187) (lf 882809987549134910) (lf 3959676955)) (node (lf 14161633475) (lf 954863182198341686) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 8634103170363527299168) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 7674539170375017906196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7674755344256643710998) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 8412535036313332006936) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162573) (lf 1144030862041055290) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274597) (lf 828743704423596040) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433745) (lf 3252619) (lf 936849888300892192) (lf 1433745)) (node (lf 7583703087) (lf 9150611964845915668504) (lf 7583703087) (lf 7583703087)) (node (lf 14295916739) (lf 1117018059967332416) (lf 14295916739) (lf 14295916739)) (node (lf 8855513644349823500462) (lf 7305676339897124077576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447000599) (lf 16643981319) (lf 8191210143922015158310) (lf 47832447000599)) (node (lf 34638576050203) (lf 139652204838996) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 8855464092651374805076) (lf 52232909905995) (lf 52232909905995)) (node (lf 16577650871) (lf 6051252709085342334988) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241394701) (lf 1008922874092453972) (lf 8781650089261079969866) (lf 6241394701)) (node (lf 14295867589) (lf 7896161326730020814902) (lf 14295867589) (lf 14295867589)) (node (lf 53332555735073) (lf 9150639028225121796196) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277079) (lf 7453232284685629177876) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 828753601236353050) (lf 11074183301)) (node (lf 2617548809) (lf 918817891968090136) (lf 2617548809) (lf 2617548809)) (node (lf 7449747535) (lf 1053967664244621370) (lf 7449747535) (lf 7449747535)) (node (lf 109412288167125515646877738) (lf 7674521149379438624776) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5435957261) (lf 3539325) (lf 6494001601647080685604) (lf 5435957261)) (node (lf 1466531) (lf 119858981978166) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509764628) (lf 8855392030659290234956) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16175186096) (lf 7305766411889671651336) (lf 16175186096) (lf 16175186096))) (node (node (lf 7896026205551422750854) (lf 1053942377691824182) (lf 855785096081817648) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 126458870415456) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321755) (lf 9150593984532266614870) (lf 6510321755) (lf 6510321755)) (node (lf 893021) (lf 7453232280287582666764) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 1008926172627337306) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 8412697182392592056374) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 747672313188892680) (lf 15369789635) (lf 15369789635)) (node (lf 3178785) (lf 8191210134026410508308) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 8781559990880253329434) (lf 9731907717)) (node (lf 10994736874783047434250) (lf 9150503878454858579992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040845519) (lf 1008918473160097856) (lf 16040845519) (lf 16040845519)) (node (lf 13429734148749317144652) (lf 6125039683181291503624) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14027202705) (lf 1008889888475185176) (lf 936849888569327652) (lf 14027202705)) (node (lf 34638307581975) (lf 16107044922) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650887) (lf 8855446073854818779212) (lf 16577650887) (lf 16577650887)) (node (lf 679987) (lf 999873891047030792) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 126453166161978) (lf 882809992917844030) (lf 10805780631)) (node (lf 1441187619047604256) (lf 139653681234026) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701903) (lf 8486511200076538052698) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162371) (lf 7674755338759085572108) (lf 3162371) (lf 3162371))) (node (node (lf 4362346521) (lf 1080989264223535204) (lf 4362346521) (lf 4362346521)) (node (lf 1613961) (lf 9371981917422762115126) (lf 1613961) (lf 1613961)) (node (lf 107598678076771388835266596) (lf 909823889604427824) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 828750302432985110) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 936849887629803542) (lf 1204357)) (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (node (lf 8634058124478159274122) (lf 1026932871938015290) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135805726941383) (lf 7010393326728413020168) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112159850864778) (lf 3342703) (lf 7453250305681208459296) (lf 112159850864778)) (node (lf 11879702699) (lf 8855419023669752184856) (lf 11879702699) (lf 11879702699)) (node (lf 16175079633) (lf 1080983764853276736) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058063) (lf 6272640657369000624136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5704458261) (lf 14362001419) (lf 855785095410728998) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 128656551526476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239449) (lf 8412697198885266473044) (lf 15101239449) (lf 15101239449)) (node (lf 7986798679) (lf 7010438364923710062604) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 139647305891904) (lf 8191264200311683235902) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 1026920777310011446) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612319) (lf 8855473106447699329120) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195149) (lf 6493974571253223391252) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 999881587628425238) (lf 4630585349)) (node (lf 6912532515) (lf 9150404799263056248856) (lf 6912532515) (lf 6912532515)) (node (lf 114912724082829) (lf 1008926169741606970) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642341) (lf 666607518621007880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695883) (lf 3449251) (lf 855771897110446112) (lf 1695883)) (node (lf 11216124835161333678096) (lf 9150620972045170425880) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 1144040757645852736) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 7010555456314998652936) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 17046683659) (lf 7674755353052736733222) (lf 84023517546404981246148614)) (node (lf 11585104751532957843482) (lf 126458199326806) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357961290) (lf 8855473099850629562452) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1693419988264583272) (lf 828750301761896460) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279072873453092876) (lf 1117009264881107028) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 14295801989) (lf 8486457137089800208438) (lf 14295801989) (lf 14295801989)) (node (lf 15101321425) (lf 9372063007504822370404) (lf 15101321425) (lf 15101321425)) (node (lf 3522841) (lf 7010555462912068419604) (lf 3522841) (lf 3522841)))) (node (node (node (lf 73735) (lf 3473755) (lf 8191102050933888303130) (lf 73735)) (node (lf 7046750217) (lf 1008889885857677336) (lf 7046750217) (lf 7046750217)) (node (lf 6375989319) (lf 1053968763756265530) (lf 6375989319) (lf 6375989319)) (node (lf 129207851638955) (lf 5903651732698609958920) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 3441023) (lf 7674593222366639472676) (lf 3288604689)) (node (lf 1515699) (lf 128655075131446) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 8634040108973627719756) (lf 14295802005) (lf 14295802005)) (node (lf 974965) (lf 8781505937789120135176) (lf 974965) (lf 974965))) (node (node (lf 18143619768329) (lf 1116992771199516679) (lf 1071957878195994672) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 139653010145376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321749) (lf 9150611998930776129622) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 828759097855049740) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966595743) (lf 1117012563684425818) (lf 14966595743) (lf 14966595743)) (node (lf 15503843527) (lf 8412724203990356328502) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 101165808132128) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 3457381) (lf 828752502127362080) (lf 1138699)) (node (lf 95668988559498) (lf 8486457120597125791768) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192721) (lf 1144026463994478656) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574823) (lf 7010483398720960593928) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 1116976279532273688) (lf 7453340379872779288612) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 14227767360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631447) (lf 8855464088253328293964) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 136348502523962) (lf 999903583229689918) (lf 88520954912905)) (node (lf 4765294659) (lf 100059853570102) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 9371954915616207143002) (lf 69825364418639) (lf 69825364418639)) (node (lf 3252619) (lf 5682272796012252938260) (lf 3252619) (lf 3252619))) (node (node (lf 6510092321) (lf 1144039659006836836) (lf 6510092321) (lf 6510092321)) (node (lf 58829979623499) (lf 9150666024534118629430) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369781412) (lf 104465953677374) (lf 15369781412) (lf 15369781412)) (node (lf 3391803) (lf 720658410730946582) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 828753600967917590) (lf 155653)) (node (lf 1008894837821472912) (lf 1080992562758418538) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 113813212455107) (lf 117653516058682) (lf 113813212455107) (lf 113813212455107)) (node (lf 61029942616135) (lf 130854232744046) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155211) (lf 3457383) (lf 7674584212968361459744) (lf 1155211)) (node (lf 1433647) (lf 8043744270026546003992) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1035944469373550656) (lf 14027448525) (lf 14027448525)) (node (lf 69826438291535) (lf 720650714149552136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 12214951990) (lf 1071946878650482724) (lf 10403094675)) (node (lf 105015777091751) (lf 15435874368) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761493) (lf 9150621000632472748108) (lf 1761493) (lf 1761493)) (node (lf 991349) (lf 6493920523659648335884) (lf 991349) (lf 991349))) (node (node (lf 12416393365) (lf 116557292929088) (lf 1071965575314260038) (lf 12416393365)) (node (lf 6644392003) (lf 1008906378532044854) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195735) (lf 9150621008329054142554) (lf 123710025195735) (lf 123710025195735)) (node (lf 3449251) (lf 6051225691885624573972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3293511) (lf 7674701301061115166742) (lf 1335431)) (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 981901273039798330) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720846502) (lf 630578721601978376) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 3539313) (lf 7674638256163890004000) (lf 647185)) (node (lf 12819226795) (lf 8634085116382599184408) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1053965465221333056) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 7453232278088559411208) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295441557) (lf 15301640199) (lf 999900283486847014) (lf 14295441557)) (node (lf 9076653868811560468630) (lf 119860995244116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950489) (lf 8486511196778003169364) (lf 16711950489) (lf 16711950489)) (node (lf 16712130775) (lf 6125012663782550487052) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590588432522) (lf 1026932871938015243) (lf 1071964470836527172) (lf 981871590588432522)) (node (lf 11953940565911115702276) (lf 1144014369366474806) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9371954918371161194654) (lf 9150666047623862812768) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244303) (lf 7674566191972782178324) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 828750302701420570) (lf 9463472261)) (node (lf 127005875364007) (lf 981868287690752024) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 1144034160575987770) (lf 114362968260748) (lf 114362968260748)) (node (lf 61030211084331) (lf 6272568599774962565128) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695903) (lf 3219847) (lf 8191264183819008819232) (lf 1695903)) (node (lf 16107577488) (lf 9150666008041444212760) (lf 16107577488) (lf 16107577488)) (node (lf 51132995625029) (lf 1144046255204073536) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856716849) (lf 855785093397463048) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 954863185621057590) (lf 999890383721447462) (lf 118209782161559)) (node (lf 35738356244511) (lf 125358956118106) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 9372062998708729348180) (lf 122610245001371) (lf 122610245001371)) (node (lf 1040507) (lf 720652913172807692) (lf 1040507) (lf 1040507))) (node (node (lf 4228128799) (lf 1026938372113596502) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 8412679167994082541622) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 9150666053121420951658) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 936849887495585812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3277151) (lf 855785094605422618) (lf 1237127)) (node (lf 1333122667527847972) (lf 1116976278525181976) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14966989007) (lf 1117021358502264890) (lf 14966989007) (lf 14966989007)) (node (lf 1071985919098699946) (lf 7010456377123196321800) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 136348770959367) (lf 828759099465662500) (lf 11879456909)) (node (lf 1515685) (lf 13690830906) (lf 1515685) (lf 1515685)) (node (lf 12618104422856248672326) (lf 8486484170782192386124) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974947) (lf 8191246156226359771144) (lf 974947) (lf 974947))) (node (node (lf 1261025489527668744) (lf 1144014369366392843) (lf 855780693203468336) (lf 1261025489527668744)) (node (lf 139650796011678) (lf 139653278580836) (lf 139650796011678) (lf 139650796011678)) (node (lf 761933) (lf 9371981935014948159574) (lf 761933) (lf 761933)) (node (lf 140204310257855) (lf 909828289194442764) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579351) (lf 1080987065200279648) (lf 14966579351) (lf 14966579351)) (node (lf 1630405) (lf 9371954895824997842998) (lf 1630405) (lf 1630405)) (node (lf 59930430972003) (lf 101166210785318) (lf 59930430972003) (lf 59930430972003)) (node (lf 3244331) (lf 5903651740395191353366) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 747680008495218710) (lf 548875)) (node (lf 123156108083344) (lf 100065759117336) (lf 123156108083344) (lf 123156108083344)) (node (lf 129207314784459) (lf 126450682822714) (lf 129207314784459) (lf 129207314784459)) (node (lf 65427854647335) (lf 104461859881022) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155085) (lf 3457387) (lf 828753601639006240) (lf 1155085)) (node (lf 7449485359) (lf 8634040080386325397528) (lf 7449485359) (lf 7449485359)) (node (lf 16174948559) (lf 981902372551442496) (lf 16174948559) (lf 16174948559)) (node (lf 110621361578709332299202606) (lf 7010501413119470108680) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013723795) (lf 1105984) (lf 8191120071929467584550) (lf 12013723795)) (node (lf 105015642841255) (lf 17046683712) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950551) (lf 8412679184486756958292) (lf 16711950551) (lf 16711950551)) (node (lf 8523817079) (lf 7305577262904345001996) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393353) (lf 125351036977159) (lf 114361558171728) (lf 12416393353)) (node (lf 13624729795) (lf 1116992771199549494) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862871) (lf 9372026973210245202010) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 7010456383720266088468) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3244363) (lf 7674728322658879438870) (lf 1335443)) (node (lf 1351717) (lf 7822239225953552613400) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 1053958868151468090) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 6051198663690790535176) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187979) (lf 3473779) (lf 855785095008075808) (lf 1187979)) (node (lf 16040583343) (lf 8486529178191163850776) (lf 16040583343) (lf 16040583343)) (node (lf 102157552558725185994768402) (lf 1035953265466703936) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238247673875) (lf 15704612970) (lf 7305766428382346068006) (lf 30238247673875)) (node (lf 16711622809) (lf 128657088397396) (lf 16711622809) (lf 16711622809)) (node (lf 52233044189211) (lf 9371954912317672259668) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783927) (lf 7305604284502109274124) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111373) (lf 963886877550231636) (lf 999907975907491910) (lf 1812111373)) (node (lf 117111747289283) (lf 8486421108292781178934) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 9150621013826612281444) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 6494001592850987663380) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 7674566195271317061658) (lf 10000375941)) (node (lf 1035927981531652230) (lf 1080947480969297944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1117015860944044090) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609034) (lf 7231799291609604079624) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1140957193) (lf 3441021) (lf 8781587015776552484896) (lf 1140957193)) (node (lf 3959840803) (lf 112162400469046) (lf 3959840803) (lf 3959840803)) (node (lf 12544308438262509879316) (lf 8412670172889455689804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13577312604388730732592) (lf 999900281473581064) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7895918115861830975622) (lf 1026920779927552054) (lf 101166479114282) (lf 7895918115861830975622)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489179290) (lf 9150566962934502342742) (lf 122060489179290) (lf 122060489179290)) (node (lf 1007725) (lf 6494001588452941152268) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 56630687883331) (lf 9150548930943806783542) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024035) (lf 675614719150833672) (lf 6913024035) (lf 6913024035)) (node (lf 3440925) (lf 7231979442191768993812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1677795333) (lf 3440993) (lf 7453340374375221149722) (lf 1677795333)) (node (lf 58827831894059) (lf 8486421091800106762264) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1144050653250650170) (lf 16040714443) (lf 16040714443)) (node (lf 7584194661) (lf 8191047997842755108872) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940553) (lf 83571943931928) (lf 8781442902787499622436) (lf 14026940553)) (node (lf 101167016476820) (lf 15033172026) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430134423) (lf 8412724216084984234060) (lf 14430134423) (lf 14430134423)) (node (lf 1007699) (lf 909801898499457032) (lf 1007699) (lf 1007699))) (node (node (lf 10268893333) (lf 123154631229498) (lf 936845486496284720) (lf 10268893333)) (node (lf 35738356162593) (lf 139653412798566) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690001999) (lf 9372026971011221946454) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204243140798) (lf 8191210129628363997196) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214846489) (lf 1053967666459263076) (lf 2214846489) (lf 2214846489)) (node (lf 1630345) (lf 9371972910223507357750) (lf 1630345) (lf 1630345)) (node (lf 57731139018789) (lf 101166881873968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 855785094336987158) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 116558433779736) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 954875276826345530) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143526599) (lf 5903588682303826657288) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112709673787525) (lf 3260783) (lf 8191102054232423186464) (lf 112709673787525)) (node (lf 4228243495) (lf 8265123213309972791320) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 1144031961552699456) (lf 14027432081) (lf 14027432081)) (node (lf 132507192090831) (lf 8191093033839028895752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 13691347020) (lf 7674638259462424887334) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 123158993305676) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711868569) (lf 9150548947436481200212) (lf 16711868569) (lf 16711868569)) (node (lf 8523800679) (lf 666609717644263436) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107160603) (lf 131950724382784) (lf 7453376422963449479230) (lf 6107160603)) (node (lf 15235375299) (lf 963870381587300406) (lf 15235375299) (lf 15235375299)) (node (lf 140202699612375) (lf 8855464099248444571744) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3178833) (lf 8191264178321450680342) (lf 872488965)) (node (lf 125355399856260) (lf 8486322012608304431128) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 1026938369496236090) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642343) (lf 7010429355525432049672) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695889) (lf 3375481) (lf 999900283084193824) (lf 1695889)) (node (lf 4362477585) (lf 9371972893730832941080) (lf 4362477585) (lf 4362477585)) (node (lf 14295916691) (lf 1144039658134208576) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 7453250292487068925960) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47832447049751) (lf 16643981323) (lf 855775195645329446) (lf 47832447049751)) (node (lf 32439015923739) (lf 119861129461846) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 9150611997831264501844) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372063017957162926262) (lf 6125039685380314759180) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6241296397) (lf 1026937272601968724) (lf 1071978764487688286) (lf 6241296397)) (node (lf 15369609413) (lf 8043735279319965663286) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457348688) (lf 9371999957110039068772) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293463) (lf 747678908983590932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 7010510430214329516058) (lf 13221666949)) (node (lf 7046750245) (lf 954846689523925016) (lf 7046750245) (lf 7046750245)) (node (lf 5302214727) (lf 1080989262411497530) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 8191029983444245594120) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 3359103) (lf 828753601907441700) (lf 2214731785)) (node (lf 1466515) (lf 123157516910646) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 9150539935839179931724) (lf 14295916741) (lf 14295916741)) (node (lf 132507124760752) (lf 7453340364479616499720) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1253401) (lf 1080963975187660854) (lf 909828291610361904) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 128657893703776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869909) (lf 9371954913417183887446) (lf 6241869909) (lf 6241869909)) (node (lf 1711434936395595868) (lf 7674593209172499939340) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10805829787) (lf 1026940571136852058) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504854511622) (lf 8855419040162426601526) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 855758704245981192) (lf 15369789603) (lf 15369789603)) (node (lf 3211553) (lf 855765300040679444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10268778629) (lf 3375461) (lf 6125057710773940551712) (lf 10268778629)) (node (lf 10994736881380318601226) (lf 9371864807339775852568) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1712209) (lf 1026932871938015296) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 6272613635771236352008) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 1035911486239457304) (lf 101166076461092) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 16643981370) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 9150593979034708475980) (lf 14430036119) (lf 14430036119)) (node (lf 111830139851395718072385586) (lf 8781650052977196253192) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094462601) (lf 128652189450298) (lf 891817192172601406) (lf 101715094462601)) (node (lf 1441187619047604256) (lf 136355548954736) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 52232909938767) (lf 8634085152666482901082) (lf 52232909938767) (lf 52232909938767)) (node (lf 3187075) (lf 8191264172823892541452) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 1117018061242564708) (lf 6509830169) (lf 6509830169)) (node (lf 1712265) (lf 8855491097756464660534) (lf 1712265) (lf 1712265)) (node (lf 107598678076773038304034852) (lf 96764875833392) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424567) (lf 7010483406417541988374) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 999900282413105174) (lf 1335429)) (node (lf 12013838499) (lf 125354526933016) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1035940071326974010) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 7231754255613330292744) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112159649513604) (lf 3408241) (lf 828759099197227040) (lf 112159649513604)) (node (lf 11879702695) (lf 9150566928849641881624) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 1117012562409111616) (lf 15101206673) (lf 15101206673)) (node (lf 132507192058031) (lf 6494001586253917896712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704425477) (lf 14630871130) (lf 882806693175001126) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040021) (lf 8486484175180238897236) (lf 2040021) (lf 2040021)) (node (lf 7986798647) (lf 7231799293808627335180) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194820755) (lf 954875280517398604) (lf 909831585313407038) (lf 120407194820755)) (node (lf 55531042086981) (lf 1035927976698970166) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699579599) (lf 9150621011627589025888) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 828750302298767380) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 6051252716781923729434) (lf 2483134469)) (node (lf 6912663591) (lf 9371765728147973521432) (lf 6912663591) (lf 6912663591)) (node (lf 112713566560397) (lf 1026940568519524410) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161893) (lf 5682272789415183171592) (lf 7584161893) (lf 7584161893))) (node (node (lf 1302663) (lf 3473785) (lf 882793494874718240) (lf 1302663)) (node (lf 11879694480) (lf 9371981900930087698456) (lf 11879694480) (lf 11879694480)) (node (lf 14698569923) (lf 1080992560946430016) (lf 14698569923) (lf 14698569923)) (node (lf 62129856946281) (lf 7453277314084833198088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279848181766) (lf 17046790270) (lf 8191264187117543702566) (lf 84023517546408279848181766)) (node (lf 11585104749883086422042) (lf 131955757547606) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608357357961242) (lf 9150621005030519259220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 206716307161204) (lf 7010483400919983849484) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1279072873855746060) (lf 1117009265149542484) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 15369543813) (lf 8855392018564662329398) (lf 15369543813) (lf 15369543813)) (node (lf 15101321377) (lf 8855491124144743727206) (lf 15101321377) (lf 15101321377)) (node (lf 3162395) (lf 7453277320681902964756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3490139) (lf 7453250302382673575962) (lf 188423)) (node (lf 3288637449) (lf 1026904284635594776) (lf 3288637449) (lf 3288637449)) (node (lf 7449731143) (lf 1080990361923141690) (lf 7449731143) (lf 7449731143)) (node (lf 130857656139978) (lf 6125012661583527231496) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436088337) (lf 3473791) (lf 747687705076613156) (lf 5436088337)) (node (lf 12416606373) (lf 131953610063926) (lf 12416606373) (lf 12416606373)) (node (lf 117112082825364) (lf 9150548943038434689100) (lf 117112082825364) (lf 117112082825364)) (node (lf 958563) (lf 7453367386077380771848) (lf 958563) (lf 958563))) (node (node (lf 18143619751945) (lf 1116992772206690358) (lf 7231979457584931782704) (lf 18143619751945)) (node (lf 140200551833775) (lf 126459138850916) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321741) (lf 9371972927815693402198) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529086) (lf 7010555458514021908492) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671579287) (lf 1144034161448697946) (lf 10671579287) (lf 10671579287)) (node (lf 15503909063) (lf 8486511180285328752694) (lf 15503909063) (lf 15503909063)) (node (lf 15772442819) (lf 101165808181280) (lf 15772442819) (lf 15772442819)) (node (lf 3260711) (lf 7674755343157132083220) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3506533) (lf 7010501426313609642016) (lf 106507)) (node (lf 1053937981793255562) (lf 8634031073187070640152) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396644407632502292496) (lf 963886874261880896) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856897071) (lf 7231844327605877866504) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812127763) (lf 1116976279800709144) (lf 7674701308757696561188) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 14362001472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 9150611993433217990732) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349909) (lf 136348770959418) (lf 104465953521726) (lf 101715631349909)) (node (lf 5033730115) (lf 918834384642457654) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 8486529214475047567450) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260675) (lf 6493929535256949604372) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 1053968765970890854) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979639883) (lf 9372026953419035902006) (lf 58829979639883) (lf 58829979639883)) (node (lf 125909249589412) (lf 108864000188486) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440955) (lf 7010501420816051503126) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 7010510428015306260502) (lf 548869)) (node (lf 123156108132504) (lf 1117021359777448042) (lf 123156108132504) (lf 123156108132504)) (node (lf 120410416455883) (lf 119852807749690) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616103) (lf 909831586185822270) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1269899) (lf 3359083) (lf 8191093047033168429088) (lf 1269899)) (node (lf 3288719403) (lf 8265105198911463276568) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1080980466318344256) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291503) (lf 6125057697579801018376) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 475143) (lf 828755801064947750) (lf 12013707411)) (node (lf 105015777091735) (lf 15704342592) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711868629) (lf 9371981929517390020684) (lf 16711868629) (lf 16711868629)) (node (lf 958565) (lf 828743704692031500) (lf 958565) (lf 958565))) (node (node (lf 101715631349897) (lf 116557561364544) (lf 936859785516154954) (lf 101715631349897)) (node (lf 13624713411) (lf 1026920777309962294) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195727) (lf 9150639022727563657306) (lf 123710025195727) (lf 123710025195727)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8191210135125922136086) (lf 1204363)) (node (lf 12013887651) (lf 819738698957897752) (lf 12013887651) (lf 12013887651)) (node (lf 59928551710789) (lf 1008922871206674490) (lf 59928551710789) (lf 59928551710789)) (node (lf 1071983720075411622) (lf 8781280757807751200776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 647199) (lf 3359091) (lf 8191147090228696973344) (lf 647199)) (node (lf 16040452267) (lf 8855446045267516456984) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1080987063388209216) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485263) (lf 7674593206973476683784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408773) (lf 15301959780) (lf 101166210678822) (lf 14295408773)) (node (lf 12416639129) (lf 123159530176596) (lf 12416639129) (lf 12416639129)) (node (lf 2039961) (lf 8634085149367948017748) (lf 2039961) (lf 2039961)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214813717) (lf 1035940073810214988) (lf 7674755370644922777670) (lf 2214813717)) (node (lf 13758931139) (lf 7822338321638029361206) (lf 13758931139) (lf 13758931139)) (node (lf 9371954918371161129118) (lf 9372026976508780085344) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260687) (lf 720657311219318804) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 7010483408616565243930) (lf 10000343173)) (node (lf 819750800901554310) (lf 1008889885857628184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 1026943867054456890) (lf 112713499443340) (lf 112713499443340)) (node (lf 59930565173291) (lf 6493929528659879837704) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695919) (lf 3375485) (lf 909815092638990368) (lf 1695919)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1144050653250650176) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 891813890416492552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 963870384875814966) (lf 8781650069469870669862) (lf 118209782145171)) (node (lf 69823350956091) (lf 126458467762266) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007723) (lf 7010501415318493364236) (lf 1007723) (lf 1007723))) (node (node (lf 6375612447) (lf 1035945571099918422) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 8486466144289054965814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 9372063010803357253738) (lf 6913040483) (lf 6913040483)) (node (lf 3326235) (lf 999900282278887444) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3318163) (lf 909828290133966874) (lf 1368199)) (node (lf 1333122666856742920) (lf 1143997876692058136) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16040730831) (lf 1144042956669141050) (lf 16040730831) (lf 16040730831)) (node (lf 7584194667) (lf 7305604282303086018568) (lf 7584194667) (lf 7584194667))) (node (node (lf 14026940557) (lf 10200743947) (lf 7010555471708161441828) (lf 14026940557)) (node (lf 1515669) (lf 14227767354) (lf 1515669) (lf 1515669)) (node (lf 12618104422856248672278) (lf 8855419052257054507084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974931) (lf 8781541966586139164680) (lf 974931) (lf 974931))) (node (node (lf 88520954929301) (lf 9328656442) (lf 7453376415266868084784) (lf 88520954929301)) (node (lf 139650795946142) (lf 128658296356966) (lf 139650795946142) (lf 139650795946142)) (node (lf 1826911) (lf 9150639020528540401750) (lf 1826911) (lf 1826911)) (node (lf 140203773386943) (lf 936849886958714892) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14966841503) (lf 1117015862219309152) (lf 14966841503) (lf 14966841503)) (node (lf 13356277897) (lf 8486529194683838267446) (lf 13356277897) (lf 13356277897)) (node (lf 57731139264581) (lf 101166210834470) (lf 57731139264581) (lf 57731139264581)) (node (lf 3260715) (lf 6125012669280108625942) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 7453250300183650320406) (lf 286739)) (node (lf 1335331) (lf 10201022488) (lf 1335331) (lf 1335331)) (node (lf 129206509461699) (lf 128649974513722) (lf 129206509461699) (lf 129206509461699)) (node (lf 108203214782563847118798918) (lf 5460866824533992112136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5167521805) (lf 3195245) (lf 7010510433512864399392) (lf 5167521805)) (node (lf 3154468903) (lf 8855401009271242670104) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 1026938369496236096) (lf 132506252353743) (lf 132506252353743)) (node (lf 110621361574202983892762670) (lf 7305649318299359805448) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161207443) (lf 524299) (lf 828759099599880230) (lf 14161207443)) (node (lf 105015642841239) (lf 116561923440716) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255833) (lf 8486466160781729382484) (lf 15101255833) (lf 15101255833)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 6789122479188201341064) (lf 125353654517824) (lf 122058139566174) (lf 6789122479188201341064)) (node (lf 14161600707) (lf 1144014369366425654) (lf 14161600707) (lf 14161600707)) (node (lf 140202833862863) (lf 9372063002007264231514) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 7305604288900155785236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3260747) (lf 8781532967083465801750) (lf 1597587)) (node (lf 6778298403) (lf 7896026202248525037592) (lf 6778298403) (lf 6778298403)) (node (lf 44535388872717) (lf 1080980466318344250) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243941) (lf 6124985639985762959368) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 3506547) (lf 891813892027105312) (lf 1187975)) (node (lf 1450033) (lf 8634103130781108699160) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1053967664244621376) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 828755799051681800) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 30238650343447) (lf 16107044871) (lf 7453340380972290916390) (lf 30238650343447)) (node (lf 136351858475160) (lf 131955623329876) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398278171) (lf 8486529211176512684116) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 7453178237092054122508) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214764557) (lf 963886877818667092) (lf 8781650087062056714310) (lf 2214764557)) (node (lf 125907840311491) (lf 9150503894947532996662) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051105) (lf 9371981942711529554020) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 7453223280784909303834) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1116976278525132824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1144037459110920250) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609002) (lf 7305586267904576503816) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731789) (lf 3473789) (lf 999887085186564128) (lf 2214731789)) (node (lf 11289668611578869858322) (lf 116560447045686) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12544308434414017740820) (lf 8486457149184428113996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507191877809) (lf 101164197412872) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026202252887867526) (lf 1035927978913873974) (lf 882798992432857130) (lf 7896026202252887867526)) (node (lf 69823350956063) (lf 139652607492186) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410617757850) (lf 8412724221582542372950) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007709) (lf 828753600296828940) (lf 1007709) (lf 1007709))) (node (node (lf 4228112407) (lf 1117010364661170262) (lf 4228112407) (lf 4228112407)) (node (lf 56630687948871) (lf 9371909859828724056118) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504023779) (lf 720650715021967368) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 7453340371076686266388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1677860873) (lf 3490145) (lf 8191210137324945391642) (lf 1677860873)) (node (lf 58827831861283) (lf 8633995044390051610648) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972615) (lf 954875276826345536) (lf 14966972615) (lf 14966972615)) (node (lf 7584194637) (lf 8781343808202534502408) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 954846692946640920) (lf 855785095276511268) (lf 11879587985)) (node (lf 1499191) (lf 15301640250) (lf 1499191) (lf 1499191)) (node (lf 14967038151) (lf 8486511192379956658252) (lf 14967038151) (lf 14967038151)) (node (lf 811091) (lf 8781559980984648679432) (lf 811091) (lf 811091))) (node (node (lf 88520954929289) (lf 125351036928011) (lf 999895881279586352) (lf 88520954929289)) (node (lf 175926223028272) (lf 131957099724906) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701911) (lf 9372062999808240975958) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203706269886) (lf 855760901994168332) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4362346527) (lf 1080989262411497479) (lf 4362346527) (lf 4362346527)) (node (lf 1712325) (lf 8855473083357955145782) (lf 1712325) (lf 1712325)) (node (lf 107598678076773038304280644) (lf 101166881923120) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277107) (lf 6125039690877872898070) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 891813891356016662) (lf 1106053)) (node (lf 3422904355) (lf 117657945423896) (lf 3422904355) (lf 3422904355)) (node (lf 8634058124478226456714) (lf 981896874993221690) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407143526567) (lf 6124949611188743929864) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 79174300680324) (lf 3285391) (lf 747685506053357600) (lf 79174300680324)) (node (lf 7449468967) (lf 8412697165899917639704) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 1008926169741606976) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090799) (lf 738665112659066888) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 14227767307) (lf 8191147093527231856678) (lf 1220629)) (node (lf 135802505322647) (lf 125358016593996) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843413) (lf 9371909876321398472788) (lf 1843413) (lf 1843413)) (node (lf 8523800663) (lf 8781316788803793485836) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959644179) (lf 136348502523968) (lf 891817186803892286) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 981884780365217846) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099679) (lf 9150612004428334268512) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 6125039689778361270292) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 909809595080851478) (lf 1409359877)) (node (lf 1368103) (lf 8633895965198249279512) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 1117010363385823290) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161895) (lf 7453151213295266594824) (lf 7584161895) (lf 7584161895))) (node (node (lf 1302667) (lf 3408249) (lf 101165808025632) (lf 1302667)) (node (lf 7583834161) (lf 8634112137980363456536) (lf 7583834161) (lf 7583834161)) (node (lf 14698602707) (lf 1080990361923141696) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 8191120055436793167880) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84022336846697872777953286) (lf 16644137080) (lf 7453376409769309945894) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 123159664394326) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 9371972926716181774420) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 1279072873855795220) (lf 1035944471588290644) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 13758931077) (lf 8265096208204882935862) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457348640) (lf 9150666049822886068324) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326231) (lf 7453250299084138692628) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 7305658335394219212826) (lf 13221798021)) (node (lf 3288653833) (lf 963853888912883736) (lf 3288653833) (lf 3288653833)) (node (lf 6375989323) (lf 1117018059967332410) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 675614717875765256) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 3383707) (lf 7010510435711887654948) (lf 3288473609)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 14295916693) (lf 9371900864724097204300) (lf 14295916693) (lf 14295916693)) (node (lf 132507124760752) (lf 8191210127429340741640) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 18143619768341) (lf 1080963973643681803) (lf 936849889374634032) (lf 18143619768341)) (node (lf 96114251527134608856825886) (lf 131956428636256) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6241869901) (lf 8486529212276024311894) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 747674510937079820) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 1035947770391609434) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 9150566945342316298294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 792710508083281932) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 7453367392674450538516) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10268844169) (lf 3391845) (lf 6272631663363885400096) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 8043735262827291246616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 1080976068271767616) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856929895) (lf 6493974564656153624584) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 1035911486507892760) (lf 7231979450987862016036) (lf 1204243)) (node (lf 11437260579116744491030) (lf 17046683706) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577650839) (lf 9371954907919625748556) (lf 16577650839) (lf 16577650839)) (node (lf 2023651) (lf 1071931485487693832) (lf 2023651) (lf 2023651))) (node (node (lf 10268893321) (lf 131948912001035) (lf 909831590682116158) (lf 10268893321)) (node (lf 175926222913568) (lf 139654083887216) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451415) (lf 8855446081551400173658) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195139) (lf 909804097522712588) (lf 3195139) (lf 3195139))) (node (node (lf 4362346513) (lf 1144039658134208519) (lf 4362346513) (lf 4362346513)) (node (lf 114362498449544) (lf 9150639002936354357302) (lf 114362498449544) (lf 114362498449544)) (node (lf 125909316706469) (lf 96765278486576) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 7453205264187376533526) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 101165136936982) (lf 1597573)) (node (lf 15235063971) (lf 128653061865496) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1080976068271767610) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 3441009) (lf 7010555469509138186272) (lf 139275)) (node (lf 12819243183) (lf 9371927857734559154200) (lf 12819243183) (lf 12819243183)) (node (lf 16174948497) (lf 1144034160575987776) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 828753600028393480) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268876947) (lf 15033491552) (lf 891813892429758502) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 136353133035596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745049) (lf 8855419056655101018196) (lf 1745049) (lf 1745049)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575))) (node (node (lf 86871821664394) (lf 981896878281670732) (lf 936853183077679166) (lf 86871821664394)) (node (lf 55531042021381) (lf 1053942375476887606) (lf 55531042021381) (lf 55531042021381)) (node (lf 140202699579551) (lf 9371981940512506298464) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326221) (lf 7010483405318030360596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 6125039693076896153626) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 83567179153432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1053962166686400570) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032805) (lf 5903633718300100444168) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433735) (lf 3506553) (lf 7453376406470775062560) (lf 1433735)) (node (lf 16107577518) (lf 8855491081263790243864) (lf 16107577518) (lf 16107577518)) (node (lf 14698569875) (lf 1117021358502264896) (lf 14698569875) (lf 14698569875)) (node (lf 62129856946225) (lf 8191147077034557440008) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84023517546408279781031942) (lf 100059450884107) (lf 909818391173873702) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 8855491114249139077204) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 206716307144808) (lf 7305631306099873546252) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1302559) (lf 981902375839809622) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9150539923744552026166) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 9150639029324633423974) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 792714905257377812) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3539291) (lf 828759098794573850) (lf 319495)) (node (lf 7046832165) (lf 1035911484024553496) (lf 7046832165) (lf 7046832165)) (node (lf 7449862223) (lf 1117019159478976570) (lf 7449862223) (lf 7449862223)) (node (lf 130857656139946) (lf 6272586614173472079880) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436219409) (lf 3506559) (lf 6494019616045590200356) (lf 5436219409)) (node (lf 1466533) (lf 136351656640566) (lf 1466533) (lf 1466533)) (node (lf 1761367) (lf 9371909871923351961676) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 7674728314962298044424) (lf 958547) (lf 958547))) (node (node (lf 1261025489527685140) (lf 1116992772475125814) (lf 7305766433879904206896) (lf 1261025489527685140)) (node (lf 140200551833759) (lf 128658162139236) (lf 140200551833759) (lf 140200551833759)) (node (lf 794717) (lf 8634112172065223917654) (lf 794717) (lf 794717)) (node (lf 14093884496544902398014) (lf 7453277316283856453644) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095707) (lf 1026943867054456839) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 8634085132875273601078) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772442787) (lf 882793496149786656) (lf 15772442787) (lf 15772442787)) (node (lf 3309863) (lf 8191264177221939052564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3359079) (lf 7231862355198526914592) (lf 221195)) (node (lf 128654538793098) (lf 8855392002071987912728) (lf 128654538793098) (lf 128654538793098)) (node (lf 12396716465226540220432) (lf 981901273039798336) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574767) (lf 7305631303900850290696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422773267) (lf 1143997877296545816) (lf 855774096133701668) (lf 3422773267)) (node (lf 11437512784544503480342) (lf 14630469696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653068439) (lf 9371972922318135263308) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 10805780629) (lf 139646432919563) (lf 107764488405060) (lf 10805780629)) (node (lf 5570601027) (lf 954863182198292534) (lf 5570601027) (lf 5570601027)) (node (lf 105785658228184424664121374) (lf 8855464095949909688410) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 1080990363735162982) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 9372062982216054931510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 125909249589412) (lf 111063023394890) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506491) (lf 7453223278585886048278) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 7453232285785140805654) (lf 155659)) (node (lf 123156108132496) (lf 1117024658312331376) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410282221763) (lf 123151745286202) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 909831586588475454) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1400971) (lf 3391851) (lf 738678306798600224) (lf 1400971)) (node (lf 3288719399) (lf 8412679151501408124952) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 1117009263874179136) (lf 132505178595533) (lf 132505178595533)) (node (lf 110620845065368920025317422) (lf 6493992579054663139336) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 475147) (lf 7010528451209908797478) (lf 14161191059)) (node (lf 101717107859607) (lf 16107044928) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150809) (lf 9150639015030982262860) (lf 14430150809) (lf 14430150809)) (node (lf 958549) (lf 7010429357724455305228) (lf 958549) (lf 958549))) (node (node (lf 10805780617) (lf 117656804573248) (lf 999910180299456586) (lf 10805780617)) (node (lf 14161584323) (lf 1035927976698921014) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862875) (lf 9371999951612480929882) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 6272586620770541846548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3162443) (lf 855766399552307222) (lf 1335435)) (node (lf 15235113123) (lf 819738699360550936) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 1026937269984591930) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647215) (lf 3391859) (lf 792721502327144480) (lf 647215)) (node (lf 12819226791) (lf 9150593950447406153752) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 1117015860944044096) (lf 5704933443) (lf 5704933443)) (node (lf 140203773485231) (lf 8191102041038283653128) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954846693886673028) (lf 15435874315) (lf 1071957877524906022) (lf 954846693886673028)) (node (lf 16711622839) (lf 125358553464916) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867253227672) (lf 8855446078252865290324) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114783975) (lf 828747003226963980) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214813709) (lf 1117004867103031372) (lf 8191264204709729747014) (lf 2214813709)) (node (lf 14295802051) (lf 8265060179407863906358) (lf 14295802051) (lf 14295802051)) (node (lf 9371954918370892693662) (lf 9372063005305799114848) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3293455) (lf 7010501419716539875348) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 7305631313796454940698) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1026904284635545624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968211596) (lf 1053965465221333050) (lf 114362968211596) (lf 114362968211596)) (node (lf 59930564976683) (lf 828744803935240200) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 8781559994178788212768) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 12214288438) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 8043735291414593568844) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992464) (lf 909828288926007304) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782210711) (lf 981884783653765174) (lf 7453277332776530870314) (lf 118209782210711)) (node (lf 35738356211759) (lf 128657491050586) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489244874) (lf 8412697199984778100822) (lf 122060489244874) (lf 122060489244874)) (node (lf 1007707) (lf 7453223273088327909388) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 1035945571368353878) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8634040096878999814198) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 9372063014101892137072) (lf 7181475939) (lf 7181475939)) (node (lf 3375389) (lf 101165002719252) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3375457) (lf 936849887898239002) (lf 1630343)) (node (lf 1333122667527831560) (lf 7896125281440327368728) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 13893198023) (lf 1117024657037197370) (lf 13893198023) (lf 13893198023)) (node (lf 7315742821) (lf 7453178234893030866952) (lf 7315742821) (lf 7315742821))) (node (node (lf 10805715081) (lf 819738704125280280) (lf 7453277329477995986980) (lf 10805715081)) (node (lf 12416491669) (lf 14362001466) (lf 12416491669) (lf 12416491669)) (node (lf 14967038163) (lf 9150566957436944203852) (lf 14967038163) (lf 14967038163)) (node (lf 974899) (lf 7674755336560062316552) (lf 974899) (lf 974899))) (node (node (lf 84122774184073) (lf 117657073008698) (lf 8191264192615101841456) (lf 84122774184073)) (node (lf 1144019320927797406) (lf 131956831289446) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690034775) (lf 9371999949413457674326) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204243271902) (lf 101164465848332) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8191210140627843104918) (lf 1144037459983581280) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1712327) (lf 8855464076158700388406) (lf 1712327) (lf 1712327)) (node (lf 59930162520133) (lf 909818392448942118) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309867) (lf 7010456384819777716246) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 7453277321781414592534) (lf 548883)) (node (lf 2617548835) (lf 10201071640) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 131948912050234) (lf 129207314768067) (lf 129207314768067)) (node (lf 108203214782563847118798886) (lf 5534653800828964536328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5167489029) (lf 3342701) (lf 7453232291282698944544) (lf 5167489029)) (node (lf 4228243499) (lf 9150548914451132366872) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 1080981565829988416) (lf 15101206733) (lf 15101206733)) (node (lf 132507192090855) (lf 7453223270889304653832) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013756563) (lf 1138752) (lf 7010555472807673069606) (lf 12013756563)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040023) (lf 8634040113371674230868) (lf 2040023) (lf 2040023)) (node (lf 8121147479) (lf 7674512144379207122956) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 126453166161984) (lf 130854232637544) (lf 1269787)) (node (lf 15235342531) (lf 918834384642506806) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862815) (lf 8486529217773582450784) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211529) (lf 7453178241490100633620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7453376400973216923670) (lf 1597603)) (node (lf 15369281699) (lf 8264961083723387158552) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140365) (lf 1117009263874179130) (lf 51132727140365) (lf 51132727140365)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 3539315) (lf 909828290536620064) (lf 1302673)) (node (lf 4362477615) (lf 8855464059666025971736) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 1080989262411497536) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 7010528434717234380808) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 16107266160) (lf 7674701309857208188966) (lf 47830836387863)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398212635) (lf 8634103163766457532500) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781943) (lf 7674539165976971395084) (lf 16577781943) (lf 16577781943))) (node (node (lf 6241394709) (lf 1008922873824018516) (lf 8191291228506517274698) (lf 6241394709)) (node (lf 125908377182403) (lf 9371864823832450269238) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332689952801) (lf 8855491123045232099428) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 7010510426915794632724) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 6272640667264605274138) (lf 13221601413)) (node (lf 3288653861) (lf 1143997876692008984) (lf 3288653861) (lf 3288653861)) (node (lf 6376005711) (lf 1035953265466703930) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261412394) (lf 7453160220494521352200) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3288473613) (lf 3506557) (lf 1071944679627227168) (lf 3288473613)) (node (lf 1499315) (lf 117659958689846) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 8634031101774372962380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175186128) (lf 1071957875511640072) (lf 16175186128) (lf 16175186128))) (node (node (lf 7896026205551489900678) (lf 1035927979182309430) (lf 909820590197129258) (lf 7896026205551489900678)) (node (lf 34638576148527) (lf 125359358771296) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 8855446079352376918102) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 958573) (lf 7010510422517748121612) (lf 958573) (lf 958573))) (node (node (lf 6375596055) (lf 1144031961552699403) (lf 6375596055) (lf 6375596055)) (node (lf 12027664488512300269574) (lf 8265123229802647207990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772459235) (lf 720650715424620552) (lf 15772459235) (lf 15772459235)) (node (lf 3522845) (lf 7674701299961603538964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 909811794104107034) (lf 9739988966106397196292)) (node (lf 10994520702000933650442) (lf 8855355973274968883224) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16040714439) (lf 981896874993221696) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 6051252706886319079432) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 963853892201398296) (lf 909828290805055524) (lf 14027071633)) (node (lf 34638307680295) (lf 15704342586) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038103) (lf 8634085144969901506636) (lf 14967038103) (lf 14967038103)) (node (lf 811059) (lf 936823496263729160) (lf 811059) (lf 811059))) (node (node (lf 101715631349911) (lf 125353654517818) (lf 1071953475720249392) (lf 101715631349911)) (node (lf 175926223028256) (lf 136355146301546) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690001951) (lf 8412724223781565628506) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148553160883421374) (lf 7453376395475658784780) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214797329) (lf 1080989262411497483) (lf 2214797329) (lf 2214797329)) (node (lf 14027366537) (lf 9150620988537844842550) (lf 14027366537) (lf 14027366537)) (node (lf 107598678076773038304280612) (lf 855780694075883568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 6493974572352735019030) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 909828289865531414) (lf 1138821)) (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 1008918473160097850) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918813498284261508) (lf 3309935) (lf 6494019613846566944800) (lf 918813498284261508)) (node (lf 7449600047) (lf 8634058094784834912280) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1026940568519524416) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735783) (lf 8781388844198808289288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704425491) (lf 14228217940) (lf 792724800862027814) (lf 5704425491)) (node (lf 135801968320663) (lf 126457528238156) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950549) (lf 8265123246295321624660) (lf 16711950549) (lf 16711950549)) (node (lf 8523800631) (lf 5682272791614206427148) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107389979) (lf 136348770959424) (lf 7674755366246876266558) (lf 6107389979)) (node (lf 1613893) (lf 1008906378532094006) (lf 1613893) (lf 1613893)) (node (lf 140202699612367) (lf 9371972933313251541088) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178765) (lf 6272613642368306118676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 8781559988681230073878) (lf 2483101701)) (node (lf 3691307043) (lf 8855256894083166552088) (lf 3691307043) (lf 3691307043)) (node (lf 114912724082885) (lf 1144031961552699450) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032807) (lf 8191020976244990836744) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433739) (lf 3424633) (lf 7453340377673756033056) (lf 1433739)) (node (lf 7583703057) (lf 8855473066865280729112) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 1117019159478976576) (lf 14430134467) (lf 14430134467)) (node (lf 9372022478413690945710) (lf 828759097586614280) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517438318590189256710) (lf 17046683655) (lf 8191246172719034187814) (lf 84023517438318590189256710)) (node (lf 11585104751532957909018) (lf 125358687682646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 50033349713947) (lf 8634112170965712289876) (lf 50033349713947) (lf 50033349713947)) (node (lf 1693419988264583272) (lf 6493974566855176880140) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279072873855795212) (lf 1080980468130512980) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 15369674949) (lf 8412670160794827784246) (lf 15369674949) (lf 15369674949)) (node (lf 1585320401323032608) (lf 9372026978707803340900) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3490073) (lf 828759098391920660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7453232287984164061210) (lf 7231862348606289805445)) (node (lf 7046832167) (lf 981868287690801176) (lf 7046832167) (lf 7046832167)) (node (lf 7449731147) (lf 1144039658134208570) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 8781325793804024987656) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 3408255) (lf 7453232293481722200100) (lf 5435957257)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 8412679180088710447180) (lf 117112149942421) (lf 117112149942421)) (node (lf 16174940336) (lf 855758702970912776) (lf 16174940336) (lf 16174940336))) (node (node (lf 13745439023113) (lf 1080963975456096310) (lf 101166881767472) (lf 13745439023113)) (node (lf 96114251527134608588390430) (lf 136354475212896) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 761947) (lf 8855464093750886432854) (lf 761947) (lf 761947)) (node (lf 69826438225983) (lf 7453250294686092181516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 1080983766665396314) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 9371927874227233570870) (lf 15503777987) (lf 15503777987)) (node (lf 15504007363) (lf 792721503199559712) (lf 15504007363) (lf 15504007363)) (node (lf 3211559) (lf 7674728321559367811092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 684626317392527492) (lf 3424613) (lf 6493992592248802672672) (lf 684626317392527492)) (node (lf 129204361715875) (lf 8412670144302153367576) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192781) (lf 1117004865827602496) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574827) (lf 828750301493461000) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 1080947482781679640) (lf 7305766427282834440228) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 13690830912) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631495) (lf 8486529206778466173004) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 131950724382778) (lf 936853188446388286) (lf 12416393367)) (node (lf 1597507) (lf 139654620758136) (lf 1597507) (lf 1597507)) (node (lf 69825364451407) (lf 9150593986731289870426) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227907) (lf 8781559983183671934988) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 1144039658134208523) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 9371999931821271629878) (lf 1663051) (lf 1663051)) (node (lf 15369781444) (lf 104465953628222) (lf 15369781444) (lf 15369781444)) (node (lf 3359035) (lf 8191075027137100775446) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 7231979443291280621590) (lf 1138823)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140427) (lf 1117004865827602490) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805189808295) (lf 7674476113383164837896) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 3457393) (lf 7305703374689027883040) (lf 253969)) (node (lf 16040468655) (lf 8412724187497681911832) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966672) (lf 1026943867054456896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735727) (lf 7010510420318724866056) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295408787) (lf 15033171979) (lf 909828290939273254) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040033) (lf 9150566961834990714964) (lf 2040033) (lf 2040033)) (node (lf 17114800375) (lf 7674521151578461880332) (lf 17114800375) (lf 17114800375))) (node (node (lf 119857371897994) (lf 1008918476045942860) (lf 999903577860980798) (lf 119857371897994)) (node (lf 11953868503918561476612) (lf 1080963973643763766) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9371954918371161194702) (lf 9150639026026098540640) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162383) (lf 7305631310497920057364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 6272613645666841002010) (lf 4630683653)) (node (lf 100617059360931) (lf 918817891968040984) (lf 100617059360931) (lf 100617059360931)) (node (lf 114362968260804) (lf 1080983764853276730) (lf 114362968260804) (lf 114362968260804)) (node (lf 8121098345) (lf 6051207670890045292552) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695879) (lf 3539321) (lf 891800694129475616) (lf 1695879)) (node (lf 131953275027600) (lf 9150638986443679940632) (lf 131953275027600) (lf 131953275027600)) (node (lf 8043744303020015894674) (lf 1144042956669141056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913489) (lf 792708308187611144) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615582834835) (lf 100064886734902) (lf 8781559997477323096102) (lf 100615582834835)) (node (lf 35738356244535) (lf 139652339056726) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 9150639019429028773972) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712130745) (lf 7453205258689818394636) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846491) (lf 1008923973335646294) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 9371900852629469298742) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 9150666050922397696102) (lf 15101206689) (lf 15101206689)) (node (lf 3244315) (lf 855785094202769428) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3162463) (lf 7453277323980437848090) (lf 581639)) (node (lf 7046733833) (lf 1053925882802470936) (lf 7046733833) (lf 7046733833)) (node (lf 14027448523) (lf 1144040757645852730) (lf 14027448523) (lf 14027448523)) (node (lf 130857655943338) (lf 6493947543058389352456) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9731940489) (lf 3539327) (lf 7010528450110397169700) (lf 9731940489)) (node (lf 1466517) (lf 139650191573046) (lf 1466517) (lf 1466517)) (node (lf 52232641372183) (lf 8265123241897275113548) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 7453376393276635529224) (lf 958515) (lf 958515))) (node (node (lf 1261021641035644936) (lf 1144014369366392839) (lf 7453340386469849055280) (lf 1261021641035644936)) (node (lf 105015575691422) (lf 131956697071716) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820749) (lf 8855473100950141190230) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544365527102) (lf 792710507210866700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579355) (lf 1026943869671735392) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 8855446061760190873654) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8634112179769926238370) (lf 87968782811168) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457321) (lf 8781559987581718446100) (lf 3457321) (lf 3457321)))) (node (node (node (lf 352267) (lf 3408231) (lf 7305649331493499338784) (lf 352267)) (node (lf 128654337392778) (lf 9150539907251877609496) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716473473078771728) (lf 1008922871206674496) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826438324327) (lf 7453205256490795139080) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570256915) (lf 12214255623) (lf 8191246171619522560036) (lf 5570256915)) (node (lf 101717107957927) (lf 15033172032) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8634112166567665778764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 139647305891898) (lf 909835988728627270) (lf 101715094446217)) (node (lf 5033746499) (lf 963870381587251254) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424395685918) (lf 9150612001129799385178) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326211) (lf 7453160227091591118868) (lf 3326211) (lf 3326211))) (node (node (lf 123705863905425) (lf 1117019160754192486) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291179273090748661770) (lf 112155286831162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369535652) (lf 111063023444042) (lf 15369535652) (lf 15369535652)) (node (lf 3522875) (lf 738672809240461334) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p40735 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474a9a0c0dd089e02a299fc04323c91e963d280a8a67b05cc95a533b808e479299cc0f108c2031a99bc0f1266b118c06347978f2e0242999c14900324b0a988c16700ed1e8e02c80a900b21e8c45887af262204d2998c6c308f94cbe03f92aca65b1de43c6531d80b202043c0931c9147228c409881106e94cae3de881ca6270dfc9895329903a20a64618828a64f021c14c80c6882b022420a528b81c6031a40fc0a9251604da3cfc0a90f3e1e8c46088b10f1a207c0378005079d4c9618883688833022420c532380ca0a6c0635321839201f407d82f125594c7e0198090a63b112c02c837f07a14c6e02c83d0a63320cc23e47a98f5202a298bc2e706394c5602c8159026d4c4e3248400a6230bb4122530f8b5e4772986d2af106d4c2e3c083d2a6131e7c05452fda5fa02a2453c8c9114e1bca983c33106a54c16192831ca607016401c806ea60316bc23f52ff868a2e0297ec7a510072254401527b802602a493d8774a5f721943f34281810e0a0297cc29f0d6d4bde03181e309de052a40cc8b110314bd608092bc904b201c41247978f2e02a2979c7a101514776054847f23ba1e7a978c29f0d9d4bbe96c8374a50b085c94252ed81f604d2137c33104dd4bae2a884a90ace14ea974c5671b2d498e0329262a5cf01fc13752e584c61f7c45d52d18e064b42971c34506d94b8646b87f991921fe296fc8950fc94b7607182baa5b7020c071929ea5b322dc40652d78536091239cc73925ab1d4c45a88c9118d1f7e45087dea52302bc05d92908e771c0c25285530e751e1e3c38846a4c70a6c93152d390d616d2968c70b0e714b3e46b885591922152966c2b506d9202694687e28fef1fdc46a8808916f22e445b47a78f4e02a2965c84f10de2372420c8c910811e2e1b6878b0fed1d7638a856d0eb94b2631791cca58f0b1c1a88336a58b038494348d391aa234c92652c381ce05b403b52c188ca031a95fc4710b494a6e06f929aa4d302bc05a9268a57b018c0f0830502914aee0c280e7040149660c29258a57309c495bc0a924f61f8295ac0df00ed4ace109860904794ac645887d8a55f22c43c852ad80b602a4945813ca55723543fb52a981de4a9e2df82088f33230c3cc51d38de61d4c8e988a4a54b4a843ae52a38e064934950c75323a6234a94fc04d01294a7646187e08f2f1e7c4608796a537020c02180948f03209405487810f514a663d180a8a52f02a41e887a3252b22c440f529386fe137c1ea5291808a01da947c45f018d4a2694480a8a51b22c43d7528b8f5e22c43d152898f4a47fc09a5287810649a23d5c8c10f5549ae054926b0f194a16153928380ca0c0c1225281912a1f0293fc1c7026949f6153831e9037018403b47bd91861ef2140c21905011de6460881a8ee7113402f81cb01521e7c3d187730ef220cc40f847b0ace0f3a93dc8c30f41067e042819ea4f302bc15d52778202052293ac17f00ed1f6e3d888950fb549b63d588c10f1947de043926c8fbb02248fb477d8efa1f72939c04300ed49c646b88879192221a937c7dd01521df43d3526d854609f20d1c0850212068a935c8c10f3d49a60258094a4cf02bc0588368a4cb01941539263842e0912930c3270e81497e03282a7042e091a44fc6c90f0b1e1444f525d8e161d6c92dd1c30e6d49660738076a4af11cc21f51c5810a068a1b1c70b23890d861b180c106c11fd634b87688f131e243fa52558442088c380473b8996211c39d87878f0e22f2929c55d03e616d2404c80906dd49460a1831ea49f065c0da524d8e1648d2913d2270fed1e0e45b8783101a0db2925c2ad06d949260f28365248f03142d3524590da1e1c407836ea48747e4018478b8f162022920c2b516bd48fe38b875ca47b0dbc17c923b90121fbe46a87eea47316cc91bc841119221a291ac7430eb948ce23986cea4631c0c39d522f82620be2454c8a90de51f2e3e588439172210a916c71f0ed11ede3c387b6a457216c43787fca4532354429522791aa22ca912c0ed0575488e3c187f305f1488629d86f310ae22e4454521f907e212e46a884aa43b1c0490dc02b005a177a90cc71d0262139290bc2a304f14856150827a8ee30e7c009881511821dc2909c40b087d48462d9886b916e22e4435520f8e2e0d2c17b520d843209e2905c4fb09ee044a904c06101d201da8ecc38b23b1481e044846707161062902ccd30c7a332a901c0b30186080a900c82123ff22543d851fd817202fc01851fb8ea621dc45c88caa3f3086c10e8700a3ef11a420c51f581ce07540b68200a3e71b3c36b829f23e311c406351ef820e12fa8f6c46323d707642d051e985c21c028f3c0e703aa05b410151e581ce01840c2807690bf230442f420b815a02ec1034205841602bc10251e38182081a8f0c47b23bf206c8eec8c11065476e14f86b4a3b3022423384108b4702241c291d88b3f168c061859ea3b310dc22f8410a3af1d4c1b688c71192202a8eac231045e00c28e9c8d511894746152827ca39f087c13c51cd8e061ce42f791cb916a21d64648874a3931d1c2aa83f90a79471e2a8853a8937122424d80c6a38b1ce43ad91c39166470646a88d2a37f1c0c387873aa37b1bec37b86270c420aa412251bb8e061c4439d51b9896212cc01851b78e920b1c19f8334a36b15443a38567095214e239bc7030e6d) (ReplayFast.packedGroup 6 0x39fc9acc1a71c394d36429908ea60f4c1c9a0d33d20ad4c1e15c929f04aa4bf671a81ab1c394a7e7a8927783563ec215cc1d500c6059493b40a9837602a482f9153057242840d28fbb02d206947dd810100c64a7a15cc06303aa05bc15c40a982da02a49bc91088fc3176c01847a185ce4382054c16d03764bf40549307267a1f843d0816926b54c1e82b908f034a3ec40b4911e815302a4983933d84aa399a999c2e720994c1e03187e10f42040494fd26902911f860d282551cfd1e8612a8e34815301fc14480631d46415c84780d503920cc40d28fb1020205240a680af03c644ec05488c30fc24a7a054c0590f4202a422c84f322694bf60b681bb25fa4b7c0b79358a5fb06ec96f92ed82de447a96fc1d500c60ae615c81488fd7075410042b981c2006404ac083012905b60dd87eb20be0ae47ae88b102da459e0d390a082db018c0ea816d029122c608081ab1f750ae615c91528fd706ec45887eaa0e3095c8a748b1916241c48b3927584ae41ba8b3d16723db3d8c0d390aea2cf451c031817302924a4487f5147820243fe87f81a7034a3c3287fcf3f03563e82838d07105724192838c0df00c60ae4988900fa15e06947e048b180c607540b693328fd7415c8fa908f0fd6214e0d38f508fd7447c15cc04300c64cf20ddc1bb057244b48af906b0fb242dc94d87e7834e3da23ecc24f21f2011c3d7d1e522e90ae615c905f2222451c807807d03920cc407d805d0526084c178827504e61f8c3f088b111861ebc40087d3027a4c1c1ac815303e215d4850916701ce1dda15cd29b24b20ae482d8f57049e43843ec81a721311f6602391ec85730ae47f48f1d202e1f640d38ff48fb34cec1278ffc8573084c03f805d0512073417883cd0fce3cb482480cf06d609c43f187e11162230c3d787d90f421fac400934d047a02a415c83571f1e180422486830d721d54022906520e2214c05886b48fcf0bc40e6821300fe0a2419882750fc2230c4009307049e0dac1efd0811e7e42bc0d582e71f410f3603b824f0fce011c826407781ce0bc40e6821300fe01741448061066203ec13a82730fc61f8445888c30f5e1f643d088010fa604f411e930706b2054c26e824f0c020acc2ba8077040202a400e8047018607641e683df21fd496603090571ea2069c0d5908f1f62039c022817900ed47b68f2914890a7017403087af269a49d47c747e780c2496483247d38392017417892ec8f8316f48f641bb83764dca1e4c2e721f109ce03e92de83770f243f3911122123a8c82b9007051201fc198805901aa072407d87b126aa1f040cc85290376423c0ac836b034a3ec4139913b10a61f8c3f088b111861ebc3e98801262a07f41aa84dd0b56379e3aa859e90a701fc144827504221e4617390d684e703ec03f936f04e506ee2ab80d500b201fc1448de7011607a4070929f0fc622c43c887af268244ec97e8137095214e442988d50f8e01bc01a81baa6831f8446187a101aa0164144936f02a64d0294fc07f010609d4108929f21ad4dbe3f187e11162230c3d787a126ee04da3e0c33100fe0a243e088950fca09d410890d726c2423c9b6c1a505ce3ec29b0c04d0f7f020c07080948f6303ec0e480d500b20cc403f82890f7e06642bb913b0f62056484780e125f91ec60e48059066201fc14492ed0f6222543f28272a5fb054c3bb45778ae64ab409e85770f6620141ac45738aea15cc97e83588f7f01643df88b10f5e4bb40ac8157211e4d769628fb08fcf4d749b6829300ba01f40e493610662084c13a87e30fc21f9c45888c310ca1ebc3d088010f864c1c1ac935b26be4dbc75d900f04a24bb4873815726fb0b9c7dd536f8a521d540e4807d0526017412a82b306d64df29afc1c900fa06649af80fb201d4d869bc91468eef07642dd820287934dcc1e4935526ba44448848ea320ae3d44144807f0662072413987e111861e840d381ab211e3ec40bd8777268301641449341227245962df820487934dbc9b9936100fa07241e4911122123a8c80382890662016407d82730fc61f8445888c30f5e2004976813d06b2054c0ac8575211e1dde9b4913a8793072403e805d05264dfc75d9147201e3d74198821301f6032c01982750fc61f8445888c30eee1ebc3ec87a1002604f411e80a906ee0f2426e8601089245949c0c06707bd4dfe149805d039201f429493790662084c13a87e30fc222c446187af0f422004983835904aa0acc1b5875526fb393c0548e7f01f604f49ba844926f7137477481d90b514de612a8eb2a6ef15cc0545375852615dc2ba9320a6e744b48af937184aa3b4a9b0d36126df415c9b6ce6704aa417a9b0c07d03924d840e4807d05264d7c8a3900f0662084c07d92df83324b7c13a536b852616942cf844909ba4c829b4c5bb04094d9e2d285a726cb12d42a6535f8526072403e82551d664d7c72753638d221db29b0d1112212401c144935f866203ec0cc827325bf4b7c3e0535d85e2403c12a8e4e900b2194402535ba2a64d6612a8ec6a6af4d542a58b9525fe2f5a9aad11f05e2405a9a9cb4126a315b45994831900e20c2904c04724114c460229310a69f124421f47bb91821eea9a6c0f702aa04d29a5c02d07894d2604281df266d4d1e0ea80c6a68b085c11952b7a56e09d28e8c08723a14d0e6078cc306a22e7a29bc5370a5e)) (q (ReplayFast.packedGroup 6 0x3d7475d9166a1cf1ca41ed86a10c513aee90a8ebb04a20b8c8734853a2d2214c99e927504ae069c7ba533d90a601dc1ef9049242a4cf28b4d29b1dd6444475d825922d14df616d8700a6f747fc3bd537982de0802775c8532536095412b8eeaa6ef47e4119485390a6415a9bac4df02794c664139318a6e705fc40d535b860a0d7a98ec44f1dda1d947745259a63a0d7a850c76506c10f7e4298077049e42841ef8255049e49640bc8e8f05ce4d6a92cd25926e33d8c0d58fc0a4b3485497e50a184ae431485082572311428612a824f2142061492c536d8ac64b1a9afc4dd0c024e029a0d0c108a2113c863876521854ce6023881aa6431d941b2531f86c20d7c394931d85561d9a98dd1890c0e45fa98ac60726270de41e853118b7a081a984c7290ecd4c1e0808148a60320443a952f589321b5a976c4910dad4bae335886ea5bf20cc23d52778eca0aac1b34853a4ee423c4298ea304b6447c9b690d690a7447c429818b25751bce3c486f2a547039421e8096a4ef4a8c7a892771d46096c86b82e3223d49de0bc9276a5af19b48e952c78ea60e26408836e870f0e241c38700a54b072c41352a38f623a8c12d936121ad42860708fbb83ae0802400c7290b161d9a3d8d33f223d01de3d8880100ee417c7ae916703563eec0bc935b1d7609449b9417981ce05e4838c045103501de3d8807720e102a6457886d0b6501de3d8825720de1ec405482ed04260a1c400827104ae093c3f2880300ee4a8c85790a122e94a8e8cd92c306d643fc1739080a1430dac96140778f6201dc127825521c2452499d8eb28fb34a8c0a540778f62200403b87d9049e095482690652676399a3ecc255049e47d4747935b079b0b9c97e40778f6202a4176831900ee41ac7f483cd267901de109828704e21f8c3f2929d251a4a04401825500ee1f64769407784aa093c03f828700ba0cc40e492c306b20acc3aa92f3089201dc727935f01f604f4294937526f501de99d80771ff920063d8929b1002417c75d825122a6439c95290a1034a4df2959c15924fd4a9675d825126c2439a400d29b0f6220049bc529381ca0252400c7b1253602a4949937104260a1c17682551cfe399c1b58331258609d494e8800a5471cc418d5293849e095492cd3611d1d0c86026809486330c6437c83208f63415c88887b1253e447c92c8ea305ce096c86b47b1a0ae44b40e49109051e0cc488880a905da4a6c75187b1211e0dac1a981a510023ec494e82750422435c173911e8f63415c3d8900725da415c3d8900703aa038410052738fca200c1a947a380ca1e8a2bbc1d10aed15ce0e885728ee701f43b9479780f61e5a92ec743254948fe229931c84df01fc13751c781ae11ea46ac44f260123460409312919f0a4c99048cd80be4aca465c455252523263a192a286c71d0c1b148c781d249ca462c0672671230e0e093149183113498d48b980f64c7a456c749258d22a63a1925c91431d0c91f406f80b201ba327c7450c9d19463a286508c9b1d14326464b8e8a192a29cc7470a7117c638285f0812301ec048427180fe09c20ccc07d03310f4602f83d087ff02041ff43cf80be0f3a1eac05f07a90f4e02f83d2847b017411e413d80b604f209bc05b026d04e602d81388277016c09d413580b604d21fec08107f9133638384cc89a31c1c26844cf8e0e133a265c707099509d603f82748803020420047598e861d6219ac749066914f63a3853c8a771d1c29d48998e8e471a19dc74906750ce63a48338866f1d2419b473d8e061cf2264c70709911d6e3a1875a8ebf1d0c3af45f38e0a17ca2f6c7050bd917be38285ee912f018c988488b917222a2440c8b91101213645c884c8fe722e43f94877917221da437c8c911591f2646487c8904f230498448139182209a408c81310211ffe40987fe8f9f204c3e747b990261ee2436c86f10d9216e437885a909f21bc427484790de211a3e6c86f0f992216450888a910722844414879914221e23f6c8d50fd921f646a8884900f235443e4671900e19c2255c8070955225640388989077201c41d486590ca225a166c8950599218e44a88628fab22543ea477f91861dfa3bac8c30ee9205e46188168ea723443a948af919e1d4a456c8c70ea522ae4628752914b23343a9488f91961d4a379c8af0de5223645686f2907b22ac37947ed914a1bca338c88f0ce11dfe4468670895720f425542cd8fda0b32009c77f00251dee3bd80128eeb1dd400952c3866207241478352a4ff03ec02d927ea577037c021881aa56b019496b52178e8e4baa3aec7430eb948560eb92baa41b021c90a51cf810e485a8afc0872419104604484108137020c04d424580ca0912209c0890825105e0448416849b0194126424980ca0922123c065048d092e032824a84f3021c13c427b810e09ea13ec08704f922c604391ce84ff021c13f414980c605220a7c063029d05460318150812f020c04b4099810602620a6c0630299052e031814a833b02140ce41a1810a06823f3c16925e906ee15592c0815306ec054912d20d622c485b87e722be4dc495a817322e94ad60218063256922c683582b91f9a22c40d58f6891634b7c0b7917482db018c02192c2815306ec0b680a9260e417c7ae88b122a64d048b3537385ce439a9a0c06303aa05bc0a45307a60e4d049a6825526df) (q (ReplayFast.packedGroup 6 0xbc47a8c1f12585059603b8165008516f60a9907082cb16f40a981648b7b3d1c8248f8f02aa3fa483285bd035a3cb27a3c15300c2231c87f480981f60bc42bb82728f231cac3b3417f81da080410280c102fd0f7e03b804302a60e3e076820101820aea0bdc04302a601dc82b83df1d4601640bd908f01a6056c0ac911f1f62401c08087e725ee44b489d8791089e116489c83e722690e361c7838d0e011e4684781bf02da084486b92db1e8d05ee1ef8ea3008601dc0bd80d7019644e47a8935d01da054c0ab900703aa4a9a0bdc17b223d004603f828f02da1ea40088825079d05ee021817b2272054c8b2417b87be3a8c03b804302a6415c02c817b1f6203b47dd80ed225a1e440e4821102da113c10081d9227505ee0768157223e4dbc803416d80fe0a3c19892b682cb03a4838404380ee05ec021816d02ca3acc0658f5704a24b6c870416582da010c03b8809213203347ab8165229120260b6817b0ae7452499d90e104a6453a0b6c04302f601dc0b680cb0ae6405c7964573808605b4065817b0ae609647ba47d3a6aa45d22b9c04300ee15cc021816d01a605ec03b87d325b6094484047d382da05ec02180a1019201dc12890ef21f2084c19882750fc64a343e992db26de3ff20b6c04302f605b4733929b1e5a03348249065267647d4826416d808601dc2b9816c8f5f1ebc06680db1ee11ebe79f80d1218115ce14e80c9057505b60b6811502f6010c05080c900ee1ebc94f85731c3a4c747b1457382f6010c06480a102da04542b987af9ede1ebc4048ec682db05ec02180a1019205b403b417f89320b020b6c21302da43fc837833104ea1f8c94687d326fe38d42de900e82db3dbc404817f1ec605b4763417f82fe4e12404c21326de4e1499f8f6910123c729c2c2131da6393c404c3310fa6202413a4e359c6a069473f537f9fea06947bf506f9f9a069485b404382f6010c837937f22914e0e34e8766a6ff094417190e0a4f3030493c527f81d20aea837c07700863acc8a4905b263a05947da81ab1ead0596030818b118d010e0bd80770086059493f906ea6f311b49c0527fa4fe09648888f75034e03b48625373889e209a9b8c0e3250d43be96d90eea4ff0a7496e51ed806601ba0b2c04302ca05ec837c25920dd405e12892db20993ea6394858b0ed50596021817b00ee059407180ed04a23d1a0b2c04302f609648cd807702f6010c1288fa902ca3d1e87f8f4705ce47b27a3cf47034e42020b2c17b051a084c19882750fc64a343e98077008609447d4927f02ca09447fe82e7202d49fe93f937126df07549bc527f9e3a06ac7bf4fa9a1f20a34109833104ea1f8c94687d324fe4dbc96d9081034a4a1c7d4536f83aa4b6c9bc90eea4ff4b6c7fe5153a4760db287cd2db21f1010e0bd8077008649fc8a98e66a6b71a943b3531d81d241aa93fd111015e03a407680f11cfe3b9c9ad81bf053a0a3403f805d06be0d94176927f23fe1e94228931ca6b7393c9a38ec6a6af006440d534d8b9e17da9a3c1e1053a4d6a99ec6910cbd41ae02293728f5b06fc0e38ff482ff4a6c7b1404380ee010c07480e301da4dbc733404382f601dc021906b1cce4a6c79687ad209205fc0d68f8e82ff47d4826920902fe41928fac25320dd1eb63d691f51fd11eb617881cd0f5a05e47c747ad851a084c07b81350f5a4a74138404382f6010c7b7929ea5fb05cc904529f81160a3410981a721fe39fc85b833104ea1f8c94687d3112e3fd27bbc29f05753dbe045828d042606ac3d78ed325fa0cc413a87e3251a1f4c0b28e4e8f5f3dbc7e680450f5d3dbe1468213066209d43f1928d0fa647d40bc8f7e8b7b01840b988c682cb07540b28200808705ec0218f77051a084c94d85bd1ed1010e021817b051a084c03f805d1ede3b4c70e83310392020c13a87e3253a4a3497987d30892393c89ec063268d3dbe0bd828d04264a6c7b4833104ea1f8c94687d323ea3c72021c17b00ee010c7b78f778ae638727b7cf73053e0a34109807f00ba44f494d8f691eee0cc413a929d25e6116c1f48f6ea27b0a7c146821300ba4a6c99e8f709ee707240df90b68b7b43fc198889704ea3c743f1928d0fa515ce94d80951cfe012c0d28e34808701dc14f80c1051a084c03f805d040e44f42de80431da63bb477483310392117495b404380ee0a7c06082070b7a1db4100828d00fe01748fa81850632010c7b48f771ee63c74198935526ae11742b988ce8087010c2478096a27b01dc14f807f227a4cf494d8ed3253e3bb299ec07f1ed23ddc94fc3310392114495b513d9dce4a6c7b8417b80ee415c89e8f51253e069c0d5908f1f6203b40eb820102f6447a94fd05722120f7c751913d1ea2032c019807700de069c84780ed225a072414780cb00b201f43c68827057603b4060829f227e114422e9139262244ea89ec3df1d4601dc96d90d704be44f293ac03700dd1ec60f2835e87bf415c1ef934d02f24a7a1efc07720ae1ec484783df223d47c614e81e5266d3bae0f28eeaa2d31ad435985d50cc1459e1bc83ce8d271a4c063515381d2444614e82ba87bf0184463817f034a3ec203bc07707be454a0ddc1e100c606ea82fc55f0ea53d7600883d09dd70aac8f84ebb8b9e1982429c5d50c4d0f7e03b906510a6069c1ef485380ee3bac7b1407780ee45a4429911120be) (ReplayFast.packedGroup 6 0xdac3d3880506a514ae01c83d107bf4cb403743c9853e1b3423286b08703164425a85468667076c084819c862b1afc30186868603043c0ce4273839a0bc409a417f896a160c2a3417b820605960e9819c80ef034401e842d012101b60ce819f0222151a021c077008601b488481651d6605ec84c815b229205fc7da417ba2920594759817b02ff09443d0417b82ca3acc7da8157201a03b49b74165a0b615cc84c815300c2231c0d38f5680db010c0b2806d02ca010c0a9807702f605fc733904900c203344638f2c82ff05ec0b2804300ee05fc1398ec702ca03242de804284e7032498e8e7f019a4a1c70e417f9e8e38d20bdc17b008601dc0a9817e82f70594021815300ee09cc0f480db0f5e05ec773427382ca010c0a9807707be39fc3d7817b80c2231a0b2c17b008605941ef8273209241940ad8f8f04a24cca139c3df02ca05ec146821300ba01fc021815300ee3cfc1808273062a0ccc08087e703c205240a59187215e0bb427981c522fe11643d3877d263608f2199cf691f750c560a986890f5a3da40f2829d01e23e8418a84ed217a116c19943158b72118c0f285a70eca431c22d83e7217909ce03b804302f605941ef8273062a09648cd431582a60c0479f83150182079c08083c91ee6084c02e816d07020bb40a684f309ea14ac2bb845d08b246a22bbd1a708b646c2295c6cd0ed6030c060916887933dcc078821300ba42dc861816d08ba0cce7d890c6862b3dcc109805d02a60c54080814902960bb4199852b02da45d412883c88a570e048cc84f308b2464a1c0c28d04260cc413a87e510063d42199cf7301e2084c02e90b7218605b422e8332862b3dcc109805d1efe05b418a8159206611641c0431586620a34109805d00fe3fd440490c284e70f7c7b98077008605ec0b283011e7e0c540f18f7f04e605640f18e0687030f9c81743558bba1f82139c213051a0cc413a87e510061f8c9468ff501f60bc409e827306b2137429485b91bcd0c560a9868906290cce1c090c6862b3dcc14682131efe0cc413a87e510060c54199875503e20d521c0c29f1f610cce2dc846326cd0c56109828d066209d43f288031fea03ec178827306b214a42dc875526d50c061808315015e444218ac3011e7e0a34109805d00fe054c2bb8f6302021f9c0a4814b230e42bc8c28dff1bfa0c3418a84dd09d6071422785af09e61c043d39299104e1e948bf85c325f64a54419886307a6182c1e782750af6235423d8381066614ac96b4f63853a0a3402e807f0f5a3eec0ac90311ec640cc413883311aa1ae415e45779e7e054c2bb868982024bda2bbc301053a0a3402e807f0f5a15dc3d388651f4205641b287550eca0af434490369f430a3403f805d0f4e219414e83650eaa1d9415e90c70d131ae43444577853a15dc0ac93211fb115de14e934106c90c0679f828d00ba01fc7b98301018202bc2bb810103c63e848cb90b72332113c2d7882710660afc35c847e9f43084c02e815302da3e84176814d09e63f04227845923493f068d7844d234d15de79f83011ee6084c02e82ad1efe079c0b685650aee3da60ac8e0784b240d2702c02d020a041c9c088518c261864380457784260a3419882750fca200c3f1928d21823fd422680fb05e209cc09e92c306b21c5425484e306ea204442843019ee60a34109805d00fe054c1568577020205240a582ed09ba1cc47b48fa1232e42dc7028e072332113c2d791750f4e209c3d2830109d613cc3be92fb1066218c3809193047a09d42bd85c3119a182c30383330a66222c23f847b113a19b43644fa1851a084c02e833102da09d43f28803258607c47ef4f6982a64bda2bbcf73051a084c02e807f1efe0cc40b68f691ec603ec0ac82f104e615dc8614f6984263dfc7b9805d02da3da40f88213051a0cc413a87e5100611248608ff5089a03ec17890bd04e60d6427685290eaa16a27bfd0b702b240827b4c28d042601740a9833102da09d422487e52502200c961835505e21d547fa9031089a40bc27685a90a5206642a680f5034e12bc093804b1e393cfe7bf8fc11ed24d1c7bf828d0426017479f81e31f42056c7ddc25921893e86109805d1f753cfe7b98fa102da112419880f11efe018c0a98fe902b606ac79f8fcd0106430c063845d053e431a7f4cf731f4205b422483311efe054c7e68fbb87ce3eea7e6c5b925ee13bc2d080f50a5209ca7b4c05d04263f047bf93471efe3dcc7d0816d1f9a078c7b4815b1fbf430422790c29f9b11247bf80631f9a056c0d590c11e7e114404180e3218e0a7c0634fcd88923dfc03181531fb63da42288fdf25ee0a7c012928b228d3f067e0815b215d3da67b48fda9f433f340ad90b69eff3e847fa815b1efd3e860ab81591f413f762ef87009fb340c422890369f773f347ee8fd9039211640b64f7582a63dbe07682009ed3113c7ee4f63a062113c8194eed818208020b2c17b008601dc1ef81651cce39fc71a8e671ede3da414681bf042601740a9833102da3d8c13a8e4f0fc61f94958880326b2084c14681011eea018c22480f10106031c0f18ee908ba3bb47d8c6cd05813dd6060829f02923bb4176823d0d060d627b4cee71ed23dbe769911101c64d627b4c1bf042601740a9816d089e11347748edf1ec6393c08081e309f6052a7b1c213051a0cc413a87e51006)))) (q (q (ReplayFast.packedGroup 6 0x11129f5c5cd0bed4fa62a885690a714f9e33a85c90c954f961d483bb00614d2e00c934aa7c70d2c1b753e1809e026a9efd105223e192489353dd8e861d144bf93ad12e54f6e41f884b09c94f6604480870dea1982815c561023244e23fac7270fe93c7e2e2870523a53c6e8158f1f083a3c6a815c423084e40aa4f3c7210e81276e4f389d10ada276a4f3c5670aea279a9ebc13120354f5605b93d3804e09129e8c47701514f3e94585b4a79b022404193bca79722349e4c84709914f1e2af8f2ca78b159446453c38ce61d6a9e0c68f0da13e267cd8f89034e3c129dec48f08853cd604480870cde19a44928ebb125523862b185571339064e79a88e10662064a9d9c68b10ca1e9a9b2cf93034e3bf21b1c70306a20d8a0c9c083010a064c47052d58112020c24a8442a45f1c0c9174f978b8e17ba7c3c089010a161c2a54f35810e3e1c79a81a703563e5a79acf870106021c78081a51e6948be96a90369f83156438188af111e211c7e04f79894a132a289c089010a144a79dc71d245d3c5e3a490bc8a2712bc2a64193a77e0bc47bc8fe3035a3c5a0b7d3bd1e76064c01280b50292054405b835f278205bc28982c7011202149d987ff066e065c9b289d8a767021446f93b313b2065c83153b38112021425a93b30a9e28242b288a0a783009405a814902a2144c4ae416f82de05a447053bd9e76064c01280b50292054428993bca77f020c042903d1f0a06b479153bd92ba0cfc4cb53bb914a1e14363489f913e22929dcc8a5207f21e42f64f878106021c0428f25207e06b47c353b785f24eac39b53b5a5421d6a9d9c089010a12d42c9854ea75b0224043933ca47b24ac332892e91c3020c04282b98572238279dc193016a00940a48f3b02ee05c40b593ac9e77009405a814902a205ac9d3923c85730ae47ce81ab1e7548f60c989470e220b1c09480b7016a020c1af8989067e48f417c82b9066e4ec63fc87f0a447488c46c48e191c241129d7d3ab05f14eb60cb8083010a410c79381ad1f114eae3c488bea75315a429d53a7811202149b2523d8e220b1c19f923c9f171e1c26541939f16064a797c1ad034a3cba7efcfdf111d4e9685e84c8a7471c0c39b88b5215f21d443786e90bdd3e2e01280b502ee0522794c2b911c33e2c0d68f28857306940d38f068327259449f8025016a05240a880b706be0224041808505724e8c0c988e1096a153c1a5859312fd0ae64b2893f016a00940a880b706be02ac04180850572081c7d4897f0696418c7b081ab1f7d064e04193a311c20cfc0c9896891c33d840d390aa83274e8c0c988e109ba02240418079068e0d2c4bf8fa912d607e479c90af035614d47cd90b302ce13ec73b90ad01960dfc2298781079d4e8e042904320c607e419f834b12d63ea44bf53a18542087c123526da60649b409a539f85364e5a9cec225044e1c029cdd1b50ace215443485b4a73301fc14287a6a72f085c123539588a60dfc1ea932908014e4e2dd85a6a72318241e9538f81f6207a9c6c08108aa209a9c5c26122494e26320827aa70f1c4c3ad538581da4dfe0eb80c6a6df03b49b5c1d9018d4d7614c915ea6b3075c8d35355805a461c8dc8126a683039c99c533f8cd644ea469c8d311654cce8e58736a643171c2f8531b884610747845311a5aa46ea96bc6c9259f1e1445d43df87be0f3a961d2cf0a754ade237876685fb03bc0708f0e85eb0bd437382fca54f14d41fe47e9912a1fa294fc2a706bd4a2e43688aea3eb197490345a38b463c328d8c2a7048946be07b80fb1df1469e14e835ea34b075c1af519b81620d7a40fc05b103d466602a8030a32f084497351938b160d828c3c5d7230b1cbc380517f88b6180c1e8517583b604240a8514f83ba0a8c1af514985360afa161c0e3012d0af616180b10579451e33c86350d9144ee2e285eea273128c26550ff8c1e43e64038872a1df21b446e50e1896a152286bc2a522bd222643b8888a18f22943c286caa18b039404b50c38dea17e2860c2e30bf142f642388aea16f15a42a885b482ff102c0bf46518cce194284cc84110ea17b437684c8a11f12bc26d5081868a0ce281ac70b0b9e102c2a390350cb541be1db84daa0cb0ef426d505b8e6213fa826c731063941262b685b4a06f18fc39b50358ce615943ac5033859e0baa817c3bd0bf94096081819ca0431cc40a1831ca02f210c3fd500f8b9e196a806c40b0a8d401e3e688ae9ffb21a42d94ff58ba600c27f5c847117a48c27f4c8571fbf210c2654fd98e1648c27e6c2a306c93f0645b84cb0dca48c27ddc1fb0b6d3ed62e985d10061231e2ae88c69f4312bc2a3464f810201fc332864e9f1f07740ce47e78aa61f9a7bfc69f018d3dce3878f69a4623d8e96c836e9eaf20244444f5188e63d1e0f485c09e7f0aac3584f2da5aa48c271ac1dd00d9381e44288a49bff4aac3e34dfd8ea61b849184de78b9e17e2328c08100fe1942463c07d00f620f60fc81b6901322dc91846518b8e1942401c46b0d611f9e252853c8fc71ca43b747e18106038406347af8c1e220c41e47ad809e025a1acc33106b11e8620a8419070a111a305c7a1038e182a3d0c7a11fce073c83647a1839a07240e88fea8d1303bc988460b8396072481245bd8f3220722c8c1d901de4cd22bbc05b09be232c900813c8ae7175432d43538512) (q (ReplayFast.packedGroup 6 0x1c09b49b58b8e199c2f749958b9a17e24c3d42b1d51260e0fc8994929b17342fe49498a8647124a1c8290fad18a62e285ec8c4b18a437a86249283250482381ab1e7925060d681a51e5523ce256906491e31c2c3ac48eb8816196a427c7271de113361a2924c85e70dfc1fe42ef838e4e3a033c0671c5238340d38e2680cf019c70981ab1cb1019e0d681a51c21008e287851b05e623ac427813105de055c0ac802308e6019c03083f5072e23c426691451285133625184cd108221a444648f1a28a2522446c5590b69213e17788eb05e6055c0ac802308e6019c03089bf0a360fd44d583970ab216d491b84d085e70bbc05d80ad11d6054c104802308e6019c030884f05e6056c28d83f513060e5c800871d09464f6c26642f380ca018c179484f85de02ec05688eb02a60824032806311e20bce7fc82591fd90bbe05d80ad11d6054c104802308e6019c031806105e6394c71e90392002146c1fa8983072e128c478806300c239540338e4d00ca390430380bb017e394c2d38dc91b960bb438e89b509ca189c314884f0b861d9444682ef1c910bce05d80ad11d6054c104802308e6019c032806111e60bb40988987137e400428d83f521263a0c7388e7d072e40e430382f105e626d489b8e7891e702ec05688eb02a6082405f806111e63a0481c85a700c23a0c0338e7d00ca39c430380bd015a018c4a686270c523bc437e876505820c8c4a08e74929b45144a648f391d623c68a2942291d723c4a1888f3017602f41b380bf0a1e149447585a711fa239c1a5917891e30cac011847300ce018447888eb0a1e146c1fa88ef11da0e5c25185590992210443481f90b69278601c806f0742205c3c749c580c60184804412d8aa24972095c12d025649ea4dac94d136a27844e28559094604c477051ab894613228a2c725064e50a24a9c2b506e914ae1bc852a9283250415a8952a26f49dc3145039817e02ec3919038a227205c1cf5093817602b4030815303f6082474050398e3e169a804cf7d201238c403180611c8f0554723500980c63df40308e769f37008400a81269efb3e6c0ac815b1ef93e6e7cd81571fe13fde11e87db027923a60ac90b2804723a40a98023017e02ec056850f0b4e444c80482091fed402619380bb017e169c80480bd06ce508c81c806300c2394c1788ed4a0734024031909304b240e27fbc06300c23a048498ff6a22723a405d8023017e143c2d3900911e6279c88991370476508c90f513782a602ec0568208a22702ec05f85a700c625349eb89c4a127054c05d80ad02b2082490f500982a602ec056806500c60184753900902b208248494e919d22450c89b860322893a4674891ab0c0a46b2748c6070c1246ca474c525004623a447988e711e2008c47e80bf017a02ec4758367069645e445085a711ba1414436911311d923ce05e80bb00ca018c1b2831891d30b8c011873f1d22509c47582ad11fa019c03294350c5223cc38988e9286648d2a1cc34b114250ce1b6942f9022237aa13c8f1017602b410488eb03f2509aa15c24f1d7d23a61a288e8a84725240fd8940a2db508c90c5001937e07ec4c34ef180ce019434b8628804750c429280230a1e0c9c80094351de1400605e80bb28553bc6193943300ca018c030900122da39547788ebf1d521d9476b836b05e225028b6c065285e1d948b68255228550be031943904aa40448b18159285d50e603280632016445c899815906d623aa800c32728660194031943904b2098488a90010eca056488788e711d650ee19f88e8a873019403094390eca3a9c12b8ebca8730194031806128723a6c7208e9f06d625044c3813111d550e6031806104a6095c7438e451d720b9c1788e2f02aa239aa19c0bb015a082405e806500c20d7c9169435286648e4a1bce7104ae39d2a19c06500c250caa1ac0bd015a3ec2a13c06500c2509ca19d41b1d05509e0328061247239c41298e6ea47309641309088a43f019403090931d02096486651138ab216ca86cc25b1d0526be7de8e2f04b23eaa011c50f064e008a4c1c8ed135e07ec4c14eefa4721322770c4e5243e1322011c0bd015a008c15d86d6804702f4056806500c2008c7708eef22820954160916a9dc31c7ca13806700ca018c03090d91dc239447528607138a23cc098894ca1b302f4056806504c2096416091128047008c748c06500c250cca1a90d904b23a42a1ac06500c2094c12f8ea4a86701940308eef2282094488054318e3e1d02a17c2f111cd4056033806300c240547628159215950b612a825121c550ae1af922ca853019403182cf063d509e0338065284b17343134023802a008c11954239096219aa10c79310420f3c002806ea83f195c32c8620a47748ec1b7541d83b613cc0ba814a8cc71754331541ba14e095484a54198d4617543105325854e4c92a0bc385082150563958768a827495412254118a6a0662a07c1c701f604f2a06c3930e01502e146823ca813073409e5407880a0e02a02cf630e79500e421880ca7ff14249ff540188d6194c1c984129a3b155c2b08d1ca7ff1c3c59d4859910a21629fec0630296009406353fb80ca091c01380c6a443155c3a382c7032e48829fcc69727ef1c9c3b353f58e1a1cda9f9c4ad27e31cc438053ef8b8e17b2262c6ed098a17c286bc5cf1d76435c32d53ed8816) (ReplayFast.packedGroup 6 0x213442b559396da19ac5ae55918ce61b42ac7c4a90a71351e2b48d46ab1b0d2c3ae558b8d36189414d86d0ab1317246d55587ab0e15542a88cf2ab0f35dc2ad8ce6ab0b1cbcac1c5d90e0156062ba85691aa155fe2ae85571aed35e66bc85510ab633a26bcccf50aaa35e2abed57d18e2155464a557d8aa2156c63747398e061ce2abdc5751a9955e696992309b3b1c346ce55778e5a1c02abac667160153962b1855d19e516b61a591bb29ca22cc2d691c1114155c62ae9570aae715742b18c70aae3158c675556f8aba158c67a556d895e015402884daaad70d2c8eb55699a36155466655678aae157468b47838f061cdaa97d21125a14cce333933327dd49c6a9792712aad4f269f7887ba79221eaab2c4a52ac7128c6a555618aa6157c670555f90ca208a2f2c5e523a55576337955b87364e92aacc2450c4d555e33f87130eb155561cd9098aaa7154c2af855919bd554624c86d2aa1f543c43d554f8ada1d62964c5c50e1a4b227fac5ff0bf20f047fa55338ce654caaa6c1f906e94bc697886d6aa9750cca6e52f9a5f21b5aaa4c72f063d537e40894de911b15b444653a58e0e4e92aa3c0e30da5551624a85c0aa8721243dc8162aa8304c4a9fc8490f720572a9ec4950d9d54ee24886ceaa731c7c3b355378ce61b3aa85d50b082554d6026809aaa670ab4369540d87225032a98c9950c4a1b4ca2e9262aa43199ca90550b818a02cca85552f8b9219fc325552d8d9e1b4414d952b81e20aeaa94c4990d9d549e43b9320aa4b11cc36b552396ba19bc58c55218cd22c52a85c2bb2a15547e2b0855d0ac63322a8ec04d012d546e2b18cd298db158c636551983f24b1aa8bc34b258d492e408924aaa2b007404b55138cd2199c67555118cd2199c67d550f908e1342a86c18f21c1542e22f846b0da9542622f8412a17b42f426855078e5a1882a82c38b08ce104aa81c38911bd54063a285c70cce53fe8fd85eea9fb0aac36a54fb8e521c02a7cc1f903e22a7aa7bc72d0c5553d68da8a94a9e7159c9e754f1a1de16caa77c41908be111aa76c1f32515351e2b68d4690131c2c40454eb83f253a619f8fc8a9cf07e4a72c34b1f91538e3878f2ca99719aca6554e18926031aa6fc2ad06e94bbe9779230a9bb1c5c1a5875aa9b71d142e4870d1b91536626794d7908e21eaa68c46b054a5342a6ac7270c55534e1c983850bed534613d802f08313d5e3868f5727cd529e31994c3294e2362a67c3b327d5068e0ed81a2a99b21b42db54cb8c72532643788b50e7953062e694c0a98f211c26754c58b8a18b433593b8a9871c4c33c8758a9831c8431054bf894a4fa2a5ed1ef0e0152ee25c8700a97312e40a2905aa96f15a477054b581ba4c62a59c667193d1cee08c873aa9630304104486b90d61cf2469c8d3246122363ae90ef111952be42388bd25a152b61d985fca957124c1da8446a807500ca4254a983f23f267b191ba9f8b3efc7e487571f89529e45b92d0a70f19e49c354a5854a1b52a51c1d3018d52860fc928aa93f1d0c43788b525a152763358752a93719946da5499916a1cdaa4bc1f314b552561f8818ca9270f9c31254918e3e1daaa47c1f9198152360e98206a9174b843ad54739b8619ac6d85421854a1aca0b6c1c902d943fe31690fea837035ca105239a472506a2bbc1cf0aed0d661478358862b116c18a4e0588de381291fc0d7247d4c863339320812300ec0485411839650429c8c45b27214e1614e9384a72707649c9426f851e09ba46ac0db11a9234622988d0919b0a4446648cb80be232a110c22128e55136225944ca893077ca24548983be2522992c1e126495076084941ca7cf19949f3514981d2452299fc62d267d521e1a588a0a90b156489c468983b21a2245cc0cb1171520e151915ea7bb1d249ee48b1854222c2a40c415082612bc1c284daa8ff05c4901547d88e20a9406347878f0e46faa3dc8b70e6d51e610b8244a8ef0a6c125479f8f3e000400583dea8eb0a6c96e547385fe0922a38c217049151be37e8626a8db1b2c967873ca8d71bfc18f546981ca0262a05c2132815519e2c990e0a8cb210426554638c7218cc6275461a312463c324914aa6430e6c990545f8e321c3c38a8dc094eb155c53a545d8e5e1734310545b81d20b02a2cc0450202059c0935457843208caa2ac4af0a91514e0ef9024a8a303442288796a49f155c927544f8bb200c292dc70b24b61d62a26c37b083a0ff2906c21f2419512e02085eb07411e461b2879106bd512623485430b49511e2ed84090cb51abe3128621062e1cb40a846ad8d5a031435754458cf21d6c46c87f311020bdc377860ea1ff171499f867921fd510e14d8246a3bb0a2406e86c523b951060278094a87f0de4226842d007a01dc3cb879b025e50f694a83cea85719bc2f6542785c617f2a11c553094a13229edc759238648c29ebc7830e794a2e94585b6a71f16e429485a0a4ef1a3c312521f897e1c028d9c3750b6e46b6436880ea26f1bdc37f8322a0cb054c8325093839e137c09b5065817602b410050478bee40e637d84daa0130ef49f55001a59e1b1a7bcc72d09fd3d1e2b28f469e7b20441b64f2b83f216da778c12f0f2d3b9e13491b69dc3234c9684e819dce109c70f4e3d8aa63de2713c65704f5384e26c81269b931cdc3f688b2937f208494a91ff2532))) (q (ReplayFast.packedGroup 6 0x358a7bec2cf230d391e34a96d10da9160e2c190e09c633df473b8e471c6131963a4874518c95ba63a3874918855b9e1d784b109b5305eb738c390aaa305ab73c5510ab63052b72c68f0cb95b8e37392349ffb21bc2b28ffcad5309a4b5456e1adc234a42ad8cd2adc315642af8cf2acdf5a043694d2bacde34ac2af8cf4ad730224b5c56df86962b1e1a28ac6adbb0d1419b56dbacfe4fc2b6cc4630b4d5b5e2ac85b6adab02ac05b82baada70a6413e53f1896a4fc2b60c0c52d815b4614c829f0cb95b3e2e789950d1e4d7432e56cd853209e2b65c1db02955b2602a85f6ad8f5a2488856c5ad023ddab61c34b174d5b0605982baad7f086413f56bd83b604240a456bb872212fab5cc38500615ade2b28ee0ad6b001c41356b381ee04dab58c39108215abe18f831b03c2052ab56d6972bef5a1cafb56ab8df61532b1ec0af2c795aa6339865c8a671fe44538533066d5a9e18d817706455a961538246ab87570c2a656a389be0bbab50cc6b067e2ff2b4fc0c506c95a7638194c8ad370d141b756998b9e403c33082192d095a5e16793f0ad2b101c21f47d98fb20c62ab1d5d90a99125e24b95631a3d4ebe38593af1fb15a4e397967f0e0159d6b329674ad235a0c380542d85264c6275bceb71d1250b4869568f990e0d14617568d863e5a2e0868700ad1302c40578364ad0f1cc4a5d56858cc21a5413c568385a20b4c0184f2d8e065704796567f85aa59fa951c04f254513d627a84eb0e015a0605880b30d6d59b65ac8b4d0ace2cfa75bd66d1d6d59fe16b8030acfb1adc3695115a2c63b5c12a91329d7b3af488a82611d4d3af612b82591d7959ee1548246abf31c2cafc56798eb21d7c3898c5d068a32da9edc70b27b559de37284c8aceb30441a88ba0ace715b46a5567198c619fc62e566f8ab2156c66a566d84b6093c74e566b9d9a455c12a9124acd31cc425c82d70e01599e2b2925aa4a31cc4928548b8dfe0c6a19cc34529160ce25bfc34506962dfa5e0d4dd178158561a28334949f0cfc5274a85ac2a2a4c2ba8a84953b2a742b38a909d6f4434a168eb68f3f017c3cf4b9198020d445c8566586960d145c55663977e30c48db8c88828f051c82d56618fe62362b2fc105020e1c02b20c70b2c8159760eb8364acb7595488682591d6d596611d920eacaf2fec19f8c689ac71c346b1565584ae098474e53c78e064f1ab29c66d245d594625d84128f430a7c15f440388861e8420187dcac9f1c2c3878d6aac9b171c3254d49894a128c6a4564b853a0d9ab24c72f0c45591e1a5836cac8b12942518c8aa9971c14a6556438b164fe2af4d5e91155139638a84e50eb1590638a8717179558fea17875aaa070d2ca8194dcac7b02cc2d4563bac76154c2aa8cd2ac77347c2af8ce6ac734cfc65b4497894a12a46894485892e1214063485990b24722b1bc70329c5513e2eb944ea69f0ec49a75585ab0a00c2b1ac575166958ce1d584daa5971c54098948709cb4b2c272563181b64c62469c70b11a520263ae880911b1588e3339622ab2b12a4aca562f80aa4ddab16c153065958ae1b382ab054e1892b14c66716dd589e34b93f90da247c43674d179a2e21ca7cbcf970e79548e38287452a4558963338b2aac471cdc7cbd1cb1f2d565638e81310ace5652b10c7170e3a354a990d4d726415656aca853aaa970d2c33b954aac3f0f6c31252c38e2a12a42ba92c32469583ea48960f0b41587643b933e86530ca43a0561b88ee4a2ab0cc2b50c761b22ac9d5930cca199c5af56178ad215b46a453518ad24d42b0ac5690ada2a0a8fdc5c70c99228e3a291fb27dd1b2e45186caa02304c480856138b921c6c33a96118476183ab07d22d08e25242202c597080a152aacad59509c9583623485a0ac1711aca068418a9c3120ca7056098fce581e42c864aac0b00bc25f5527899e535c9f75523aa4e223aa90d5212a45580e36b920907e958061c69380aa031c14a8055ff8736508ca6b85f2abfb0e6c9e454138552504aafdc0b30b4d54fe0fd953eabf348c48e1875aabef12dc8ea546d8c7e0ad4a3655f588e216828b6d16d0b6557ce3938768abe312dca7d525787ee495a967d2cf0d9557be0aa85b4abdb12dc38055eb8cee56aaaf4d2290a75579e0fd93ce9a2f48a468b54c38ada530aaf2c33d2921578e9f285f6abc30ad436455df856a2bfaaeec86f11ae1d62aedc7430e8a3712aecc4690825575e3a2886eabab1734ae755d38d3a122c36755d185520912ae7c3db2a0d554e2b2876a9993554c6645211a42248c2ae6cb0d0cd22caa68bc4a523913326664855b0aa2331a664ccc90aaa345a8c2c5cd2309361e3a28d86aaaf1594aab53a9894a4ea2ae5cb530cd22c4aae4c7110e1a2ee2a22c7172889571e6bb84a51a5157162318405087d570e23485a6ab831c2c388870d17e156fe3818f2cab7b02cc2d04dfd917e37f2a77d4ef08894f462ad93d0ab770e1420955b996e219a458f55b796e219945ba5597ab2e19a43328b1aa003400496855b5969219945a355b396de19945b955b196de19a458e55afa8661d6aad6c66516a956ae96b92d0ab5319e431986c6ab4f53741a59432ab4b15b492d55a385521acaad0c6770c961b8c3ad4d878e861d1c6c3559f90de202c1ba559da5360fd2acdc3930bed56662b69252ab2f2db43368b18ab2b) (q (ReplayFast.packedGroup 6 0x1b6c95048db91b6229436c875aa27f1c6c11d972e8f1746dc19f878aa1c7438c8799157049e4492871d0e304ba094c88650e3a1c6095c8695135a85e4f8a7cfc7071f2b15844374f8d9f1a44d4301913e9f1b181c30291a89f0b3e147854f399e723bfa429c6b310a61ad27c2cf9f034e3e3279ccf85034e3e52793cf39034a3c9a821c1ab208536a6bc186370c7a18fc6d45783af0636d431a8daaaf0718c431d8dbea7a74f4c063578184aa3d52bbfc2ab0d655df6125824706124952bbdc0fb026d5de69ce8278aeef11a42a19416aeeb14d47654ee39dc614d476f577388d2505abb8d39d239d3f9e0e18fe6aedf0dfc22983d0aedb04340a855bb88be56eabb5c2c7066d5bce0ef819c9ef7078c0a74e2f9ef65bcc7174f2580fe01f47924cdb94e2336c0988bacaed3087c1508244ad970424b65576781ce0822bb2c46707164e02a19d387056a50cabb1c1f903e62952badd75b195207cc532575b83f207c45545537a9b615342a485fb070a57629f3c45d0d190bee02d805d05f54dee17d93e700b64deaa5dc40b0a9948662c3854882d305a4080814ca1830aa41254fed83c2053a488c5612b7d219e225847c909715749e744d18ac2046426842dbaeb62b2c7f682db163a18f431f8b1516364fac1db8b0d15ee212c589849925ea1b3c15686730d2e569c58f484b83f2430216dc2db13ce3fb216dcfed2eb62b2c4338b1b0c7e18ec58e8b150b9a2bdc15a85f90656284457b822f05b6212c28d8b0c9097147c58985cd0e424fac2ac81fb1222244c1cb93e529762c3c25191ab107e21248e0884b1022563490c83732aa62c7a433cfed10ce2c7431e8b1505c62652860c7112af246ec2b288bf27f220449f18b1e90cf3fb4bad832b0a3e146c5898b0d0ab22844565850f161e04c457b851f162607ec43386d725e21b3c93c92250d2e0d9c0a78b1f06963fca433caf70a3e2c4c2878b0f08e612741f385b72b16219c15d91c10da2563434b8b1e9fdb5d6c565891112262c5c31b86310c6a1c6c11d8b1d162a2c6c2878b0f2a6e0cac57b8a110262430428f851b16262c340fd870709461564bb186fb0b86173cba88b190e8a3fb423985b710d2229c1638ae29fdb1b5c9789279244a053c7f657638bf217dca38822f05b64f941f686d725e21c04912810d1fd94306a9b86f5218154de2878b0f0e8250c428f86f50a36149458f8b130bee2c34508856d07da128c098953709c95d6ebad8b1d2ec30c9cbafc7250e815d6e31b8b170e5e5d6c5879261163a18f458a93eb072e0edc586975d8ac21e1c8d5575b8e5e5d6c9308b1caeb70b3c48889130c6e18f458b8b150b9a5ab44ca57598bae0f7431354af894652bc26555ab8e0a4e8c37186e129fd56a627483f4aa871c2c3a195bea9b71bec2a4854d072657629f3c2f705f6073409b52e7aa861342939c7290ece164c327c469082118362ea86228a63103c2a3432f8aae21ba10ac6770e161c0c2e492d11152496cad588b51176074415a82b1056e221c44187850c9e4f9c326860d0c1e56a422a805f06fe08ec3d482151062536ca4f8531083e0ff210ac32f042a49cc97354c98e06158ca64575780aa5ae23acc86911ae16cc35f8758a45748ac29d55e590de4f3c40585652bca0dbaa76c74929d95cb6b968fd8a4471c5c91188a0aeab36c43378d06a51f074c04280ef251d5d4e1bf845300be02040e387a925e620c494e83fd032e4b9a3bdc37b00821dea13ec2a50cae09f2ba8d25504915d3e20e944aa66b03ac03081e526695d36229837f079d089e13e8279044e196a9bac1cf26e9508632b94209ef7056c0ac8f7aae97173c32e57498d221b42ba3c6910cb9554e19e9552ae8b1e4c03757438e2a488c3ae5741a85e5a6a80dc55b10dd23a680d88e91d955cfe1fb865aae7b195c209573b832e485ab9cc2c705ed138e25184e291fb23f42b688eeae6f0edc2fb4961928a15b44b055798ab255e2b9ac15702aa3a0a8e5d13b23964fd2b99cf8b0e6d5cc626f83deae5f0b1c19f82f6ae5b22d4b95c84123555ca61db93eaae4f0a94b92d39d04f55c8e30e967aa1ff1c4c87f541b889a506a9cdc55127350d660e4835891870554461564d8cce59328fdc66723f5559e2b09566a9a3195ca6853ef8cce4fba048c0cf01215c863a196e898cb1d0c6325355805e4d52a1fc05b287d04ae02d812a8a6f1d1c29b401183920042944c05b25110d4e0e18352937f016c4df48c383825aca1efc159283647fc461800f00060f7a177c07d05dd5c7e0239242a46b16cc8779234a17b1c1c85e50af8e0a42bab8ec1f12e215c6e39386ab0ed14b3e9679036ae330ad48eb57178b1e1702b8ac7650b815c4e07792c0a34b1d9c3b582ab23493d8e7b187369eff1a747bf57118aae129408c84cb0f96493ab87c29f26dd5c362c385c0ae1707e42ae85b4a5f34be43675709ae12370c3368d06ae1319943348d08ae0f15a445057058182030c3595703810602242225701810a02242a656ff828a0c7ab7ec4550a6a0bcab7dd67f2d0d5be609f831eadef1bdc37c8112adeb17441d785f6ade7056c0aa8e44ade31bf437a831caddf186c3804a25868a2892b76c1e506c959ce3978626a96302c4a585581ab0259cc6bb56a1ad423312b75d11904a23b0aaf6c5d30bf1517e01e9450a1c31cc4af64d63a8be) (ReplayFast.packedGroup 6 0x114c1bf864907f2071c2978ef3134e185496a8ea713ca0a34465923493e3189c1e689772fd61d044bb812b0b4a28244ec97ef13ca15a4765412b811202142a5897702560224042854d0dee1bec31097ef105f02e405b8089010e45a22a7c9770c02393405c80b50112020c01480170a9e20bc7078e4f0b4a14a428993a70b4e264c72593cd0789264e1bf8453084e264a2d2c977017202d42d285090b5120be1e6897709de02e405a8089004a02140a885a906225aacb39454f879a25dc0448087010a20bc72e8eb31c863ad429a854e905f20bc4bb83cd016a27c4b158089060a3b1a4f8c977079a153c72680b5004a27c41fc8e1102a21cbc18283112ce617543a08a049c2338442a7c0b52c560224042872f060a0c44b3986fb0a9e1d044ec4e1186fe114c30080b7016a021426e8e1107a927c6726837f08a60f344bb8601016e02d404289f107a23846411877d06d20bb4188940b1cb614d475349f186fe114c4c9482f8c02393404480851c76394c727853508b20dfc417899387fa214c415482f9ca6022472780851c7614d44178edf13b120be0448e4f0106383c01480170836109c725851b07890f364bb86011c9a02240418079010e02144c989f102de3a8473c860b079a38ec7078e431ca6393c29a828f08b20dfc4658e51105e0ff421383ed1c9520be198882f105a4bec9409411001a09ba465c05f01a24a5a429d29507a10f364f889e702de3a843008083010e02141e68e211cd63ad4198828f10a6207494e91971d2606ac1738e3690a70224bb78ee8879b1c843008089010e021422c84df10a6399c7598331051e0f4c04280891cce021c7598083103a4a748cb83cd1d1d214e3008083010a232c40e87bd1cbe214c708833101f6504272fc8cb1042218c8ff84df08b2073404380851cba03ec29a940f26560d442c048538c02232c94a8459039a017c05c80b700f20214147808d2532033c0688e5f1cd24f5431286cd10a53a863008089010601e404380851c323b4c7318eaf1cf239240468ed49cf3147c095c089017202d40429366811b071c07d837f08a6137c29a857711964e5440e88210f7a20a48ff941107fa04dc135826d011a023c09549f18e4249824c9c9771412264c4f889f30c76281cbf789e512f602d4055832511f608244cb81fb068a39e24f8c977141202e405b80b5003e02ac4ae93d30c4a19cc4cb834b29ba3a7c46f82571e79264e4bb8a0912f6265c1a28ec292ef3a843fa80b701563ab4a18832b064e0b044ab89f1131a252c4b782b5067e3ae24abc0b5004a052431d899312ae23dc4bb833f0a1e392409889c89d5b3b8c4f94ea19d1a3a84a188a050112021c7568ec72eea192476757759d42022476380851cc250c43b28edf2eea2762750d79f1d414cae04380851cba390c75a88cb26565042bf9c0fb0aee3ad2bcfc327250702dc05a835e9d4327cc75086971dc718ec5034edf811202142a54ea1816e009c94186249d1b1c9c2ea979e9c9b393474680851cca021c7588ee32fe61c9c75087651dbd5fce0428e65010e3ac44bd8ee51da30cc47684edf9dbe3b42bf5c0b7016a0c0c1b44ee5816e02d41b24ee3810a39940448ee29dbf0cc44bd4ea1810e3ac40448edf1dca188432485d514093a363908741064e02dc01382451d42005c12982331d19393672697f10c625fac05b8027048e3a8411d832712955fc631889f2afdf00a400b849925aa5e641fa57ed896a153a771c54b1dc62762bf5d4310e8202e405b802727b21c9435b824d2fd33b943028ea09c9b27fc05a80250a1e14940a589c711ea3b1472681310e7e49844a757e789220ecc22385ff25b64bb281cc3bd207240babf2c7450cd2158c43755838e4e560abf1c55d0ac23092bf0c02d09765f7e2a696f30a8d31fe2ae8c7eafbb155c2b08c229873155c2ae8c38afb715742ab8c94afb3021c0448eba9ae715742ab8d72afaf1d14beac6652b7d5f4e2c99308ac7f0d14b1f969aafa3157443757cf87364fbabe6c0f7039e04da996c54323d504e607b813889574cb4ba640138956004abe5c77910295f2622691e12e995f1e0e696b2af8b035c98148a38cce228abe1c7111ec55f062cd9382a6f718cc55745cb8b964deabdfd70f0d9d5ef624e86d6953b1a6c3684a85950a2a7455457bb8e5e0c8aa7bc3db29ed5ee62ea865cac231c6cb0857b78d221b3cbc786d0af6b4304a3b86d0af67534c20957b18baa5ebe350865caf5b07942d057ab867e5ea63a491d6af4f153c19984feaf4b0d740a557a3872214fc20c57a1acbe00c2a29c54d28a6151a84cd09929315e7e3508620af3b012c04d56fbadf600c2b87c4712e1d5e6e394859d0ed55ce61a887110c6e436c9d592d0a22f11c42348572a1d31c9c3508622a1b708ecb9c4987a1b6261c74a50dba1b6095412890e8a1b7436c12d9116af3314541e2579580b25e52bcbcb0b16064e1c583579580b6017c726579381ae034c851579180b2035414287a4af1f54e48f8922caf1b15a447850c5809a4312bc5c3512f070b1c19a56e58e2240da821c5d52dc93c9ebc190431e4d5e2608181070a915e1e24a843eaf0b1a3c2b95783835a3c9aad0c1ad034a3c8aa45d1730c0e4462a17c6f7291532e665c8c0b06a22e6a8d4c6ad0d6211c43b548db854a09ea36dc7450cca236c442864b2b42))))) (q (q (q (ReplayFast.packedGroup 6 0x20be2aa855b13a11f1679a82da8f03007c31f892e803f007c49a472587f219a4b0385388e47022404183b308811ade9f583e10d9d191e2ac80890106110cb818473072e3bba00fc01f017200a4323850f2701198e12c82611f55191e00f864707b60f8c1f587210e825b5405b8027064e091405a8525004a052c28d80b90112021435b85a70a96198c75e46b7802e02d40558209064e02dc1af8025024e1fd4b6a80b7004e0c9c12280b506be4fac17187250a6e255a331c9db150a26f44b389c12ec65c444d646478a3e24d2305c6972a51141604480870cc5138637c86fd0c410ca68b4865e811f42ac0ac9012803f023c49a9761003d04de7cc8f3703564102046d3651f0501e6798903b03563e4a00fc08d003e02d405c80ab016e4f4c12c807906be52441958329004a005c0938136865302e405a85130a2e14142d04137816a02ac1008083010a04da03cce79011202142a5801f016a02e405580b727a6096419483670112021c0428079209e4424883853512d2262419f894680f3007c05a80b9015602dc9e98259065205bc04283670c160164044808300f2138482b90551e463f9482984550196137c14787812e9913860b780b7016a0d9c12c801f017202ac9e9808909c244b4802912b0a6a137c28789bc865302dc05a8367010e0214885913109c24162046c01f016a02e405580b727a602240418079004a021c042943113ce1d0439193d9065205442d486b704b244148919003223e3d34828911d224e180c046453784b2098412f90d0832b15743a481f92b3d06460c8819524f5023e0479761126914be1d99702826f4efc79c81a5025706ac799408fadaa023a094c9411f09023e94181292fb202240418079010e021409b812b11c62574502899702de25ec47a833f1cc63abc70c8ed31d723924135826d019e114c1bf81c701f65d4c047927a825704a409b80b7004e04ac29b824d131e259447a8607105e3a7a095c129026e02dc013812b0a5e1c7c32385cd2ab1191ea48816f245a5f6405c80b7004e093435886d72fb224fc2dc84730d121f144b9864703f225aa323c089010e39fc3238e72927f1d146e58dd11ba60bc44a847c592d61f140fc8dcc8f8b1574a50452f825204dcbec80b9016e14dc35b852f0da21f12297c0b702525f6405c86b7004e093429797e88f8b02dc05c86b713fa28044a789fb0cee0d2c76c4537816e1f12095c129026e02dc29b88f50f8a04a4bec812b0a5e27ea47ac087010a3ac47688e648a5f181c29747c58b9a1c843139479132914debec80b9016e02d400f80ab0e3e48b49e994250d621b5c29b86fb0a9f0fb42fb4537a45a02e405b97d90e3e007c05a80ab27a6509435894910dae16e405a8089010a143c2a6960e826f153c49a4129825204dc2a789f30c6227fc382895d017202dc05a801f015602240418087010a4f4c312863b0ce6281c34b90431412281438b86670b8e0da44cb816f12f61f14b3294dd058e41ac46b87d322e644648318f6110ea094c29b89930be1232e37c946e8f8b25745048717016e02d41b4816f12f6265cb1f81e903251c964a5819312dd153e05580170a4a206a194c089010a1bdc2a64137825224d439280ab002e0ca440d41298a9e04dc09487c50b4a5fc2417c087010a3a641988e5a8f8b27fc2d2c3272861153e09b81290a9e5d844ff454f825239343038631016e02d401389f912de0d944c68345048e3a7a09bc1291c9a04dc29786070a9e16944fd80b7016a0da409545a58112021c32f454f9402253c38b80b7016a020c042867306d2263c4b8834b2c7e38640d38e628a5f02dc013824d016a021c0428e991cb60da474f84e18662259449f834b12fd04de05b8027049a02240438755026e14bc74c8ea309c23aac229837f0c060a443468853112114be3aa80b501120094043860713fe253c29784dd02a2149447a81311c86393c72b828d08a60dfc324868d2abe45fa297c6070a9d04de09b860713d227fc297854f8a1e271a297c607129e02d40448083004a13740a8852511ea04c47078e4f08a60dfc1e89295106e18ec12b89fd1c8a4eb41e48e5101a2108c23e4137816e009c126813702de390209bc0b7004e09340448ea306fe114c0418e15010a396c0438e990eaa017c05c80b500f203ec0e3852f1d4e1d9474f828f066204dc26e854f0b4214a40cc87c5250220c43d28401019e03443208e9b07923a922a7c5bb034e39c209bc0871d32021472d8e9f051e071c07d80891d46114c0418e1500be02d405580792e9a208494a91ff253204dc0668153040239c2297c0851cb6071c0448ea306fe114c26f85350b0250f443043cd8112021c330412b82de02dc013824d0172021c32086b702560f342708607129e28041a8897089c33a643248eaa879b3abc3248ed8825702dc013824d01123b4c7278ea31f1a0bc44a74129816e02d44bb83cd02521cbc1b44129825616942a78129079a25dc3008e4d016e02d404484e10a5e188437d85d509fe0da4176882f11963ba426f89c90c76270a465c08300f2021446586491c4a3bcc0468e6c9197021c04297f31cb920be4f5863b140514be4bb882f09c304ac2d2854f02520f3419e89771c9a02dc05a89f10df613fc1b492610baa1804044808300f2021c0428a0913b228144e684e109be3ba47108e6b1d6a) (q (ReplayFast.packedGroup 6 0x3c0a07dceb31c1a03ec785845b1d5e3ad207dce0d1d5e03ec7598e0d1d6a11447878ea5037a0304706947905da49b41f08f089d6b03ec03e81bd01821e8a759ce0d05220a2c7808f0326ba3a92758c2ed04893abe10b8ea49d5b3c3c078825b1e05324e649881a9d5711bc9c04ea783c20542752c25f1df93a8e14482971e063c54078846526453a860a981350382062477d4e9b81d2254274cc2450056053270ac0ed22790fa6225837b07fd09f678283e91e163c4c99d8efd04fa0fcc78743e9830a3c4c782933b23ca3bf400d83e904ba5c8c78186cf2291061677f8f131c2a3c0c0c2920904a63bf2749c3e91e1d392630086871e1e0a84780829b1e060aa478a805b05064e644328e490d161b047894e49818a03043aa87571c923c42343c2a11e0201fc14d8f0305523c5402d8283018a030406e84510d861ea497988950f7a1a1c34586490eaa1d5c7868f110b5214a42a18ef9235e0cc40cc400d839a016c178800925324ab4958800d0479002600380091fed3a3e26e860107b63c2c02f930a9d130a0c14d829d1dfe3c1c10982f11d0f08f43ed940e9d0b07040e18ef706223c1a73fcf13016602bc05880ab1cf2383472b8e169cf3097c7894e6d82165a2a735c44f261d39a678780eb1ccf3834732c2611e25398e0f287650cae15342d44e5f81d23c0c789825704ba3bfc72ecf05250a3bf272dc6071e25395e03080e9018d394e0e18289104d39460ce8ef89c9f01fc14792989c9b05dc7824e4b88ca1d94724c5b90b4d391612a8efe9c8709647894e4184aa3c0a71dcf05060e3bfa71bc387233138b678283071ded389606e883710ce1b147894e2383c6052a710c0e704b6383270ccefd1c2f09747814c5f88b2317c7884e159e0a4cec1278efc9c23061c3bb427d84be09747068f0307e23c240c392091dfa01047088061003e5c3c7888379089a017c7b781d303aa3be477b807d01f6137c1e7881d102e1dd4ba782111e1a09f47804e11830e039c2398f15062a3c0c9048efd04a63bfc14d86cf058106160c28f049c1f0374362847e9ba7195c90647e9860e3c12138c29104e21fa43434dd18dfe1bdc30086032c023c2a6e6c4692f45372e0a0831c99730c0c7824c9383163c1221bc4372b75317e229844d1e1a3c3c0449334987b150c9034b8382123e3a527c2571e2528969d08f009413096c77e431585161b0c06e844d00be098412b825d1c1a3c1477f8efd26764a1477d8f07038628248bf837700160dfc3d491dd26323c3444a85af08360c5478886412bb1282612e8efd04c23834782933b1df6095c77f92851e0e070c06e828b089a017c411929510ca4a6418a807f0c8248347804a079e26094c77e92fd1e0928160b98f049407031c7bf938308c61b524eac74513a927fe4ff8ab2940329a46708ccb18e65c7460c49ff9a6a315cb888d8093fb19bc58f49fb8cde28424fccf271f1127c665c8c5f067e2fc24f5cbeb19660cfc62b48e191c22e641a88c0891c30d2c1a28b8489e332e41a588e089d313c4274870093d327945648ae106a22c2a4f2d6df15be0cfc57a49e3931e293c532498f931e28ea4efd6752d41276e5cb8351180d079e10281a103cd275eb3f904c93ab1d1c3a48c3c93a74c6c7eb49d193a23f6c2138f0e93a310b420e8f0c9393272486e828921bd2726142828f21c904ee0ac813a938f00bc11185f90789270e1bc917e938311bcb91861d005e4e024dec58d270526de02a83c490cf107443349b389be35524d8c55d236526be390860d8d1e18324d6c81f137e269600783ce933f2674879912504a23b324cec99d04b2094c744499da1a6097c74e499ba8ee5da482149999332266c70b82571c29266e12c82611e9526667af97811c45264eb2d966a931f2894513498da47250dc741498987e614da4c3c98720e60964737498784be094c7384985894a3fa429c4981868a0d2c5c1495185360aea331c9af0cc638e412a8fb2929f0b8c29b46638cc6095c7164537930e254429b894f130e254429b8e8692ff2efc618833f191125be61b8bcd067e324a4a8c98704ba097c1298e9a929f095c742493b83e2540a495d6d112531a5436848e1868a2e1a3e2d3ad0d225edca9c86cf0aca16e401147818ac2158c6664647868a5ea200fc94f12a21e0400f86470cd21f1439189a48c8f5f64495401f92a21e0400f86b7129e24a200fc93b003e191c3c088e10e8e2596381886f116a3f624a7c637003d246e0fc924e8d6f173434b87270d6e1882484c4ad2aed238629488e091eb0ecc2ff47c5a99e0b6a323c6470a26007c31e863713a65ca44ea4647815602dc15d86470f8a1e049ee801f128e23d44a78089010a246c4848f871276152c1a293c4929f26244c289811f0e266438593c692430c9481948f58c8e1e044a393dd0f8a007c381886f10d2243c49081f92a4a16da323c089010602144a788f50a9a12842a585650a5e259432393bd12de007a4bbc55b2c3525ce3a4874512e525c63a2928a92df278c31c89de92d711dc2db4969894a259e08c84ca92cb007c4db86391365255e8dd9227236d254600f863d12491c8e2488722929f022404184910885252e4708513128f15842b1855d13364b544d848e18aba155c47092d513a124fe1de970291eb007c31f89d691c71d1c3a48968905f20bc4cf85511339) (ReplayFast.packedGroup 6 0x42477c807d000e07243d3877d05da502c11e8f01041e293c77e935d1e05115e085810908ba116c22b8f111e163c3490597648c3f3c5418b8eff00ba0424010802501f61f9439687270e5e053c13a861f089211742288f111e1e126c2d3461f8c82180478a8ef9039201f400387a70f4a219494087d50d1a1d5c788911702a6072407a8021004a03ec06385a90b4e14a42d581ff03323bec1a281fc84eb042477c81c9062e3bfc02e807d000e03d4016802b04f63c0410983310c3e09d4782864902e63c34706868b0f4a4a0412a81991e0614a4b6084188fcb3c540848ef903920c5c77f805d021a042c01587010baa09ec78082130662187c137468b805a008401280fb0892114420994e11e1d187e03e800701ea1f9494e928125e6066422d84570a523c2c9038f0c862f1fa418b46178c2e187c380428da7121002003c28300560a34003824486d33c3c07880eb1d69001e7918f1506d23c2c003828d014e03d407d82ed05ae3cc430086150d421a8c7439687021a12f477b85a91e221a2c9ba4f31851a0a0c793c02b048d3c8e14682830056091414b8f231e0d0da6146836911220b5c003828d005a0a5c1478f151e02187432a96871d553c8e65c828c86d30a34141831780560912003c28d050600ac122828d000e3c5414b8890800f0a3414180f500563c8c237847108d63c2c7888f0d06d2093417680071dee137c9ba92012e99001e015828d05060da4126810d062e0c447839727000d0da679186a90c0211ac78684711e2211bc785828d050603d401580fb04f63c041478f0706d24c9417685771ded3c8e14682830042009401580fb018e09ec780828f1e0e39fe73f8e5c9de7091c743c6152ddd0a3677f82931e0e0a34780802b239d39963b386f50cb528960e28e6a852b0a5426f86091d0d2316228845b08ae3c3c7858f0d0112231209dce651e05001e1478f008007073402d889502b2000c002878d255e1de43d5813b026a1374003800f1de63c544e08f0b089a230472786011449001644a806e8007073402d8895000200140018037026a3bf43da928d273e209430088c11e16187478a8ef388a20a5c94c4eef9e163bbc3018f129ddf3c2c1bc844d07a24a5441b88d50d7e3c4a774cf091e160de4226805f0112225407d84691dd23c547778efb1de601840748e5726464c9c14e8eff1e023c1c30481c310a6393a779c47307e93bbe785844d1e12225407d827d01da383499185bb1dfe1824295815304113ba6234847301f60a7c771ce5707e93b7e23780fb053e395c76cc01f1e253b4e14f92c09da3293c78149bf937e0f3a752c77d2815390e1f58f0a912b035c06d889481f703ec7858ea507d638320c2ce431dfd03ee07d8eff030a3b1e7218e0c9d7b01bc00283d0830b3af4787844d030a3bdc0ed8ef900fa06f407d8eff00ba075477d80db03c23c1c1499299252a3b2a0c2cebd1e1e113407d8eff00ba06f40c28efb01b63b1c26f8f1103ca077c7838ef9235e0a4c178807d25324a2494a81591d9f3834765c3f11e264c547844ec79d7a3c3c0c28efb01b6113407d8eff00ba06f47638f0703ba3be403e8ecb26163b2c75e8f0f030a3bec7638f0703ca3c442d7844d01b60f7c70680fb1dfe06f40618295051a3c5478083f107a63c24410929510c620dc2bf847b08fe1d544e886b928413b2e07d8e5b1dfd3b1e75e8f0f030a3bec22680db01f63bfc1498e5b0019061675e8f0f089a03ec77f818503a607640eb8e0d1df23c4478380d709be233a75ecea507e63832757c2571dfd3a9678980fb1d33096477f4e798baa195c3114dd19c4e3c32649c0d901aa225677d827d1c19224665c8f068443116444a40fb815e03041108ef7112203ec649824500362816502881a99270884716489184423bdc05780c102a62244706881b00361fa4122489184423bdc0608f0511220c1ca3c42218182324c1768dd11c1a03ec11081591e2a3bec44881d303b2085c9cb91af1e225c8c3008f0b26ea137c22c87b5104a0f4a649c0af0182091400d82171926054c40d88911c19324e0608245003602bc64980fa9ba302bc7898e9b1e0609747828efd008e0c9440d40fb9e263834060825f04c23bf47828f0328f20c1c1818ef701f6489477d48919cf23bf2345c7b5104a2252110cf131e0a054c33980c104b23bfc1108ef7060e09141258e99044613cca8344e987ce3c3a110c1591df60764788845d1e0a016c34580d71e1e3c4c11084e911224a5444a83e71e15225626f83d28d17075c783829703b23c4422e81d31df201f40de87a9112a3c4c274c1d71e0e0a5c0ec8f110eae117405780c104421a2c35c86c105830b047814221818603043008603048e0884bbe8f0b044613a46e845a380163c041ea8601274103ee70680d31e0e06f406080bb016a03ec78a8eb504be3bf4782821728f24e7c757830905fe0bb430086151e161c047528f1103be3be48d792b324da1ed48ff8f09104a1e4c71b806f097a001446083d11e1e114c2d14eb59d66383207dce0d01f63ace1308f0281f7383406980fb1df2077c788845d1d663c1c0de80c1017602d402c825f1dfa3c1410b94791d4a4e7c176830905fe3c2c30b8701022238dc784930324da5ad43c64eaf818218749cb4ea581a606f405780c109be11643cf83df052e0a247878f151f62))) (q (ReplayFast.packedGroup 6 0x3c2c1078f150c120cc40518ef701f60a5414683588663118478580a31dee03d414c829d1e023c1c17887db26e90a562308f0b149e3c0c0518ef7039e137c00380f501f63dd440f420f949e3c0c0518ef7039e118478584df000e03d407d829f041e09bc956828d85da2812137c02b00fe02046e88f0084270a9471341f783ee084c78a828d1dfe028c77b81c700fa1184785800701ea008401280fb053e083c13780c71cae03b40788e0d1df63c3c0ac844d2d464a2478882ed0fc909be1098f1501463bdc0e3807d08c23c2c02d8007089211ac23887a91e1a3c44412837f09be0f3a0fbcf0301463bdc1468eff03ee0bc478382ed04de218a0fbcf0304de0a3477f84611e1607dc783829518be115a14acf0303ee3c1c64982131e2a0a3477f80a31dee071c03e84611e16016c00380f50042009407d87a9255a209426e84df1e2211c477587651c964e4c76580f283ef09bc64982131e2a0a3477f80a31dee071c03e84611e16016c0038021004a00ac07d829525e61e9c46783531052201426e84df1e023c440fb827b018e190432b8f0d06fe1004294963d0b421d542dd835706d63bea14ac4611e16008401280fb089211340638f0f01d6115a137cc9304263c541468eff01463bdc0e384611e1603d401680fb018a0aac1528f071e020bc4198826f06a6066422c8453089a14a47888f0d1e1e106435385b9257d084e1468eff1da21a3406284611e160a3477f860901463bdc0e380f501f60a6414e8f011e0e084c744833105e20a5426e88cd105a3c443eb88950f7a3c3c9c781988d1b1184785828d1dfe18240518ef701f61a344328359140b0bc4449c35f1e0d21960518ef7051a3bfc41682f11e0e1a34431482d88c23c2c22d80a31dee071c003807d00b61ea441287a70efa0a3477f860904791a362308f0b08b60a3477f860901463bdc0e3807d00b6001c17683590aef1e9c3d4877d104a08f67ae823c86b3118478580a31dee03d4010802501f6032444a80c71e1e118c22f8f110aee3c32146c02b06b20a3464994431e050a361ac868d005620b415082a705363c047838f03051a0d4a416c3591e4d1e962dc85a08d1b11847858021004a03ec224845b08b2113478a8f111e1e0aa499b80c701d61a1e09d8e0c86b300ac1ac82a709d332e412243698eca58f21acc3591e250d4e2308f0b01463bdc03e81c701ea001c95684df1e224a240a9805b06620d4c9b48efa86b33c1c0c784611e16028c010802501f613a41548359089211341b480c686b3028c230818f09d20aa410786150c023bdc0e3807d1e16016c00380f5005a00640108025005603ec3d387a90f4a201441291ff0d1a4dd4a078f1109ba11c41e8837f1e1a0d643aa85a9097a5a4c122435986b2374c78044e9adee138431086fb022511860518ef708c21a1c77f82f11e0e13a470682ed01f620b41af486381f60d7a416c29d1c811a1e2748e0d08c20bb401592b5027513a6274860108c20bb40518ef7005609f477d81c1105a3c1c1788eff048a0f6c343482d89d2008401280fb07b2397c78980c7053a0a9c7578f028d0f1a1c74947e585e24284783468b81463bdc010802501f647c40788f0726460bc477f44e988c20bb4274802b049113a63458efe88c3028c77b805b000e13a4224846d08ce11842378f111e1a3c3c78a81cf010222543d4883b07c63c2478986bf10cd13a61f58e0d0d163bfc09d802b01f613a414d87e48d170fac76344e981463bdc02d800701ea00b4416829b053a0a6477f8f071e02073403f868b2532225427447db8fb6502a416c0a31dee001c07a8021004a03ec0638e57019203b47068efb02b2070409a928923fe0004ba247e5918a3c5430e82468f870a6c346c02b1d611a2e94692b1027a4d7ca054317a55a0a36176824884df1f0c97d826e8147028c1468f0305363bfc5038ec6851b399c05180b10032281213ac68b1dfd028e0518f07062e3bfc5278f05268e3c0a0fbc449005611bc238846b1e163c44786853506fe0a32051c3171dfe01740848ef900fa001c07a802b0392028c107827525021a34224846f08e211ac3d48f0b1e223c34418853528220dfc19881f708011a3618b8eff004a1a2e789861f81f6095c12c8f031cae3832137c21304dd13ee2a4841884eb028c10781091df2072418b8eff00ba01f4086810b000e008401280fb0f4a112406382751e22187c226844b1e163c3427d88512ec9187e05181091df2072403e8007062e3bfc02e820f0f4a009401080fb0892031c13a8f111e1e4cdc0758f0308af09547064275889e3c3c0788e691e05083e010802501f6032444a80c708ca3c3a051c1091df2072418b8eff000e0084012802b01f63c5410780c9112a031c787846108c6117c7858f111e1a18243ab85350146224c41693e711a207de320827b1e01028e44a8f0f08c63c4422f8f0d0a6a028c431857d0b5607dca3f8efa841f3c540848ef903920c5c77f805d00fa001c30f845725324a5410784dd09e64e44785420f82123be403e800703920c5c77f805d08ae1e9c432877d041e3c4413a86051e2509d63ab83171dfe001c01580fb27ce190413d8f0128160bb413a814e841f115c01693791e163c1418b8eff0c1201740848ef900fa001c0e49299255e4a541078f7b02a605cc75e8e0c841f0c5c77f860900ba) (q (ReplayFast.packedGroup 6 0x3ac00f80fb1c320c5e991829b062b122c15f42a187d63c2c78983151e061afc44a827d1df60fc4784826f1dde4a5478888371dd2219c786428d88d60a7c72b426f889a4c4a11ec27d1df611342388f110b5e383c789423988da13b49c080291e263acc07d81f72645083e0ac8e2c83ef51dc0768efb01e23c3c001cf0505da0c1c1818ef700063c1a099c5cf0bf904be0698efb025e0624782412f912a3c3c07d80d325523bea051c1c5271902760788ed2801b383404e800d286a3c0a04eced901f61a1c14f9336801b01947224009a8f22822003c02d08c23c2c0fb8ef9021e0444003844908b61164229844d1e2a3c447868f0f0a86106420886530e021d842479448800f0024788800d013a04cc0fb8ef908c23c2c0518ef7000e03d400c8021004a03ec0978f0326923c3c1078efb03820f7c7068e5701d211a440d8f0d02a6020440f420f801a00247888021025e3c0c01296c126dd04be097813d949e3bfa006c133025e3bfc2308f0b01463bdc003813d041e3c54304800d047a3c1a09ec0c5026604bc77f80091e22118478580a31dee03d404f889519263c3c781868b053e0a6409e8f151e021ecc3048ea4841f04cc0978eff01463bdc00380f505560a947838f01039a0bc49974133825e3bfc0048f1108c23c2c07d84dd02662254649809d1e1e3c0c06285b90d160a7c14c85a11e2a3c04304940b12860a32099c4611e16028c77b84dd025e3bfc0048f1103ee3be407a8021004a083c0e081cd02663bec783827d0b760d6470683531e2a3c34304837f04721644787825511823c0c410936f23fe480c7508f04847316ec058948c841f04bc77f82391e0e083c11ec29d1da1083e10782ed0472218c783420f88c23c2c26e812f1dfe083c1508f1504de396c11e423988c23c2c0518ef709ba04bc77f805b000e03d4178820f05423c54137929925e64a2494a823d079604bc77f84611e16028c77b805b01ea08e43ba806b1d9d08f60518ef7000e016c94c92b1252a04bc77f8461047a3c2a150c20f025e3bfc2308f0b01463bdc02d80070c1215dc2308f0b025e3bfc304867300123c440fb8ef9005a008401280fb00fe02044938f011e1a11a42a18419018e58f432c94d4841f04bc77f80091e2207dc77c84611e1600b407d80c5041e01fc0408f011e1a0a942a184191e2a16a432c860929aa249a107c20f1e0602c40978eff01463bdc00380f500324a240a9825510363832107c12f1dfe118478580a31dee016c003829f05323c54780860900fe49bca05412f825e083c1508f0100fe001c14d8f031926028c77b82a71e0e07347478e48841f0024788812f05423c041548f1500fe001c14d8f031926028c77b805b054e3c1c0e687a910620a3441387d10f4e201406280f5005603ec1078efb06d60c5c0e684dd0b4216a42d5875503fa04c41ab428d83ee3be42308f0b0a52150c4688f0c841f04bc1508f0100fe001c14d8f031926028c77b805b054e3c1c0e687a910620aa478a80c500123c440fb8ef908c23c2c10784dd0b760d4c8f58f0d0a522342107c12f05363c0c64980a31dee0a9c78381cd05423c0403f800701ea00ac18b412f825e118478580a31dee03d40158f270c020f4c41091ff048a0bb4a048890825f083c0048f1103ee3be42308f0b01463bdc003802b09ba0cc409784011e2a0f5470681591df616ec1a98f0d051a48fa200c1f71df20444087802b1de50cc610780091e2202740fb8ef90222043c0518ef7000e03d401583311c1a09f477d81c107aa3c54743826f049a0bb494443d588c23c2c7898e9b062a3c0a198c0a31dee137410780091e22027400380f500560cc43d181cd1e0e00ac274435988e21d949c9435388d24cb2198c0091e2207dc77c802d01f602040008f0d00de11a42a184110f2a168420d883b062716ac23d420f80123c4404e81f71df2028c77b800701ea0084012802b01f63c3c2c884631df6031c0e080eb1c1a056410784dd0b7216842a18f0d01021e8a107c4611e16001c3cf409d8042009407d80c9112a031c2318f0e801300ac0048eff013a0a9c75880091dfe027415380a31dee073c2308f0b09be07dc77c8111021e001c07a802b26ea1ed4412820f255a01fc040800b1e023c341ea8601241a093432c83130e01083e0158330813b002477f802b1e0e02741078c931e060a6c198c359051b1804123420f9e0e083c2308f0b01ea028c77b809d26ea1ed4412928d00123bfc0e784df03ee3be4087805b000e00ac9568e4f00163c041ea82a10c0209bc1268f15063a41343958757139d083e2308f0b01ea028c77b809d26ea1ed4412928d00123bfc0e784df00b6001c10792ad1c9e168a107c1f71df204446498f0305365df43008358813b002477f87c31e06324c17680a31dee073c230856503ee3be4088802b049209147bc8e488013028c77b800905e202747834009949e3c0c2308f0b041e3c54304833101463bdc0e784df000e03d41ac80092559027604e8efb149e3c0c2308f0b041e3c5430483310aca07dc77c80a31dee001c07a8021004a03ec1768f05229e0d9c780953900fe0a34064889501a6031c7878e0d052b122ca2d428d839e137cb16881e813b293c78184611e16083c78a86090662028c77b81cf09be001c07d828d013a002400682ed11250a365278f0308c2) (ReplayFast.packedGroup 6 0x32e609e8622992754ac3674c5f83c6169a5c9c3450eb9293e27796ca947b128c387973287bf11341ef4a0989de3dea16ac6fd05ae0b54af14a07895e102ca2984da81cb173c11c813327da086402680e4940b1c9c2c686a90ecd278e0ce81a103be151a4e7cedd08463b6a4c7cf1b2051250e00d802b024d23460588eec919f1d2443748cdacee48c2462c7270ed5230692c876a912b078494f489388be1042448c455254d21960eb919b040d218e05580b5040d214e44786e90bd920c61678f7d2b0920b6803924e812f012c04b4823a6fa1d0240fc4bd09764752402c6910fd31ca43b447e596fe2e4a3edc66f16851f5eac08da68fa300bc13c827f054a511a3e1c40b26791ef62ee82388f671ecc3de8e7504a242223dec25b049e39c23d9d0771cde095483947a78056006411947a38e9256fa3cfd2071cf2410a3bec6910ed11dd619f81f12f851a56bc2904323b2507a349c6950d251abe1cd942a877f0efc26d468d8dd24732345c2cf064a04841754687859e0c94810465983e24db230fc1f12809186e37286e10ac23f7a2d1c73d02ba1edc45e4591859e0c94928457f87b650922bbc44708860e1420c44e98ac204647ef446f96e62d5c23b8b1c88c30224234936a88af123c223444982ae3b22200c5671ad50f566ba96171b150f2e0e9976686b3077cb064357a406169a1a9c6f70dfe0c72198d67b0cb90bfe03282fe862f19ccba543159bce54da184c351058e04c49d742fd89460e6c2af84c8858318f46cb427583ca169a11cc40b0cc1039604a80b101ca484c13d41858ac215746944143887e4a4c222413d8dfa1bd418d413b889e0744413412f85564dfa07dc1032389029e06c8356809f263c4f1834b06a228f201bc0db26e5003602796b880131ab435a846b0cc1001e0699730800b10ec3d64003825e02cc05880ab04ea003477d8007014e04bc055813d1c1a03ec0048f0705123a8c7818f0f00060012006c12f01da3c0c00382891e0e0a1c77f8e211cb9001e01b8007025e02cc05880ab01e23c3c0068274806f001c01b8ed11dfd00de097813d1c1a00dc77e8ead001b0034785813d1c1a113c2288f111e2a187411c400d827a113422d84591e1e3c540068f10806f085c09780b1027a3834123813b025e02c407d80f1118a3c3c78a844d0c3a3c2a003c2c11dfe001c004ce7f025d001e09e8e0d030a002478180071e0e001609e8e0d24c63bf401b812f02863bdc0768efb02b203c478781cd01920164bb48f011c9e4abc0024009827a38347228009000f3c1c16080071dfd083e2dd8352800f083c03e8ef9000e03ec0ce420f85da050c77b81cd025e032409e8e0d00b24a6494682fd041e04ea17ec1431dee04bc09e8e0d000e03ec17e8efb2566394217fc2171c6d083e097813d1c1a03b410742a18f264c0a0fbc5af0afd050e0978143054204f470682c11dfe07dc39684eb24aa4ad471d82c1827a3b1a0a1c13d1c1a3c0c722800701f6050c3f4814882870a840a18f03001304bc058813d00123832150c00701f639340a5429582e2052a148d29504dd08f620d83fe825f04bc09e8e66825f3c0c0978f12841f000c77d412f825e180411e412f827a383409780651d3104be00f813d1c1a001c07d825904be08f477f8efd1e0a4c8c93182170612112417f812f1c6e3c241ec8f0b0a56054c1078f6f1df509f692a8246847b04f4706825904be3bfc9cf8efc827b03ec0308f13003e0a4478a827d058204f4781829f062a1a64063413d85820a4478a8f13003e018407d813d1e1e119414a413d858209f430082a11e160a4478a8f13003e018407d844d027a0aa4063846b047a3c3441b837f10a50b0613e860105423c2c1488f151e26007c0308007016203a40758f031e1e11341608eff0c36097477e8f05008e51e410b82ff00623a1c71b837707223c241e88f0d252a3892160cf13016602c400f861e84fb3c4c00f82c11dfe09f405880b30c3d09f61508f0b1e260b0477f860705223c5400f827d1df6018407d8317027a3c0c04e829f051a3c3c0638f0d089a11c41bf8f1107a2477c46a43179e260b0477f86b9062a095c781431585221e8478a40498092206a160c2911e2a3c4c00f827d1df6018407d82a921824e849cb8e851e023bf418a80c708ca3c3c18b86b90d8a0b0218bc27d1df60a4478a84651e1e11c4788889500fe0a84785805f1cd60a14b608f02862b3c4c0748e1685433c4c1488f151dbe3c0c1ac83151e260a4478a8edf1e060a8405893971d5d0c5678982911e2a3b7c781861d1d5d0a861488f151dbe3c0c2378f13003e018407d8295818e0aa475742919e260a443018e4285230a8478783eb1e16116c78983ef1e120de41e888230efa0a4477f831501d6007c03080fb149e3c0c5038ef705e23c1c14e8295018d0c560758f1300c203eca0582571e023c0c993829906290a46198892707d63c2c22d8f1305423c3c1f78f0906f20f4441280eb00be007c13e8efb01f64e84780829107963a143d48c93062e3c0a1e5cf1328ee51c470c435984ba3bf2198c3eb1e16116c78982a11e1e0fbc784837907a24a5402f8673003e09f477d8061000e03ec3128331008e085c01885d70c421abc3978ef724c65da493281c11e063c047838c931c9d0cc633983eb066218921abc28b25310cc678982a11e1e)))) (q (q (ReplayFast.packedGroup 6 0x3f9c7f14cf18ac61574678506788d65cf280cc4bd022516f62de80769f87021ca3e4f6580fa4a92051c44b01b6028c96f4ec9aaf6365a3dfc70d266519268dd91c329b911268d1914d0c924682190c061008a5e82139c5612a35052625784bd024d00567e180150666419c0a482732065052600a833320ce3f0c0a4810b05d609ce13981ab1ec9052600a833320ce3f0c0d281ab21623d940ea80e1040e05242868150802b00548aa844906424d8494d90f104b63b2200ac44901060c8496d82eb20661efc37c801526b245dc4f487692e1e1daa224c3210892455407682bd25e20aea224cf651f860c840d5906703a61124764826123151126073818704010c867e190b1064206b47b24321a5363b2413990f10642038c12d9154864309cc17582d30df240cc858929b031a3f0c80c8155013248d40d2906706020774a4491770ed6013a139c04d012a03848588fc304e6406419981a520cd09ce7e180df1d9200d422480f7064202c405780c901c201bc858878d038206943d5813520ce0bb40ce802b048a0d7c890827322ed371603f8285253137066e28dc0a49f0bcc994974ca487125436b844301c648d291fc55f0736543c35752398df21bf431152358886510421f522b96c219bc58e5227ac522d8290ec66f05b52166254819710b148362359416a41719b445551ed8e56161c3b551e5881615ca8efc66b1e3d47760f99710a39b065c82c51b38e0a19ac46751af867e454c89f519ba47644fa8ccd059276244fa451c705114522663fc8855066e1bc444c519783be067a7efc4a50e923f7a8c9c66b111d1fde19f87f720b145fe5cc866f171d4526347953aa26b0ecc9a6512d8e1a18dc39b5117868a43ca885c25d25c527ae2b489eaa21311ac20850a983e20dba42ec85d10b61ffc46e90a8a20f0d9414e94fca1e70dbc96c92d0a1df1bf437d90e9828a044a86fc55718093c0e2b08197094a0d4e915976a854f0d4c1538f0293af02dcb3f89d6a1bb464c98f49d78e6249f44eb50d18aba5462865c33f258d42a6b7196dca147157462550999b8e0ad4662506383f24f8a82cc33f2ed5415e2c994670e521dac3098fe8a0ab07e4b4d4fa59f4a5cd47fc5053a0a6428c36090caa0a71b1435f90a8a09f1bf413e5029860248740ce502183f2212a63fc56118fd401e54f8667154540161f9844691c3125436b46138e6212d42c997d328ce1dac470835b06ba151c235833307265004329819d20b600ac30985df2fce1ac27fbd4b31945185e30b831e9fcb3f94557866715793fa60ee88c09fcb19ac3328aac852729a43358a6e851f0a4c147910494bf297c65181f115453dc655281f914c13d4ea478da29e9350042a34e1fad12081a4f5c34511a5238625a859328ce1ca43b594fb086b0774180442b91c227aa214c6912fa51096212842b086a3dc2210c6f90dfe5c92021c669008610a42108e1f1ea609447a4459b8b364ada753c10b1d4d236e37e86f90dfe4e7490688db0c453f6e1a8875c9d4b1c443858bcc9b1b56046c64e938cde3a92077c0ef1d2525a62a989689c9707947254fd78e2a553a4c2c5531309101e20397e09f6301fcbc8484f909e1fd241ec55d10793eae12a938a85e7114c17943e9883a0fa27c9c44d22cd22561888894851b0224146429583aa0a527c7c5d521d13e3606a97929f13032c8f64f858e5a5d626b1c7351ac53e0e39497c09e4b01ec7924f7980524d52299c7490a653dd616795f69ebb1d0ca8b4f4b80c25c7a79ec8f12cf13cde38394e29e671c1c9e5401180be0042798c2d72d193c9e33395fc9e47199ca934f158cde548a6fec7031bf93c4e33393c89e2319bcaff484f909e589a6b1c70b1ac53c3e2a993a88127024ca554f0d81c21eb21acc54306b13c2e02892429e13071cbbd4f078a861f72782c2a50cae0a02781c6f728d53c060e8875727653bfe245869907b254c277ec48f076610fa77dc2a70495297e0f981f914bd3be62ad839b213121ae43592529a5f18f4697433b9c8a0cea4d8c1f9136125ae2ad896a9def171417e862d29ae1aba779c33f1d8d3bbe3f982f69ddb15b4ac68ee9a1de5c2a76fc7051dbb0ad4acf4edba5565daa76cc71b21b53b4e123939f2bd93b4696991be9d9f165c9c14ecb8e425304a128995055251e21abc1d906ad3ac62e694250c420aa47584ec7858e3cea75ec7071fbd3ad62ab81972bd13ace96b87369d6311c43594eaf8cf222a2756c1f12d353a962af955489d31c1c2744ea382325cca750c703293d3a6e40896469d331714b084e9388ca04ba3c3c56102321e1c89c4e8f83e246fc96c969a9d1344d4a434e85895e55b49bb4e7f832e362a6e2cdc51b7e19fc6e14dc58cee19e46de4dc19b82371c33a8dc4811f023c76147d98fb20522738c667160939ae0e281c31dc139a6036854a9ccf1a842b94e5f8e560c6cbd2831e9cbb12642934e5b876617da728c40b28a612f4093805300964fb2726c6610cb60a9435a4e49af7e1b5a722c07f2571390e31a961284fb0c7418f82a704f93906845900302b23a7271dc2a7049937fe0cb81f1067e493c6ff976a9c5b0ad48ab485987f221643254e27832e5daa712c2cf2d5938863a482c7114d38662c98e17896a4032706c8812c21374e226847c9ba3170c37193c30cb935ae11c86fb2975058602d805902c1) (q (ReplayFast.packedGroup 6 0x847da532580425e3a991c0212e254a3e010928e9eff00847bf531b80425c3a98ac0212d713dd60108f74a6270084b6d4e2580423892987c0212d0512160108484a6170084b3f5305804253827fac0211fe94bf601093e4a5f700849934f7980423de2979c02126dd4b6601093848fc300843f04eeb80423baa8f9c02123e5475601091d4818f0084063449b8042126a018c021006146e601091b8a37b00848de52d785fa535c03252d383f2254a961c2b5258307c41ba52bf8bb657c2956c5671da14aa62c3900c8f87161c90c96510a95089e348840b0f8623ac11386f5248b0a8c3be4fed907e0b1c3f64f338d224d8c3b386f70dea1cac2a4914f2e8d39863488587139639849b186f70e565d1c8a792188bd3063ca3345e3860a3fb2011c0230bc617a479951f1a0b20cfc0d4836ea35b4e9437295bea28b157c1cd80630dc61b9443d942aa0cb3a4ca4c503f8456405e08a9032a02b065c8cc4f9badaa1b42791c2192e8d3b6e37c86fd05a21df48e797469373065c4b490172ed51e5e19f90d08c9b0cfcb8c45e7832e3b6a29ece210bce508a29dc7110e710fee1fd82a3044e3e6cbb843fba67a26e4ba3426bae9207ac36741ef80421a443679749275a399432d91f10dea1df20f5c0210e5650548f88766837312942a981191e460e740cb8e3d2e22211441f884903de07ac442922925561f3c29e853b03720fec2b2879704d61932789c4a31e253fc601596049f371bdcb58928926b53dce35382789ed30e6c9564ef9a556482a759c04b09b53a0e04d93e1009a04ca736c40b1c6a152a298c0211efa14c40184e618b0e1bec37a85470ca6272a70dc70106ab00841aa49cf83fe5c324e5c5870ecd271635794d705f926e62ed864e93571a849fb4999a48a16da326c727118a1d9c19e8673066a1bbc326498d848259224c1c101029525e6736814a92c3273c70d495b86f20e7a4a7c6e10dd65cca48ec6eb28c9242e2518ebc91f31994b4e48ef8ace3ad205ec23b0c6a5112056c4a509d10196318862880c30ad49774021804202f4056806500c20aec4a748ed930e421c7418251212923a64c681ad1331239e22683ce911b18cc446452d8dfe136a009c52d0025223638686650cea3aca2f2c5c510b10dce1a5888c85e346b41b9420b813e01ba104d5531f9102fe19e936280c719bc77c40238bca4e92010c0bf0042018c4768515017e008403188ed0a06008c05f806311f22474477870f0412242a031c0211216018c290891d0a3a14444d5870f041307e417840638042008c28e89b8804302fc011802111f2148403140bb8b8a40fa031c023123a242c01080bf11f202ec03180610416260c288818d06de272c08a940281770194031833d0632256c19f8978804302fc485806500c608244748021067a0c64a1d88e68043247405d806500c2008428488ef237e3dcc45a88bf108220442b0819d06da44e40d28e6104aa4142474c2090a422472104c90b03f208242d594290e120bc2104c5ab11d2082428892a905e1251619f836e85e3242c03280610416422c73b825525dd082647485ab121602fc05d80ad00ca018c030820911ce3fc48458e7723760bc445f881104aa0dca474c1f9121502fe0a980bf20ca3e6c4e24763867e023a05fc153017602b41008023121602fc05d806500c6018480a85030a2a24740fd8ff1128a272c09884df12b623a418c94290ec6169a4a2c063123a07ec7f88061202a01947208961128a0c64a14833d0e123da24a2d2a9246222f4436894509be494a4b0c2f11f91008e8a2802291fb0ad48a84023921602f405d80ad00ca018c030943106ce147c287891d0046258429288fd041207ec720808f05e23fc295cc6650cea1b1a95bc557119d4ad647586fb20194ace25783b109b54ac6290832ca55b1c14a6252a98e1e1c444a252a78aba1ce2952d29f2a41138637e86f90dfe189ca0984e0a53f196c33082a52ef110861518420a08f0ef4823518d8ba6085c2fc50db86ba5e6a7d1c33f21b64eac8964889884622e2003d18d23021164003408d91125932003d181216a462c80e80071d9901e603c808c9e833d040d581a71f453d0600181a51e813c8604294a280f301e40d681a51e414a767b381ad21694a5e64c8ca50ace323a948c5f7046526fe216803d06f209bcbe583a08b7b16f413749ad935a002c4df494982062522944c53f08d25ac2051c5af014538b631f8e2ca50b065c96146db8cee1b6a7afd0a71ebe069c830528188b60f4a93ed75b258d3a9615a8b7299771c143838d3298eb1c3c752498594c2321465d8c9918ea04641fc8984a4a346e426d50e1a1c25bea8e1c3f1008e494493e91c3042e011c0309471048e04fc11980b71f6a17da93ed25124fa51c410b96a507e2011c11983252de217da93ec3f1008e470a93dc72f24c149beb529265acf65052930c2cf260949662548c7ca0631c047bec4bd097600c278ecbf919820cfc633439187223df24c7cf1b131e3c742169030a4a3011c40d80b1272e0fc48e1d3eb2689468e171831ca3431da42d451558ac233462b18cd0a29b32bc31e8cc0a1e30e141d9974b082542c622886c308fd41160b381012522052a7f9c4d723dd1c962aa85c90cea1c927f3c0c308213f8e3a1874918d506fe0df81c70382073482241bf9fc606fc0e48ff29fc7) (ReplayFast.packedGroup 6 0xb9418f40efa70a317c248872f003e01c416793f902821e7c34a9521093a0fb426d84ad0df65c8424c8473067a1c0c1f383f30c4259cc07781bb060638c45428d87015223241604d878c7a55c26bcc4d70e01317e9c293f902825b1c36b479f8e5e12bca2a8fa1182e136c0ee85d507625a7ca40469989aa1c020a0c72f00e20b3c62f8c170d324e140a0934f0762111c95d83f5240e1e7c4589042828301c462f8503270a1a6428a93f90dae1cbc03882cf182e4e1434a95211b0e4f1c1569231117e20440a095be98bf4e1403885030d320b3c6bc94552d96317cbdd4d7980e24e149fc85030d32145462f85d51b0e01c42eb93c7270a1c0c9d38419269e48c445a88bf102235e4156814124f935e636b93849a571a3c3674699a70a4fe416780710e5e12642488d790ce61a3c2818d2b0d32305e25787008d334f1c6c395210d324f1cadf95f9182e0d14abe4d2b80e20fb400f86fb0bb234aa6bcc0710e5e007ca49824107ce0fb431086fb1a57175c4e0d39509b51a666bc90e0828355bc60b92e32af901c69c2801f00e214440a089c103ca1a6434b835b1197122c3674699938207946958699119534ae4e081e51a5654b49d34d2baa52169a4e0c325059e1cbc3fa92610636078c46586992a59232e29085a682cf0c94465892082834e14038851127f24f1c0a0833d02ce148491888b5108234ac4e0952d0ce657e49e281e705821564a4291ab022a0e5c4908f85a3860fd2695d38500e24fe40b386cf0d364f0a0b3d38500e214440a0833d27f24f1c24c8491093a059ca9686732bf21a3c6954167864a0b3c397801f063e06eca494141864a0b3c397801f24c20c6c0a08243091627047c291c302ce24824e0c9c12a593e1609f82cf003e0fd417f816b1241122e245849d018d34beb9588d69197470c0c645958e5e5a9a0f3c63d1a6901c69c281e71a5e1cd429382cf119601c42ca83db0e5e18842738e868b2b1654465938518bf185436745959196090c0388d2f0e5e4e1400f8491093a031c86d85950d2a4f2a465c0711a5e4e1400f88cb18be09d49f286971f09317e1678c5ea7cb09d40f293d986b6031a62fc72f0fea317c19148cba70a0f6c31288cb0d2e1a6c27796ed2f7501c6697873500e2149a695cd2b21c1183682188b10c194f563d384bea1c33194187d5212b7d01c69c2807103cf122c0a3c6990d9d01c61ed8071270a1cbc18781470c2a007c12093f91a5e1a3c87093f12c16079c9ea93cb98ca1c0c9e588b51fb25d6c31e89fea7ab0ed422092bb07e94f2e664927daa4221ba0f3c071270a1cbc1ed830f028e18549fc8d2f0d1e5a5c27593f118ca19cc2488cc903ce413419e95210e0657e493e93c883cf01c4121801f270a1274063872f07b60c3c0a386151a5e5a5c27593f129720c0c0f353a98c7a2d8a0a3c3db0486007ca8386fb028e031c7c2c49d0d9d0c3e37f830f09fd01c69c28d2f07b652e49fc872f003e18347c286252ce61a6c37d932d028e031c24e807107ea01541da84132a42151c10295672a865d6c4c34d2f9a5e15949c293cb0d2e19cc28493db275134be9c284990b824e1428493cb0d364894347869711c234ba9e9c4bb097a104c0b2854aa79b00747bc53c78e164f1a697cc651a5e3f648df93c4a79754a49c253a9a7524f129e4c63d19654ea631e93a8a78f1c3c9e2c63d1ab54f0e19282cf0e5e0c6c18f81e106c94e560929394a77f169c9dec1df0a994d5637d859f0b4e078c0ef935529b54ece2b68b36a7630d9419153af91c23dbcaa24d2faa4234ba7cac8e101c6100a697c7350e0622d47ca92052fca34ba9d5cf0b09b54ea655987871a694e9e34c83d90c494e7608c861aa70b18f49c240238ac2008a9cdc471053e031a011c4a300454e660ff812e874b0e9421f5395823e00c2274c4a309d14a162ab9284a7231bec3114cb98e5e0a7414f8cb8a71f0b5cb7c538d848259ca3acc5590ada44e4420875892ef19b44bb48319efa20c29c4c743276936ce3a187451b654e1631f8b5e98a31d146284f319e625aba9c1d30b21c14dfe7c7937d91625ec29bac1f925594dcea9996468207040c093489986a25c1c2b481971132235a911d50d115914f6252853c9e7704c4163835124463cea9b6c35123824aac9b688a0a6df04c4ba152238fe2488c3fc936d8aca4d9cbb5412d8ad204b29b5ce890fee15949b3c18f28a94d960cb855726c937461348dd0a6cb22ac95588ac8d471a8ca0c84670ae548862b39220a6bf0fe49cd535b8d221b3a8fdc1fb29d10fee3be83fb0ecd46a60cb959490fb46a43b4487390e621f48fd4edd83e23b728a9d1531de547260cb91c8a6b3048c490535582260efc01853498e02582c269843ea3c702c48f147918eda075c3c853478e4e1a843b7524f83aa053a740c0b30186080270ec535249d25864b08e81083a10b470e53378b1e1daa99ac35b2e3548ee19f81fb24763b1a997c0e3013149463399610804300849284fc380423f0a790c0211e4140c601090309efb00847be50e180424382785c0211e15275e01089d681df00840774e498042392216ac02105a9207e010881e88c30084230532d8042513a995c0212d2120c601088308d270084349400d8042003271bc0211c6d4ca60109756813b008404e412f804204ba501c02114054c9e01096929f6b))) (q (ReplayFast.packedGroup 6 0x55a2021c9d500865104ae69636808727548d6804305b5416e39585f5003e0b543808feb109e1dac769810d03c6052c17f96a69da74e5c19141eb803e1b3c0f586d0884b140c2124ccd8bea4e0a605c3b70bfd17ee31b85fa884b007c03884252966503c0a28e2505c650422fdc5fb16cd1096038801f1f0a0eec21281451f6a17e2212d4b3084a01c46f38509289e387c47a85952542302c19e8c1b07130e246fe4c1b8c6e5082605c01f091252cc21280711bce3e141dd83a926162336395887d29461da2212d4b3091201c400f90db1fd6122c36b8ed320b652ac03884891fd652cc00f90db09161b5c769826b1f06031c0718d0120b61b3c07482ad05aa17dc1fa86fb2802503ca3f947d0a1213cc173833d199a044c0c78c0b2b9a53041b6880b101a1fe442088b724622334373870d084a0cdc60d54c185b619a45824c0b9bfa20443ff836d181656fca5cc7490e8a3032605c6e70e1a0cdc605505b803e3fac86d848b0d9e0b5439585f90bfe511c37d814506461d941f1905aa96712243958071003e17341ed9669284a090497e8e25129952ae2fa8e24a9470aa419152a18c7e18dc65a45958c6e1652680c3b3088d16562ca8dbb0cd234027f5c35b0d3e50526afc55b25423f5a6a4c66d162d33961cb972c8d370fd4bb29601088202cc04a45fb8cca2d922cac6650cda33fa244c5950a2a17ec34d848919ca358c31f86371a72357c55b9231116a21048154ce58a121652244c63f00e21a6c2ca8995046208bca3284890b9a17dc39794cf059e007c8188397165a1a6cb278d491fd6508c264855f19c91226a1d84888bf714842ca44898e5e0f6c2fd945d284a1224ad154a185ce0082a4fc7350a4d502e2e8940aa08f17dca1e9046857f02bc15f543d8dea1bf437d827d0202052c06081e1287916562ca869b293318fc31b8b66a91f0af44c9547d859e007c398947d064551fe167801f0e620c7ca3ec145281d500ea0185f6a8534c14a1483f4a4f70fd405993809f0b17fc0384e1f8c7e18dc69c85591b31165603897290e6a01c434d947d0bf6149c03894870b9a1cbc2ca94370bf1165600f8071290e0eec1d4930b0d361cbc70f85951d630c949c791d48b2b1cbca1285cd0c460f646f3977f0b29387e39780710b9a521c1dd83a9003e0904018813f2cbe51fc70f927b03ae059a2fdc5cd0e5e007c1ed9425048217ec97e943b1d6252e22fdcf850bf5521e9f58070a8ff265403846b384861acaa3ec0710a9f17342a74e1fa3aa04fc192811d24c2387c0c654779d02170234dc07128ee1a6ca9492f509324bc415d96810b9e379c00f8e251bce4bc415d80e3244a1704b1e82e905c65a642a189f8a8ef01c434d92f509324bc415d9225003e0b549f5872f132a17341dd822f20621424b1e85c08b1316242e053abadea007c2fb86fb0dea4eaaa37d7e505b54136b76904ca88b0fb4369543b8b9e59a234dc071003e1a6c1db941fae6e5bd437d85d313814ec6b6092f88d371cd4038869b283e4ec46f3801f0b9e38942934331a7420cc29d8c0710e6a1a6ca0f852700e21a6c398801f05aa5114118822f28ca0514a0f9435199a3194a378d9d08e64ec4061943aa8df18dca35d4211605519600f9442a88b1cd4038869b283e149c038869b288e57b40a285f90bfe0fb437a801f05aa4ec40619444a83f007c192944f046208bca0185f725fa04fc08e941ea89f0c942fc868b2805510e97e928b9f6a17da666d28b0c6e3332945d4430abe18dc6764d9d8e06513cadc928b1b39513e7ec9543117a5334ae553b1a5f2031412393b0a88f007c2ff95ed25f936766ce95bea88b17fc6f383ed25f150f62e982470279507ea4a941f23c650f2a21c6371a45510631b8d0ca87b5254b2e8318a877030493c967ca807007ca08813f1f691a6e39a8071132a1a6cb9494030a4d1a6e03885cd0d364fac1d489950e5e007c19291d5023a04fca4a965d24c11a6e397869b0486188aa1bc3e523865092a1ac3b3269a124447a94cf0462111ca15c09525b659baa14d765088150860f881f91541507e12391c323c60632a08c6fd2821506600f8fb51c6e17daa09d67b2a59504637a9408a81f47542e88e249feb17fc1d68ff4a817174c9ca5409863e502418e45a7ab8a169aa04d18d2d49081e05980c3040d500e2e6801f1c494f9e0a5831ca7cb486cb2f53378e560d7499b53cb894655729e3d3a51a1933362ac855b199909ae00f869104d54f1604d80f2a03719bc80d43f98cd20fe40cb960880e318f403893c38c6e2d6a9d3c63719554e16017801d04654d561f9818ca42315b4908527d8ac6332a62fc63d18bd31463a48c509ef318f47bc95712c6d492631b8aaa9ef318dc6aa4ec99d9235ba6d6d45508d21e7a62fc6371b59263631b8d8e8f3f12bca294147a3721c02077c0af2bf501c6038851d00e24e1407781470f3e007c092811f265a0b3c34b8f79131a4e523cfc2cf003e049408f932d0e5e1e7a0a3c0ef059e01c49c2801f028e317c3fa90e186ba0d6c2454c5f8e5e1e7c37d88c987da136a0a3c14701de01c49c2801f109e14542819248828f03bc16780710e5e4e143fa81470f3f305c3cf84ad0e011e7e28a859e828f007c167807101de17542eb85150bb24e143fa8503028e4d52077c2cf00e21cbc00f80ef024a047c99686988283) (q (ReplayFast.packedGroup 6 0x6525e2c70d1789367637e82d105a6361e97e85f6989f18f431b8c4e976b010c215862f09e10f8600a83e10c93126436b96c52a510b0639a82c087c30f8432480151a0255bc5da4d018922140c1d8934f18db111cbb2959c96cb18f49d3464987c219243e9d737076e1bec2ff8e3709b5192602180152b8218f49d386490922361c3e946498086192482d8f008fa7550c31b8c6c883f2d9458b43e1802a0f8420f87d32a3e2ed400a80432a865304324863716ca2eaa3e9cd011dfe23d220fc01508e61244a8f8bb52a3e3194aa18d9d298207e4ae543e198ca010c00a95c118be1f4c1f0841e8fa7319402184910c7a547ca9087d29dff0134a154e7f894a4722636cb651b9633fa5dac0432b8248c445a8c650e0656e4437498d8c7a26321d3c3b9074e4c3a212c6252a0a10923e9d5432b7e1c445f544258a8e1bdc9c8441fab7e3c044b243d78aba158c5d343678ac2158c66a41e78ac231b2038c5610aba2ed200ac071002a5ca40f385151b0d079e00f849107624d3c223929b07ea0f5c90384af211e0494987809510a2551a00ac07100861cd400f81e7299e3bfc42793eb132a1cb4a8f83a9045e1264a9492f508261094978867324f248941b38e570b8214842b28a09065a1f4c9ed82e9002a38c420f8a7283cf01c439a82c100e2007c248884f03ce0f849bc953c87c331fc32483e083cf15840f343e18ac239fa160c5610ac64812038c2c1299e007c42783e12b72010c0388c651e9331d4adf43e18582010c00f884f00e231d49f58397299e5ca41f086730e86010c38192312a8657e445a94c11e922dfa1f0c2c100864fac1f089949e93210443791ab2b993c06324830f2a8519268dd88bf10224dcc3244ee388ba3c02187cad50cce2b62160c01f109e0b0418749659ce22c022cac05100610c3e9d48ee31f0a2594a9084910da618f42ca42c1a7520ab493c82c11dc61c0c18785211f0a18f4580943923ae15949d79520861f010c7a442c1a4f2010c16091a70fe90b06160870b1dc60c3c36793798ce6010cafc8f498c7a10aa187c491061d0b0602193c9058207e49bc94e91e914de631e8c56a35b010c31e8ba887b30f642d051a3873631e25fbc7430e8a2fda5d2d625164d1cb62b08563174915fe396857e9a4315742b08d20a0b7010c2b0855d1cfe14545ec4f85808618f456a4f498c7a2faa771c63d1b6539fe021863d176d399ea9e869f11c2125491282bb2a8a5c347ca4c598e921d1462c4bc58e1e1c445e24e37823e4eaa244cb1709122d963348b648913122445a92310dc246b4ae4448990821c0c43784890e8a34da6b8c5550ab635c26e5c703246251bc45a41ff8dea07fa670c4b323a92a762c38a9c98c339fc6344a9d886a1daa34dc55719c116563398b6315da0d44afc44e18e921d146304489891246b2038c995045e4fac02a801f0b9a1cb40388701097238da244c6eb09910f8636892630d9e0f843124425a4c62a74122438983f65b5a038c01f09c20f74987404380e212240218c0b076e1cac00f82cf045e08c48dc87010ba2270216dc7490e8a2bba0ffc6fb0b0e3d244e541679d564de43b340f3875a17da03ac35d1b95010e244872b00e2007c16780752822059c03a8489266e0b3c212872b00e203cc0ff80430bea25e482d404380ea1224038816701e607fc2128231059e1cac2fb85950df60e242128075008627542fd82db2b7e1c3c3868b388b2b123c22b92bb0d350e26167872b24325b2c82d41ff845e0b3c395801f064a07fc2fa8e372d1650220ffc2311dc503ce03a804300e223d42ca8489084a513c0b387031f0a0e5c07989d505b6223c45b81eb237e5102079c72b0b0e272c1f6876b0b820d6c74086b080eb059c244872b00e2281403a8e670d424d344e583b3282d01d603884890e5610944ca9487286e059c99b801f266a126c02182bd140a031ca678231013603cc0f482cf230a207c16d85cd00ea25e41c4833d2b2e07fa1c4c2cf0e56468a0ffc38927f901d603a81ff278950462e78de7269a1c0411783a9076638dc40f8331021a0c8ca01d1cf1fe75d2c75d86a38d4a10420b3c07109121cac1678735084a059c3518ff30e0208c41179465021a416e17194089fe708c42fa85271dc70c94a0146a3884a1cd40388167289e149a0b3c2cf09121cac038801f230a059c7338de7269a1a8c1c8881f076610420b3c071059e461400f8ee302ce332440f89949d63597c093416780e20b3c2449185003e1cd42128995103e416c19e8231045e010c77195970e564faca3283a91fe60434a08838903d2149c00f81671d615046021801f084a01c416791851dc6565c4ca881f27fb2754a0888b527f95046381886ea7fb46fc57d505b80e20b3c2449185132a08c4117872b28ca04348d14ee3a99e01c269cc6371a713b4e086831c85b718fc8aa41eb8ac246b2021c42509121cac0388735003e213c0f5869d059e010c1178231282650640168eb105b6007c427872b03d61a74b008feb0ed63b4c82d81e327fa122c77197bca7070b3c171831a8087122400f807103d61a7442784250e6a513c02182dba1c21d9436b92d90b82149a021c01f00e217fc24481eb0bf223d4a009447109e174ca098397289e0b3c34e8feb04d61094395876b064609ec9f081e302124ff424597bd1cae536c02185610c6e) (ReplayFast.packedGroup 6 0x4ea639a832d040a42d40f893a783f228629cec735065a00549ce84990a2a4bd428492f124f25b54b6090ad244a395c85a8ecd02b2283a9cec015141e1cd41969391840a42d49bcc1f315fd4dce1d7930ea6671bdc3b5531184aa4542984d1bb117e204445987ef0e220cfcb97824f06d942868509058a4fb1574b4e5259a0b642d2929cacd1c7a2b428f8c1190ac2253c7cf51c9a43653ea8d6d3e5024d0bee3328b0684db19a457b40ffafae2c1a009d1bb11661fbc45a87f90e221c0c163905912ae09b471082fb01fe004a8a6d2a714b142c63348acaa15b40742938e5d029e3dec0ea85c0a07340bc49f940b207142860d294e8a0b753e4a4b8c9e877f1bfc1df4cb9853632e281ec0dd21613e8e3868fa28d1b1b8434641f7889e07da4e3c217138d0f7e06983de842b199410a4a9d8df22a727fbc1dd033d3a9e24a84468b371ca42cd40f38ba203ca65dc70319750c361868ea69f9312c4b19419180fa0642429c70510a520b63a4882c9f831574a76461b8db2186a731c4711cc53dd637d8f749f0b0344a1f468d8e961a32729c0d91ca500de0e2803683ef07140fb49c78036271a3bdc0810ef5085631b82149e4f157c7934f158abe3c5252fca5f0cce53e4a4b8ff69b5b1e7c20980c3204a36b2664c01513aa3324b4e4bc997925a7254ec6ff153a486279fc38700a60f120a3c727028d3ad61a5917a976b0dd41b681f1009d1fb62ae8bb489871c0c2e3933309861fb2488c9111909051e99681469a4b15746924c438aae310a6edc5570e712ece2b085571765372e37f9633077d36462ae8d909b77155c5e84d3d8aae325a69cc55715d133462ab8c3a98f715745694aa385a20efc9ca84db072e2a8a1dfc2d1272a0efc9874c5b86a23b1a623d64d0cee2c2a60dcf9f15992fce92c8c7a97bf161c8d2970c979300543a486e10dd61d146158ea314912eee2ae856319dd2af6381888f0e7221dc371870f0e2217b45e14aa3802a1cf445a887514fa0f5cab8957327de15745518775188d29f600a873d116a21d445b87032d3a214c62849ef98b618bc6294967953e327c7798c44923b1c0c9ce89108fa719dc7eb45fb8aba35322b7c55d153d138e1e384e28ad7158453b43478e4e40c20b0c57f2ba2575200ac63f002a05846ed801502c2306c48e87d31791058648e8161068e14742b54347923a1f4c5e487030bf615bc3a28015123a0d1c2ae9310923b14840b043478c6e36620b0c1610fa60d1a2b7c0150c6e36ea1a3c015068e4ffc0b085fb123a259c69c8561023224442b7923092cf24741a38161299e00549ff92311b9622d469e8509108240ac59d491d82c217ec00a8043157a29f479f87450ac23cdc7c28a8c868f05842fd801500860d1c5ef8bbb17e628dc3a281191f8117ee00a85fb299e565a1a3c711002a33441a38d391e7e46ec08c95bf0adf247445a43478e2200546688161299e0d1c8dd8dcb2b7e22d469e86eb1082259a1a3c711002a372c55e4161802a376c2b787450e221cd40b0851513de15748dd914d2b7e22f445f85030c7a19a44368811068e18f46ab4bd38aae2f4a6d7ccaf0c5e32d26a3c4a90aea3ad21a4c02d0825058600a816127fe1cd48a68d470ac215bc3a280152b7e48c47f288bd023207c43db816304c24bba0b0c01500861cd43818cd1040a0cb46d489ef229a376c2b781f923761c443a28fc925de22d445e95bf05120d2429387c92fca1edc4368fe507b6231c0b092530b6e42b422c94b4979318fc6d7804317923e16aea857f1ef30aa48c682449793010c00a8bc91b5e533c00a8dcb16d936be31f856b99a200546ed87110ade1d142b595be9a8f18f469849ef8c7a364a2b7c0150c7a36ba2b5c0152b250d1e4f689ef1b26351c0fc970b06de0dd42b7856b068e0acc98c469b8ac61a6a79fc637156d3ce61cb975c9c3f15842b18cc78aae331a668c0152a3e387c66894cf0c723482795c5610aba348a667c5610ac6333a764c55d17b138de2b18ba89837010c60d4ddb808618f45f34d479e56364a4b5c1f912d533462b0855d1a4d31667d48f3f10012f2638787111791306e31b8bec976b2f7c65291f1189127c62b0927d0c7233424c6c043177618e45db47e98762111a2cecd471d9113c62ce93088913544c6c8441f976a57e21f0c4f113e107ae3178a86802b07ac28a87d3002a2d940f58d012a42010c39a83e1065a081460d8ddb0a063de21f0c51d03d718dc02183e1091214244c692f52ba6126400a8e370a424bc4912970d13aa1cd419697e72f6a107c4cf8231045e519401693812c060e5c3f481eb2ad11fa60218c5889ff0f8c27f44899e720f844c697e7002a010c39a85270fd202bc24e97bd01d21cd429387292a3e010c46084ed09120fd23f4c01f0e521fa488886d70da206ec1f683e7214217dc37d84fe9e7300544c697e72a3e010c2888c59978a18dc62c841f2b7d12261cb8637091104ae79c95a1025640f23f4d79b1efe1fa22aad5611996155468c4f01975656fa77fc56124f9399e5e295be97571b94388870d2b923bfc5d5498d87c200544c68e672a42313c1608f009c6f007c36b92f124f2395a4c6c015131a157471b9521189e3c063a480432b7e1b94388870d2b9246b477fd55d17c938de97682ad002a26340218c4f16ca38dca75830e9c6f2d94627898d0e06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31549b28be893a733c439c407980f2019a474cfa502b605647c0466391d2198a4e8c9d113a63f52758c5cd287939562f181129b4b5cd472a407980f209440954d71ad960c626b7d4572085353e6bf85751ab13516abf8a2116962b745798b5723522cf21cac6f70729349669286050c0e460a692d11d0c06449a68cd18b22fa10b47b34ce1a8ae331a004c0090cb90a961528278998f197432f808906a932160298eb0952f2f1439c4a7b94f62ab454b8f1114d931f6016801d024d023604689b498f700d4019800298df034c0fe4401845e08c4a5043d588020f52623cd1302622ef260dcc5517d23c0c6bf43d59a9e36942ba83d48803585c20083d497e704645dac62d1757171491f45519ae2338c2a88cec95b35f946634aa38ac62c32522c5630aae2c42509c5630aae31ba4f2c5631831272e99b872b0b0e272c734846b08261f0c016819c939f1cac4e549578aae31f24a2c5610aae3462488d337140a4cd424289cf018d240e0cb8c96861f461c996932681ff1cac3b5401381fe2b640098521061d2406154876891ff158c5c74887aeca10fa3f6c557179d0c3e18780ff00261474038430f81fe005400987ed061e0df420d87450e7a5a7445e88bf0cca21b44088acd159223fc4808ad303f25c2cb6b837506de113c0e880dd055e4c62187c0ff0e8a0054187969c8fdb03fc1eb801501fe1d14858969c8d6f2eac39c452d8a5a0baa07fc0130a4203fa321c5611a4903fe07f864316a61c4400a8737117e20443f68aee86fb24fc091837c8c8703fc582456b8e6e14f645a88b710ea214a1d6c1a920b10826420853c81ff004c1d6850d00260eb428382090e2203fc00a8737117e204445a8745110e15ac3328f9e8ad72bc43f68b5484131c4407f80150e6e22fc40888b3238222d43fc83ad0e8a004c2b585070a1a221c10489e52f8607e45ac8aeb0c863e7a104c7110e6e22cc3f787290d6e0824575913f16a108263888737117a21b41044887964a2b943f6c1f9128915ae07f83ad0e8a1c4400980150a1a141c3f687390cce15aa3f6c7110e6e22d43fc88868c87190c8db420983f20824b8546438c865372322d5970e710eb61d6852100250eb61d6871101fe005439b88b50ff21fb448188870e221cdc45a87450e725f5c488864503f253a4bf38af08c8b2cd457584a30c89244657294eb1649240e38880150e6e22d43fc87450ad6199c29d8887afc620be82c81a929d1191638887030c890d1e2e683468fdb0eb407f87450e220054a8f87390e22005439b88b50e0619a4ae68b0f15c6128c322c9570c8a38823e4d14f0ed91dd63348ae28ca30ef41178231004117a6289882e8ad72d3ca758aec8987155c6b740ff8026148407f4481ac8a2fca1bec3bd20723f2467084da81ff0df41d6848118fe1c4407f448198fe1c4400a87370e8a1ce445d8883002a09b4a678e5b2a762c0c2e19250875b1474009437d8e8a1c4400980150e061cdc45a851d18fe55d443741b59f2a47ca079c0f323aa3fd20d8c4af2ac651520d7c5571a89004e0098ad90026287400981af03620cfc57741b1802a187a0d7c013160901061d696948027004c5058013002a010439e88bf102206bc9618ada835f00540098041035e1cf445a88410f921d1438181f10c3e5f9456581b10ea20df456689e902321e1c0da92530bd22b3a1bec903077a40e4118822f00425bd49ca41b18e7a22d4b4e8c1b0aae0ef481c90ad15a106be00a830f0e8a5a7439e88b510ea1c0c63d8ad51836187cbf2855727de2b2c56883971d4e12bc84789e924d2409490c40419592004e3a28735065a005438187110e6e22fc45b88110902004c15e8a0f143e199444782b506ea06a40d881af20ba3d647db92692049004e2408735065a010400982bd1c59004e02086650026005438887371176220c45a837d2fae079c72194cf23e2320a1bec735065a14549c840418082120400a877515e1010624080150e221d1417d927d194a14544884013890200543888737116e1d14381801300820df47f2856b111d0df600a87110e6e22fc40884c3258600541be44c38e221d146408caf0ac25f521bec77518a5004e00a87110e6e22d43a286670082004c7cf8a128027010400a87110e6e199c3f68481117e20441be80132fae0ad4a368bb506ea0db423981e9067e5c34bee40138cce1d1429d8013058e2bc21bec0410e220df4beb856115f10df602080150e221cdc45a87ed09022104642902b0a12323a020c5150fd9004e3888737116a21d49f787030e8a171c453837d136a0104443865111661fbc2618c2d1de6004a3f6c481002a1c4439b88b510ea22dc3a287030fda3f945518a45136a15bc4474a458a764c242ae8a4495471d148a647ed8e6a00541968481040a2a8c92c87110e6e199c45f88110e8a4b0c3888737117e204445a87f90fda14ea551c735002a0cb41029259002a120438887450cce4e745518c7f245d2a8e00a84810e221cdc45d88830e8a199c45a939d1c86005443a93ef072e199c44387450e0621bcab997db0a2612bc203908f15464e54a2983f7188e560c581539da4fa3292856c2e9211d120639a832d0d7200543888737116a1c0c9ce93a90b56126428a92f50a12462c97892792daa5b0485692250576395c85a80c901c63b347b381591f121e5441d97e50901) (ReplayFast.packedGroup 6 0x1d2c3a68521131a3e2c61649ef9eb2547c437453d8e6e102c9d1853d04560e5c90993ed2526006c0258c4d1fa11c2600987091c32559c75189ee97cb2bb43358af093df27bc5f695bf22fe54345a794eb15a927be4f7969d22fe54345764709978a1c243819231116a2154038956710de45fca868b4f15da53ac5e8973b178501c63fc80130e0601c4437917f2a1a2bb456a882fa0b250ac8db4071afc631fc41780708e131d244f78e00835f2f140d78be50e12326469e49efa8c627ba5e7c33f17b12a4e622970b181106be5e2923111661fbc45a9507035e5f6c64795bf0e8e30120d7cbc520ca1c0c61c855d256e06bc5498ef3179d326691888b50ff2326457687a3216207c4a748ad4993333444178dba991f2f14381874929962e7c64c8cb51b5e323c16384a90b8a3722832d5bf1d471d1c3a48ae887f71a44394842907f535f63a48f00984f3c043378ae2970b1a441fd498d970a3d6457687491dfe26325c2c0131cda35f45238b85184e30ec388873a9afb53fc4a28749131a42c475193ff1af93a8e858947d15aa37fc5a1498dab7e1c444c68a3102322eda616cf5923f64aa43a486e10dd648c445a88411d4630b49b984ca9d472b9431c90651d4628fa954d4cb2a1d47ee0f389f10e5a1cf445a87f9105e15842b18c129cdb161c9548e6d26653e2e8fd93ff2a321d243759231185a4dcc7c55519a3f6543e9ff95bea3f7004c31c94cb0e7a1d1c3a486e10dd614f41cb8ae50c72123c9098ea314852f96858917f15da2d3c8fd8ad48e13004c57687492b7e1c2438687112a1e2f92a83d0b122fe19ac89581fb2a0d543e350943e983b30746248c2d13de018aa86c66b29fa541e57894e915b52fb6386871117ca1b84386871129962fb24c6c7350dc21b944c654ffa9fe320408c8a5aa9ff45fc6408c9714b6186c39d54fd83f244aaa7cc55d143142c68588a1e931b5a74adf8ebd0e2226328bfcb0718d719ac580493bab62576c510893b22fe2b7249dcb8b18d624eaa20cc55183e19bca204f3b9e762cf28bfc1f106de1fdc405880d032e3e7c3f98b2f1d8e14049b58d4aa15320448544db98ea236e24edc2ad2b2126068bf978b181219bc5ff496f92de26044ed54ed95e6288491d8b3ca9c72ac45f48c5524763562a70c68f29b31754ae7542b84d2063c6b54db9ab7e19bc90e94cd0c3e28426d5ccbb0026489caed8db119f634cc6d58be91b7250ac33f855f0e364ed2a6bccfb156236e4658942b0e861962a6ac9fd0cde5334b238acaa99b19bc57b54c586aa305aa60d3c514c552d624887e8a96719bc5894ee7ad3658fc40586730ff23b9cba554a396ee528c3828b60a9570d141a58b88a947277c6d28fe316d221bc46b938716e5528677088a90aca19cc95a87810cf24552a4bc5650ce64ad2a43c39b29b21abaa3fd47f0e7151f6a3e8b26a8ff19ac5ba547d823242c2a37c0530096115aa36c55f2ab9341e1398d06a89f014c1fa54479b6236d45588d331ab219942745441949a304432c8c1ea87f175432e88b10c45263e94d83f108ad25864e8896102ae263aa1ec97f0fca5d744ef54399fa6409c0aa90b8a85732c45f4834b1b714bfe2ea88b11d0e197286fc55721be3274621833f17ad437e97f834b06a2437a97fd2ff172926e66338bf9158635044dc8d88a8332ac46998d7f18aa5c746585373985a04645254e399ada2b140988bfc9b4b2dcc3358b6091d323a46d28e38a47f5b4c3684c4d8dfa0baa05dc8a5017631328f8c68f20865b34368512b8cd62d5285ed23f23e142c63358a1a87870f0c9b94eefa6da2ffa5bdcb7b06a20d2c5ff4b7b96f60d145c74c6bace231aa626c8a31b791816302860322550e562eb83950c411f467b6919d085a4642262c8a5217a4e9443c84c48bb7176c3e890b092df3134654833f17c51ad605880b30d691f963f2896e98071c5c3ad8eef11b11f963f2835116fe300aa08c7432bb9502e593866f161926364c68bbca81334a46a0847719a54ff66a086771a854fbe2b0897ea79715842ab8d1e92af15844ab4b918a762faa4bfc97f17220d141a58b7c9acb1bd49844d079a7e341c9e58d64a0db1d0c79ac74915e9244e79a8912913327f43378ae315962c4c44c8b109fa31984152865a9ed71f5c2cf906d1fa206ac7b54d7d9afa4f9639d8d30a7b737e4adf53c98e0a1c1c53b53c583e607c4653462d8c5a2b0a9d7c66d0cd633ea9d5c0b101294ea655381f914c50a4e149866d0cde2aba66fc55d19bd4e7660f8bad19ce37fc63b53918e0a53fa984d6850cb54ba60169140a58726d499f8dbca4a71a943b65251881e1e7a60dcc1b1a6531063a38749188148fe3358a1b15da2c9c5a191dd169d47c650f8af1165a2d548ee8b48a3531d1c3a48c3a987f1d1c3a48c3ea307370ca808db49f4b3e9439c516ba5d236028a6c2790011450620797dea20335045618d892e22319a53ac56114e9192eb2695890c9542c62048660a15b564c82ed70306a93fd638287071a613f56ae18548815b2ae469d80ad1b052eae6848db51b7e2eac6a04fb7873635027d2cd212c46190a7cacecd216a056480e4f818e92315a7accf590cda19ac58a4f5996be19bc58d4f039e0636e26c6cd411b12319c56191dd1b451f5eac087d71b1a159c6b64f11a2d645041279100905b1c144164f039afe)) (q (ReplayFast.packedGroup 6 0x25c4457884714c625c49e58a38918b281439388c49fd312bc95985132b064e526e5c48f17bd23162c387c31fd223126a5d12b169d2f3e5e78c449a7f51cc333949a9a7b158469f4c478aba2d5a54dcd4b02622a6a53fcc4714fd1f76913888f230621dc9618b6080eb1cac03a479198fa250c69e424d849a490a0c9c2d10326372a126c7dd08325514062869d0f21064e12681929a2731040c2888f1a2622ba60dcd7f1ab2306c2b38d94939b3104452875310f21ffc88049bb939a242c4dd4d699aba17f2011ccbb1b4a229443c91cd165e2d8492b8dbf1ad22fe489d8719058e008a92bd33f16d1473662e8c55267e319a7efccbb1b4a223c4218b2f16ae521459e4d139086216c8e68d131fbe352ca428d769a27344c68f973b1a5147366178c35290a312a880ce27220258e46585101a202482a713cc671e3a2fe47138d88a2034cfc8804c1b9962495c60d510198aa2fa48e68d7e9587330456181f1220138ee65d8da518824f2c6c69419015a58744474a6394c638ea98fc4190fba51da1e0c6fd261e0f042fe52bd997a318c6c28d3f2e3a2afa922cfe7248a1ec2954ce8125513fb66d28cbb18824f2ca0c8a39174232dc6088c872c8a298c71d871b0b8a3fb295cc5151fdd4aa646886b10f21298e5318119190d32063838c809e2b514c20995d9018640942a440bb8e0a02ea4ecc6e913b1341e4b88d07163a3c5459747b18d221ec43be529f981207e46224ef798ba30d460f8c5518ce3bdc61752599ac234ec17e8d02a41731746c191cd17dd3ede7db8d088bcf310467d8cb118aa36d45f48d7f24ae179c905525798aa0cfc5f44901840e2402602c7470e923012928ccc1196232dc63b8c911dee321a90fcdad281a1e7a7f7d21f1611388e395831d1c461daa7abca212b62561c4ea8b0903e23fbc382925093e704546ff46a5a53e197429686a5282d27663a387490dd646a460a94871845269e7ac8c412c763d5c65d94191ed22cbc9ce88af2aca0e6ca63482d91f625ec4cb89a713e627642b181f110591a8e66386a30cc13da65388ab91ed229fa8e4c4b92391494e25a859328ce514c81281dd28021f8a0c9c16f250625ec0c9895ca34b28244604e3b992244e46434901a3d64692392cac314e22ae45478a9b154e2afc25485670e4909361268e3b1201494659e8b4b29e62d5a90fcadd29da2d5a8fdc74921a147de73083491cba5c321a4c5871d024f4c3e18547069205928e5cb2f023237fa8dbc5bb2349216633a8858a0cb0814382905b1bbd40fe37b9218a02f32f463b8c912982329c9af8c9a9fdf33ec6bf8d591b624d7c6ca49718e921d14631446fab622dbc237897116ad3f9e8e891f70ed139d66ca8d9f1a52571c7934c599cea32c22c5cc591f52162c061931e9f4b298c6088c9b190e47746534f9998960cfc5f04a39947236ea5dacb1d16d22cbc5da8b6097e7288458e8b2f17e62d826ddcdbb258d3e2e23793ba9ee709e48e780c1018a1a9c7b94a3994723bca7b9d1a10edd28e60f88a389eaf3c744dc4ef3a58e2bcc19f8adc9bff2c245798a2115ba37fc5a54e75a9c63652732ca63196e31dc5f98c869a6f007437a8d371c5e399432e8a4d0ed938be00e801b0d4e1a9413c84110cc113e625c84f9257a1daa6e4c19f03ba077c3b547c98f921522526d1cf05460d7c0178fe69473293419f8a389b7707c4510440d881a1a9432d47b18f621d9a6d7ce2f1f3239d40ab8fee91f30b6ca7c8a1f11f2287256cc7030e721cdc667856115b222d26b2ca452d3935761c3921e9a6f1d84327865a97771044bb992529237010c2f788b50e6e4fd4370870f278d1546b4e869b1776246c2a84cff8e6e22d442088752c4644ec6ae8cff05fa34da6aace5d07e91b96a90951f1f4a1b8c387870d2722355230dc703115e1ce43e688470dca1c3430d4d3d8bbe52f2691cee50279346e4fe8b6299a31a446688b850daa1bd4b669746890f1a4424a84871a1a5d1c37a877d2f5a1d9a686d15f239e0304671c5a126c533465c288931ac932d692893949907101c2ef93f098a70d546298701005e47ba403c8071155314e1aa8031281a196c7b9866089af0eac2ef80310e02135cb8143ab875650340a14c2b840a56ac92c4c1d8a2653122aacc25183a472c2aa4c25ab5646a4b4e4c1daad2154c2af8ce2980f170c7e8498d931a1cf25ffd2b924ae3d5a307c5c50c1d246e38696228c37559c2658d1b190630a448d8d228bdf010c381887510de1ba43a4874518a217bc615822b202e253a29ec0430e0614f49fa87370dc61b84387888f1aaa343443b85ef207e186a29ec0430e0622d443787490dc225ac29e8aec92d71c0c45a886f0e92010c609896b180e2ffc60491451801304e3708749183a314a4b5c703116a21bc3a488bd10da010c1678c13129e0454175822b215e30644b58c44982730944b58c12993315846404c8f8ac22b9261cc66b032e2d224c6c98d185b15842ab8b2297db1cf43818f591c3e263645b8ea3111d200e8f693370b0e273c1ad88031cd11d36616898c875b14e4ac784a51a15082600987030e9a30e473683ad0ea245fc5f28bed246222d43fc8209189b2b545d9d059032e2d0a104c66b165a2d241048ada875b004c61c8e6d189a5f745d98957237653a445a87f9075931365f695be98733d648fd8f008e9b) (q (ReplayFast.packedGroup 6 0x1cdc45f8811160e198e60d8b54881b35243368acb15c63e8c57b420982ca0824290840d0cc621941138013244e25c428e8cbb0f2d33869138b5703f2377c0ca48658cc60594290851d1976219463fc013244e25c43cbcadd15e62c243cb8b5690cb05941048521081a261c4328ba105c63ccc1ac86911826062c03c4c13a65e51a436a4ba184925da41119746817f5c2c0fc8565017e0dba432c69110ca478c91293630d121b524c3c691267a196c37a92448cc71034bf3866290ff0ccc2a6854b0b325db2331c40d10fe210c58486632a1617441c2942690e31a24724466382ca0824290840d10fe21c44218662909708c411790192885198e4b895b10312062c0bb97b5109608bc11895350cc60ab4b6a881f2886044c0c78ba103f20dd44058f9f165d212e4b885f90df6536c2a3818f0aca2e840fc884b130e377a438c5212dce06240c582e31bce06c40c7950b16122e840fc84af1f425f7c2b2802b04925c2c3d994df10e12e865f08d9b2332312a43fc01310871a442e7974b1256457caf68278881b05941048521057a10346d48071002656cc5848b6112e2304c8478397188e02ea038c8431b520af4205807110fe06146098cb1190e2e8465b8c911822330425182c70e361d248ef4c13997606146d289ef19c101c6421840b057a21fc6d48bc50e6e22d40388c7f22fe1e8c5704071857a01c44f7c7491bea0ad4578487f895e5f7c0c5802b0f4e304a421cf5910fe539428e8cbb24a23bdc3a489ef111e2d843f8884324b244fc56e487f9b522f1439b887f1169304e124853690ff1c0c7ac82bd0a3a547c4f788cf182637d415a8ae0881b0594290840d002656cc4b88d0706fa2cbc0c2887e9a0f004c4b895b329ca1474597887f8e0e21bc43f8ce300262e8465b8cc11c8632f2671c01312e256cc670cef31ea607e47cc971881cb0ecc0724c638e9a26c46a08f1d18ce368c38391fa93631d3415a8b5703f226c41ba940908ee202c38388cf183d306e0fc806106de2b6c19f8af0881b0b8c6f3420982ca08242068c05187e3134009851d197623be60d8b2f2aca23bc64d8ba1196e32446088ca70e36171491048ef802623ba626c6910922313436a4c598d225d24626c6cf2d8249e4078911119c530fe61c8a4d8d222e1437a97470cb629349b184690c9e168401780c104f110366028209081a30e60098a38881b10346f34c2398c6361480a8dbc8413082451c4c15961255fc6d28c4116c21c140fc8ef2980b14840b24bdfa2fe5f6c39c4bb3867e4b32586cf59148a1ce2104cbc502ca08246d4851d161a347461f8bb322fe399a5d9cc3f1a3a1cdc39c88b517ca1fe45d98c3920b22b6a5d9cbb317cd2c363818737116a2c34602895722fe21ba586c737116a1fe45868c2d1d461ce2586cbe50cd6313251ecbc51c3e1cdc39c88b50e8e1ba43a491a910ea308c3578c1494732c24477cadd16d22bcc80a8b4a8d3b44d400944819882326c6438c911822329c240870711dd1946a8f8737116a1fe475187390ca21a745aa81f9160d1946a8f866d15ee2b2c5718b0f161a428451e420985c608221a4cd1f177a34ec80a8c2e8413059447a85211bce004cabf95b313aa2c245b9851d165e1c1c3a98ef30ffe482c10486750c6a3e2a104c1f91b3d059669b8651065a0bac115820902ca0d243d393851472004c62c8bdf2566149a5efc0131a0e12bcbef95d3082528e634887c92ada149a3e4c7a719c10d261758f1f02cb161c1a487a7091a1254aa28bdf02ca40fa246c51523ed0d262c3881f0a8e5f9c730834923ee5204246970c84130cb41758d370ca21f241048a391aef004c7f74a399b5208143d3814d0a4e423cab68e8507e20fb41f19457198e1d8400342098f4e05342c382091cda35da104c51519763d646d482091c0209cc51c8b088f930cb41758d370f923c7e6ec85269c8f102c86b47c9865a0bac69b8651103e161c90c91750f9235de0098a2125525c341f98e308f930cb41758d370ca2207c90c8587046208bc15e94710a62066c3e486a709365c349a089928f931f24ba54d37810a020c05580b504020cb44fc4d0d8c6236f25ddd34d00291d3658e866d16e5130e2ae84c28e4b31046a88d7709522f846cd8c4b1b2a1c6c1638f1e8d3b2cec5a492ad16a9194619682eb0e9a194429344878d2210343d393850e4a124436a92db26ba111c02a8cc6881b1a4411785cf2e96121c2068d0c8ca30cb44e686511a6e37643d381a11c8e4d3c5dd869d0831391e102953513f1376611782311b0f0edc0104d37939a1a443928bbba96a124496d86d48e4b2e1466886f51e4519464e68205065a19445dd801312e2405cad987252afe07c46ec8a38939b5b9c9c24651845619446d49065035e55fc6d289cc977751c41968bbb0f4e523c023835528ae1a8a5ddc22f0462435c7f9802129062eea3a6c32d05d61d34679c02f005a4e142e88d868e9b1d3428a8013239628823a6c32d05d6145467985cf0bba08cc02a804d0e9a3a9c668474d9fda115c3a64cf38a2a0cb41758cf31c8e08cc3d38055009a12fc38084571a6d391e19682eb0a2a33cc86e448799a2121cba38e4722bd437686b934d0766500c5dd4cf3843208bcba382091fd9160e694839b19e507767d4858303ba4372488cf87139e244435089ca9b971c9c6e58a63a796) (ReplayFast.packedGroup 6 0x2fd22c7cd9517d235fc0cb819319610efe633863b18a90df62b1855719cd06e67938931169606e457943498e06227a011c02306921fd4941884e86930efc01183490b1e0df4477458fa6fe004a2b3cea32d390d261df83490045120637d881f0bf90d262908349002656cc59787071b96231453143bf8a2a0efc24043c38a2617341e18c16877f004c1bed37f00450d264d5858f0d4257cc1af82a32f710b762518f2680e301c45f78b8b175a2f5431881971a2e5f3a038c5c70e0e01c416e837d058e0d244458cb70ff6482a1becc5d0c623c9a1a4c2c70e0e1724710888b0fe2215c89f8e7f19350b7660f8d0318ee405467341af80265c24139807112e206bc24b87070ca20b742e4834917962e2c5fc8bad10b22f521a4c5c906920b1c1df888b0c6a0df216ecd0305ba36fa1dfc23b0b921ebc445867506fb1fec713434998ba319c4038e4285bb32dc77c920a835f0d24643419383f21fda072cbc501ca06bc0c982c7189e302494f97c2835f130c5cc81af17b1064e0c9923111661fbc17b823b295232aa0c9cc9f1b1e3e8c62240e589862f140728193173206be5e893751785064e91888b30fde064c0d78c8d067e30ca0d7c8bd10da22d442a8567242e2a4c19f8902832735ec61d913f192d03965e78c9e80e301c45e5871917dd01c638d871d1ac1008e07280230dfe01c40d782dd0326101cb8083bf0e11064e01186f901ca01c40d782dd0d12004c1be890105be064a344c0130dfe2c2461c84072e020efc46542dd835e004c0118a9d147106be01186f91db61bfcba882d905ba274a038c0e500461be40d780710d121a7476786a50e1332ec63f46a580260b4c37f97df2902048c7f7469d8d1206bc61f4689835e01c400994e512e20394a908da916c202ec58e839b165e120628e8fee80e306bc07280230dfe0b4c76d84812fbe0224038869d05a232d41d3908e80e301c41964481835e008c76d80e51eb236a433194e5182a1c920d7c023153a30e40118a9d147206bc07280231db60af41688a9d0df23dcc37f97510dfa1a2424082e121c51a2607280231db62a74602448189b61a944e680552f3106be07280231db63d646d48a9d065a146451e8a3881cb008c16e80230dfa17e2011cb0d035e12040728cbb0e12008c1138c7e804712040728023022a1a2458681af0e12210c438d22b19760822421c013044e004c4c397652a3e2e843488bc50f3e3c046be8e031bca37ec6278609129e30a23cfd40b246222d44209139166e2c3c31e8e928e1303942408b0d0046045438481851fbe1d24579470981ca1204586868900460454384879e81cb12040d78b0d0d12008c07288432fce004cad88185022a3fbc090811d12e226ec7da85f910cb08bca214797802625c459787070f2d039608a887110ca0394477cb0911970614597870719c5219608a8871030a1d344328ca71922304464387071e2e5212432c11510e2219243fd18d049121c600980e50f3f2f14a8f879f10e24a8439c8749129e3002438c2bd2b7e1d2460d8af08f3f2f142068599a46222cc3f788ee89032c3401181231fde008c3448b0d035e12042898125023e004c3488f33196a0d54ba3859904ee232a2edc125023e3ed4b9b4481824612046d48fef02460af43cf8125023e004c2058f590bb655cc425822b1855212e87197692182331a2edce012d3a455c15a8cf08903048c6bb8513196a08bc1db8132835f2c340d785db09020df461f4481835e5f9c240465180262fd46118cbc89032c340d78023149a12040098935024204747da82e90bf1176e0d78b0d0d12008c091848105d21244a5a92bb26e21b548608eb6890304545268870835f2c343448023022a06bc2408da91976176c3848da51a25176e65d95671eb2276454b8d12890306bc5868023022a212c08e86510bb6004cad984808bb75f642ed91d510fd19460d78b0d00460454328874d0903344c240870706911946011884b023a04840d78b0d00262f14bec8c53218608bca328650909706bc5868526835f2c340118123109606bc95c484b80460edc0918115109621c2586c023161a303c28a85210b0e5e248fb946f024d303e2908515057a2c3401185872f121a24093894300a209248714b0d8a422c32602cf591b5228f2586c02305d21a240118515128631f412489d3161a09343489528961b1a2428a8023128609244e98c7d022a334443849d3857a438a477cb0715e22d9c89f8ada90ff0ecc0994871802637fa425c2e902651a261728022890f421c7ff81591d290df6626868884132bcc3a4879682cb36540fc8cb08047059410482eb180a0df428e8cbb0046121c63f46899976004c47744878f4e1a442438f330f9216640238151031a478c34492250da9008e1158da90d3a1c240c28e0100451a766d4869d10ca494234ed51f1eb22f1470087388cc72f147518b0c86fb0df4bf38209180a0df4421816518720bac4218231045e1a7443f86630dae5ef49aa8863291a212a34ec0892a1600b4a214663a4f25b547348871031a4d5407491f286fb301410482eb02ca198c1be869d1472391c5b98b09030a0af415a8deb19c5198e1048c0502ca1474a8f866318c62c22432d51f18c5198ea4c8bc52a3e0af44328d0713a637f43a488110cc6303a683d51f0e721d245708c1b856a37b2432cbc5081a)))) (q (q (ReplayFast.packedGroup 6 0x149c01182cf0e561c040ff81370e3a17540dc86971cba1b3a0dcc1b90e4b010c561863b283106e6a908bed2832125c95e8a2103722cba38ec02320660ee429382cf0e561c040ff862b026e1c644de8e5d170a580490d86a507ea4854b8a86ce8e33387c65d8da91eb22fb45618c41283239947b4886f081a202c960462b826e008c39582cf0c5649542cd86b100aa4d12315c3b907c60fc409b8023059e18acac186250d2e1c641da82bd046614da38cc0230e560b3c1c389b709e118ae09b80230e5618ac1da9377077218ac29383ed07e2008c99b82cf0e5613c436792ed24861a447b7970d2c1518ae1dc83f100461cac16783870a4e04dc38081ff136e5e6400d85df19a213c21dcc4db00461cac3159255026e0b3c1dc926f1d0e08cc35846cb815e56f2358c02320660c0ca0a462b8c56136a352c72b06461a2697b876a8c57008c395862b23f204dc1dc82328c57145426d88c907e20ec41f1862b0c4a14dc34b82bc8c57008c26d93e10e56081409b862b0a6e49e481480788c5714dc9ad82bc8b373a1cb3d4599acf6160eb528768826f008c167872b0e02174c8c2926f026e41bc2934505926a244cb4e413780460b3c39587010b9e461409b89cb2fce200a09bc023059e1cac38085d1230a160c2fa84db026e3974a948eab2c0504de0118583059e1cac380859906b617d426d82310ba2173c8c2802f0b36263c40d8417015602cc8ea86b1026e18ac02185048c5727542f394612579179eacb8e1f2d39166e2c182e3291d166639593828b07008c99b819f059e1cac38085d10b9e17fc1f88583049a4f8497a8f6f00f1160e2ff83f109e1111605c86b0826f1da46e48e54805f00bc011872b1fcd00be0118583005e12bc2939337139e161c32b8e68805f008c2c1859911621cac7b98dc9003600ac0178277097e134c2cd8f8f0a2a316409b844525360254949927a888b021c222844729a24c141ae9414826f36a415e809b0b962c245108ea503e204da2e5cf590b9329142b3459b8a2a08122ccc08700461cac2c58219103e3dca2c5c6fb0bf1160e39597712ef21a9ca0a450596d218d45b944f796de2c245b987452e3113c615e853688f354048578cbd10160f0223ac69109161b52206cea516110e765b78b090e8a3a941ce4031823a048401843d9aeca0f621fcc63b1f6d0f7643989b487b33aac32f4207840e47aa1e0c36f03f22d5a1cecdf323ad0e6615a92c70d961c1c6f88dd50846334a1c1d1f91fb90d7eb708d291b2a367c6a885831e250d06699863b1a810cfe6868db083cb0f744374193809a0b0a0b7c72727ee573c3b4862103ca0f62030d5112ea9008e01185110046415c01180610326590c0b7884e832730e403080230e521ec4402869103260a74151c4910da905be00b80ab016a02dc0b793ad10c6206c009832d06be265c4bd895d0ec623ea0eecc1121a2312a0c9c7291709064674680151b1a0efc31d8d951afe34cc8ee8ab082c31c4416393b68237360c55c8d3b23ba366a08bc729096a164cbe9876b05561ac42cd846b2f4d0186011806102c2045c19f801312e234fc78e8cc11b6a1c148688da30a02064a08bc11702c2018401184f102362fe46338cc10322064e78e81dd0a1a26e208dc02300c2045c2e6872900261a849be974b023618aa08bc16100c2008c08b83831981045e0b080610046045c19f801312e234fc6e18f1d18ce34246da87050b8e43446d188010a0207743398d4107f236220c8cda30326063c0cb94671b11045e0b0802300c2045c0098b72822f173439486a126fa403c08b862a82c30f0458482a308360f040b0802300c20cfc69f8971081a1a242818cbb030a172443787531016226c3e782b50c9a1a944ac8be9177a07e431d83711146540486386c906820d0c1ce8399045a11d423c9451032220f2206c0231f5214040ee850d067a32ec9e58dba8547008c0308161067e0f041518cbd196231dc31d856311460e6c2818c86854705841e093af0046018419f897105465394344871d1976223c2e488770c9a2eb45f48bbd0c765f3a151d3af100214040ee86730d4209cc65d89d50bce21bc44d961882c30f0458483c10546018401182b502c2103446584f18b9a40bc47982e1121110360118fa90a02077419e93cb2b6610320b0c2b507820a8c030802309e2232c2e6890905a20582278d70900463ea4280833d04e610364b891d707bb1c1c59742a380c2173401187290d424df4ba5900f054618aa1e0c06100460e0e009833f8baa1a849be94f68547045c08dc11b054613c41af411b87ba1a8428285d50e524d1c27b94fb265608c41e0411787ba1a84939406180c2004c584802300c2162c00985031195018638c8061022e3c746df8bf918ce33047a9919a822f0184011811700c22c2438c806129ca1c744d841179c3228e2030c06115b61c442cc40618e32008c03085031c32547c206874915c218fc15e89ee80c31c64751802309ba140c08b8ad315ae2b240fc870d00c1045e38187112dca22d445988bf108221543f78811067e2b8457e8aff15f22c0c48682c7032e47742528e3d04761f9c453811b022e0e0c2e5433f856a0dd41b6833f03f22baa206c40d0c7e5a7238ec50300451c6628480228d4b2f846538d290d3b1c1c32646899896428c6338c55182207e476f45c98c9a) (q (ReplayFast.packedGroup 6 0x51a126c023005e00a44a1926f0467008c01780290a4e050639582cf266e260c0a04147828e0c8a114c5cf190a04ca0a3c0c1130500a601182bd005e049408f872b059e135428a80292b0646148c38147046647f405580b50a26206c2d087671d0e14da014c51500460b3c395802f09aa1c0426c8125023e09346d49377063a42b482e8371070e08a401380290bbd0e1e01182bd005e0454167806920d641141f980b1119a5df419e8f11070e311c1ce438785b65a7439e88f9117a1edc0b181f10b622bfa114c023005e135412682cf023e049428a8da90e560c7426c870120ba1cac114814b119a0d6c982942907ea0254059960086e31cac092811f059e397c92a84d6863b3d6408a872b063a0b6c90f8d651ead0c767ac872b0e020d5460e85e911c65a74416424d80461454167872b005e13543808125023e3ed400f8513049908a639580c106ba21f20ffc025005212fa0b7c015179104de65d951f10de202c43483c1067a03fc2b2970a811b4e149ea402f826e1bec0ff808d0a4e12bc0b78023063a533c1dc81370df607fc0468527095e05bc18e94cf005e5ebc15e84b303420814114822b091610348308fbd034a429a0b7c69702dd0c7609b808d0a4e12bc01781ff2f620c741c38022863b04dc0468527095e08a46ec801f122617a42b38934811b07fc0119337045208ac09b86fb005e0c749c287a706e2145425f848f0472273c8f685872e1a19cc34b833d1cd207a41fb808d00860d042b08406811b0e644b884071a7a0234a234407ab2632ec27b4399ab265014a5c839919323e5c5824399ab265a721b8c229063a1e9c9c281ff026e00bc0118515097e5ec44e5431d83fe533c09b822903fe2814305802f0622008c4e585150e561054acb89d52a6a1bec99b8979059e0b8c2fb831d07c60fb419e945d0eca17040f48399008609cc584840d06e207944054399ab2e275415e85e704e62b0c1cc8b0886231a84ba541ff826e07fc29384b309a612bc25882290456008c1678407062227542248d011b524194245957f0fb9122eac9856709863e5c6b9444993aa0684102822b0e5654d420b952108923fac9cb96af0d4a0cf41ae85e30936007c021848b14422d843828b57163a43442e5896113a232dc30183eb1281126ea9089d520ca126c58490d116ad1126a9089d51b52154483294e50fb90c46011802f026e1bec11481ff0a4e12cc39582cf0cba1a9c18844079bb2007c126c8e3127e244c2f4844883ff093411480230e560b3c3d3840723da497c0ff44078452093409b87a7270a145425f42a7ab2e275400f8d651269093609b822900461cac37d933712f208bc17186fb059e3cc41538246845304dc37d802f00461cac16790330b160934bd782290a4e12bc26989d502de1aac34b9593070e1234b81934908e60f9c982967306ba0c1c3b585650772081483288e9143253e40544387870e0ee60218b610c762dca1c3c38729ca2d84510870507710e1eac985c8845300bc09b86fb00460934bd7858b20661cac1679337266a28144bc85150c1606e41c391ed1f0e161c20384bd0606031c734871d0452024c98a43878df65ebc30581b9131e123c5029335266e15dc3f0872513aa564c4748a752d3a28820dcc9cb0371093609b80230b161bec017872b059e093429384b1095e134c25983872e0634046d4848d0bca53bc344848309264a4c00d86a306ba4f62351d4152cf61a92344c43f07ea4d248fa45e58a4e340439582050cba0f6435383f5260a0d743b592f711d242c451094f90acd123695d9004870f04dc12685270966134c25784b10046162c37d802f0e560b3c315952113aa0e1c7f595d32c021a241fa8473091a007c02190e129ca2d843b587051ffa2d5a246c023026e162c1268527095e00bc37d84b3096218ac1c38feb09a61a2439582cf2ba65804a908205091a126c2f28a208d130fcc93f86d68bcb1cac1fa88e921c21a222e5c70513aa07748688c91196e31dc65e85e51935126e4ea95211ac912364ea894b08935a7449a4387840a36a42e58b0915e63a94670424d826e008c37d802f0e560b3c99b848d0a2a123c224898f070e126cba388e1049a3dbcb86449b80461cac09b86fb266e25e481982cf0936233418184f08937008c017872b059e08e46ae802b066213c2246c0230e5604dc37d858b059e126c7f589bd091a580428a8e5d25ea0aec07483f52696357224dc023266e04dc2c590330a2a1c644e589cf23da3e1c353830309365c3490a84f08c57197471786a2844f089c626461780461cac92a967b0d6116360ce80c3082511be36585a1057602e450143b9961207c42374311a72e07fe17196ae826f008c167872b0e020ee429393370c561c9c0ff813724aa166c35887670ed2470c2c687a506220c0cb52861707e91c9e31580230772149c99b82cf0e561c0422485d5266a461c502871d891e10fc22b931f0fc25c32224c48f087e263cbb283f4826f18ac1dc8527026e008c167872b0e0200bc0ff871d23f21c9c2ea9187140a104c293933504564cdca9a87a704661a940a58017008e0cf424d81b927f21a5c2dd86d3055a11240218a21161225849028ce72e3a307a224c8e9144229ec9eb84491422296c1cd8a528e4f008c395871d23f20ee429382cf0e0207fc09b93850bbe334438c471d8772) (ReplayFast.packedGroup 6 0x8c01483250e5609ac1678075004e2484126824102460aa4018838d07220474345932d1aba0e5435485a10ed60cf4629899502350aa605c81ff0b42166c3b342a7925e24d4716890e84d71484014424d80460b3c0148325004e2484114c16b2a9102ee9828446804f009c2888028804f008c0c8802724be085c9324027804600a40c88233064a0b3c03a8921204a048c1148da927421cac0c0816b24c209f41ad96a50942009c290824d080a1ef4982960107ea0e5c05d81851e56190c3df8d208177564c6d4891b12e202ec5b0424d822a36a47ac951f049a14f44b582db27ea3af4594424d976a2eaa119c92102461cac11988950ed259ec7f8925484670c94167926104fa3fc4b5242298322008c1678029064a01d4395822924be08bc9cb823124c259ec05b80c5027e1dbc8ea8fb5234212ec3804229804600a40c889210d1604742fc822384463ed405b8246832300a415e819083733ed4818419180461cac1678325063e05d408bc325132502b62fa8d5c805f1474014c0ad029200a40118613005e08a40dc8029015a045c45897b1032106e6114802f037108a60178023022e02b401482cf230a12d4458831113aa26547ba801f247a24bc28495672baa19cc49a890f056a0d2208bc0ad0052045c34b961e822f00a40118613005202b408b90e7005e06e40c8c3db0322559cac98228837302b40dc8028843b4a6c29b41b9a0ae20047d486a1067a046eac981b8822f02b42bf8028815b00a4011872b015a045c08d822b042e4e5c92f967b016e03047f58fa90fc6164c0cf821d1b520c8210ec2cf281e38940a2931721dd046e0118117015a00a4395811b1fd6091c4a1925520660c0c27380fe8237046c08b80ad005236a4119811512865a94b3d8fa90fc6164cab390bd043a3a8c30d4233804602b4014872b0c2e40cc18184e70ed5046e01180ad02363fac09bd5ed048d046e0118117015a00a4395811b1286166208dd3a100461cac30b86b120661bec25a84b709720aa418194ad0c5621f208bc0ad0052008c39582cf27e612b4111859b0b0502b605682e9015a00bc4a18c7d026e008c08b80290e560b3c11991ad0bbe005c02280532d2e046c87095a8846700bc056802300521cac16782e5063e051409380530bfd04de0118029022e3fac86d80ad0e560b3c95f93ad0efa09ac3488429067a20043b38565026e11d4156831c826f0b3c9f985dd2729045e05682e9004602b43958137022e00bc8d6804509e1045e09b8029022e04dc01780290a1223d4acb8cc9043904de01180ad00520b3c09b85030a1208cc9f88e5124a508ce6d49567217a08a62b3821d843a2c2209bc02900461cac281822882371caca1784f9064502b601180ad1fd604dc8af822b0052436c017872b059e093465d87a7270a0674352833d054e0d741c184b513aa08cc0219227023508ceab38233244e11e4a0c423393aa559c11989652d3908ce119940486bb00a40118feb21b61cac1fd93ad04d61a446b584750ece0ab42b2831d863a3e9410ec21d16950c769eb8a0f10d62bfa153c0230e560b3c4008691070613ac171831e849b04dc01480ad005e093482b802300520a9cab3801f27ba1c8c282424d8052008c3098137005202b44008691004600bc15389d5003e4b544a385048467297cb4e41378052008c82b80ad1f063fac09b8491046615dc96e86d6846712449ad4137805e08cc65d80290046415c05682cf07f64724a9089d50d4a0cf428481370086046ea0c81dd0c62046a09bc9d52a42093458e8e75026e2c22126d521199108ce014802320ae02b416795ed0bf208cc2ff83ed25fa5b5436b421d95e62cbcb8e8a20815b02b4115802f004600a4167824d1b520c74284832127e2386410e8c82864342f471d956718490c76056824d0f4e08ac017802300520b3c18e93f10b261a94be9835d28020674bf6431d9eb236a42aa85091c7509360568023049a00a2153c2cf281e08cc712424d8e560b3c171831b063e0d6c277814509ea1d9ca0785cf088902b605684f101e70fc424640ad81e63d646d4802920ae00bc12695670ace31046c68bf301590936284802881e700a40119057059e0934a5682330a5e03ca126c0230052415c16785f90466173c2e9802920ae0a9c97e85fe84671cac8778145033e0d74191414799261b420a0c5f509b500be2818029804600a47f5802f028e250c0a0824702931a5c7cd884e828305040a3c02300523fac017872b059e047c092814705ca0eac72f8e2306ba225428a814927f23fa4237414980460b3c39582e509aa09f20a3c02f024a047c01180290e560b3c0a3921f04664fe43fa93cd06ba052412091fd0a2a1682119c02f00461cac0148feb0292091c26a92548293008c167872b005e047c17296ae828f049408f8c1d170900a601782e90052149c1198147049a00bc0148023266e409418e93370486250c63e872b139e3e1c90c81490c2a18741908485289d0c760178023028e0b3c3958029049a0dc418e9593046631f48f78e872be60cf40dc437198fa175472894bc8283149c0118141005d06e665d81b9279613da0dcc0151319051e014852700460b3c126814711625ec4017802903710c762e68c850bf9051e011824d005e00a44a1872b059e051cbd88527037331f44e591ef230a06e20a3c279239e))) (q (ReplayFast.packedGroup 6 0x25341d78dac827f0df4b209721027e1c1445587ef030a2f2c6a38bd4830b0b1c1a8936515360be209fd7211e062fa46bf8d4f0dba0d440cb835280eb009c05d8075027d060e34790432f0a5da48ec8624827f048c08a80071bfe004c0398c752e423d6452295be80eb02ec86180748177009c00382eb065a046c4ca80e5002602ec039813798ea045c9f7951f06ce1cb48aa81e713e23b84be182b5259e15947a8411798ea41b4adf40c588561f944bf943d1e6e0e6c3a18749184102ee0098f5900e71a3c2ea86d1125654ac6954063ae96403c13c80c5282d00be571866d15e1009e01780070e66009c0318073015a02ec072c52110e102ee0038c7506c21ccc79f8cbb2f3a04544f4906d05ca45c48768f61017603943c0872d03ce10cc7d18ae281cb1d4c39c881118be2d948858c4e81771d443cf40ad824e250c022809384920cb41b089e92dd643b2046c78106ce455410a8cce80e7001c3998027005e379caf681b9003a014c2408f1480c7049460b8355243d00be175832d022e00bc03185210e11018e1758117005e32ec1968063245614841044063800e009c1758117005e01c40c282eb022e001c196802f0a42547c8368f01000e0bac0138117005e01c44f48d1b00c62d9420f8fd90ce622fc92586d080c7001c1758027022e00bc196836113d2018c68d873305d622a433981890316015c1aa8e1b0cb6151415c406398ea0e5c83685212a3e3c0468d940b2e5a2cdc59a8b0f243a018a038c07104e6528a038cf591b5232ec1b08c750e6e22d44f48e0b10de52841b3402f85d6045c0178de7002656c43cb40278176009c0388073022a001c399808d012602b40908526817701cc09180bb002627ca05dc007024a1ccc072402780e201cc08a80070e6601d401380938b3e0d8400995b113be1f5c7048d1280e302ec03980072e421ccc28a808d0126048405680131b5601c459740ad86aa02b2049c0070e66049c63e804500a647bc3c8870101260f646aa408d80e6045415e81af011a04840c1884a811b3d6415e8da9000e5c8419689a7011a1ada072c3550d3102ee03980070e6601d40138649035d01d60928fb51af217f2039c1a1000e1ccc175832d005e01d409f813701ca045c38480bb06aa01cc02b8185a65e51a436b413f800e1ccc08d8027187101d601782eb065a0684003873300ea04dc07281170e1202b41aa807306aa1954609805681cb0d841cb93e101ca277c7b540e5ae42039444c8a450c7a2af209bcda90cc62914a514075800e1ccc03a811b85d6045e28e832c80e3125c038865081771c04b5d8660815b1c0425f8ff1281a4c22049c0930bba1954b66955081274744b69955080eb009caf6827e805f4ac41754029943e199450e40278b9e35a2003c0290a22009c0a480230052009c0178093000e1e9c39582cf064a3fac9cb831f015a0c6c03a819d1d0a3b3cb00816b02ea0a5405d81170236007c87083f4823732ec115811b030a25c491388a510f22d84a80913b1b79046e115811b09220fd208dd5210dca1b8467f8c50822f4e1402a83c525da4b6c4fc40bb804600a419282cf0e56009c7f58007272e0c7c0b58093005e1e9c056829500ea06741139535004600a419289f8815b161c73089cb052a5512003c0230052009c049872b059e00bc76796011242048c1928075204a02b40c0816b063e3fac123827d27f612749d086fb2e8e02ec930817d19764bb436794750ce61d9422183f7000e010c19f9227030a25c4703864a8177271c1fa40ad9d9e161c73087c302fa5512017c029004e024c017852100461cac16783251fd64e143d3807508de1d9c34883830a3a12fa017c023059e00a4192872b124208cc01740938046009c0498feb272e008c39582cf00520c94118938f063e05d443296d5022d024e013802300523fac09b802312420c9439582cf005f05ac18f4027805214440ff8023059e1cac013819111625ec4ac9811b00524d1400b8055009a0c9403a87a7033a00bc05682431222024c25080bb2a3e04fc021897106822d841fc93a4827f008c167872b00520c9403a811b005e07fc0138191268a1e9c0ce88b12f62090c056891101261becac98055009a048465d91c3045604fc33986210ece50541f385650a7e2254220818d05b607a40f293cf06bd07fe08d81911162008c01382410e5600a401780ad12220b3c8c285cd04620d1c18884a112e648f41189291072e0ecca8f93a5122d07962f78869116a16d439b86e30dc21c3c9c88d4c827f564c09f897103ca460c44d840d0d9104feac985ef116a1cdc37186e10e1e4e4459b40938e024ddc2a4970129b6165c04980c6815b048c74283c3211d00be08d82e9005d02364ab8d1d1c5a0df2017c11b005e470c013802300520b3c1038e870a3a0234017802700460b3c014811b2386081c743872b064a1854350851d03fe275425086a9048601d42fb80ad072e04fc930818d26464d849cc85772ace565c9d2959719922cba103c3250e5650543b38895031a16ec103402f804600a4192872b271e046c01382cf005e02b49c284bf0452005c9bb422980460b3c0138029064a1cac9c7802f023602b49c284bf057a3d2c4c940ad8b9a02b42fb411b804e008c014832512421a2c08e82bd023608a412082a7106108a60118029064a248416782288237) (q (ReplayFast.packedGroup 6 0x91c45981e71dde284a123c63d299a3a82120c5630cde18f439a8ea1004602ea11fcea1161508de134961484671c0c2b586e30dc24ee2114c5631421089e2b08aa2844718c474c4215877a411a106c66d27a1082614b8ee2840f036c51241ff83a651520f2c735000d078e6c592b718d107765ac8b1f228a2cc2072c11701c906e63818ea12dd221ba0d9c9fb143505860b08b1e835f19b457b41918ce65cfa0c6c26d16090616120832282f712bc847817b1fa905be37d904e82cb078ca2a4009847e00220b0c66d16e904ce134974a824319b4589411d8dc251ea046c40b11d6393435a8465246901c65658b1f115a2b8a018c99502421cd40038071006217e2038c5ff07660ea41cb8c0b0e6a001c0388de718ca023408e81330e164b4445a884102ca0fb4a85838125f104760388c0b0766379c04685f907520e5c39a80071ac61bec63287372a1622d43fc8841023a06140b28751012657340b094db23561bc40c796dd15f5023639a8007011a565c0b74185a5a222cc8e0870b1d422b6466787812aae151a099c735000e04ca0b2cad92b9a508c5888669168d05863a884c92b9904ce6328367026504761b395b90e7100c62e985d1064a2484345811d0062088c691413fada24b72099d5b92d390316bec8012804f009c09080c4822f3d64a90866f15c62b2cbc5973904d2410c58b40e5a5a222cc385874302361ce47ac952115da2b541a8811681772bd43a480ba818b001c07280c50c7a140c77f40c5800e039406292d113d222d477087f90aca04cc3968a452446323a099c00713d24b444598507148a04cc9b688ff0c3e282a099c56315c5046e34d89e51dfe4db471b40e5818a0394385874300261c0c75088ab0c7a4704215875b0ce6536409940e5802613747ac811b0c7a039208dc9e90e161d0c96888a91dc222d445f845d0ff2204408d8db9299a19bca6a815315c62b2c15782b302c20bbc456411b9eb2004c5768ad5022f4b4445987ef116a1fe44548ee108ba1ae438586412e720b1cbc582f7046e09c2072c63729c22d6a062c01301ca0314ab7850106cd031657a87490189039662f863d0c7e53846db40c59a3602ee39c80ad8e222b7a049c77515dd01c66f38014804f01c405680bb004e024c16286f90dfa0b4c0728273000e277c9158fe3197659049da867324ba15943a987ff06c205340c8832d27c23214a208fc51ec206ac19b40bb815a024c0388027058a001c06294e50a3202ea062c00713be48acb208fe301761464062870517d23154658858f02ca4daa062c75324ba07743ff85652b024d9c19b40bb93be0d849158fe3065a37dca20813f15ba3cec51040ad9b3a009a049c00700e22dda03ad2d1116a21043a8940b023652bc3768b0f099e0e6c59b4071804e01d4038809301761bfc16286f90dfa02b40038117030a0b043a18013000e31d438186fd018a4ed433992392ed219720c2c007004e1bf403880930dfe0b1437c8075015a045c009836105a60b449688ea1116a22cc45f93ef0e5a079c77f8e1f10ea1fbc4089141241e591c018824f154617cc2638fa6822f31d408b83670c7a1e8c62b41378d1e54a208bc36718ea3cd439c40bb8dfe0b1437c86fd015a02ec003811702671d0c79640bb800e27a462f836706c231d439c82d91bf102b6009800718ea27a468d80ad254a02ec7ac40ad815a48749e140ad8ea21d2c0098737115222d433987f90cba09a44c0833521e61484613929e8127147403ac071004e0b4c16886fd0df2001c0098075030a4c2404980ad0177410cbb48e788127009c1688013000e01c403a818523e2009c16886fd0026001c0388075030a4c24196836105a6053412489e92eca3efc6fc9013223245cc04981331ec206cc05d4133a65e4a6c75b40bb865a0d844f48df91e01024e63a8d1b1b7257e44698609136501d601382df065a0e9c2964071804e0b4c168801325fa04ca013c02700ea01c404980e5004e01c403a80930bf2173cad885210f2d024e05d8101000e024c915934b0321024e003832d06c204044ef90131c72379c4ca8fef12762c22038c075004e00ac0038013024201c48f88f59026d01c603a809300e2045e290951e80e3001c03a812100e227a48368f2d1a363f64afc88bf0ce6204436882ad29aa0db4580407180263d6408b80711c3d04866f38012812701d4049802682371cdca5788b510ea2cdc3578b0e8127006401580070026379c9a5818d030a024c40d849d01d21b5a05dc32d05d501d6013811f0235009e01380bb00ea04840d7899501c906be003814d024e014c4ca922b032332ec1b0832d13be535c8b8901319b60e6c53f412180ea02ec08a80270c02001c63a81af0242004c3208995032206e49f7872d03ce3bfc70f863d0e6e22a477088b5117e159422e87f9102214c41b6820d056a323c13897828373004c0038115132a06443a180731eb23d220c8c3671a3631d40c841af824e250c029818c83231c0c91888b5108221bc3a486eb099630c20c6c007002604cc8f88185865a0d847ac82bd030a550c9f7915511fa079a0c2c36118ea0d9c06293da80eb02ec01380070246053403a8185031a2ddc579922b1fc60d8419689df202637dc66d856315ba4db4455418d831a009c0398012831b009c05d8075095e048c19682bd00264bfc87141859bce) (ReplayFast.packedGroup 6 0x78a19fd4cf091e3bf41d98c6c86771cdc45d878517fd0cde3a187471b010cd610b833085f70bec582411d842e0472190c6930d9d0c7e382901a863b0d142b480ad032e217218dc72f0c190c46a4292372b310c0e2ae8302854f1c1415343038ac22c9217cc0c102950bbe16b96fe83ff0d5c0ff42d38e921d1452442d18df61bfc7984165ad96059413e42c59ae21522154cd2f1fad0a9e26286e90dd621ec2f842398ac608e213ec4af1fa909b609390328473155c66f41e3897243a20eec2cf004a02d477293e6823b59ec9cf86d4822f03b479040bb8b2e1aa49fb40ad832e3c3a03ac8a9292e3b82011c63d0e6a008c08b80bb015a01d205dc7350046045c17787052e4202ec08e87110e6e22d445f87f91022077433582d310dd07766348c6120b1047608b873500465c8405d82ef002619043828bfb12be2e345eb866b056a065c2ab8753023a0d241ba836d218e1ce4ad587ff052e07d40e184510dce08b419d40bb85de1cd40118ba30e2209f203ac73500460bbc39b88b50ff221d403a801303c6175411c8269022e0aa415396630ac202ea08bc1dd0026078c2ea82ef0bc209b408b8be51a723a82136c1dd25a222fc40888b505de09b416282d1259a2f4a0eed2d11166470400981e30baa1cd4011807511d6077433984af096a22a4a1e87e5072e3f5c909848f12dd0b4e86f92cc84fb330c64e866b0aae48ba0f1c735004609f417795c10e6e22fc40888b5002601d43828b0b05522b7c169972103c651fc5d98c4285a71cdc45a87f9105e2bd2168c73500460bbc1a282d2858b1c145ca8b9f16f219ac95b426d85de09b213ec2d10e861cd401182ef2b821cdc45a80750bc20b145ef827d06965f0ca7e8271037109f6177827d04d90b16009840b011a1bec80694bb03be0b12168c2d10e6a008c1b082f925623ad217cc2f90e6a008c17795c10e6e22cc8e0826d17a6437c9c38ad685a30be43a1873500460bbcae085e122fe2b2439b88b32382004c39c90df05a10be603a873500460bbc009817f011a1bec80685651dc2123c1399213072e50f2177c63d00ea004c8a487350046570439b88b30fde0bbc56f89e916d63b6457a42ef8e6a008cae0873705de27a412642ef8e6a008cae0873711661fbc56489e916063b6457042dfa32a182489942738a2a09ca169d72117122e345c0866b0e16376a168cb0b15c25e5c2ea8116858b27a4b5b8e688583159495a42a98e961d44a3f42a7895e102c50397df072e00ac60385ec84ff5e340c893e884fb15743f64273881612bc28183b11f4252ec0ef85a684e3155c2ae8b4084db3a843358ada84d738f478781a5216d091e205924283bb23ac80686732ccd045e96888b50ff20d8cb54978a80eb18f439a85e1004601c411581dd00ea045cad5956f07ae55cc2d68b12822f178408b41dd8c7a01c411581b38cde158cad541a99ba25e2a08dccb5211d01d631e8071045601d47ac95ab0a2a089a03ac07500e208ac34680130e6a001c08b811b175e14ec1b38557259233a4682956d1add046e038822b25a23a8445a88750be60ba41cb8249211e291208bc735000e27f496888b50ff2045a03ac63d0a2a1cd40038227035101c639a803100e2009c639807519d607e40038cfd02362ea402191171831046e39a800729ce33f207fc33d01fd01d60188071004e31cc39a800719fa046c02192d1117e204403a8eff26b229a40f8969b13c901d6013803100e21cd40038cfd0236010c6398ea10366332c28080748367009c01880710e6a001c67e811b00864b4445a88410a12335c89c8787022a2484534411b806201c40138c730e6a001c67e89a31342004c5d4864103ba4b440d9811b1165077631f863719f204dc67b41b38e86091c1a592d121e622a477088bf03da07d422e88112c8e1af415786710f51009e2b18027008600c40388735000e06cc0ee8ea11ab61c3c11487388367009c39a800703ba01c40188b011a3601d63858071008600c459b8aed1d1e06cc9ac8921022a01d2126c8b3117e4704408875b13b60db2013c735006201c44928026848f3a845c841dd8a12091c0218735000e07740388031169e2d8c0fc911715d9091e2848735000e07740388031169e2b54a738b6284531d0c7c041e7ae7230220eec031160201c639a800703ce2c7c12381dd00e24d640f380431d422bdc571911703e208a2123c735000e00c468d824700e2079c02192d1117e2044135411d8e06202c406811d10dd0776126951f0e6a001c038804304da3a840ee426d8e6a001c0188d1b00e2010c96888bf102209340f3826ba99a2b8c82a94b2849b079c03882470e6a001c021824919aa0d9c61087491e6e247466e850d14e509261138ea0848f079c0388735000e00c468d94cd00864b4445f881100622b8c7ac834525c622a4120c2ad046719ccaa841e78ac619bc038804304661cd400381e726b23a84bad82051bc25a72119c51503cd06a633781a883cf01c439a8007044e19bc02181a99d4208cc1cd8c310e925322072c5d5264d01c631e824103ce039412487110e6e22d445f87f910221cd4011824706960dbc0d4807084931cd40118baf07ae1cb49688519117e2dec8548a2881cb1cd4003824101ca091e4d48735004d039631e8ea10c7a4b4445a87f9006203920f3c2410c7a2e3c0f28c7925a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5ca69811700ba022407794490a8a0c1c14393eb0b9a015499392632d9e104c2358424850f0c1c077828724f2534c1ca8333204a0d5a1cad34d2d82104a1abc5f526ba4e7ca69805d2d82104c87896d1051a489417183571c62013c12c428786664e7c143431598f601ba183c2b10bf2500436740ef860e17e404480ef103e1522183d4d30df6173caec854884b33b0c88c825922f503be2a19289062a045c158805d01121b3c97894010bee0e1402a932b05d2475415d96f709fa03ba08bc2b10dae1b3c978846b280217dca0b83070a86045c2e0430785621b3ca0086d70bf2064c04492f1060e392417482e313f10c1e91285c085630ac4a8484372b350ac61f6934c85234454148826104b2443a148ceb904ae3a7a143c2e30631017602e877d0e3e001a02ed4d308265764235876c808b01142fb85d10b9e54241fa4045a69a541201dc05f0102114c94c400387e2000c06c8395008a054c95d805d23223db4143906b01d646743e88291007643f4899809107d60c1c3ce9195204e20ec7c282b11ba50a4602282e7050f01740a992bb04f70a1c7b6405d80060e5402281532576097412b805d04f6470c7d781ad1e9d09ee86a830708650176001825704ba0fc406c82ad072a01140a992bb20d603ac02e86c505ce3d1487a90d5085a0fac18390f7075e374c9d088370c020a4202ed0fb238644ba01dc24f04f5000e0a992bb07e60fc41f580032412470c8b08f5b22b6458c8ae910f01b6113430381f307f5000e0a980452576000c7a290e5263a06b47d34003808a0fcc1ca8003233a458498e8fcf02aa408c1838253225d000e1f5815307e2011495d83a700064c747ad915b22ba00ec2f5842d06f20e8440c879b00ed000e0a9839500860fc4079805d00050e9e8b18f6d263a0a1e0d68fd280bb01741d385ff050d0e9e1ca8045088a0c1c129912880070e5402281532576000c0aa8f1904a60c1c7a74395808a0174b1642878bd610b467d427b84ae43f2022c15325763d84066828707e645dc95d8f6107e245c4216804507d6206c8bd9173016203a4226837922a21b146e98837252a20641e8944b0c02522c9cb90ec80bb09ec1ca80eb22ee054c95d805d1ec243b41f8917100ee10b43cd881907d645ec8b9837928950e5613d815325763d8440d8045050f06b47df405d84f6054c95d9209008e470c40d80eb050e50c4287851f01de45dc8a88f61223245e4362807b00b90a1e8bd827b874e09ec8e18721050e0faca124287808e470c39083eb0c4e1bec9bb405d80ba0a1c103427b864e147c0a9839504f610cc22083f1088a17ac1d3894d20b5111680f81551f9509ee0a98395074e11041f8894d07e61c8495d851f20d64c741f5851b0162112431385d50bb209ec1d78153088911260a989430489111682d85eb04ba456a220c3a70c02054c22083eb2329110695d8f6d07e60fc48ce85bd23210e9e28f83a688673e9c0aa8ffa875f43ec87b8f451ff643d44e48f84874f07a40a9832707e60fc41ca83a728720b9c835931d21fa02c48b1824f049644ca1d3c3a702a60fac31a8631041a416cb0185fe874f054ca1081f319410e56287814d829e05340579356841b07cc10642dba86e4faa106c1f11949066e84e8257211901b6003806d0a3e001ca18832b14320e549bf82d302922654ac982bd0772146c9e4855d032a286c31d90a7218e16bc8108a0e832b292c0ca8a6081772d3c0fc8b0080db001c28d800728621c7c0a4843307d6054c07992bb132a4dfcac982d90a3e0e54a8f850f075e02ec22087010bae536c20989e3033601b42b283a705b6547c0a982bd041a1c14383905b08910e9eac983a68883547c0a9937f2b261c7c8de801b103602bc460856508820e9e2708adb160e0e9c5aa923b15e11106ac982db2a3e08343828707164d083622095e7041a2bda220cad315fe193457543afa6fe564c22089d50e3e37240a98395057a547c0a984450c763d7c1d384e9075d1116a8f905b140211143838449875e375a222c86f12ee1fc46a6896717b111064ea951f02a63fd42209297130911060f895e51aea349cb8e8c4888670af40a98007072a0cc44748daf04c209747378e3f02aa38aa198c71f14120cc4a484395872a0812214c21904f24d74a52441f8d2a1cbc0c143c3878616746ad4415802a1c2c39c4407843209e49ae89292d7d10162b6855909463f5c27288d711ba210443695ef22710fee21691e104dd0cc60f091a484ff22d44598855238209fa004d3a100120cc21fcc44b083a471a1edc79900ed0f663d5877909be11644d2909287af00e403797c501a642421e2d6bd0a2245d21e1c59d22d50ee61dc8a0e8783075c0ec949087730ad450f43af965a0ad457c43ab955228bc1a58a58871b0e340b343a796422b3c57d8b3b0d3a2b9a15fd1a7053a0afa1cec39d21fa458c12d8ed6873b0e7475c825f21c90e0e1c18afa873b09741308e8a87331b3499243958e3e46da1c8d1311daa09648cf4387815e0c021c1c2b516750e0677d90c124590df602c805f1d890dc61f8802085a31bdc1684363a23a1164891435f808622a21aed0532192433c36190a685570aacba54357a92a17da1a9c1f92dad05be37a816e86933d048258f411e5e3e42177c73105dd0d1e7698700835f06bc5834341a4f25b042d441e385ae) (q (ReplayFast.packedGroup 6 0xebe1128278820b0fc40a9800b1d3a055c7d681050961086e784843520a107de1708fac81c3446405580b3016207dc84592f3221a0a240708f4d01ce3a7402c807b09ba002c06484ed09de447480181cd135a1ea40ab88251d6e3eb4ba6821b020a4ca488f41f783ee0e9e1f88e9c83ef12b40fb912081c312b489080df01c23a7484581f789da0e9c88e40fb8896447a051c4c51f59024606f8f4d01ce422c0d68fad015e0ebc0d38529006f03ec828400b801612b489080c9006e447402f844d03ee3d3405180e901ce443484583dd223610b40489119224a1b146e98837106a4a544148f9304de0ebc26e8d250a520da2048c0e7211603a4886807b095a448406482890386024498c43dd87e2028a136d2f309c9028e00581f7015602cc0588037223a01dc84592f3132501de7a68e9d095a448422680c901460e9c3cd882b106e01dc88d826d08f6069c20d842320a25ddc88f426d895a44842d586cb0a520ebc211911f0a8609b21d7c0af035a0bcc26343a789ba13bc1ef90028443037c1cb84ad07e900de01b8f4d03ef037c076c0e3132500de059800b224a0f8c88d84ed095a4484064842d006e443407680e921163a741108281224e07dcbb29601223e1d8443386b923b50a0622883a683ef446c2569121085a022c00580c910a207dc88f844b08f616ac365854104db069c8284221a11620dc95784f483ef111c9444037855a0fac4c9400b895a4484891800b0b5e07da005d12307ca44740058f4d006e07de84581a381da4434073849c806f01ec02f84ad2242113c06481c5006e081c94c80a31d3a03a488680918d8a449201bc037095a448422781f71d3a03a48868285220a135c41b8835252a20a43cc8091223e0dfc211974d11220ff426f90510a52068c8014091895a448405886570442024414090d28443106c2169067070a446a0fbc1c5006e19cc2569121089e03240598de31bca028c41b886108f6106c211842f086210b488f911b070a505c8338529051e15f42bd87152769028e03481e9095a448405780ab252a4abc7c481531c82056c2428fad0202260c26e873109d63e4c473911b06ee014c26c8f0b04d900de02f84ad2242113c0649127006e443407680e921163a740fb911f06fe108c23d80a3106e20d41108829075d07de8938037221a03a474e80ed2116017c2569121015e0f741fd88d5106e20cc957822110be3e2434281f702a639040ad84dd092d0fee01b910d01da422c0e280e91d3a12b4890844f019202cc33d867d07f6446c110883710c211ec2be841b0a52505a110c0af252a4abc94082211f121374801815302b6125a1eed08b224e01ec2569121040e1afc892403780f6017c2569121089e0324145903d1066209c09d8f65039e446424d905080170f9488e805f224612b489080e301c24434845800b223e020401b912705161b0c1034037a23e0dfc070908b01c6443406f8e9d00be12b48909123089e0324339803722364f8420d847b014620d4144882922325bf471a9050806f00e41fc841d106e20d4051965504b62064414828507420f741f4400b81c644342569121089e1384070908b01be3a7402f84ad2242113c064883710664a5427b803700023d9400581531c8241441e784dd2d950f9689184cf07ca447c2698f4d09ef037c071910d05160a1489391051e0a3ada269d123095a448422784d30f361e74957883b09ae443407680e921163a7427acf8909ea056c7d644d3a246133c1f2911f071602ac2698e9d01d2039c886908b05160a14893910520ce195c20d9207012206b48698fad2f1208642ca44d387ca447c27b910d01da422c269848a89ef0e2c1458285224e4414833841b1171134e2569121089e032427a87951076134a27ac069015e13dc7c443e5895a448422780af09ea20dc41a92af10520f9488680e301da03a47a6908b1d3a06b47c48fad09ef054c72084f313050f9625691210512446427b911b1f560f9474e44f7a89a14a429a8ff720a113d62569121019211ec2118f4d01c6138488644cf895a4484891844f099e3d3406f80e301c244342708e9d00b2422c2569121089e032441980011eca054c720905109e65b2a000c059106e20cc9578037000201ba26bc4ad09c24482267c4ad2242448c22780c900f6133c801805b039e209c26b44cf816602c405584cf2116039c70a84e79d3a13967d5910c89c3383c89244cf80f612b48909123089e1384267803689c312b489080c909af20cc269c47b085a0f8c88d44cf80b213261f58e9c898f3eb4262911e82eb05d480144c5834e252482844b7838a070c0e091232232400c2778e4a8963014c70944ad81e24434075849da7163a7224dcb832005125e4c18fac891b13bc801448b835a3eb2242d08b1d3a39040ad93071f591206970978a88f3474491f44758e360d2c33c95ae88df475401841139d022344790913d022508361068f7088cb04ec96f44498cba104a222c0071b8106462b494bf03225042220c7432ad510dea6797b288671c6c3898bfc884b15b4a788fd6882f150c327441183e615742db43af8d020ffa1d3c6bf08f90e56bb4974a86af1c5c17b966111410c86ba08b92860f094430742b185c600c2143c665002a57aa0c2d241160103be37f86f70309017604482b129a6017420b84110166030c190405d8562) (ReplayFast.packedGroup 6 0x1f408792990246443408181a71e99048e00580a70512449c7759118820703840c08102821f3a74006810e81db449474e800d06b2077c88f80ed021f4abc083cf89020b3d344c98103a5b6267a076c01f001620dc01d8283018e11c489382810516106c211910d05863d32073c0e1224206040768e9c81c34484005820501c2039c07640178016106c00b40eda236002c030800d2f8a0f6c3c740e787c644741f88e9d00a6422c008800b024e040c083810120a2400c1ef84dd09be149c89194310b3e069c7a687ad08761532030d2871e9900e65348a710c5e29aa008c0112242130400584d909aa446c28e850300c2106c01c80e1a0e23a72061c0b526f62ac205ac62f0c5900e600680d700725f143c78795102e20ec4ad839f074644741bb837b223e44940449765050217ac89390d31c0a1864785406189b2446c00891210982003405a911d06f2030c0708e9d00720184be240e18a3a002c83840c389b2446c0058016816b146c28e84d922361304006800b07d63a7489280d700725f143c78795102e20ec00b800d14e20e8c14080150c5e18e48938a6b0d1e29ba030d1130f1d005e21680971e99004626c911b002e00441f984d50a3a140c28d8e9d224a097c869806101864d3405a40c3a23e003400a8a71084e43147a640b5a24a07bc7c78da880c3030c05a8fa0802f1364008800d0016117c24f83f30a3a140c1f3851b1d3a0114892911d04be434c03088932a1249dc00b80e10d2234940f28b6881c3014426a81652006137c891827506321ccc9bb406187e6003426c8011224a011428d85030a3a0fdc070801500c22a9c5388abf0ab6001c5628a8f0a3611cc2b6842524e219cca498b6881c3103c00380c3801a167c5429122816b4ef4b6c404989563e22008c41b09821364091820522360fcc74e80112115005e54481eb151d00460698039001a0f9c037911d0f1e205c4ad400d801a422c0a9801122ca4482008c00d2116054c00582010022054c95d800d2116075480180111d3a055c9628fac8023005c88d83e31e9a003484580ed03a641440ec9123223a0124073900309be043c88f801722363a740ab8fad09b2014c0eb911901c202d401b80c300b6034403d8153224a041488c9051024e250c63e810709f6084c32080112209012600b911b02a6002c024410f88463872082d1271a4a1afc10440ed801a422c0a9800b0401039e006908b02a6002c3f540e1a24a002c0a9801722360124b2d4017802e054c006838f2115005e00b84e6819310b43cd88b8802f3d3406480170032011c86991250bd6438c07083eb22390386216803d001a422c1e38379137e0e84692881526361de48918f9309be137406fc295200503260a980c8806f114422791272636448a006c1530016003474e8037200605548388fac8193002c40d4037a24a054c01b800d1d3a03241f991208193036cb6584dd03b650741f88a4f223a446c89183631f2616bc94a88371c1e235423d910d0d7e1074893828d223d00de01b80b3a0a2028e0d28fac81234aec7a64037801a3a740058896801b056c7d6800d018201a400582e905763ada006c15b1f5a054c0f480691c820034080814b0fb20404034800b0a06049c02891111d6d00360ad8fad00d20b844cf400b815e002c0d180371e9a037c04880371e9a037c74e80e3221a003489181a3211612b489080c90166028c88240b380b207142d7844f00fe0a147d882070faa0ad40fe40a3801602c41d7409182a60b3c242403781463eb40d1908b012202bc0d380368147068c0d6908a8123003400586ff0a920e1c005400d801a446c25680b3020a039c74e83d70f2a20ec3c987d50016024484580ed224203240518f4d01c6443407086cb0b5640f40fe912706d60da488c40e181463d34059908b01c241440d28fad0096002c006911b020a039c11084ad1d3a0f5c3c68813224202ac294944d223e0e2c98740e1801a446c25680b3020a039c74e83d70f1a204c0059121015e043c8e2948901c1028e006911b095a02cc08280e71d3a0f5c3c688132116002c89080af034e028c828911f021e47140a8c52928990416059908b001602bc06f81051e99003600683a6820b069c18040ed8386070488c830d2005028e0d680a280ef0694828400d8166422c0829003038201a40738059001612b489080c907c64474226807701c644340a892af1b8a441411280ed010201f488f9051021e0032076c00b00d202cc84583e3223a01dc071910d00b2041480181c1095a448422680c901ce05449578dc5220a024437f80ed2232029c8938421086a398a0a8c069001603240378eb7006a07da076c0690166422c1f1911d00ee038c88684ad2242113407380591ca61e34076410580160244057810b059e0542073c0b30122002c37e86f9015e054c4bc8e40816702c405980e71d3a02ac13640e18a520f72048c4ad22421374070911b020a024474e97c50f1a1de47c9821a87bb513488f430186024142082c1050123024410dc4ed22390246070911b01be3d342569121085a13747c9881d10520242082c4ef02a64da472040e1895a4484070844d07c64472076ce9d1f1203b47a640e189ba002c256912101c213b4277911d200604141ee8e9d283647fc10d43dd820a447400580c9016203a4073910d211607044d68285220a))) (q (ReplayFast.packedGroup 6 0x446c01f8001223e00cc88e837f08a600342d585b90a3e148489080db083a11ec41b92951032449413783a10c02178405a9787007101de000911f006644741bf845300be00447d6800d00160fb41f891211d3a449406d803500de007c087878d0ef20f446928eeb2232070c727910500ee3f0a040c001223e00cc88e845300be02040088fad001a002c88d808b08c60fcc74e912501a614ac981801f1a4a1e3425b88270506031c03bc1df00ed022e019911b0002447c890841d01b64474892808b20a2077c0488dd3106e20d494a882904de513469285292be9024600f800b0d8a1afc886939b224d022e00880a28067000488f800d07c6446c1bd83e72242036c20e83eb1d3a4494be2800f93c21e5441d863b10cd00169df859e800300447d6800f211600040d68f4c8003026421c9121001e422c01991230b5e113c002911d01b6106c23d83eb00023a72019c005223a003c84580111f5a01dc27681df00650016007908b00223eb403b8103013210e4890800522361134007908b01b6106c0088fad224616bc23d81a5106e000482892951d3a030c7c94053a402230a01bc0c30165003e002911b001a002c0458f4d006e117c21c85bf07ce127c88e83f300be3a74892800f01820a0c0489127292634944e1845b124e14ac04f8052812310e422f80890d26545420940539d3a4a5494c80d5221a064c4ce400f806e117c1f3911d000a446c04480111f5a00340058461251e44f4891836320a2400c26f80f9001e424a01bc00522360224006800b224202940488e9d00b2035cbe2878d0f76032c06f911d08ce0e2cbb28053200600dc06384611e4206f40eb912320a249b488c844f1eca0a5c147834f224e195c0cc8529083100de005800d01124484052809101be4474233976500a6400c002911b1d3a5f1495780c122423a7406b80590016038488c81cd132600dc97d8e4f2209038696c899280a705c40ea814f00a644f206fc00d000a446c0488e9d2f8a1e5441d878d0ef24abc06b8059014a022c7a6800b04de037c801829502e204140ea814f0032414403e80e103960724891911908d211841ad939281c31134044800b25320a0c063846b224e19ec1458dd3221a106c16140df889a0294065800d000a446c0488e9d2f8a1e343d592af01ae01640059093224616ec1ac846120a20a0c03e81c72531032e0088fad01ea03dc06f40a5800a446c00680a50f1a5f1474e8091830e0242052c4dd000a446c3bc87ab1f26447427680e122450246048808b800a446c0088fad01ce13740458187014a44741f9912101a210b47c9844d03564a54828883706260f2a052c3eb0117039c04580052236003474e80cb014a13b489180e123fe0a82052ce9d09ba001488d80111f5a003488e83150f1a1de43d59167014a0d8cb59848c81cf00447d680e703564142073c005223600447d6800d020a400c07b820f2246039c1f3911d06c6041a073c1052006083c89181cf00223eb407b805b00f6001488d800d001644840688109089e44742338f2107d60a0c93580e682131134083d09309be003e3da882522cd00160088fad001a00147a6800f07c644741f6912101a206b40d5908b20a20fc474e83150f1a041480183d9041e448a082c1090529026600580988207150c8cb409780223eb40ea81db012d03b6255806e81c300447d6800d09ba13ccbe69002800b002c002400f870a1374044800d001601ec1f183f107da447474e837d2242449406b8f89089a043c3c688370ef20f3c1e9800f1a4a0384235900309de448c07d908b01da44f207dc011091503b6097828302764462070c00d283647fc226808900223eb400583df1e125f1c849908b20a244648918461082e3bac14e841b224e4cc488640c9a8d23d32061c4dd09be030cb6590028187137c0ba409780ee422a029ccb913250116be2930d07f100ce2369765187a150c7c785a88023002c0228e9d00a63d3401980cb002200341f383e300de448488d92af0191004688e800b0022011474e800d0a3e14840038097224216fc1f685b90932422c88d8363224a034c2958601018634949a686ac812f004400580451d3a16ac22680d7224a043c41b847f1c1e1ae435f910d0f42449a022c18120e1005e20d843b01f611ea008c011002e002c0228439012d011600b804500a30fcc74e4045a24a3d340068f890f1a1de40348993133e0af4028801101c2446c00b8491008a1b3489389c3223a1f24a82404988be124436684488023004400580490202225c0b580ed024d01268018049223d03b6028899e8093005c00683f307ce3a7488e80ed00920412076c01707ce447402d84dd09be448c00b846307ce447422980e122360fcc892837b0102002c073878d0ef2204cbb786011a4a392c88c80ed2116394c88683c90d9a190411e849e81db05f43bb40e79d3a003408340e187da005a030d2a31e99014e00592868003071406d800d106e20e400092af0faa3e2493a8c6f1e9a0abc86992db2219005e890800d01c214440be818121163a74029911d07c6446cbe2878d1026005c89180e700c2414200bc00d2f8a1e5441d85af089e005c8e340e788da0d640ef911f02a21682030c00b034e0182029c0e102fa422c0b590030382060474e80592242036c288844d07be137c89180e700a6449400f80ed20a2) (q (ReplayFast.packedGroup 6 0x2fc55940b5948e3f6c55940a18142027428e82d3143a199c93e40a1813a1cf445e886d0a36147405080b500e208ac346800714e619bc93e40b58a2a140c28d851d269e102c0038a65150a5c2a050c09d0e7a140c28e875501424d3c13983f7016a290452a89eb150502d645991c1116a21548da8a431726295a050c09d0e7a140c28e87431166470445a831f14ce29445c98a3e80df147428a8a190a36001c037851d144501be28e870b00de028439b88b3238202d406380c90fa6530c53694cf156903261db85030a3a299c54594cf06762a22063c0b501870edc9a640b5814202d4335874324f902d638580a10e6e22cc8e088b510aa1d5403785030a3a29a454395a50fa6530c3398aad155615cc13983f729e902863aa806f0e16140c28e80150c6618e404f8a69155609cc2ea8a95246209fc2548a86813f0edc5dd406f8e16140c28e855b08ee01bc04f863924222a1a04fc55b0cda3a82037c4770ab6140c28e83b7177654bc037856d269a2a2a04ec5150a3a2862031c2a500c5026615a864680ab088c87c862880a3028404e92f509325c3404c89950b9a4fac1f180510dee1bfc25e862705fe02ac4a8405180a20274050851f09325c3404c93eb075214844ca82e925ea482402a85cd013e5c042a69327078a0cb47188a20813f534c04f40998142027404c85c10b0a4be204fc09f013a0264aec95090b81014604f80310132005404e82e905c654d494e8050816704640f892e6814b0b8c16840a3ad9217e2050c0a1013a12642e040a18a3e001c284834125e9027e04e8495013e5c34b8b954525aa02640da409f8a3e23d404e9545092a4b5404c809f08863a9c20183851b9a3c1c23485f500aa16248f992f92d124c9c00989df05d20ae204fc49525b61b5a04ec5bf0dae4bc491240998b9e396c97a81170b9e19849ae8de6812f4c447614091ad9e4f02045caf316ee0d145844081998a07e46d34077819a033c853406f8cca19dc80040618df60502029c22f04620edcb9b86f51d620774010405185c63f1a023c0071b8d011633586b903ca2d8c3859037117e2044635924125c62f9201dc3e31d9500e61a2835e806f075cbb34035ab5a2d4a019c1c91c9d003601985f90ba626542ff800d006a14dcb3d9444806b00cc4ca8de70bfe00d41f693b0806b143c0034033932a00cc6f3850f00621112019c50f1bce003415e8039006600d477a825b220500d6130825d1d2d00ce8b78ec104be43aa006c3f1001a17fa008d689064500368e1850f002200d401983a9001a4752019c0110a1e00dc0194039800e1ab201bd1c3006b1644062893480670034023928a802f1c342194011801a011c40d80ab1f6a17dc0068047103602ac1d491d4801b0fc4288800c801f277c855400da3860b8c177857f008e143c40d920901d64d3400396810da6004c6e0840d22b1002e0cd90b88003004474e800b0002447c00683e707c64484892911b01ae5f1420e837b001d00461f5800b806e00cc88e80172116000488f80111f5a003400591210072479c74e803501ae03b201cc00b224200dc88e8001223e16ac01c929b1e9a034421197c88073002c8908001223e447422980391d39002e00b908b0b7e005c845803303aa002c0b882028073005c8458001223e00447d6800d006a035c022806f22361e5441d847b0836108c7868f4c806f137400b908b00660044005829502e20094086810b022500ce88e80172116002c80180370066137c70891228067000488f911d200600ccba680111f5a03dc000911f06fe114c006800b103a208441491ff07fe04e48498f092f8e0bb4891905122320214775914f27bd00de801911d0002447c0088fad001a3a7401a803700725d3201bc03b1d3a00cc801911d09ba137c8918017211616ec0ec80111f5a00d4000911f223a0dfc229800d006e448406b806f0f1a1e543bc881310765dbc17983ff00a211f201bd11d002e422c000911f001a1f0401b8529087a0bcc7a6882b255e3e2201dc0111f5a3a7401a8033200603dc000911f223a0dfc22980172116003488d81070076448c26e85bb00a644843e0852905e620ac94a88192ede0e84318912480a7005c84581d90002447c229800d2f8a035c3c687950a56204c41d83e9289a219c028c6750a5257d48934037802e422c2dd81d9223a000488f800b08c61f04b6c849f0a524494179801f10563dfc94a8d252edd00ce000911f083600cc89080372236109c064403b807e459c01cc821104a47fc3ca820b2d6500de01983ed224100ce20d8001223e005c8458423083a3d34786911a802f00cc01c91210b5e000488f800d006e447400b911b008a132201bc037002e446a01bc001223e0dfc0198039224216bc06d8455001a1074022847b1d3a20dc01b929511cd005e01c80fb1e9a00cc89085af01b6002c1f8810f106e005a01cc033038a000488f80111f5a003401c911b007e01441f983e71d3a4474069806f255e00ea028c05300a100de0198011006d014e05080111f5a00e488d803f0002447c0198455001a01bc3c683e7223a14ac1ec900300a6025c892910d003e0274692405380160a24142828b223244148938087037500e60088fad035a018200bc0170f5900ce8918033223a000488f80111f5a01dc01c808109ba13bcba68053200500e60088fad00ee) (ReplayFast.packedGroup 6 0x39c818920d132a51941a3967304860fb404180072d8e0d9436b97048107520c75d40338b9a17e42a785cd028a59cc8e180852302039c041803307e902160a280a11bcd020e0a2945c8067470c76683ed231600cc8c4846b086d00ce06b844d00be1804bb7881d10424a543cc91ff01060b5446d830b010a452c8bd803320d1020e2e6872f230a03d497e808311123d9a07ac2ed01ea0434088965f203a41a47e381c702ae04d2050c5cd01ce533c39797d9269a028c05082d525fa40c41a39483003905162e683e30bed05065ba82b5161504ee33587051db904e639796730d661882097cd59280a3232071ccb32346322206cc00706c1034e0038be281774c8417e40b982ee05a4287832c80db37b403640b78256081420682bd214901fe1db8935283d01ee25984da80ef1c1c82f4025804a01dc7a1406780f602e445a806700fb010c39e406780ce01f4003897c80fb02e445a87f100f6243403f807d0e225cbc3c582570e6d01f6003896280cf02e445a807b00ce4b4405b807d00fe243403d870b067219cc05c880b25c60ab436086d112a902de03f890d00f61c2c05c88b50fe25cbc3c5825725a1019e03387fd0f9a243405b88c715d502de05c88b500f6243449e92d111ae5374405802312da0144b2386c112e9019e05c88b500f6243449e92d111ae537440580bb016e418cb238aeb0d82014403340bb817222d403d863d25a102de486807d00fe02da05cc007120e1fe4486807d00fe420449c40b792da001c84089f681131994aeb407b921a24cc03e807f000e24e403d85230112247a03dc8e503e224cc03e807b016e247c28b850b122a24642b081190946132c3e581b6816f001c49c807d00fe022646387c72556420448340878e0a5272033c07d00fe25d48408990804f009c11580670046010c0d94067800e2d3c5b18b0101761c2c977818500ce415457640678e06202c40697e5116e2d7489691bf16b6538459b405b810e022405b80b9065100b68c7901d1ece455c85a917d1a32462c02d81c10516517a015c32d040a42d4095802320b5003e1b0800e804b034c06c8ebe803b1974884866080334e842cd865e801b00740f184b9028a1cc427f81df001a140c9a58019280e067a00cc0070032009404a800d0a064d2c28483ed003a078c39884b9028a00ac27f40258a120034281934b07da1cc40a2801d03c612e427f8025000e00aea248442804b02c4281800d269610ec07192ed001a0074281850f197614241818511040a0fb40a283f100560e5c0038279065245a40978a7d025610341ae8daf00cd0036006802d003200940158ccc82574f149d4401d8e6212e40a284ff0a120074172812a825f1b4cac9412b828a0b5c016801913ae4132094d05b0c760832093c1270c6218d45574127955618ec55b412386a202f208dcd5b18660d14646410b8912544c3378cee80f359b49a896351681001e003851f003b001c292801c80db37ac8eb401d800e146c085812700da046c00e811300f1046e003810b024e146c08d806d800e0e040368943048a46c4b8d40798a6e01e409141278b4a001a00ec01d000e516c15f829f2459046e00e84f0822f0ad45aa41098e92432a04dd301258101e61e0976680cf0654552401d8292001c0858109064e0e0400e89890dad007608482d9000e1c7c287838d2ba60074193832b06621f1423c82e50702147c10286b92daa49e41cc91a711824bc472b979500f2106c22183591e4a06fc0334079800e1c7cb6a839902120b64287838d2ba649e49788e5707ea0074193832b05ca0e0428d851f040a046c085934b033a01e200ec00702120cac95d850f003a4bb4a9d869f25b9007638f93e128d2026c1fa801d02cd044e08981168247048c093908904ba4252093c253049e429a091d07720e6095c843411b800e0424195810b0bfe0fc419389950702014410288ed022e044c4764117a74e283a089c1f126f1043e3828c8082170b8c0844067869204a4033812b0572113406b942c821350c400341078e0a4baa07dc66f10ea157c1cd8852817f1994320801525a21c2c33b80fb082a22ec95388a924b60a242b18785017e1b1a082cded111d040e3878737117a21b445991c120925694a61856d1cd61a1434196310b6503fe2ff85f70dea0b8c3a040fb8c820a1a07bc2db132903b625d92e881cf17649c640e18bd20c0a06fd0090429036e38a875881a31c5c77340cf8e86357a066c23110c9032e9b786f125950326424881127c5031e3fc8236817f03742278464816b1b64ad740a187524faa04fc3bd2372270204ec68f135e266c368406f9d3622fa01dc03b27d501866e383451981014e1d88a068053147428d80291441009e20d802680531474029806f14961d242818a8d013a00a4557802300861cf493e88b51fca0a4c42a83b1140e5cec54c40298a3a014c0378a4b013a15743a48503151a1c3c47b83b7013e1cdc39c88b510aa5cec54c8031045e046c0144053813a140c28e8053003e010c00a809f00462a1c5189249148e410c4278269016a12045594053814214746059737017e140c28d800700a60b9c03040a18a3a02842818a87013a02fc28a8a5b0e7a22f4436856f20b65c2c82494050aca03fc55940bf81420274281851d00261cf406188b3117a22fc5438a3114b6470443688112b1a)))) (q (q (ReplayFast.packedGroup 6 0x31d4ac987390bf63b246c8813102be016493e8b59017e364a00dc1ff02f5001628a83b10a3a140c00d92bb000a0fd4003802c800b14542578503090610e47d080070009006ea5a85150762423c28e85130022049408f928b1b5200aa008c3b10a06106c28e80110926123c24882bd006e006c289908f095e146c1f9802907ce001c1678125023e09cc0b2830f040a4a1c08997951b521ab485f8f43004a429c85d8ff9219e00f41c1828b08b63bc200dd7610022123c24880070a06167c28e8205003e00dc08980410e0601f400d88b521660f0c1ea866b0255006e172801a8083167c02f401b85c600dc28e8011091e044c24880070a06167c10282bd09060ec426d83f307ce1bec02092930872006c7e881391b5205c2020d70309b61bec7e4805729de00840738da90012421c853824f212900de1d8893f006e100481c40378a3a140c06f402d895e5d947d0846d00090046016804b0762004428a851b095e423c289851d059e40e4092811f057a0814089830f1b52421c85a90a701e64362016c04b002200a41d892130a2a146c257908f0a261474281956d000e0b3c173811f02ca0c3c3568041270a4d146d4831900f600dc95d9209005901ee1fa8f9524064e02020c04123a9012e00894b5076214548478503000e00fe934902504f9004601f8011076210fc90383f4807f147495d87e8802300441d8843f0fd200fc26d804b00f6047c663407b8762136c96285150a3a4aec329813f05d2044c172807a807f135428e87e907625c0c281803f009a008410b80a4807f1fa437d813f0022197425981a10a3a19043f492bb002214541028113000e140c1d89703087e10240c082eb0052130420d803f0296187429b405f8fae02da01fc59f003e02540578e291cfa396473d8e73007e017c1bc80f90422029a057c59f00b23e3412d8daf214a427c8209097060a1164108816d2139025683a907f21064214737907d207641dc142837901ae1dca03dd0791cee096c84d401180f60ec426d84b3087e5c0c3f4840903021474281801104f20be40a840118dee006c10f8095015e004203dc3b1087e5c0c3f484090a3a4aec02592c500f6145407293a126e24e5410c81130f6501ee3f4804b076210fcb8184090302147428186f72372087c025809524d2004603d80070021060637f8eb32615052e1d8850307ce221a03dc98300f6052a0b8c079219903ce0c580f280c7173c0314157856a2c6a051c031103e40d2024cde72a6a5d2c33985cf01460cd400397d900a20174181833d02ae012488892672626010c1af8d631ece380439c918b086206020abd34d0dae0fbc4c941239ef205c2088c0032155018e00e806304ee457a00fc01f0a36001c5a68123003e147c56881570a3e143c292811082af2c8c5a081f906e6143c5994123aec2007a088caf9192a295c0ab8c8a819b19bc7ae401f803e2d2a062c7210221007e00f807d117e20440038b4d15d22bf47569055142e14845a0401f8046007c0508bd0803f007c06280cc803f001c5a68743030e007cada8414803f2d2400f800700b6061c5a6870b0e8648bc3358ae9168600c4118822f0b9e533c1d9914d168a02c409194a7012a2b4422b8e2526a505f68a693ab08ad007e5228193148a05f40038b4d0e8603d420a8ea10306007c0118637019a35ea0bec19502fa2ba20cac7510327001c5a6870b0e862d24b298b1082fb05f44898193019b0334009419380fa22fc408817d00a2244c0038b4d019a063482a95ca830f09c428a8c2c810b113c04240cd8062173c0038b4d00a217dc06680c31cb60e5c20f81870c6e2d120c3c23925a222fc59188112e5a2ccca1d8ad115fa418c5a04181808631e467a81f91ec505f63ed8b1081430284176802300261c44381817d191a001c659818115f248c425188b511661fe48e08c09085606a4710418181420bb40118007196605f46468c0908560c244048a5b0a32327a0bec17d01420bb4011801303025384655418181420bb4011800703ce32ca0bec2ed0046028400387110a062be42b08cb30e8632bc8bf922e81430bb401180a102ef001c5b140a182fa0ab405086d105da008c0c2817c81430bb40098023014205dc831817d055a061434792f51b1d05f6b238177901a22dc8dd40a186960bb4050817d055a06040bb8233115106060be82ed004606120bec6010e221cd40be8da900de1cda0bec2ed01420d2c388878302ef54a4339834b0c021c4439a95af055a4bd46d440a18c6e008c3888737117e204483187110e6e22fc40888b30fde22ec441834b11521a0c77089dd27c60db40f881ed01424a3411d965905ea1bbc16490930c2105d63198eae82e35da4bdc40839076020a0b5c39b054d059e1a292c682af046418840c983e20324815408792a6204404341558ae2021206ec28901ba02120a8d1cf116244da0a7caf10cca2bba095c747065d03fe11d82e30001003e196800e80775d8407f83ed007604ac93c86cf000e592cb628de72d320ecc02e4149997e2e741a88c0c828b0d8402e969882571b5c1f680fe801f04ac00741358c0a0b7a088c5cd072a188a081c2b1006503d603e88b5008606e2033c067020502fe03380be814f019c3b840a180ce029a042c0672631020e03387a8806717342fb83e328ba533c1d48033003e0eec985872f0b9a) (q (ReplayFast.packedGroup 6 0x1c0c114886f002200ac60b8efe8057004434d802c80530c6c00940258052004c2ea872f0e02128403e88b510aa00540088005000e00943479785026e47941fb8303005500960028007002600a42ea872f0e0201f445991c1002a00440198025007a19cc5b1803511e100f62ea865d23ca3fc425f810d02a100d62b28033091e16ac00a80070022004c2ea83cd00521cbc3808b6306be0cf401a8d570aea007c20592130a960ed47be85212d9603ba01ac35f03a2106c03e88bb0f0a010c008804512462cdc36486c70af20adc144803c806700540038011005201f445991c10026175401988eb0ce62d8c47893b3169d00ce0028303000e004c01485d50e5e1c04250807d116a215400a8011003e3fc41e1853907ee3f42015c01f078614e2014c0130baa24249f8801f002a001c00883370e5e1c04250802900561c2c02194e10a120c0c6a587388057004c0038043002a00446cb8d350aa604dc6db80452d3900a600985d5003e001c03e827f002601f445f8811002a0044a708cb325a636da00ac0130062040c09193eb002a0b8c15e83f11325005604880138052004c03e88bf102222d4003802b0e06005400294350606319443780352b6e0bec82a814e802b00a4018822f0096004c03e88b5000e00ac38182e918ca0054acb886f01c2361c1814015802600a401882e30066001c6328015045e012c03e88bf102222d4015870300a6504c4c9886f055a0634adc92e30125014e0708052802b004c01480310056001c8e1801526720c942c880331ac6004c03e88b50e06319428e830310de0634adc959701260d141264015802601f445d87df005200c4115801500d2099c156822f0096001c05580eb0dae0ba40a0837100f500ae009802900560144003810302822dc45ba888d16d501ee00a807a805700ac014407bab2e0922015c5090a2a1c2c3a18051002a0cfc1138644805300ac003800500e24e1403d8029036101ee0088db3002a0014a90927d0d363a8428a8d96805300ac00280710f4e5bcc015800500e24e143d39521002601f445a80290b1a3e82014c703005101d600880748057001c008801300f6020ca909593092a2bb45b1802b12c9020e0088db3002a5a740088561164d01ee18180111b660054b4e801116c601f445f8811002225945768075a0aa2d3a035c73d117a21b43db88b510821574008886b03e625a408c84d1205610440b185a30996113c03581cf094e0e842c0885f1029017e7ec88bd10da22d442a884104d50176b4c805d067a473c18b875a80b3159402bce17003d014e18185db1b0d012e118803080831474181403d810611ea01cc8bf102222f443681f92e160d4c1b78375089e074406e403783f24122015c07d117e204497195330071009624784090749008e37a872b0119008603e88b32382010c1af924d296e19cc0104011807a001c8368041002216ac011807d116a22f445f831f10da20440158025000a0c0c0838036805700442d5803d0c7a001c2f0917f161600ac0078ea0808300f431e80070bc22bc45f28ae115ea0ad438592d1259e3a8445f881112a616c4008403d8bc21ae4011801100fa16ac45e88bf10da20440038027007a24145708af515c607e4385800506ea0dbc572828905660d341a981552af100f600885ab0bc2009c003802300fa22fc40888bd10da22d442a884100861ae4381855d119e00dc7388b0b005600142488af9015a007c03a9213067a0e5c268975d141e1a1c57d40378aba41540fc8937163e0dd41b78005055e0acc1a18b3106a602142da402b80462bfc03e906d15ee0c7c45a402595c62c7c1a28024802300ac28a8010805304ac00f4011804600dc0258007008600441138561091e2cc4572834500510046003906d009601f445b88b50bc21c0c008886f0cde199c01e8b311a362dc40bf848f167e3ce4909403d80fa22fc408803d2b260104577403d80a62b945788ae30a12126401e8ae680a701f445f88111166470401c84cd25c619cc2b282ad256a55447ac404b800e01f445b88b500861c0c57c856115c22c2c8d980fb119e2c1c57b8e710a12126457d803d99ca484a01bc0070046010c2f0801f2e42155c01e803712ca08fa01bc557000e01f445b88b50e060044095866715de00dc5b8404180720904971403d803e00f457c803f0e161cec2908a0e807f001c585403d803e155c0039721004601f445a8855116e178400880f5007a2bd468d8b751662065c3f383f7248500f600f86410e1600dc572873b0a42283201bc07d117e204445991c1116a1fe402181970072445c26692e32dba4204339845d051607b40fa82ad059655444968e448057008c03e88bf102222d445b804315d62bfc01b800706062d6401591b300724b8c5aa8673055a0a8a01bc0230086147457f8aeb0226445c0038b58805b3d6407a402b964a03ec5894029a1e63d1c770402582ae0db2010c2c1003d006e08c9541205500463829192801f0c0c002c51b0022145400d8023000a140c003800f000e140c00883b1127e533c81c8733045e08c404f91b90042050c1c991e88037147428a80050022140c6a2400f8142130c1e18bd917862e640fc8ed0800b001c28a83b1211e140c002803f2969001600294cf00a60ec484781150a2a00a400885030a3a006c0078023002a1cf445e87b71b66) (ReplayFast.packedGroup 6 0xbc24887310cce00d416780d70146033438083b5001a0d5206bc00700621424030403dafce00f2030c04100460c7401c403d81ae00f2010c061004103762b2856900ad035e01b80070062035c046808b2865035e35c807d0cd60356a678008818712943a180c323a50336052843e811f42ac761808f02b64c1c7df40cb80e2475a061c747115e216c2e186e3032102fe3828ced0ac651ac06640b7a476315a057c56d0696032a056c631178502ae31a863117cd029e3a188ab24520644a5f871307ee5e14046401f8a96007a052c40b003d028e25a801e8143001c69a407f8a3601fa02dc5590551003e02d8515001d016e2b08040801f003c02d409f83f200da04bc631085502560b9814c80ab18c402a400980122d8203fc00900fd024e0048a2080c3002403040478012011a045c00901150206004808081230024b3a408d80122da2042c0091d49020e00483be80fb00243a6407b80124ff203cc0091b4901d60048fe280e30024206406f80124262035c0092455019e00489de80c70024b47405f8012576a02ec0092b61016e00494e480b300244984053801230d2025c009182101260048cc0808b002458e4043801231da020c009165d00f60048b72807300245ab403780122c2201ac00916dd00c60048b76805f002449a402d80123312015c0091ad900a60048d42804f002460f402380122bca010c00918cd00760048c2e8033002456e401580122cf2009c0091a8100462ad816a801300a400e8019000e01f445f881100120c940088161035e00bc971969b03e20ee2008c0290032001c010851500fa22dc381802d06ce41b444740098026001c0088015005200742e7801900e208bc0048021229a008c15e85151d0601f445f8811116e1c0c18c8027066600ac016814106ce0412016c019004214540148043049100ae0b081af005e5a6c1a28f28804f00a400380150026007400885cf00120064038822f2fb200848a680230632000415e851502025164237809701da387c07a8161035e0d14017402381823f341554021803a0064014807100fa22dc0038703057a008401181412ade223c1718dec8047008400e8019005201f445f8811116a010c3818743004621bcab980410226254a012c11715fd008e6788ea080430074003801500260044bec8029003201c42e78e251ac601f445e886d116647043a88161035e008459d803716a900863a8874b002a3524b29812129862c3a008c0190042008c00e800700220064014807d116a1c0c1148f5910dd008e00c80110049007600c8071002a004c00e82e300425f642e785f721ae030c6798063080e0122010c011004e2c5200ec015093200640388013023a01449c2802900fa22cc8e088b5000e004439a870305c610a4114802510de346c010865d003a19cc284852106be3cf4168833d0aca0b12010c13d02de07848834019805201f445a88550086004c00c80210a42091c2848011000a01444a2801f000e1cd492183f7075a1594aa281e913fe15d408d812e8043006435c8005083600a403e8007002250d40108d3513ea2d6401c8cb28043004c00c80290046001ca1a80050606106c03e88bd10da010c00a80110056008419e8687023600b42b6970a805b004408d8cab1316019a015c0190052001ca1a807d117e20440088aeb00ea327a011c019000a106c0148043000e004c008943500462d3c0088005000e50d4181807d117a21b482d85b5216e0164a4f4023802234d4559806b16b1006600c8013000e44d40088b628033004c003805b005201f445991c1002a0044011801901462d6a00cc743002a008c014870300fa22d40028019060621bc00f802b002234b402f8d4a805744d40094019802a001400980070031008e0098007000a005401580198032008c2e78031009608bc1d9817c8047007c15e870b0052010c0038011030a251407a9157064a01149f28aae8033004c15e848f000e016c014807d116647041678015011a028c205802324261bec2ee8019088658bc10e402b8e86004c003805b000a106c014807d1166470445a801500221c0c015808d0146102c37d85470aca529c6c989ed1a625f4401c917e80571c2c002802900fa22cc8e08007003e00b433c94a702ea5e3403c833d164a1a1c015402d803e004c0028011226a364c02f8d308057017c39d8a18805300ac00a80072b8200b401a802915ae2d9c581806f206d00a601480310026001ca1a8144806b00b40158029002a00d40288ad71606539c5a8403596ce0ad4581402d805200c400a887f01fe00b4015912d1166470400a8013005200c411780072b8200cca1a805c80672b6c15a8ac8805b44b445f8811005200c4115802d006600d456492c10a42282a01ad12d117e204456d8ac925a62b4a019c029006208ac016912d117e20440288ac92a9a2b4a015c00715be00a4018822b002a001c015805102822dac016c63704764b94896402b800e00a4018822b002a004c43f85cf2b821904008802b02a6010428e802d0c6e08ec8968001117622f417387df10da098c132814101aa1ae42fb943527c237a47aa83150e722cc43c7877f16162d642188352805b00545b5402b802a1cd4196800104762daa012c5151dfd005600a8025005300440508ad4804b0b3c00a8029004a004c2ea872f0022001c7ac807d116a))) (q (ReplayFast.packedGroup 6 0x1b3c0a38b3907e60a7400983e1006d01160148302806f00141c8856d16a100ce33986cf028e0f9cac540318eaa19cc01880331732003c5ec801d005228c4215830303f648cc4cc4033806219cc00280330052003c18180370e0a1d54022875712de015c5ce86670d9e1d0c23980a880af003c01b8ac7008b00a4181801d0e0a1b4436782ad08e6011402e8057146a0164506405d8e0a2f7457580598cce5ea202bc1fb05e23eea022c01d0d9e11cc3828b79173a289c5cb86671f8100ce5c38b9b003a28cc36886cf055a11cc971880f10da00a40078bb907122f6a018cadb057a1d541b0801d000a19cc33b803300620f84027842b005e0124007863b12de429c0fd943f173900c60188b9914620124007909d03f62f62018c63b22c5001600286730042011436786d12a5203c4018404587ce1b3a002c679000a00d600c8ada806319cc3688755028e444414d8013026a1d5c7484005800a19e458380050cfe00240188cad0e0a171411d82ed0eaa30340a482c700ad00c63aa82ed0ce61804bda95290042002401881470eae025c009823b228500c630086732f6a051c3688299053a197cbb28134800b0d2c176867f0cf21d0c00e8031006a016450f8b6d00ba00145968045001e2d52022c1fb0089017600e8a1f0e0a2c6c7ac865880b300d41a5867305da180411d86312f6a1b44367913301e2444201ac0310ce600d436882ad235e2bb201ac0310cf22d7a018c01d0cfe19e433980090062003c50f892f16da2d5480785cf1bce02bca6991d5006a12e459d40578e261d0c17b87f10f12229c46f802115f61d74251804280030254000405381720002028c1690001012e99d8000806300c40004049800206240078204808f1d0cacf92c7069600ca022cadb06e63a2406e8b3a8087003c020c029164900f62b6896e80770e0c2b695de8073007410240098076002201bc09d001100d6411800880631cfc004402f8e420022016c2e7000100ae00c83608053146c004402785ca000200bcaf9002e00640078b25004e3bb45664027800e007400c8bbf15f2003c5928017150248ec6184017802e008e0078302802f002400b850f1a1600640048bb115f200ec68882b5000e3454aa595a708ea343c33980c516710066bb08008802f005c0078b24802f005c00480070a1e345200bcb2100125d843a18af903f21c1400b8f5d02ce2df200bc5e115f22e94a058acd01ba3a22006cfd304c238ca000c01701b2002400c800d04960002006c9e7001100062928001001a008a00cc0d9003a003400c80230012279cbda8000803300244f38018804745ec11a825304ae0964876920922a10066010800d000e003c0099179003a0304a5880190046007c000829b07724542011caa1157615b459c40218a1e002200fc23b1476289ca198a36803b14940044019801a0444047400d801a005ebaf8008802b533ca3888f4801f147c004400d800e27a2004c00900fe0032004c01500d6003428a80090e0a005c3a18037001e006200ac0050019004e0609246801b003400a800f003a004c0248707010a001c02387430042475a00ec01f001e00340118af9000e00a415a801d0072026497186730dbe32ec40580c72e95008e01b8023000e1c1c0078015001a01d47cf880b004e00b419e82b52582024c343802b1216014a015c33d0d0e001c007800d068a242c015402d801e001c03a80ca8047003c00a800d000e01d47cf880b0046009e03392cc804704640498007064a0af4038808b00d9007e0038035003e00b40188043007a1c1c00a800d0cee003c044889b00e21b2431a863b01aa023200fc015006200f401a8707001e0224405801f0cee008a00fc00f002a0224405801f004701bc4a992c1005e020200fc00f0112226c00a800d003e009c01195e0803f003c00687450ea61ffc04488d7068a1b6c9c4875f07ee1b9c2b296dd031e065c00f403d802a00f401a4031806a00c400a803d805201ec01ccaf9001e003400e8063056a02d404c4031806a003c3838031007200f4044880b00820ad496085110125010600687070cee1d1402984e9019e024c2908aea807b012c01cc0310e0e00dc007800d0131008e0418635299e023200ac015006e008c003803100ea014465d800d001e059c0f8802f8a42024a00ac037000e0034181801500be010401c870710de202c003803120aa008a00ac007006201041818015001a1c1c01797850baa02940538038805f0c0c0068015006e023402c8039005e5f9c004402f8e261d0c38388a510f222ac91485c50c6201949c88397092208b406680c3297e04b478780fd0ef60d2c1a282cc802b00dc006800f002e1d0c0178cbb115e211c437880b001201040038045007a00e402b82fd0029015e0118ead0a1a024a01ec08b21a100be0208017001a00dc3a18051001e1c1c00cc86f1016008c82a8038802f001c018400d801a001c03e806b00ba01440188023002e005401180390b9e00dc04f806101a2028cb4b8018802f01440178038801b001c006803d0012199c01a8017002a015c011803101164a14052924280af00c4006803900460054017c037013e0c8200bc03d00f1003601e8079000e003401e80090cce00d4a70808d002e1714011803101220064163874f04763b641ab87f10aca14cc02b400d807a01e401b803d0012) (q (ReplayFast.packedGroup 6 0x92002c00f000a015c013800300422ce400b802b194200640648bda8057014c2024027809e015a002c057000a0074013802b001e012c0178021005a017c57d402d8ab20132015c009003a009c02b80050c6200840078a5b00622a1c022804d00c1009e004801900ae00fc03c80350042003c0158631015a01bc013402b807e015c03c8035001e0194010801d00321d54016802b00a2493c7bd803d02b642e401c90cc807b00643aa8fd31fc200e601e87e4805b00fc007803904a20124474802d090d00e6010807b2016056401c909480f7007400c8051249e3ecc0ad9094806b002400c80ab00f600d438980050cd601f48a3889b113a21d44408307267d01f612a825b21fd01ee00480190eaa2e645f3842b286501e602b8021000a01e401d8afb080a003c57f4079801208ec00294dd0696002c46c86310fe62cdc09882f480cb0064bda405d801205da02bc007003a006400b805914ca2e8c0108afb00ae006a02cc037000e005c02c81f10042006c59f4059800e006456f4037800e00745114033800e006456f91af15e900be003801d003200ec0198037001600ba025c007003a2a8452c8061155100fe0048021001e000c003805d00ca1d0c01f803b00962bec00c80130e2a128c2028c9f172e0164650807300ef328c03ac5c712de2bac16386f31d8d00fe02e80750086019400c803f015e007a01fc075004200fa03ac009004201d459b80750e0e019402e800f008a000c010807703f60064009807b00e600643a1807d00f22f1c337951680fb00643a1866716fe4b1a03dc021167201645674079978e3364ad382ad25d901de03a800f00422cd203ac06500ba003c00180190026101400c80c915a501c6007800300df002400c8013080a2d3a032c00900ba001c0078065196600346cb8019016e2faa032c05d000e003c00e802100ca2bec036d75b000e00645d1801b0075019600b870500ba001c0078045004201946a981fb00322f340368cdd0cde042461b406d800654ec33992ed055a01740078021000e354c0fd8705008a0bb402c8b39009201cc6e78d670cce026a035c39b0165019e0038baf19ea48ec61040658032001c56f8007001e0074bad801b00b9018e0038b6a80bb0064004801d0006001c0278021152200cc2518ab300ba19cca9d8a730cde0e6c17e884510f2019455d807318ca51b202ec009003a013c00180071476003c0108a910066128c559804500b22aec0398ac10e8a199c023946d14e5011e004800714ca011c97682ad2f56283202cc6010c6208ec77a90c11d51013e007804500060074010804f00762bec02c8a58809f0024007801d008a008402780050032017c030804d0062017401740618012006454f805d145d017e0048019150e28b402ec6310015013e007801d008a000c0108017009e2ce45508059809a014e00c8012809f000c0048019002601cc0238007008a013c51783ab200e58849c4404f8032004c50a804d8e2a15b402d84251fae0e5c23988d907ea213427140298052038a025c029021d011e01493c8807f00a4590403b80522be201bc02914f100ce0148a80806300a453b402f805228aa013c029176d007e0148acc802b00a4050400d800e00da004c0090005002e002823b0696537460188d90dde3832001c0070006007400c800b141a013c1b08749057a00348e183b9143e283c5058a2322c618ec1b695a70cee286c408804a801b002c15e800700320d8400e8003009e0e74006804d003251e4058951d002a4d12006c019000e0074001804f06c20af4024800d077242740d68f5a80170af40138049003a000c00c8007009e0d84148800b2576007c007802f04f600740248129001500be01780f6803f001c00c8361003a000c0278a0d006200cc00f8abb156e28cc15a954b2b4e458c3c58ab50ce604cc0934033800e00641b0801d0006013c1dc910e806300740018019000e29945308a27017a2972001c0030232005a012c02906062fac6ad8d9719660284098953f2271008e0148af9176e02bc68540038006003c01482bd0032008c181802515f200fc01995df00422bec01d84a3080a00c4361916c806700a457c8019008e2e6464f803301b6008457d403380663ef2023c0190c763ef456480338042014c8088afa804b001c15e8023004a05040198b62806f00846ad403380520c0c31d8df5027500960148023003200cc01b866b0e0e0c0c02c802503f6011a02cc0290cd61c1c181801900b211045694059805219ac3838743060607ecacf403795aa2d3c0578021166d00ce0148023164e00a459281fb0e860c0c0434023805200640a98007004200cc57c8afb006e2e8c0988023227221243dc815d00af003cbad4037805200840198afb15f200645648023227220fc3f78c5b15c1008e01480228067000c15a803300420af400c8003000e015c5678717006d015e003800300320af40198715006d012e0148de711ea565c5958077163100de014874306c227a41b691631f7237bcad7880b005a19dc35d886f1bce23d4667403380420064003814115be2cfc4f4915315e9000e00c800706c200cc15e800d000600dc016817920f6427412e90b8806f3ee47e98f9d04ba012c7d3400d873a00b40068fb880674d0ca559656802f00a400b40138ce654a4339800500661d5401086d12f6a) (ReplayFast.packedGroup 5 0x1e007400380050012006400b80110016003452c8c9f19522e5c0108afb000204c41f983f10006008c0098c710cde0e6c17e8f1b00aa40b44228ca10d1e2214b268ca28023007495d8004801700340048043003a0084007805900162a7c0388d4c8017002400680590e86002c0218707000601cc0078045004200640118053021622ac8e08bc100120034005800300e6003c085874300861c1c0228715094651b4b61938880170034007800716b2000c006800f00360104010800b00120034013400b801a00540088023001e006c0208045003218c4005806b174d006e006804a8023003c004800d003a00640318743008a363c5ed8aa1017e008c09d8d98801b000c00d85ab000e00840068afb003a01b4532400d801a006c02e400d80220084003800d0036005c2d580450032008c5f88bcd175e01cc251866f07362fdc9d24011800a001c00d80170e0e16ac02282ed003e0124039801d07e2008c01281fb2b7200a41cd80112176377412e959e80530084003801b0b56019c66e402580460084003801b002e16ac0228a91158229cc25187450cce556a00fc00d0036018a006c009002a006c00b85ab008a0074003801f004a0084011800d15222bec0358cdc804b006c0038b0b0036001c0a08032803f000c00480170036001c011801f18f200a4659866f25ad007e00d805d0046005c00d80190b56171431889c500ce007a011c00525da54ec0748f76803f00dc00dc0150006008400d80170b56011400f802b15f601ac0028003003e054c95d8021002e00ac0118b0e803f001400180210036005c00f8afb003a014c02d92bb0736008c528401f8042007400f8a14804700141f89004803f000c029856d1dd23f5a00dc0230012007450d401580d20016003801d0042003c00c801f000a00ec5328ba315f65d6c00d4005803e006400a8705000a000c0398007003a00840078017004a2aa40698d531b425884251874500e9009600f8019000e2b7c00b801f000a00540018073000e003c022801d004200fc0128a911582199c0238a7305ba097c05d4025803e001c0108b3f03f6006c00b401f8032003c0168041004a007a016c04f0032000c010802d00562b3c012c04f004a07ec00180532a0500b6010800f166a0094027800500061d0c00c801500e6003c0648bdd0cce13a2012c04f000a000c3a18019002a1c140398007001e008401d8afb0e2a128c0158077172d005600c8015009e008e0048019002a0084007802500460102012c0090006006400a8021001e0094013c06f1a9900960048021002a000c0158b36802b00240078007003a008400a8ab30232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40735 : (runProg 6 (evenMask 217) (s40735,get4 s40735 0) p40735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s40735 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3608,Z7216,(R u1 Z4 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4708,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1897,(R (R Z5511 u93 93) u96 96),Z1897,Z1897⟩,⟨Z2613,(R (R Z6563 u28 28) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,Z7405,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u93 93),Z4867,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2056 u36 36),(R Z5611 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2838,Z6790,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4195 u22 22) u86 86),(R Z7559 u116 116),(R u65 Z415 65)⟩,⟨Z1370,(R (R (R Z5241 u22 22) u86 86) u96 96),Z1370,Z1370⟩,⟨(R u108 Z2269 108),Z5744,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6889,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4428 u96 96),(R (R Z7752 u28 28) u116 116),(R u108 Z587 108)⟩,⟨(R u1 Z1674 1),(R Z5423 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2427,Z5827,Z2427,Z2427⟩,⟨Z3328,(R Z7051 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,Z7259,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z4782 u22 22) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1927,(R Z5541 u93 93),Z1927,Z1927⟩,⟨(R Z2660 u116 116),Z6728,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3830,Z7438,(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),Z4884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5633 u96 96),Z2083,Z2083⟩,⟨Z2862,Z6811,Z2862,Z2862⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4228 u22 22) u86 86),(R Z7592 u28 28),(R u90 Z480 90)⟩,⟨Z1392,(R (R Z5268 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5768,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4529,(R Z7806 u116 116),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1735 u36 36),(R Z5441 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2449,Z5849,Z2449,Z2449⟩,⟨Z3384,Z7076,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7296,(R u1 Z45 1)⟩,⟨Z958,(R Z4817 u93 93),Z958,Z958⟩,⟨(R Z1973 u118 118),(R Z5564 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2719,Z6751,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),Z3866,Z7474,(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z4900,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2136,(R Z5650 u96 96),Z2136,Z2136⟩,⟨Z2885,Z6838,Z2885,Z2885⟩⟩,⟨⟨Z525,(R Z4318 u96 96),(R Z7625 u116 116),Z525⟩,⟨Z1555,(R (R Z5285 u22 22) u86 86),Z1555,Z1555⟩,⟨Z2334,Z5786,Z2334,Z2334⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6941,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4596,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,Z5474,Z1757,Z1757⟩,⟨(R (R Z2504 u110 110) u128 128),Z5868,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3446,(R Z7131 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,(R Z7351 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z989 20),(R Z4835 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u71 Z2010 71),(R Z5581 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6769 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z3918 u93 93),Z7506,(R u71 Z362 71)⟩,⟨(R u90 Z1322 90),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2209,Z5726,Z2209,Z2209⟩,⟨(R u57 Z2938 57),Z6864,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4366,Z7700,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5301 u22 22) u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5809,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3254,(R Z6992 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1845 100),Z5492,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2560,(R Z6343 u116 116),Z2560,Z2560⟩,⟨Z3519,(R Z7170 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,Z7224,(R u1 Z13 1)⟩,⟨(R Z809 u96 96),Z4732,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1903,(R (R Z5515 u93 93) u96 96),Z1903,Z1903⟩,⟨Z2632,Z6589,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7412,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),Z4871,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2061 100),(R Z5616 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2849,(R Z6796 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4200 u22 22) u86 86) u93 93),Z7572,(R u65 Z424 65)⟩,⟨Z1376,(R (R (R Z5245 u22 22) u86 86) u96 96),Z1376,Z1376⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5750,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u108 Z591 108),(R Z4440 u96 96),(R (R Z7757 u28 28) u116 116),(R u108 Z591 108)⟩,⟨(R u65 Z1695 65),(R Z5428 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,Z5835,Z2431,Z2431⟩,⟨Z3339,(R Z7058 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,Z7266,(R u65 Z30 65)⟩,⟨Z859,Z4802,Z859,Z859⟩,⟨Z1934,(R Z5546 u93 93),Z1934,Z1934⟩,⟨(R Z2664 u116 116),Z6733,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3837,Z7443,(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z4888,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),(R Z5637 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2868,(R Z6816 u116 116),Z2868,Z2868⟩⟩,⟨⟨Z493,(R (R Z4236 u22 22) u86 86),Z7597,Z493⟩,⟨Z1430,(R (R Z5272 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2295,Z5772,Z2295,Z2295⟩,⟨(R u121 Z3056 121),Z6923,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4552,Z7822,(R u14 Z656 14)⟩,⟨(R u100 Z1741 100),Z5458,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2453,Z5854,Z2453,Z2453⟩,⟨Z3390,Z7089,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,Z7301,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z4822 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z5569 u93 93),Z1977,Z1977⟩,⟨Z2735,Z6755,Z2735,Z2735⟩⟩,⟨⟨Z334,Z3875,(R Z7481 u116 116),Z334⟩,⟨(R u57 Z1251 57),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2157 u44 44),Z5710,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2900 u64 64),(R Z6843 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z540,Z4342,(R Z7646 u28 28),Z540⟩,⟨Z1559,(R (R Z5289 u22 22) u86 86),Z1559,Z1559⟩,⟨(R (R Z2344 u110 110) u125 125),Z5793,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6954,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4612,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1777,Z5478,Z1777,Z1777⟩,⟨(R u57 Z2518 57),Z5961,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3452,(R Z7136 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R Z7360 u28 28) u116 116),Z141⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5585 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2780 62),Z6774,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3994 u93 93),(R Z7520 u116 116),(R u71 Z366 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2217 108),Z5731,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z2942 57),Z6871,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z575,(R Z4392 u93 93),(R Z7721 u116 116),Z575⟩,⟨(R Z1605 u93 93),(R (R Z5305 u22 22) u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2404,Z5814,Z2404,Z2404⟩,⟨(R (R Z3259 u125 125) u128 128),Z7003,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R u100 Z1851 100),Z5497,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2572,(R Z6443 u116 116),Z2572,Z2572⟩,⟨Z3525,Z7182,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R Z7246 u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z4773 u22 22) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R (R Z5519 u93 93) u96 96),Z1919,Z1919⟩,⟨Z2637,Z6715,Z2637,Z2637⟩⟩,⟨⟨(R Z270 u22 22),Z3821,Z7418,(R Z270 u22 22)⟩,⟨(R u7 Z1145 7),Z4875,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),(R Z5623 u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2853,Z6801,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4210 u22 22) u86 86),Z7582,(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5260 u22 22) u86 86),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5758,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4459 u96 96),(R Z7774 u116 116),(R u14 Z602 14)⟩,⟨(R u65 Z1703 65),(R Z5433 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,Z5839,Z2438,Z2438⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7278,(R u65 Z34 65)⟩,⟨(R u90 Z910 90),Z4807,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1940,(R Z5550 u93 93),Z1940,Z1940⟩,⟨(R u20 Z2670 20),(R Z6738 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R Z7448 u28 28),(R u71 Z321 71)⟩,⟨(R u20 Z1189 20),Z4892,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 Z2117 121),(R Z5641 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2874,Z6822,Z2874,Z2874⟩⟩,⟨⟨Z503,(R (R Z4245 u22 22) u86 86),Z7602,Z503⟩,⟨Z1461,(R (R Z5276 u22 22) u86 86),Z1461,Z1461⟩,⟨Z2306,Z5776,Z2306,Z2306⟩,⟨(R u121 Z3060 121),Z6932,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z667 14),Z4564,Z7841,(R u14 Z667 14)⟩,⟨(R u100 Z1749 100),Z5464,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2469,Z5858,Z2469,Z2469⟩,⟨Z3427,Z7101,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R Z7322 u28 28),(R u65 Z69 65)⟩,⟨(R u20 Z973 20),(R Z4827 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1987 7),(R Z5573 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2744,Z6759,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z338 7),Z3879,Z7490,(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5214 u22 22) u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2162 u44 44),Z5714,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6849,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z545,Z4356,(R Z7688 u28 28),Z545⟩,⟨Z1566,(R (R Z5293 u22 22) u86 86),Z1566,Z1566⟩,⟨(R u62 Z2351 62),Z5800,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3191 62),Z6965,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4624,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u36 36),Z5482,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z5979,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3469,Z7142,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3764,Z7387,(R u100 Z180 100)⟩,⟨(R Z1046 u22 22),Z4857,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2023 71),(R Z5601 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2795 u22 22),Z6780,(R Z2795 u22 22),(R Z2795 u22 22)⟩⟩,⟨⟨(R u71 Z370 71),Z4022,(R Z7526 u28 28),(R u71 Z370 71)⟩,⟨Z1358,(R (R (R Z5232 u22 22) u86 86) u93 93),Z1358,Z1358⟩,⟨(R u108 Z2223 108),Z5735,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z2947 57),(R Z6881 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4404 u93 93),(R Z7733 u28 28),(R u108 Z579 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5309 u22 22) u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2409,Z5818,Z2409,Z2409⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩,⟨⟨(R u14 Z770 14),Z4684,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5502,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2585,Z6509,Z2585,Z2585⟩,⟨Z3574,(R Z7192 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7252 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4777 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1923,(R Z5536 u93 93),Z1923,Z1923⟩,⟨Z2656,Z6722,Z2656,Z2656⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3825,Z7428,(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1158 71),Z4880,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2073 100),(R Z5629 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2857,Z6806,Z2857,Z2857⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4219 u22 22) u86 86),(R Z7588 u28 28),(R u14 Z453 14)⟩,⟨Z1388,(R (R Z5264 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u108 Z2281 108),Z5762,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u57 Z3032 57),Z6908,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,(R Z4468 u96 96),Z7784,Z625⟩,⟨Z1720,(R Z5437 u96 96),Z1720,Z1720⟩,⟨Z2443,Z5844,Z2443,Z2443⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R Z7290 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z921 20),Z4811,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1954,(R Z5559 u93 93),Z1954,Z1954⟩,⟨Z2677,(R Z6746 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z326 71),Z3861,(R Z7459 u116 116),(R u71 Z326 71)⟩,⟨(R Z1206 u22 22),Z4896,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u121 Z2125 121),(R Z5646 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,Z6830,Z2878,Z2878⟩⟩,⟨⟨Z517,(R (R Z4251 u22 22) u86 86),Z7618,Z517⟩,⟨(R Z1471 u30 30),(R (R Z5280 u22 22) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2316,Z5780,Z2316,Z2316⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4582,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u100 Z1753 100),Z5468,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u108 Z2485 108),Z5862,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3439,Z7119,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,Z7329,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z980 20),(R Z4831 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1995 7),(R Z5577 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2764,Z6764,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),Z3883,Z7496,(R u7 Z342 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5218 u22 22) u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2177 108),Z5721,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2933 57),Z6855,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z551,Z4361,(R Z7696 u28 28),Z551⟩,⟨Z1579,(R (R Z5297 u22 22) u86 86),Z1579,Z1579⟩,⟨(R u62 Z2360 62),Z5805,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3232 u64 64),(R Z6982 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4644,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1797 100),Z5488,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2548 121),(R Z6309 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z194,Z3780,(R Z7401 u28 28),Z194⟩,⟨(R (R Z1070 u86 86) u93 93),Z4863,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2050,(R Z5607 u96 96),Z2050,Z2050⟩,⟨Z2830,Z6784,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),Z4042,Z7533,(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5237 u22 22) u86 86) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2228,Z5740,Z2228,Z2228⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z583,(R Z4414 u93 93),(R Z7738 u28 28),Z583⟩,⟨(R u1 Z1663 1),(R (R Z5418 u93 93) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z5822,Z2418,Z2418⟩,⟨Z3322,Z7037,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z774 14),Z4692,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1879,Z5506,Z1879,Z1879⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6535 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3591,(R Z7200 u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R Z7217 u28 28),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),Z4712,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1898,(R (R Z5512 u93 93) u96 96),Z1898,Z1898⟩,⟨Z2619,(R Z6567 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,Z7406,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z4868,Z1129,Z1129⟩,⟨(R u100 Z2057 100),(R Z5612 u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2842,(R Z6791 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4196 u22 22) u86 86),(R Z7566 u116 116),(R u65 Z418 65)⟩,⟨Z1372,(R (R (R Z5242 u22 22) u86 86) u96 96),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5745,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6890,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4430 u96 96),(R Z7753 u28 28),(R u108 Z588 108)⟩,⟨(R u1 Z1678 1),(R Z5424 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2428,Z5830,Z2428,Z2428⟩,⟨Z3333,Z7054,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,Z7260,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z4783 u22 22) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5543 u93 93),Z1928,Z1928⟩,⟨(R Z2661 u116 116),(R Z6729 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3832,Z7439,(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),Z4885,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5634 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z6812,Z2863,Z2863⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4229 u22 22) u86 86),(R Z7594 u28 28),(R u90 Z482 90)⟩,⟨Z1393,(R (R Z5269 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u108 Z2287 108),Z5769,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u121 Z3047 121),Z6919,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4531,(R Z7817 u116 116),(R Z651 u93 93)⟩,⟨(R Z1738 u36 36),(R Z5442 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2450,Z5850,Z2450,Z2450⟩,⟨Z3385,Z7077,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R Z7297 u28 28),(R u65 Z62 65)⟩,⟨Z961,(R Z4818 u93 93),Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5565 u93 93),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2723,Z6752,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z331 71),Z3868,Z7476,(R u71 Z331 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z4901,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2141,(R Z5651 u96 96),Z2141,Z2141⟩,⟨Z2888,(R Z6839 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z529,Z4330,(R Z7630 u116 116),Z529⟩,⟨Z1556,(R (R Z5286 u22 22) u86 86),Z1556,Z1556⟩,⟨Z2336,Z5788,Z2336,Z2336⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6944 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4600,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,Z5475,Z1758,Z1758⟩,⟨Z2507,Z5869,Z2507,Z2507⟩,⟨Z3447,(R Z7132 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,(R Z7353 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4836 u96 96),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2012 71),(R Z5582 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2771 u125 125),Z6770,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z3966,(R Z7512 u28 28),(R u71 Z363 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2210 u44 44),Z5727,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2939 57),Z6866,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4367,(R Z7703 u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5302 u22 22) u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5810,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3256,(R Z6995 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z749 71),Z4664,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5493,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2561,(R Z6409 u28 28),Z2561,Z2561⟩,⟨Z3521,Z7173,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7225 u116 116),(R u1 Z14 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4769 u22 22) u86 86),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1905,(R (R Z5516 u93 93) u96 96),Z1905,Z1905⟩,⟨Z2633,(R Z6595 u116 116),Z2633,Z2633⟩⟩,⟨⟨Z247,Z3806,(R Z7413 u28 28),Z247⟩,⟨(R u7 Z1139 7),Z4872,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2062 100),(R Z5617 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2850,Z6797,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4202 u22 22) u86 86) u96 96),Z7575,(R u65 Z427 65)⟩,⟨Z1378,(R (R (R Z5246 u22 22) u86 86) u96 96),Z1378,Z1378⟩,⟨(R u108 Z2274 108),Z5755,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3019 57),Z6894,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4445 u96 96),(R (R Z7761 u28 28) u116 116),(R u108 Z592 108)⟩,⟨(R u65 Z1698 65),(R Z5429 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2433,Z5836,Z2433,Z2433⟩,⟨Z3341,Z7059,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,Z7267,(R u65 Z31 65)⟩,⟨Z864,Z4803,Z864,Z864⟩,⟨Z1936,(R Z5547 u93 93),Z1936,Z1936⟩,⟨Z2665,Z6734,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z318 71),Z3839,(R Z7444 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),Z4889,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2105,(R Z5638 u96 96),Z2105,Z2105⟩,⟨Z2869,Z6817,Z2869,Z2869⟩⟩,⟨⟨Z496,(R (R Z4240 u22 22) u86 86),Z7598,Z496⟩,⟨(R u90 Z1436 90),(R (R Z5273 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2299,Z5773,Z2299,Z2299⟩,⟨(R u121 Z3057 121),Z6925,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4554,(R Z7830 u116 116),(R u14 Z657 14)⟩,⟨Z1743,Z5459,Z1743,Z1743⟩,⟨Z2454,Z5855,Z2454,Z2454⟩,⟨Z3422,Z7096,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7302,(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R Z4823 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5570 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2740,Z6756,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z335 7),Z3876,Z7482,(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),(R (R Z5211 u22 22) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2159 u44 44),Z5711,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2904 u64 64),(R Z6845 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z541,Z4348,(R (R Z7650 u28 28) u116 116),Z541⟩,⟨Z1560,(R (R Z5290 u22 22) u86 86),Z1560,Z1560⟩,⟨(R (R Z2345 u110 110) u125 125),Z5794,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u62 Z3181 62),Z6960,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1779,Z5479,Z1779,Z1779⟩,⟨(R u57 Z2522 57),Z5963,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3454,Z7137,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3760,Z7364,(R u20 Z155 20)⟩,⟨Z1038,Z4854,Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5586 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2783 62),Z6776,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z3998 u96 96),Z7521,(R u71 Z367 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5228 u22 22) u86 86) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2219 108),Z5732,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z2943 57),(R Z6872 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4396 u93 93),(R Z7725 u116 116),(R u108 Z576 108)⟩,⟨Z1614,(R (R Z5306 u22 22) u86 86),Z1614,Z1614⟩,⟨Z2406,Z5815,Z2406,Z2406⟩,⟨(R (R Z3260 u125 125) u128 128),Z7006,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z759 14),Z4680,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5498,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2576,(R Z6493 u28 28),Z2576,Z2576⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7248 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z4774 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R Z5532 u93 93),Z1920,Z1920⟩,⟨Z2651,Z6716,Z2651,Z2651⟩⟩,⟨⟨Z286,Z3822,Z7420,Z286⟩,⟨(R u7 Z1146 7),Z4876,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),(R Z5624 u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2854,Z6803,Z2854,Z2854⟩⟩,⟨⟨Z436,(R (R Z4212 u22 22) u86 86),Z7583,Z436⟩,⟨Z1385,(R (R Z5261 u22 22) u86 86),Z1385,Z1385⟩,⟨(R u108 Z2278 108),Z5759,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u57 Z3029 57),(R Z6899 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u14 Z603 14),(R Z4460 u96 96),Z7776,(R u14 Z603 14)⟩,⟨(R u65 Z1704 65),(R Z5434 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2439,Z5840,Z2439,Z2439⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,Z7280,(R u1 Z36 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4808,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1942,(R Z5553 u93 93),Z1942,Z1942⟩,⟨Z2671,Z6739,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R Z7450 u28 28),(R u71 Z322 71)⟩,⟨(R u20 Z1199 20),Z4893,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2119 121),(R Z5642 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2875,Z6823,Z2875,Z2875⟩⟩,⟨⟨Z512,(R (R Z4247 u22 22) u86 86),(R Z7603 u116 116),Z512⟩,⟨Z1464,(R (R Z5277 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2308,Z5777,Z2308,Z2308⟩,⟨Z3069,Z6933,Z3069,Z3069⟩⟩,⟨⟨(R u14 Z670 14),Z4568,(R Z7852 u116 116),(R u14 Z670 14)⟩,⟨(R u100 Z1750 100),Z5465,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5859,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3428,(R Z7105 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7323,(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R Z4828 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1990 7),(R Z5574 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,Z6761,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),Z3880,(R Z7491 u28 28),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5215 u22 22) u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2164 108),Z5715,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2927 u116 116) u118 118),Z6850,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z546,Z4358,(R Z7691 u28 28),Z546⟩,⟨Z1574,(R (R Z5294 u22 22) u86 86),Z1574,Z1574⟩,⟨(R u62 Z2354 62),Z5801,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6966,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4628,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u36 36),Z5485,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z5995,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3470,(R Z7143 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3775,Z7398,(R u100 Z182 100)⟩,⟨(R Z1047 u22 22),Z4858,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2030,(R Z5602 u96 96),Z2030,Z2030⟩,⟨Z2825,Z6781,Z2825,Z2825⟩⟩,⟨⟨Z386,Z4030,(R (R Z7529 u28 28) u116 116),Z386⟩,⟨Z1361,(R (R (R Z5233 u22 22) u86 86) u93 93),Z1361,Z1361⟩,⟨(R u108 Z2224 108),Z5736,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z2948 57),Z6882,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z580,(R Z4408 u93 93),(R Z7734 u28 28),Z580⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5310 u22 22) u86 86),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2412,Z5819,Z2412,Z2412⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z771 14),Z4688,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5503,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2586,(R Z6525 u116 116),Z2586,Z2586⟩,⟨Z3575,Z7193,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7254 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4778 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z5537 u93 93),Z1924,Z1924⟩,⟨Z2657,Z6723,Z2657,Z2657⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3827,(R Z7434 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1161 71),Z4881,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2074 100),(R Z5630 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2858,Z6807,Z2858,Z2858⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4224 u22 22) u86 86),(R Z7589 u28 28),(R u14 Z458 14)⟩,⟨Z1389,(R (R Z5265 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5763,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u57 Z3033 57),Z6909,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z638,Z4516,(R Z7785 u116 116),Z638⟩,⟨Z1729,(R Z5438 u96 96),Z1729,Z1729⟩,⟨Z2444,Z5845,Z2444,Z2444⟩,⟨Z3375,(R Z7072 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7293,(R u1 Z41 1)⟩,⟨(R u20 Z926 20),Z4812,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1957,(R Z5560 u93 93),Z1957,Z1957⟩,⟨(R u20 Z2679 20),Z6748,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z327 71),Z3862,(R Z7466 u116 116),(R u71 Z327 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z4897,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2126 121),(R Z5647 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2879,Z6833,Z2879,Z2879⟩⟩,⟨⟨Z518,(R (R Z4252 u22 22) u86 86),Z7620,Z518⟩,⟨(R Z1472 u30 30),(R (R Z5282 u22 22) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2318,Z5781,Z2318,Z2318⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6937,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4584,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u100 Z1754 100),Z5470,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u108 Z2487 108),Z5863,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3441,Z7122,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,Z7337,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z982 20),(R Z4832 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1996 7),(R Z5578 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6766,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z3884,(R Z7499 u116 116),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),(R (R Z5219 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5723,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2935 57),Z6857,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z557,Z4362,Z7697,Z557⟩,⟨Z1597,(R (R Z5298 u22 22) u86 86),Z1597,Z1597⟩,⟨(R u62 Z2362 62),Z5806,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3233 u64 64),Z6983,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4648,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1799 100),Z5489,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2550 121),(R Z6311 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,Z7402,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u86 86),Z4864,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2052 u36 36),(R Z5608 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2832,Z6785,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z398 1),Z4044,Z7534,(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5238 u22 22) u86 86) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,Z5741,Z2233,Z2233⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z584,(R Z4416 u93 93),(R (R Z7739 u28 28) u116 116),Z584⟩,⟨(R u1 Z1666 1),(R Z5420 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z5823,Z2423,Z2423⟩,⟨Z3323,Z7042,Z3323,Z3323⟩⟩,⟨⟨Z777,Z4696,Z777,Z777⟩,⟨Z1885,Z5507,Z1885,Z1885⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6543 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3593,Z7206,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7218,(R u1 Z7 1)⟩,⟨(R (R Z807 u78 78) u96 96),Z4716,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1899,(R (R Z5513 u93 93) u96 96),Z1899,Z1899⟩,⟨Z2620,Z6577,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,Z7408,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z4869,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z5614 u96 96),Z2058,Z2058⟩,⟨Z2843,Z6793,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4197 u22 22) u86 86) u93 93),(R Z7568 u28 28),(R u65 Z421 65)⟩,⟨Z1373,(R (R (R Z5243 u22 22) u86 86) u96 96),Z1373,Z1373⟩,⟨(R u108 Z2271 108),Z5746,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z589,(R Z4432 u96 96),(R Z7754 u28 28),Z589⟩,⟨(R u65 Z1692 65),(R Z5425 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2429,Z5833,Z2429,Z2429⟩,⟨Z3335,Z7055,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7262,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4799 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1930,(R Z5544 u93 93),Z1930,Z1930⟩,⟨(R Z2662 u116 116),Z6730,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3833,Z7441,(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),Z4886,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5635 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,Z6813,Z2865,Z2865⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4232 u22 22) u86 86),(R (R Z7595 u28 28) u116 116),(R u90 Z486 90)⟩,⟨(R u90 Z1423 90),(R (R Z5270 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5770,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4536,Z7818,(R u14 Z653 14)⟩,⟨(R u100 Z1739 100),Z5454,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2451,Z5851,Z2451,Z2451⟩,⟨Z3386,(R Z7080 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,Z7298,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z4819 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5566 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2726,Z6753,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R Z7477 u116 116),(R u71 Z332 71)⟩,⟨Z1235,Z4903,Z1235,Z1235⟩,⟨Z2145,(R Z5652 u96 96),Z2145,Z2145⟩,⟨Z2897,(R Z6841 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z535,Z4334,Z7631,Z535⟩,⟨Z1557,(R (R Z5287 u22 22) u86 86),Z1557,Z1557⟩,⟨Z2339,Z5789,Z2339,Z2339⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6950,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4602,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z5871,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3449,(R Z7134 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R Z7356 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4837 u96 96),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u71 Z2013 71),(R Z5583 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2774 62),Z6772,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3983 u22 22) u86 86),Z7513,(R u71 Z364 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2212 u44 44),Z5729,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z2940 57),Z6868,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z573,(R (R Z4372 u93 93) u96 96),Z7712,Z573⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5303 u22 22) u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2401,Z5812,Z2401,Z2401⟩,⟨Z3257,(R Z6996 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z751 71),Z4668,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1848 100),Z5494,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2563,(R Z6411 u28 28),Z2563,Z2563⟩,⟨Z3522,Z7175,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z7232,(R u1 Z15 1)⟩,⟨Z811,(R (R (R Z4770 u22 22) u86 86) u93 93),Z811,Z811⟩,⟨Z1909,(R (R Z5517 u93 93) u96 96),Z1909,Z1909⟩,⟨Z2634,Z6713,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z262 14),Z3811,Z7414,(R u14 Z262 14)⟩,⟨(R u7 Z1141 7),Z4873,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z5619 u96 96),Z2064,Z2064⟩,⟨Z2851,Z6799,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4203 u22 22) u86 86) u96 96),(R Z7578 u28 28),(R u65 Z428 65)⟩,⟨Z1379,(R (R Z5258 u22 22) u86 86),Z1379,Z1379⟩,⟨(R u108 Z2275 108),Z5756,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z593,(R Z4448 u96 96),(R (R Z7766 u28 28) u116 116),Z593⟩,⟨(R u65 Z1700 65),(R Z5430 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2435,Z5837,Z2435,Z2435⟩,⟨Z3351,Z7061,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z7271,(R u65 Z32 65)⟩,⟨(R u20 Z868 20),Z4804,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1937,(R Z5548 u93 93),Z1937,Z1937⟩,⟨Z2667,Z6735,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R Z7446 u28 28),(R u71 Z319 71)⟩,⟨Z1182,Z4890,Z1182,Z1182⟩,⟨(R u121 Z2112 121),(R Z5639 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2872,(R Z6819 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z499,(R (R Z4241 u22 22) u86 86),Z7599,Z499⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5274 u22 22) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2302,Z5774,Z2302,Z2302⟩,⟨(R u121 Z3058 121),Z6926,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z663 14),Z4556,Z7831,(R u14 Z663 14)⟩,⟨Z1744,Z5462,Z1744,Z1744⟩,⟨Z2458,Z5856,Z2458,Z2458⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7314,(R u65 Z67 65)⟩,⟨Z969,(R Z4824 u93 93),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z5571 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2741,Z6757,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z336 7),Z3877,(R Z7486 u116 116),(R u7 Z336 7)⟩,⟨(R Z1256 u26 26),(R (R Z5212 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2160 u44 44),Z5712,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2914,(R (R Z6846 u28 28) u116 116),Z2914,Z2914⟩⟩,⟨⟨Z543,Z4350,(R Z7665 u116 116),Z543⟩,⟨Z1563,(R (R Z5291 u22 22) u86 86),Z1563,Z1563⟩,⟨(R (R Z2346 u110 110) u125 125),Z5796,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 Z3182 62),(R Z6961 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4616,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1782,Z5480,Z1782,Z1782⟩,⟨(R u121 Z2535 121),Z5969,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3762,Z7367,(R u20 Z158 20)⟩,⟨Z1041,Z4855,Z1041,Z1041⟩,⟨(R u71 Z2021 71),(R Z5598 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2786 62),Z6778,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4010,(R Z7522 u28 28),(R u71 Z368 71)⟩,⟨Z1341,(R (R (R Z5229 u22 22) u86 86) u93 93),Z1341,Z1341⟩,⟨(R u108 Z2220 108),Z5733,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z2945 57),Z6873,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z577,(R Z4399 u93 93),(R Z7730 u116 116),Z577⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5307 u22 22) u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2407,Z5816,Z2407,Z2407⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7007 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z761 14),Z4681,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5500,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2581,(R Z6495 u28 28),Z2581,Z2581⟩,⟨Z3559,Z7189,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7250 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R (R Z4775 u22 22) u86 86),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1921,(R Z5534 u93 93),Z1921,Z1921⟩,⟨Z2652,Z6718,Z2652,Z2652⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3823,(R Z7421 u116 116),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1148 7),Z4877,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z5625 u96 96),Z2070,Z2070⟩,⟨Z2855,(R Z6804 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z440,(R (R Z4215 u22 22) u86 86),Z7585,Z440⟩,⟨Z1386,(R (R Z5262 u22 22) u86 86),Z1386,Z1386⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5760,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u57 Z3030 57),Z6900,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4462 u96 96),(R Z7780 u116 116),(R u14 Z605 14)⟩,⟨Z1706,(R Z5435 u96 96),Z1706,Z1706⟩,⟨Z2440,Z5841,Z2440,Z2440⟩,⟨Z3359,Z7069,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7281 u116 116),(R u1 Z37 1)⟩,⟨Z917,Z4809,Z917,Z917⟩,⟨Z1943,(R Z5557 u93 93),Z1943,Z1943⟩,⟨(R u20 Z2673 20),Z6742,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z324 71),Z3859,(R (R Z7451 u28 28) u116 116),(R u71 Z324 71)⟩,⟨(R u20 Z1200 20),Z4894,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2121 121),(R Z5644 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2876,Z6826,Z2876,Z2876⟩⟩,⟨⟨Z514,(R (R Z4248 u22 22) u86 86),Z7612,Z514⟩,⟨(R Z1469 u30 30),(R (R Z5278 u22 22) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z5778,Z2310,Z2310⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4570,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u100 Z1751 100),Z5466,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5860,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3430,Z7112,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,Z7325,(R u65 Z71 65)⟩,⟨(R u20 Z976 20),(R Z4829 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1992 7),(R Z5575 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,(R Z6762 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),Z3881,Z7492,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5216 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2166 108),Z5716,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6853,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z547,Z4359,(R Z7692 u28 28),Z547⟩,⟨Z1577,(R (R Z5295 u22 22) u86 86),Z1577,Z1577⟩,⟨(R u62 Z2356 62),Z5802,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3211,(R Z6969 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z736 71),Z4632,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z5486,Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z6057,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,Z7146,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3776,Z7399,(R u100 Z185 100)⟩,⟨Z1049,Z4860,Z1049,Z1049⟩,⟨Z2038,(R Z5605 u96 96),Z2038,Z2038⟩,⟨Z2826,Z6782,Z2826,Z2826⟩⟩,⟨⟨Z387,Z4032,Z7531,Z387⟩,⟨(R Z1362 u28 28),(R (R (R Z5234 u22 22) u86 86) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2225 108),Z5737,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z2955 121),(R Z6883 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4411 u93 93),(R Z7735 u28 28),(R u108 Z581 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5311 u22 22) u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2413,Z5820,Z2413,Z2413⟩,⟨Z3319,(R Z7025 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z772 14),Z4689,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5504,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2596,(R Z6527 u116 116),Z2596,Z2596⟩,⟨Z3579,Z7196,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7255 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z4780 u22 22) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z5539 u93 93),Z1925,Z1925⟩,⟨Z2658,Z6725,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),Z3828,Z7435,(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),Z4882,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2075 100),(R Z5631 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2859,(R Z6808 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4226 u22 22) u86 86),(R Z7590 u28 28),(R u90 Z469 90)⟩,⟨Z1390,(R (R Z5266 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5765,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4524,(R Z7789 u116 116),(R (R Z646 u78 78) u93 93)⟩,⟨Z1732,(R Z5439 u96 96),Z1732,Z1732⟩,⟨Z2446,Z5846,Z2446,Z2446⟩,⟨Z3380,Z7073,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,Z7294,(R u1 Z42 1)⟩,⟨Z943,(R (R Z4813 u93 93) u96 96),Z943,Z943⟩,⟨Z1963,(R Z5562 u93 93),Z1963,Z1963⟩,⟨(R u20 Z2681 20),Z6749,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z328 71),Z3863,Z7468,(R u71 Z328 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z4898,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u121 Z2128 121),(R Z5648 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2882,Z6836,Z2882,Z2882⟩⟩,⟨⟨Z519,(R Z4315 u93 93),(R Z7621 u116 116),Z519⟩,⟨Z1553,(R (R Z5283 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2320,Z5783,Z2320,Z2320⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6939,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z705,Z4592,Z705,Z705⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨Z2489,Z5864,Z2489,Z2489⟩,⟨Z3443,(R Z7126 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R Z7343 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z983 20),(R Z4833 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1997 7),(R Z5579 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6767,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3885,Z7501,(R u7 Z344 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5220 u22 22) u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R u57 Z2936 57),Z6858,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4364,Z7698,(R (R Z569 u28 28) u44 44)⟩,⟨Z1598,(R (R Z5299 u22 22) u86 86),Z1598,Z1598⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5807,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R Z3234 u64 64),Z6986,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4649,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,Z5490,Z1805,Z1805⟩,⟨(R u121 Z2551 121),Z6319,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3505,Z7160,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,Z7403,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4865,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2053 u36 36),(R Z5609 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2834,Z6786,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z404 1),Z4046,(R Z7537 u116 116),(R u1 Z404 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5239 u22 22) u86 86) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2234,Z5742,Z2234,Z2234⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4419 u93 93),(R (R Z7746 u28 28) u116 116),(R u108 Z585 108)⟩,⟨(R u1 Z1668 1),(R Z5421 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2425,Z5825,Z2425,Z2425⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z783,Z4700,Z783,Z783⟩,⟨Z1893,Z5508,Z1893,Z1893⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6545 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3595,Z7209,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7221,(R u1 Z12 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4724,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1902,(R (R Z5514 u93 93) u96 96),Z1902,Z1902⟩,⟨Z2623,Z6579,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R Z7409 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z4870,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R Z5615 u96 96),Z2059,Z2059⟩,⟨Z2848,Z6795,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4199 u22 22) u86 86) u93 93),Z7569,(R u65 Z422 65)⟩,⟨Z1375,(R (R (R Z5244 u22 22) u86 86) u96 96),Z1375,Z1375⟩,⟨(R u108 Z2272 108),Z5748,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6892,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4434 u96 96),(R Z7756 u28 28),(R u108 Z590 108)⟩,⟨(R u65 Z1694 65),(R Z5426 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2430,Z5834,Z2430,Z2430⟩,⟨Z3337,Z7056,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z7263 u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4800 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z5545 u93 93),Z1931,Z1931⟩,⟨(R Z2663 u116 116),Z6732,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3835,(R Z7442 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),Z4887,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z5636 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2866,Z6815,Z2866,Z2866⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4235 u22 22) u86 86),(R Z7596 u28 28),(R Z488 u78 78)⟩,⟨(R u90 Z1424 90),(R (R Z5271 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 Z2291 108),Z5771,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u121 Z3055 121),(R Z6922 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u14 Z654 14),Z4548,Z7820,(R u14 Z654 14)⟩,⟨(R u100 Z1740 100),Z5457,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2452,Z5852,Z2452,Z2452⟩,⟨Z3388,Z7086,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,Z7300,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4820 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5568 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2729,(R Z6754 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),Z3874,Z7478,(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z5709,Z2154,Z2154⟩,⟨(R Z2899 u64 64),(R Z6842 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z538,Z4340,Z7637,Z538⟩,⟨Z1558,(R (R Z5288 u22 22) u86 86),Z1558,Z1558⟩,⟨(R (R Z2342 u110 110) u125 125),Z5790,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6953,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4604,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z5872,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3451,(R (R Z7135 u28 28) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R Z7357 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z4850,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2016 71),(R Z5584 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2777 62),Z6773,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z365 71),Z3990,Z7516,(R u71 Z365 71)⟩,⟨(R u90 Z1328 90),(R (R (R Z5226 u22 22) u86 86) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2216 108),Z5730,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z2941 57),Z6869,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z574,(R Z4388 u93 93),Z7720,Z574⟩,⟨(R Z1604 u96 96),(R (R Z5304 u22 22) u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2402,Z5813,Z2402,Z2402⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z754,Z4672,Z754,Z754⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5496,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2566,Z6427,Z2566,Z2566⟩,⟨Z3524,Z7179,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,Z7242,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4771 u22 22) u86 86) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R (R Z5518 u93 93) u96 96),Z1914,Z1914⟩,⟨Z2635,Z6714,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z265 14),Z3817,Z7417,(R u14 Z265 14)⟩,⟨(R u7 Z1143 7),Z4874,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),(R Z5622 u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2852,Z6800,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4204 u22 22) u86 86) u96 96),Z7579,(R u65 Z430 65)⟩,⟨Z1381,(R (R Z5259 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5757,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u57 Z3021 57),Z6896,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,(R Z4452 u96 96),(R (R Z7768 u28 28) u116 116),Z599⟩,⟨(R u65 Z1701 65),(R Z5432 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2437,Z5838,Z2437,Z2437⟩,⟨Z3352,Z7062,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7272,(R u65 Z33 65)⟩,⟨(R u90 Z899 90),Z4806,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1939,(R Z5549 u93 93),Z1939,Z1939⟩,⟨Z2668,Z6737,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),Z3841,(R Z7447 u28 28),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),Z4891,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2115 121),(R Z5640 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2873,Z6820,Z2873,Z2873⟩⟩,⟨⟨Z500,(R (R Z4244 u22 22) u86 86),Z7600,Z500⟩,⟨Z1458,(R (R Z5275 u22 22) u86 86),Z1458,Z1458⟩,⟨Z2304,Z5775,Z2304,Z2304⟩,⟨(R u121 Z3059 121),Z6927,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z665 14),Z4562,Z7834,(R u14 Z665 14)⟩,⟨Z1746,Z5463,Z1746,Z1746⟩,⟨Z2463,Z5857,Z2463,Z2463⟩,⟨Z3425,Z7098,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z7320,(R u65 Z68 65)⟩,⟨(R u20 Z971 20),(R Z4825 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1986 7),(R Z5572 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2743,Z6758,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z337 7),Z3878,(R Z7488 u116 116),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5213 u22 22) u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,Z5713,Z2161,Z2161⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6847 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z544,Z4352,(R Z7676 u116 116),Z544⟩,⟨Z1564,(R (R Z5292 u22 22) u86 86),Z1564,Z1564⟩,⟨(R Z2347 u125 125),Z5799,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 Z3188 62),Z6962,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4619,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u36 36),Z5481,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2538 121),Z5971,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3458,Z7140,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3763,(R Z7386 u116 116),(R Z163 u36 36)⟩,⟨(R Z1044 u22 22),Z4856,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2022 71),(R Z5600 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),Z6779,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4014,(R Z7525 u28 28),(R u71 Z369 71)⟩,⟨Z1352,(R (R (R Z5231 u22 22) u86 86) u93 93),Z1352,Z1352⟩,⟨(R u108 Z2222 108),Z5734,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z2946 57),(R Z6876 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z578,(R Z4400 u93 93),(R Z7732 u116 116),Z578⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5308 u22 22) u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2408,Z5817,Z2408,Z2408⟩,⟨(R Z3263 u125 125),Z7016,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u14 Z769 14),Z4683,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u100 Z1857 100),Z5501,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2582,Z6497,Z2582,Z2582⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7251 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z4776 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,(R Z5535 u93 93),Z1922,Z1922⟩,⟨Z2655,Z6720,Z2655,Z2655⟩⟩,⟨⟨(R Z295 u78 78),Z3824,Z7423,(R Z295 u78 78)⟩,⟨(R u7 Z1149 7),Z4879,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5626 u96 96),Z2071,Z2071⟩,⟨Z2856,Z6805,Z2856,Z2856⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4216 u22 22) u86 86),(R Z7586 u116 116),(R u14 Z447 14)⟩,⟨Z1387,(R (R Z5263 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u108 Z2280 108),Z5761,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 Z3031 57),Z6901,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4464 u96 96),Z7782,(R u14 Z609 14)⟩,⟨Z1712,(R Z5436 u96 96),Z1712,Z1712⟩,⟨Z2441,Z5842,Z2441,Z2441⟩,⟨Z3372,Z7070,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,Z7282,(R u1 Z38 1)⟩,⟨(R u20 Z919 20),Z4810,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1951,(R Z5558 u93 93),Z1951,Z1951⟩,⟨(R u20 Z2675 20),Z6745,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z325 71),Z3860,Z7455,(R u71 Z325 71)⟩,⟨(R u20 Z1201 20),Z4895,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2123 121),(R Z5645 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2877,(R Z6829 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z515,(R (R Z4249 u22 22) u86 86),Z7615,Z515⟩,⟨(R Z1470 u30 30),(R (R Z5279 u22 22) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2313,Z5779,Z2313,Z2313⟩,⟨(R (R Z3092 u44 44) u64 64),Z6935,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4580,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R u100 Z1752 100),Z5467,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5861,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3437,(R Z7118 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z7326,Z87⟩,⟨(R u20 Z977 20),(R Z4830 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1993 7),(R Z5576 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,Z6763,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z3882,Z7495,(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5217 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z5719,Z2171,Z2171⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z6854 u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z548,Z4360,(R (R Z7695 u28 28) u116 116),Z548⟩,⟨Z1578,(R (R Z5296 u22 22) u86 86),Z1578,Z1578⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5804,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3231,Z6976,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z739 71),Z4640,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1794 100),Z5487,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2547 121),Z6305,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3500,Z7147,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3778,Z7400,(R Z188 u84 84)⟩,⟨Z1062,Z4862,Z1062,Z1062⟩,⟨Z2044,(R Z5606 u96 96),Z2044,Z2044⟩,⟨Z2827,(R Z6783 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),Z4040,Z7532,(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5236 u22 22) u86 86) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2226,Z5738,Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4412 u93 93),(R Z7736 u28 28),(R u108 Z582 108)⟩,⟨Z1659,(R (R Z5312 u22 22) u86 86),Z1659,Z1659⟩,⟨Z2415,Z5821,Z2415,Z2415⟩,⟨Z3321,Z7026,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z773 14),Z4691,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1871,Z5505,Z1871,Z1871⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6533 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3589,Z7199,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z7257,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z4781 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1926,(R Z5540 u93 93),Z1926,Z1926⟩,⟨Z2659,Z6726,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z3829,Z7437,(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),Z4883,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2080,(R Z5632 u96 96),Z2080,Z2080⟩,⟨Z2860,Z6809,Z2860,Z2860⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4227 u22 22) u86 86),(R Z7591 u28 28),(R u90 Z476 90)⟩,⟨Z1391,(R (R Z5267 u22 22) u86 86),Z1391,Z1391⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5766,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u121 Z3045 121),Z6912,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4528,(R Z7794 u116 116),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1734 u36 36),(R Z5440 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2448,Z5848,Z2448,Z2448⟩,⟨Z3382,Z7075,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7295,(R u1 Z44 1)⟩,⟨Z954,(R Z4815 u93 93),Z954,Z954⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5563 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u20 Z2684 20),Z6750,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z329 71),Z3864,(R Z7472 u116 116),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z4899,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2131,(R Z5649 u96 96),Z2131,Z2131⟩,⟨Z2884,(R Z6837 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z522,(R Z4316 u93 93),Z7622,Z522⟩,⟨Z1554,(R (R Z5284 u22 22) u86 86),Z1554,Z1554⟩,⟨Z2332,Z5784,Z2332,Z2332⟩,⟨(R u108 Z3107 108),Z6940,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z707 7),Z4594,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z5472,Z1756,Z1756⟩,⟨(R u108 Z2498 108),Z5866,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3445,(R Z7128 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,Z7347,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z986 20),(R Z4834 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u71 Z2007 71),(R Z5580 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6768,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3886,Z7503,(R u71 Z361 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5221 u22 22) u86 86),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2207,Z5725,Z2207,Z2207⟩,⟨(R u57 Z2937 57),Z6863,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4365,Z7699,(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5300 u22 22) u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 Z2365 62),Z5808,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3235 u64 64),(R Z6990 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4652,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,Z5491,Z1817,Z1817⟩,⟨Z2556,(R Z6341 u116 116),Z2556,Z2556⟩,⟨Z3512,Z7162,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,Z7404,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4866,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2055 u36 36),(R Z5610 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2836,Z6787,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4193 u22 22) u86 86),Z7549,(R u1 Z405 1)⟩,⟨Z1369,(R (R (R Z5240 u22 22) u86 86) u96 96),Z1369,Z1369⟩,⟨Z2241,Z5743,Z2241,Z2241⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z586,(R Z4420 u93 93),(R Z7748 u28 28),Z586⟩,⟨(R u1 Z1672 1),(R Z5422 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2426,Z5826,Z2426,Z2426⟩,⟨Z3327,Z7047,Z3327,Z3327⟩⟩,⟨⟨Z802,Z4704,Z802,Z802⟩,⟨Z1894,(R (R Z5510 u93 93) u96 96),Z1894,Z1894⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6547 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3596,(R Z7213 u116 116),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40735 ok40735)
