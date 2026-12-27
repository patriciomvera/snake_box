import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s27504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 8855211860285916020764) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 8855446079352376918102) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 7674566193072293806102) (lf 14967070935) (lf 14967070935))) (node (node (lf 352267) (lf 128651921014795) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 8486457129393218813992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 1103469879568367636) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974503) (lf 8781541976481743814682) (lf 1974503) (lf 1974503))) (node (node (lf 1812111379) (lf 1116991672695062580) (lf 1812111379) (lf 1812111379)) (node (lf 96768634421388) (lf 9150611975841031946284) (lf 96768634421388) (lf 96768634421388)) (node (lf 132506252353743) (lf 1103503968053215306) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 7674737344151785357360) (lf 974931) (lf 974931))) (node (node (lf 2214797335) (lf 6715317487938654404632) (lf 2214797335) (lf 2214797335)) (node (lf 34638307581975) (lf 8412670160794827784246) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 6494001588452941152268) (lf 66526963769431) (lf 66526963769431)) (lf 17248952545))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 8412724189696705167388) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543875) (lf 8855464099248444571744) (lf 15369543875) (lf 15369543875)) (node (lf 123709890961569) (lf 8781442895090918227990) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112710479093893) (lf 1116976279532273688) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670247) (lf 8855464068462118993960) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1103475377260806166) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 7674701306558673305632) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46731190509573) (lf 1053944574500093963) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226795) (lf 8855274923874838855732) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 7231799291609604079624) (lf 14430150867) (lf 14430150867)) (node (lf 2007269) (lf 8781587032269226901566) (lf 2007269) (lf 2007269))) (node (node (lf 119307817394327) (lf 8412490000317058220056) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421721) (lf 8855464076158700388406) (lf 3691421721) (lf 3691421721)) (node (lf 14564384921) (lf 7231799298206673846292) (lf 14564384921) (lf 14564384921)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 8633850937998068514856) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 1103466580228128776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772459235) (lf 8191291199919214952470) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433745) (lf 810740300963545128) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 9150404810258172526636) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 1103500666699710496) (lf 5436465223) (lf 5436465223)) (node (lf 925773) (lf 8781650066171335786528) (lf 925773) (lf 925773))) (node (node (lf 117108257235077) (lf 1117009264881107028) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833297) (lf 8855401024664405458996) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 7969786148149640167432) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 8191291226307494019142) (lf 16577781975) (lf 16577781975))) (node (node (lf 102814874558611) (lf 9150404799263056248856) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 8634112156672061128762) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 8781370836397368541204) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 8043600163634562908200) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630345) (lf 1103466580496564236) (lf 1630345) (lf 1630345)) (node (lf 61029808136231) (lf 7674611231267590848538) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 819754097556504628) (lf 3288604689) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 8043744281021662281772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 1103496269324222506) (lf 16040714439) (lf 16040714439)) (node (lf 16040943847) (lf 7305793452179133595690) (lf 16040943847) (lf 16040943847))) (node (node (lf 84023517546404981246148614) (lf 1080989262411497483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 9150620987438333214772) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 7010456379322219577356) (lf 119311441748119) (lf 119311441748119)) (lf 17248936127)) (node (node (lf 1279038238836817932) (lf 9150548914451132366872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309487) (lf 8855401042256591503444) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 8781587009179482718228) (lf 15101305037) (lf 15101305037)) (lf 3375413)))) (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 6375596055) (lf 8855247889082935050268) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 8855473100950141190230) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 7231871356900223533078) (lf 1843297) (lf 1843297))) (node (node (lf 1400971) (lf 810731504870522904) (lf 1400971) (lf 1400971)) (node (lf 100617059360931) (lf 8265105207707556298792) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314800843) (lf 1103478675661520916) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081637) (lf 8191291202118238208026) (lf 16712081637) (lf 16712081637))) (node (node (lf 12013707411) (lf 954863185621057590) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1103512764549021776) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 7969903263730184568880) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 8855139800492854706200) (lf 2214797333) (lf 2214797333)) (node (lf 105015642742935) (lf 8412679167994082541622) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 7305703363693911605260) (lf 53332287332377) (lf 53332287332377)) (lf 3252619))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 123156108083344) (lf 8855464061865049227292) (lf 123156108083344) (lf 123156108083344)) (node (lf 14295867589) (lf 9150639026026098540640) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 7969849206241004863510) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7526974222789667537028) (lf 819740903148535836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786647049) (lf 9150638995239772962856) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 1103500666028621846) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 7674728328156437577760) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 83418980732527781374738436) (lf 1116994971498381370) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 8855355988668131672116) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 8191029983444245594120) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 8781541999571487998020) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280490633) (lf 7822230218754297856024) (lf 119307280490633) (lf 119307280490633)) (node (lf 991287) (lf 8855491097756464660534) (lf 991287) (lf 991287)) (node (lf 123709622493337) (lf 6125012668180596998164) (lf 123709622493337) (lf 123709622493337)) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 7527082322370501181480) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 1103475376321282056) (lf 13893165251) (lf 13893165251)) (node (lf 15504007363) (lf 6125039693076896153626) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 1008898684568207400) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 7896125292435443646508) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 1103478676735262756) (lf 6375989323) (lf 6375989323)) (node (lf 630829) (lf 7969759141945038684196) (lf 630829) (lf 630829))) (node (node (lf 117110136348821) (lf 1117010364392734806) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328720) (lf 8855419039062914973748) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330671253) (lf 7010429357724455305228) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161176) (lf 7969930299621600002122) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 837755303000948874) (lf 8412634115505134338072) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1414162721943142426) (lf 8043744298613848326220) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 7305703368091958116372) (lf 122610245001371) (lf 122610245001371)) (lf 3326235))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 8633895973994342301736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613961) (lf 1103475376589717516) (lf 1613961) (lf 1613961)) (node (lf 15504007335) (lf 7231916395095520575514) (lf 15504007335) (lf 15504007335))) (node (node (lf 10805715085) (lf 954862086377865268) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131661) (lf 8855401020266358947884) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 1103503966308384816) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 7969885246033140170794) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 1117018059967332363) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187605) (lf 8412553067204515938358) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631447) (lf 7674539165976971395084) (lf 122609976631447) (lf 122609976631447)) (lf 16577716415)) (node (node (lf 86322065875085) (lf 8855464059666025971736) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844192430) (lf 8412724220483030745172) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 5903651740395191353366) (lf 14832738461) (lf 14832738461)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 2214830105) (lf 9150404801462079504412) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 9150666042126304673878) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 6494019608349008805910) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 80999653353768227677749252) (lf 918817896196046872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486285992611741450374) (lf 9150548923247225389096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478226456714) (lf 1103492969312894996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16711983273) (lf 7674593220167616217120) (lf 16711983273) (lf 16711983273))) (node (node (lf 14161207443) (lf 1008906381418037302) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 8043600170231632674868) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 5534689829625983565832) (lf 15101206673) (lf 15101206673)) (node (lf 2023651) (lf 8781623053369664536624) (lf 2023651) (lf 2023651))) (node (node (lf 2214797321) (lf 7895963151853741735960) (lf 2214797321) (lf 2214797321)) (node (lf 855784546461073558) (lf 8412697182392592056374) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 7969930265536739541004) (lf 123709622509781) (lf 123709622509781)) (lf 3178761))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 3422855203) (lf 9150666010240467468316) (lf 3422855203) (lf 3422855203)) (node (lf 14295801989) (lf 8855491123045232099428) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397715736690848) (lf 7453367393773962166294) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385041) (lf 963856091224653852) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 8633886968994110799916) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510062301325) (lf 1103496268250480666) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857655943338) (lf 7674737335355692335136) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117108257235091) (lf 1008922873824018516) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672361) (lf 8412670159695316156468) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 6125057697579801018376) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8781587035567761784900) (lf 7986798647) (lf 7986798647))) (node (node (lf 972861642219094152) (lf 8633886957998994522136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434217) (lf 8634031091878768312378) (lf 434217) (lf 434217)) (node (lf 15101272217) (lf 6051252713483388846100) (lf 15101272217) (lf 15101272217)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 8412526037910170271784) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1103490769484300296) (lf 15503843527) (lf 15503843527)) (node (lf 8634112179769926238370) (lf 7305631313796454940698) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187857) (lf 1116985075893731368) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 8633995055385167888428) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 1103492970386636836) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 7969786164642314584102) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957885309074) (lf 1053965467167572064) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959857203) (lf 8855446060660679245876) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 6493929530858903093260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 8781623067663315697738) (lf 2105589) (lf 2105589))) (node (node (lf 981886983751221386) (lf 8265096191712208519192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 102816351084699) (lf 9150611993433217990732) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253801626) (lf 7674728321559367811092) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522845))) (node (node (node (lf 9740061028098951421958) (lf 3416479) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8412526040113757855906) (lf 9150422822457658785832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 972891882010476680) (lf 1103490769752735756) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526599) (lf 7969849208440028119066) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 1008905281637974068) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 8855419034664868462636) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 1103492972534120516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856716849) (lf 8781623050071129653290) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7896026202252887867526) (lf 1080992560946429963) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134152566751396) (lf 7896125297933001785398) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061571222) (lf 6272613637970259607564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140753998954686)) (node (node (lf 720662262378037388) (lf 6641584557038233780252) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 401441) (lf 8634103163766457532500) (lf 401441) (lf 401441)) (node (lf 53332690034767) (lf 7305604289999667413014) (lf 53332690034767) (lf 53332690034767)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 8412679153700431380508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940565910645915652) (lf 8855491117547673960538) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025212065) (lf 7453277321781414592534) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 95118293082253) (lf 981868290979348504) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 8634085125178692206632) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 1103512760522489876) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974441) (lf 7674638256163890004000) (lf 1974441) (lf 1974441))) (node (node (lf 46732801122323) (lf 1053942377691824182) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 8855256909476329340980) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 7969660047360073564168) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 7674737351848366751806) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 9150341748868272947224) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220062870) (lf 8634085132875273601078) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 5682272796012252938260) (lf 15101272279) (lf 15101272279)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 7822194198753371848744) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 9150666053121420951658) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 7969885235038023893014) (lf 7181492323) (lf 7181492323))) (node (node (lf 647215) (lf 1053928081825431563) (lf 647215) (lf 647215)) (node (lf 11342766217) (lf 7822239236948668891180) (lf 11342766217) (lf 11342766217)) (node (lf 990904631520952460) (lf 1103489671583268896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 876645) (lf 7969930276531855818784) (lf 876645) (lf 876645))) (node (node (lf 86321931657349) (lf 1053958870097805396) (lf 86321931657349) (lf 86321931657349)) (node (lf 97318524526761) (lf 8265105214304626065460) (lf 97318524526761) (lf 97318524526761)) (node (lf 1531272257522516036) (lf 6494001586253917896712) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 7969903275824812474438) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 8412535036313332006936) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120606761) (lf 8634085135074296856634) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 7231844334202947633172) (lf 1794139) (lf 1794139)) (lf 3277079))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 9150395800859894513704) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027382981) (lf 1103503963624030216) (lf 14027382981) (lf 14027382981)) (node (lf 125909316706469) (lf 8781370839695903424538) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957261) (lf 1080958477897957420) (lf 5435957261) (lf 5435957261)) (node (lf 129205167022243) (lf 8412670155297269645356) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 1103512761596231716) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 7231916403891613597738) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 1053967666190827620) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8855464075059188760628) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249001711) (lf 8781650096957661364312) (lf 17249001711) (lf 17249001711))) (node (node (lf 15944730714125) (lf 9150539907251877609496) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 9150666036628746534988) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853205) (lf 8781541973183208931348) (lf 14832853205) (lf 14832853205)) (lf 3260709))) (node (node (node (lf 11342651529) (lf 116557292929035) (lf 11342651529) (lf 11342651529)) (node (lf 8412526040113757855876) (lf 9150503887250951602216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291233317385788735498) (lf 1103503963892465676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 7453376403172240179226) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027202705) (lf 1053941277911760948) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 1103512763743715396) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248952529) (lf 8781505959779352690736) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143619768341) (lf 1117021359777448042) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 8855355989767643299894) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7674566187574735667212) (lf 1777753) (lf 1777753)) (lf 2105585)) (node (node (lf 990879889489035404) (lf 8412471988117571960860) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033730115) (lf 8855491114249139077204) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162959) (lf 6493974572352735019030) (lf 123710025162959) (lf 123710025162959)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 6715425576528734748700) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 9150593984532266614870) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 7969714098252183502870) (lf 14967070927) (lf 14967070927))) (node (node (lf 614411) (lf 702645114081869848) (lf 614411) (lf 614411)) (node (lf 100616656707747) (lf 8634031081983163662376) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206375243971) (lf 1103472078591655956) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040039) (lf 7674755346455666966554) (lf 2040039) (lf 2040039))) (node (node (lf 1812127763) (lf 1116991672963498036) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 1103512764146368586) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 7969885249331675054128) (lf 974899) (lf 974899))) (node (node (lf 48930482233367) (lf 8264843990133075312664) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 8634031089679745056822) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348761) (lf 7305676342096147333132) (lf 53332287348761) (lf 53332287348761)) (lf 3162371))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 88521156264080) (lf 8634085118581622439964) (lf 88521156264080) (lf 88521156264080)) (node (lf 117111747289283) (lf 9150612004428334268512) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 7231979443291280621590) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552835717) (lf 1116976279800709144) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663433) (lf 9150611973642008690728) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448781) (lf 1103478675795738646) (lf 5436448781) (lf 5436448781)) (node (lf 13355938164155175485482) (lf 7969849211738563002400) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46732801187861) (lf 1053944576715079738) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 7896125296833490157620) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 2007253) (lf 8781623061066245931070) (lf 2007253) (lf 2007253))) (node (node (lf 119307280507017) (lf 8855211858086892765208) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120623157) (lf 9150611981338590085174) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043033) (lf 7305586274501646270484) (lf 136903762043033) (lf 136903762043033)) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 8855211866882985787432) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1103469878763061256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 8781587010278994346006) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 810740301231980584) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 7527109346167288709164) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1103503965234642976) (lf 6376005711) (lf 6376005711)) (node (lf 925741) (lf 6494001601647080685604) (lf 925741) (lf 925741))) (node (node (lf 117110136316053) (lf 1117009265149542484) (lf 117110136316053) (lf 117110136316053)) (node (lf 797232803100295312) (lf 9150548929844295155764) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510330785941) (lf 7674737322161552801800) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 8781587036667273412678) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 8412553050711841521688) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 8855491099955487916090) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 7969741118750436147220) (lf 122610379350219) (lf 122610379350219)) (lf 3195163))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 99517145063557) (lf 8264961092519480180776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1712325) (lf 1103469879031496716) (lf 1712325) (lf 1712325)) (node (lf 65427854647335) (lf 7969759136447480545306) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5436088337) (lf 837768495797583924) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 8412679162496524402732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 1103500667370799146) (lf 16040845519) (lf 16040845519)) (node (lf 16040943823) (lf 7674728333653995716650) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279848181766) (lf 1080989264223535204) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 8855491096656953032756) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 7231817308207136849932) (lf 122610110881943) (lf 122610110881943)) (lf 17248805055)) (node (node (lf 1279039888305586188) (lf 8412724187497681911832) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325111) (lf 9150548947436481200212) (lf 12819325111) (lf 12819325111)) (node (lf 15101304989) (lf 8191327227616722354196) (lf 15101304989) (lf 15101304989)) (lf 3424565)))) (node (node (node (node (lf 286739) (lf 3293511) (lf 286739) (lf 286739)) (node (lf 6375858207) (lf 9150395794262824747036) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 9150621006130030886998) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7305658333195195957270) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1663115) (lf 810731505138958360) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 8412679160297501147176) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314768067) (lf 1103486372243030036) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974501) (lf 8781587012478017601562) (lf 1974501) (lf 1974501))) (node (node (lf 14161191059) (lf 954863185889493046) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 7527091336166825705524) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1103503968992739416) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 7969930285327948841008) (lf 2007267) (lf 2007267))) (node (node (lf 1677893641) (lf 9150287705672744402968) (lf 1677893641) (lf 1677893641)) (node (lf 135802505322663) (lf 8486466144289054965814) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 7969786150348663422988) (lf 66526426865689) (lf 66526426865689)) (lf 3318163))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 9150666047623862812768) (lf 15369609413) (lf 15369609413)) (node (lf 8302034753247350751392) (lf 8191210135125922136086) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7527046280383705464964) (lf 819740903416971292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2751766537) (lf 9150666016837537234984) (lf 2751766537) (lf 2751766537)) (node (lf 121509793849541) (lf 1103469879971020826) (lf 121509793849541) (lf 121509793849541)) (node (lf 129207851638955) (lf 7969876233336327274528) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 83418980840614172431630340) (lf 1117004866834595916) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 8781325793804024987656) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7969903274725300846660) (lf 8121147479) (lf 8121147479))) (node (node (lf 720660063086346376) (lf 7896017195049270280216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691323417) (lf 9150639002936354357302) (lf 3691323417) (lf 3691323417)) (node (lf 16711885013) (lf 6272586620770541846548) (lf 16711885013) (lf 16711885013)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3457387) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7822230227550390878248) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 1103478674856214536) (lf 14430036163) (lf 14430036163)) (node (lf 15504007331) (lf 6272613645666841002010) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 1026913083346157608) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 8043699245025388494892) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731147) (lf 1103486373316771876) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 7969786163542802956324) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1117010363385823243) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026295952) (lf 9150566944242804670516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9003002018649834406084) (lf 7969660049559096819724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018103) (lf 8191291228506517274698) (lf 17249018103) (lf 17249018103))) (node (node (lf 981870491076804746) (lf 8855355973274968883224) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015911276715) (lf 9150593979034708475980) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 7674701299961603538964) (lf 120410684874907) (lf 120410684874907)) (lf 3375389))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 8855256902879259574312) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777873) (lf 1103478675124649996) (lf 1777873) (lf 1777873)) (node (lf 16040911015) (lf 7305703371390492999706) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1103496270666399806) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 8781541985277836836906) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782145171) (lf 1117018061242564708) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 8633913996089433210934) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 7969687071156861091852) (lf 122609976533143) (lf 122609976533143)) (lf 16040845503)) (node (node (lf 121506572230805) (lf 9150611964845915668504) (lf 121506572230805) (lf 121506572230805)) (node (lf 516145) (lf 8634085149367948017748) (lf 516145) (lf 516145)) (node (lf 8265136760400524181660) (lf 6493947550754970746902) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 8634103167064992415834) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 7010555464011580047382) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000833945388945089052676) (lf 954846693215076376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322021408760414342) (lf 8412697174696010661928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058123378647646346) (lf 1103496267847827476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1876137) (lf 7969741125347505913888) (lf 1876137) (lf 1876137))) (node (node (lf 12013756563) (lf 1026920779659116598) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 8264961099116549947444) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 5903624711100845686792) (lf 16174948497) (lf 16174948497)) (node (lf 2023635) (lf 7674728344649111994430) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 8264898033328603856920) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974220161190) (lf 8634058111277509328950) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 8191291194421656813580) (lf 14564384981) (lf 14564384981)) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 6644080675) (lf 6641602578033813061672) (lf 6644080675) (lf 6644080675)) (node (lf 15369543813) (lf 9150639028225121796196) (lf 15369543813) (lf 15369543813)) (node (lf 9445746396616225063072) (lf 7674728322658879438870) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647185) (lf 963856091493089308) (lf 647185) (lf 647185)) (node (lf 11342766245) (lf 8855247897879028072492) (lf 11342766245) (lf 11342766245)) (node (lf 990906280989769924) (lf 1103500666297057306) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 129207784521898) (lf 8781541979780278698016) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 99516339626131) (lf 1008922874092453972) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703085) (lf 8634031088580233429044) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 6493992579054663139336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 8191327254005001420868) (lf 7986667575) (lf 7986667575))) (node (node (lf 972865490711134344) (lf 8855247886883911794712) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 434201) (lf 9150539925943575281722) (lf 434201) (lf 434201)) (node (lf 136904298930329) (lf 6272613642368306118676) (lf 136904298930329) (lf 136904298930329)) (lf 3162391))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552483) (lf 8486313014205142695976) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503909063) (lf 1103492968507588616) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 7674566195271317061658) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 819749699509993516) (lf 1140957193) (lf 1140957193)) (node (lf 102816082649251) (lf 8855355984270085161004) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 1103496268921569316) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 7969849215037097885734) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7822230218758660702340) (lf 1053965465221333003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 9150593965840568942644) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 7231799293808627335180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2105565) (lf 8191327260602071187536) (lf 2105565) (lf 2105565))) (node (node (lf 1286173) (lf 8412670144302153367576) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 9150621000632472748108) (lf 104466155454634) (lf 104466155454634)) (node (lf 990912328639266970) (lf 8781532965983954173972) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244321))) (node (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (node (lf 8412490009117514285188) (lf 7822338313941447966760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1103492968776024076) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 7305793443383040573466) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 1008905279020367883) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 1103496271069052996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792661942320) (lf 7231979457584931782704) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 963870386017198214) (lf 1080992562758418538) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134152566751380) (lf 8412634131997808754742) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076770979996205891734) (lf 7010483400919983849484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753462083774)) (node (node (lf 990879889489084564) (lf 6715371533333206204444) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 175926021586976) (lf 8855464092651374805076) (lf 175926021586976) (lf 175926021586976)) (node (lf 53332690001951) (lf 7674539171474529533974) (lf 53332690001951) (lf 53332690001951)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3260753) (lf 1138823) (lf 1138823)) (node (lf 88521223381137) (lf 8634040082585348653084) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940565911115702276) (lf 9150639022727563657306) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025179297) (lf 7674638250666331865110) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112710479126669) (lf 1008889888475185176) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 8855446054063609479208) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1103469879702585366) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039977) (lf 7969786161343779700768) (lf 2039977) (lf 2039977))) (node (node (lf 29139004497941) (lf 1080963975187660854) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 9150404814656219037748) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 5903633718300100444168) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7969885257028256448574) (lf 1728691) (lf 1728691))) (node (node (lf 84122774184073) (lf 7527046284777389129752) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 5903633724897170210836) (lf 136904298930391) (lf 136904298930391)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 7895981175048344272936) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1103458883646619656) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024067) (lf 7674755344256643710998) (lf 6913024067) (lf 6913024067))) (node (node (lf 81605370723245044590002182) (lf 1080949679992307723) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318121808009) (lf 8412535047308448284716) (lf 97318121808009) (lf 97318121808009)) (node (lf 990906280989720716) (lf 1103490771094913056) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 876621) (lf 8191291205416773091360) (lf 876621) (lf 876621))) (node (node (lf 99516339658901) (lf 1053958868151468043) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849709) (lf 8412679166894570913844) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522515988) (lf 7674593206973476683784) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023655) (lf 8191264204709729747014) (lf 2023655) (lf 2023655))) (node (node (lf 85231410240267290920763402) (lf 8486322012608304431128) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 335897) (lf 8634103149472806371386) (lf 335897) (lf 335897)) (node (lf 52232909840411) (lf 7674566191972782178324) (lf 52232909840411) (lf 52232909840411)) (lf 3293463))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 7527091329569755938856) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630405) (lf 1103512759717183496) (lf 1630405) (lf 1630405)) (node (lf 15369543845) (lf 6494019610548032061466) (lf 15369543845) (lf 15369543845))) (node (node (lf 2214731785) (lf 1116987274648551468) (lf 2214731785) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 8634031084182186917932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 1103486373450989606) (lf 14966972619) (lf 14966972619)) (node (lf 16175194343) (lf 7305703380186586021930) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447000599) (lf 1053967664244621323) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 5903651734897633214476) (lf 52232641372183) (lf 52232641372183)) (lf 17249001695)) (node (node (lf 18143888187405) (lf 8265105198911463276568) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8265105231896812109908) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8781559987581718446100) (lf 14832853197) (lf 14832853197)) (lf 3162407))) (node (node (node (lf 6198790635083801870468) (lf 117656804573195) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540153895) (lf 7896161319033439420456) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455107) (lf 1103512759985618956) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892581) (lf 7674737332057157451802) (lf 1892581) (lf 1892581))) (node (node (lf 7674638256168252833928) (lf 1053941275965161483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 8486529189186280128556) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178595533) (lf 1103500669249847366) (lf 132505178595533) (lf 132505178595533)) (node (lf 17248952497) (lf 7453367408067613327408) (lf 17248952497) (lf 17248952497))) (node (node (lf 13745439023113) (lf 1117024658043895920) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309031) (lf 9150503894947532996662) (lf 4228309031) (lf 4228309031)) (node (lf 53332287348821) (lf 7969714092754625363980) (lf 53332287348821) (lf 53332287348821)) (lf 2105569)) (node (node (lf 2214846491) (lf 9150341751067296202780) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 9150639019429028773972) (lf 5033746499) (lf 5033746499)) (node (lf 15101321431) (lf 7010483406417541988374) (lf 15101321431) (lf 15101321431)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 8412526031313100505116) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8855464093750886432854) (lf 13624729795) (lf 13624729795)) (node (lf 14967038159) (lf 8191075027137100775446) (lf 14967038159) (lf 14967038159))) (node (node (lf 1155211) (lf 756688309341978648) (lf 1155211) (lf 1155211)) (node (lf 100617059377319) (lf 8855392010868080934952) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314784459) (lf 1103473178103300116) (lf 129207314784459) (lf 129207314784459)) (node (lf 16711999657) (lf 7969903251635556663322) (lf 16711999657) (lf 16711999657))) (node (node (lf 10134659219) (lf 837769595577647158) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 8855491092258906521644) (lf 3288719403) (lf 3288719403)) (node (lf 16174948557) (lf 1103500669920936016) (lf 16174948557) (lf 16174948557)) (node (lf 679987) (lf 8191246178216592326704) (lf 679987) (lf 679987))) (node (node (lf 1677910025) (lf 8412417942723020161048) (lf 1677910025) (lf 1677910025)) (node (lf 105015642841239) (lf 9150539923744552026166) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 7453250294686092181516) (lf 66526426882073) (lf 66526426882073)) (lf 3187075))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 123156108116120) (lf 8855446047466539712540) (lf 123156108116120) (lf 123156108116120)) (node (lf 125907840311491) (lf 9150621011627589025888) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345441489) (lf 7305766419586253045782) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112711552966797) (lf 810733703893778460) (lf 112711552966797) (lf 112711552966797)) (node (lf 2751782921) (lf 9150620980841263448104) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082885) (lf 1103486372377247766) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962059) (lf 8191210140623480274976) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801122309) (lf 1080966172666970123) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 8412634130898297126964) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (node (lf 2007221) (lf 7674737355146901635140) (lf 2007221) (lf 2007221))) (node (node (lf 88520954912905) (lf 9150359763266782461976) (lf 88520954912905) (lf 88520954912905)) (node (lf 450601) (lf 8634112154473037873206) (lf 450601) (lf 450601)) (node (lf 15101272277) (lf 7674521155976508391444) (lf 15101272277) (lf 15101272277)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 9150359772062875484200) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 1103472077786349576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789603) (lf 8191327228716233981974) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433739) (lf 819747500218302504) (lf 1433739) (lf 1433739)) (node (lf 58827831877675) (lf 8412553061706957799468) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1103473179177041956) (lf 7449747535) (lf 7449747535)) (node (lf 827469) (lf 7674593222366639472676) (lf 827469) (lf 827469))) (node (node (lf 99516339626117) (lf 1008923973335646294) (lf 99516339626117) (lf 99516339626117)) (node (lf 1080961229026328744) (lf 8412697181293080428596) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112149942421) (lf 5682263784414951669772) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 8781623065464292442182) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 7822338305145354944536) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 9150639005135377612858) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 7010555462912068419604) (lf 122610245066955) (lf 122610245066955)) (lf 3244315))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 8412535045109425029160) (lf 125906229469349) (lf 125906229469349)) (node (lf 1777861) (lf 1103472078054785036) (lf 1777861) (lf 1777861)) (node (lf 13208400242012121219142) (lf 8191120065332397817882) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5436219409) (lf 918833289090400308) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 8486466138791496826924) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 1103496269726875696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 8781532978078582079530) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279781031942) (lf 1117018059967332359) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 9150639001836842729524) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 7305604284502109274124) (lf 119311441649815) (lf 119311441649815)) (lf 16577847519)) (node (node (lf 88521223397525) (lf 8855446045267516456984) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 8634058127770183745620) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 8781623037976501747732) (lf 14832804045) (lf 14832804045)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 8412535038512355262492) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8855491115348650704982) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 7674593214670058078230) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155085) (lf 819738704125280280) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 8486466136592473571368) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1103489670777962516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175112361) (lf 8191327230915257237530) (lf 16175112361) (lf 16175112361))) (node (node (lf 10403111059) (lf 981884783653765174) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 7822239241346715402292) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 1103512765085892696) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 8781587024572645507120) (lf 2007251) (lf 2007251))) (node (node (lf 48929945329673) (lf 6641584554839210524696) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322647) (lf 8634040096878999814198) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 7674737324360576057356) (lf 66526963769369) (lf 66526963769369)) (lf 3449251))) (node (node (node (lf 1597603) (lf 3359063) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 8855491083462813499420) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 8855473108646722584676) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191840) (lf 8781505945485701529622) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046286980775231620) (lf 954848891969896476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670217) (lf 7527082324569524437036) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 1103472078994309146) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857656139978) (lf 8191237162221244547104) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 86321931657363) (lf 963886877550231636) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688749) (lf 7896161325630509187124) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 7674566185375712411656) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7969930296323065118788) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969714099905612644488) (lf 8043591147639215128600) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120623145) (lf 9150666024534118629430) (lf 8120623145) (lf 8120623145)) (node (lf 14564368537) (lf 7010456383720266088468) (lf 14564368537) (lf 14564368537)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 55528894308389) (lf 7896017203845363302440) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503777987) (lf 1103486371437723656) (lf 15503777987) (lf 15503777987)) (node (lf 15772442819) (lf 6493974574551758274586) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695919) (lf 1080956277062172683) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 8265060173910305767468) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 7674611237864660615206) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6641530511650192507012) (lf 1117012563684425818) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961228892078224) (lf 8412724202890844700724) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9003002018649834406036) (lf 5682272791614206427148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956299993) (lf 8781587038866296668234) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 981886983818403978) (lf 9150503878454858579992) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911276699) (lf 8634103159368411021388) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867210) (lf 7969849205141493235732) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391773))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 9150404808059149271080) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712265) (lf 1103486371706159116) (lf 1712265) (lf 1712265)) (node (lf 16577781927) (lf 7674638252865355120666) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940557) (lf 963869285632622644) (lf 14026940557) (lf 14026940557)) (node (lf 3020251149) (lf 8412697176895033917484) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418129) (lf 1103500668712976446) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 7969903260431649685546) (lf 1974385) (lf 1974385))) (node (node (lf 819738705199775878) (lf 1117019160485757030) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387137825643986964) (lf 9150422830154240180278) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 8191048000041778364428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753999085790)) (node (node (lf 88521223348365) (lf 9150638986443679940632) (lf 88521223348365) (lf 88521223348365)) (node (lf 516129) (lf 8855446078252865290324) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 7010456384819777716246) (lf 1826911) (lf 1826911)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 6509830173) (lf 8634031075386093895708) (lf 6509830173) (lf 6509830173)) (node (lf 11953868503918561476612) (lf 8855464095949909688410) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315872) (lf 7231916392896497319958) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81000834017446539126980612) (lf 963853892201398296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707362447494) (lf 8855419032465845207080) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8634058124478159274122) (lf 1103500665894404116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040049) (lf 7231916398394055458848) (lf 2040049) (lf 2040049))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 8412535051706494795828) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 7010429355525432049672) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 7969876249829001691198) (lf 2023603) (lf 2023603))) (node (node (lf 5972893705) (lf 8412471985918548705304) (lf 5972893705) (lf 5972893705)) (node (lf 1107989974220161174) (lf 9150566945342316298294) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 8781587004781436207116) (lf 136903762043093) (lf 136903762043093)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 6715389554328785485864) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 9150666049822886068324) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 7453376400973216923670) (lf 6913040483) (lf 6913040483))) (node (node (lf 647179) (lf 1026906486007955484) (lf 647179) (lf 647179)) (node (lf 97318121824393) (lf 9150395803058917769260) (lf 97318121824393) (lf 97318121824393)) (node (lf 936861435992506508) (lf 1103472079396962336) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1071985919098699946) (lf 7674755349754201849888) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108525670547) (lf 1026937272333533268) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703081) (lf 8855392017465150701620) (lf 7583703081) (lf 7583703081)) (node (lf 46734814781461) (lf 7674584199774221926408) (lf 46734814781461) (lf 46734814781461)) (node (lf 2040055) (lf 8781623064364780814404) (lf 2040055) (lf 2040055))) (node (node (lf 972865490711117960) (lf 9150395792063801491480) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 991285) (lf 8634040099078023069754) (lf 991285) (lf 991285)) (node (lf 16711884953) (lf 6493974571253223391252) (lf 16711884953) (lf 16711884953)) (lf 3211543))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 99517145063587) (lf 8633886966795087544360) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044291) (lf 1103496267042521096) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778560549) (lf 7969714100451206758426) (lf 6778560549) (lf 6778560549))) (node (node (lf 2214731789) (lf 1026915282369413164) (lf 2214731789) (lf 2214731789)) (node (lf 129204361715875) (lf 9150503889449974857772) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 1103500666968145956) (lf 14966989007) (lf 14966989007)) (node (lf 16175194347) (lf 7674728331454972461094) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957683957892) (lf 1080987064931844192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 7305586270103599759372) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007261) (lf 8781623070961850581072) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 8634031073187070640152) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 8855491109851092566092) (lf 104466155454618) (lf 104466155454618)) (node (lf 999919527894007962) (lf 7674737328758622568468) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277089))) (node (node (node (lf 92919001391241) (lf 85770966892555) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526037914533249156) (lf 8412634124301227360296) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 58829979623499) (lf 1103496267310956556) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941383) (lf 7674728324857902694426) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 1026919680147488820) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8634085127377715462188) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 1103500669115629636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194289) (lf 7305766433879904206896) (lf 16175194289) (lf 16175194289))) (node (node (lf 963870385950048390) (lf 1117021359509012586) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1098977826827436180) (lf 8486421108292781178934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061472918) (lf 7231844329804901122060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135255903944894)) (node (node (lf 990879889489084556) (lf 7895963154052764991516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 8781343815899115896854) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293521) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 8855401011470265925660) (lf 123705863938201) (lf 123705863938201)) (node (lf 13758931139) (lf 9150666044325327929434) (lf 13758931139) (lf 13758931139)) (node (lf 123710025113761) (lf 7969786155846221561878) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552868493) (lf 1026904287253135384) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782949) (lf 9150593959243499175976) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664420122792) (lf 8191147090228696973344) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 46731190542357) (lf 1116992772206690358) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 8412553066105004310580) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (node (lf 1108019663920054450) (lf 8781541996272953114686) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 119307280507029) (lf 7822194189957278826520) (lf 119307280507029) (lf 119307280507029)) (node (lf 450613) (lf 8486529194683838267446) (lf 450613) (lf 450613)) (node (lf 123709622509721) (lf 6493929535256949604372) (lf 123709622509721) (lf 123709622509721)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 8043555127638289121320) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1103463281693196296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024035) (lf 7969903249436533407766) (lf 6913024035) (lf 6913024035))) (node (node (lf 1187979) (lf 1116978478555529244) (lf 1187979) (lf 1187979)) (node (lf 11879653541) (lf 8633895976193365557292) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1103492970118201376) (lf 1695823) (lf 1695823)) (node (lf 876589) (lf 8781587015776552484896) (lf 876589) (lf 876589))) (node (node (lf 117108525703317) (lf 1080980467862077524) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390276241) (lf 8486466143189543338036) (lf 97318390276241) (lf 97318390276241)) (node (lf 1531270608053633044) (lf 7969741112153366380552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023639) (lf 8781560015069509140550) (lf 2023639) (lf 2023639))) (node (node (lf 85232590831888008332066826) (lf 8633895965198249279512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 991273) (lf 8855464078357723643962) (lf 991273) (lf 991273)) (node (lf 1558297154224275530) (lf 7969714097152671875092) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326231))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 7822239234749645635624) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712327) (lf 1103463281961631756) (lf 1712327) (lf 1712327)) (node (lf 1099004218327990436) (lf 7010528444612839030810) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288473609) (lf 1116987274916986924) (lf 3288473609) (lf 3288473609)) (node (lf 8633859947400709554314) (lf 8855392013067104190508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 1103500667102363686) (lf 16040714443) (lf 16040714443)) (node (lf 16175194319) (lf 7969786166841337839658) (lf 16175194319) (lf 16175194319))) (node (node (lf 84022336846697872777953286) (lf 1053967666459263076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 8634112153373526245428) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907479) (lf 6125012663782550487052) (lf 65427317907479) (lf 65427317907479)) (lf 17249001663)) (node (node (lf 1279039888305635348) (lf 8412679151501408124952) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228341815) (lf 8412679184486756958292) (lf 4228341815) (lf 4228341815)) (node (lf 14832853149) (lf 7969930269934786052116) (lf 14832853149) (lf 14832853149)) (lf 3260711))) (node (node (node (lf 106507) (lf 123154362793995) (lf 106507) (lf 106507)) (node (lf 88858040197222780681601030) (lf 8265096200508301541416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 1103464382010146836) (lf 120410416455883) (lf 120410416455883)) (node (lf 15504023721) (lf 7969885237237047148570) (lf 15504023721) (lf 15504023721))) (node (node (lf 1204243) (lf 1080962875676033076) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 8634103141776224976940) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101206735) (lf 1103496271471706186) (lf 15101206735) (lf 15101206735)) (node (lf 16174948529) (lf 7969876242132420296752) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677910037) (lf 1117024658312331376) (lf 1677910037) (lf 1677910037)) (node (lf 4228309015) (lf 7896161326730020814902) (lf 4228309015) (lf 4228309015)) (node (lf 66526426882133) (lf 8781370831999322030092) (lf 66526426882133) (lf 66526426882133)) (lf 17249018097)) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 9150666041026793046100) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 7231844335302459260950) (lf 15101321423) (lf 15101321423)) (lf 3195205))))) (node (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 4228112407) (lf 8633886960198017777692) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 9150611998930776129622) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973774) (lf 8781370837496880168982) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1269899) (lf 774702708119928856) (lf 1269899) (lf 1269899)) (node (lf 127005875314855) (lf 9150539916047970631720) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509461699) (lf 1103475377126588436) (lf 129206509461699) (lf 129206509461699)) (node (lf 1892521) (lf 7969930273233320935450) (lf 1892521) (lf 1892521))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 9150638997438796218412) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 1103503968455868496) (lf 14027432081) (lf 14027432081)) (node (lf 1666396739890462770) (lf 8781541988576371720240) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5972893719) (lf 8633778871607937433624) (lf 5972893719) (lf 5972893719)) (node (lf 100617327796375) (lf 8265105215404137693238) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 7969759128750899150860) (lf 66526963769429) (lf 66526963769429)) (lf 3195139))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 123156108116112) (lf 8634103132980131954716) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182403) (lf 8855491120846208843872) (lf 125908377182403) (lf 125908377182403)) (node (lf 141302345375905) (lf 7674701301061115166742) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 6346382602072256233604) (lf 810733704162213916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670245) (lf 8855491090059883266088) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 1103489670912180246) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411962027) (lf 7453367399271520305184) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 83417800140907063963435012) (lf 1116994971229945914) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 8633995059783214399540) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 7969669054559328321544) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7969885260326791331908) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394325) (lf 6715425574329711493144) (lf 119307817394325) (lf 119307817394325)) (node (lf 450585) (lf 9150620988537844842550) (lf 450585) (lf 450585)) (node (lf 136904298930389) (lf 7969669061156398088212) (lf 136904298930389) (lf 136904298930389)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 6715425583125804515368) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 1103473177297993736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772475619) (lf 8781650060673777647638) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695883) (lf 819747500486737960) (lf 1695883) (lf 1695883)) (node (lf 96218878664867) (lf 8855274919476792344620) (lf 96218878664867) (lf 96218878664867)) (node (lf 5302214727) (lf 1103475378200330276) (lf 5302214727) (lf 5302214727)) (node (lf 827437) (lf 7969741127546529169444) (lf 827437) (lf 827437))) (node (node (lf 117108525670533) (lf 1008923973604081750) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855234388183685070992) (lf 8634058110177997701172) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510599237781) (lf 6272559594774731063308) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 8781650087062056714310) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 8265060162915189489688) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 9150666026733141884986) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 7231916391796985692180) (lf 122610245066907) (lf 122610245066907)) (lf 3293467))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 8486322021404397453352) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564237449) (lf 1103473177566429196) (lf 14564237449) (lf 14564237449)) (node (lf 15504007367) (lf 8781415875692177211418) (lf 15504007367) (lf 15504007367))) (node (node (lf 9731940489) (lf 954862086109429812) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131685) (lf 8634040091381441675308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1103500667773452336) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7674737340853250474026) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615582834835) (lf 1117018060974129252) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 9150666023434607001652) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 7453178237092054122508) (lf 122609976631495) (lf 122609976631495)) (lf 16577847487)) (node (node (lf 88521223397517) (lf 9150593950447406153752) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819292335) (lf 9150566961834990714964) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 8781650059574266019860) (lf 14832803997) (lf 14832803997)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830175) (lf 8633895967397272535068) (lf 6509830175) (lf 6509830175)) (node (lf 8338874188302428700867) (lf 9150639020528540401750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 7969741119849947774998) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 837753102903230488) (lf 42334217805837) (lf 42334217805837)) (node (lf 6715398561535624495238) (lf 8855401018067335692328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634004080183119200394) (lf 1103490770289606676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040037) (lf 8781623041275036631066) (lf 2040037) (lf 2040037))) (node (node (lf 12013723795) (lf 1008906381149601846) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 7896026217641687826484) (lf 7449468971) (lf 7449468971)) (node (lf 16175079633) (lf 5682227753418909384712) (lf 16175079633) (lf 16175079633)) (node (lf 2007219) (lf 8191327243009885143088) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 6715371531134182948888) (lf 5972893717) (lf 5972893717)) (node (lf 135801968320663) (lf 9150548930943806783542) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987481624) (lf 8781541968785162420236) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 9150621013826612281444) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005126304) (lf 7305793441184017317910) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 139275) (lf 954848892238331932) (lf 139275) (lf 139275)) (node (lf 97318121824421) (lf 8412526040109193527340) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793849485) (lf 1103475377529241626) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857656139946) (lf 8781532972581023940640) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 99516071190675) (lf 963886877818667092) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 8265096207105371308084) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 7969714090555602108424) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 8191291225207982391364) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490711134356) (lf 8412526029114077249560) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120623129) (lf 8412670162993851039802) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 7969687075554907602964) (lf 16711950553) (lf 16711950553)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 8264952085320225423400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430101703) (lf 1103489669972656136) (lf 14430101703) (lf 14430101703)) (node (lf 15772442787) (lf 7010483408616565243930) (lf 15772442787) (lf 15772442787))) (node (node (lf 927837190414745734) (lf 1116985075625295912) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 129204227498147) (lf 8412634126500250615852) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 1103490771363348516) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143666798638) (lf 7674638259462424887334) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7822122132367603810436) (lf 1026943869403299936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 8634085131775761973300) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 5903633720499123699724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153058410315284696) (lf 8191327257303536304202) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 8043618171440365453450) (lf 7896161310237346398232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8855464088253328293964) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867162) (lf 8781505944386189901844) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440925))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6641602578041397330052) (lf 8412553059507934543912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1777801) (lf 1103489670241091596) (lf 1777801) (lf 1777801)) (node (lf 15503777959) (lf 7969786158045244817434) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715081) (lf 981883683873701940) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 8634058105779951190060) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 1103490773510832196) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211025) (lf 7969930282029413957674) (lf 7584211025) (lf 7584211025))) (node (node (lf 963853893275631750) (lf 1080992562489983082) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 99517816152213) (lf 7822338321638029361206) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 8781343810401557757964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753999085758)) (node (node (lf 121506572181645) (lf 9150666008041444212760) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228259873) (lf 9150593983432754987092) (lf 4228259873) (lf 4228259873)) (node (lf 53332690034775) (lf 7231817313704694988822) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 6509830169) (lf 9150539909450900865052) (lf 6509830169) (lf 6509830169)) (node (lf 11953940561512599404548) (lf 9150612001129799385178) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401054597152) (lf 7305703369191469744150) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 81000834017453136398098442) (lf 981868290710913048) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8486322024707295297670) (lf 9150566937645734903848) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 1103503964429336596) (lf 1679437) (lf 1679437)) (node (lf 16712081577) (lf 7305703374689027883040) (lf 16712081577) (lf 16712081577))) (node (node (lf 1220629) (lf 1053942377423388726) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 8633895980591412068404) (lf 11879702699) (lf 11879702699)) (node (lf 8855446076609906966672) (lf 7674512142180183867400) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 8781532989073698357310) (lf 1859795) (lf 1859795))) (node (node (lf 84628054144109948558278664) (lf 8855193843688383250456) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1107986125593821334) (lf 8412724203990356328502) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 8781623033578455236620) (lf 119311441764505) (lf 119311441764505)) (lf 3260681))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 7527046293573482151976) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 9150666050922397696102) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 7674737329858134196246) (lf 7181475939) (lf 7181475939))) (node (node (lf 385055) (lf 1053928083772227612) (lf 385055) (lf 385055)) (node (lf 11879653543) (lf 7527091331768779194412) (lf 11879653543) (lf 11879653543)) (node (lf 990906280989769868) (lf 1103475377931894816) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 925803) (lf 8781559994178788212768) (lf 925803) (lf 925803))) (node (node (lf 117110136283283) (lf 1026937269984591883) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703057) (lf 9150539922645040398388) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 7969732104954111623176) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 7674755370644922777670) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 7896026202248525037592) (lf 1269787) (lf 1269787)) (node (lf 3557105689) (lf 8412724206189379584058) (lf 3557105689) (lf 3557105689)) (node (lf 9150593986187843240088) (lf 7010483405318030360596) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3227927))) (node (node (node (lf 73735) (lf 3359091) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 8855247895680004816936) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1103500665089097736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369789605) (lf 8191075029336124031002) (lf 15369789605) (lf 15369789605))) (node (node (lf 3288473613) (lf 1080958477629521964) (lf 3288473613) (lf 3288473613)) (node (lf 129205167055019) (lf 7896161321232462676012) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 1103503965503078436) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090831) (lf 7674737338654227218470) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7822230220957885309060) (lf 1117015861950873696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 8634103146174271488052) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 7453160222693544607756) (lf 52232775720983) (lf 52232775720983)) (node (lf 17181868252) (lf 8781650092559614853200) (lf 17181868252) (lf 17181868252))) (node (node (lf 18143888236557) (lf 8855392002071987912728) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 9150639015030982262860) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305051) (lf 7969885233938512265236) (lf 15101305051) (lf 15101305051)) (lf 3195173))) (node (node (node (lf 10268844169) (lf 98965106622475) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 8855355982071061905448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1103500665357533196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 8781532969282489057306) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 1026919680415924276) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448525) (lf 1103503967650562116) (lf 14027448525) (lf 14027448525)) (node (lf 132507191877809) (lf 7674701315354766327856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1117021358502264843) (lf 1253401) (lf 1253401)) (node (lf 134152566636692) (lf 8633995060882726027318) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798001593970114710) (lf 7453205258689818394636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105593)) (node (node (lf 990878240020267148) (lf 8264898035527627112476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 6272613643467817746454) (lf 15101321435) (lf 15101321435)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 9150548916650155622428) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295802051) (lf 8634103170363527299168) (lf 14295802051) (lf 14295802051)) (node (lf 141302345490593) (lf 8191147084731138834454) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 95118293049477) (lf 1053925885017407512) (lf 95118293049477) (lf 95118293049477)) (node (lf 22542605918217) (lf 8634103139577201721384) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448837) (lf 1103473178237517846) (lf 5436448837) (lf 5436448837)) (node (lf 1925227) (lf 8781442900588476366880) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 1116992772475125814) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 8633913994989921583156) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 7010438362724686807048) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 7969903271426765963326) (lf 2040053) (lf 2040053))) (node (node (lf 88520954929289) (lf 7895981166252251250712) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691421737) (lf 8634103147273783115830) (lf 3691421737) (lf 3691421737)) (node (lf 16711885015) (lf 7010438369321756573716) (lf 16711885015) (lf 16711885015)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 8412490009113151242280) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1103464381204840456) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 7969930271034297679894) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 1187975) (lf 1187975)) (node (lf 11879653513) (lf 8855256905078282829868) (lf 11879653513) (lf 11879653513)) (node (lf 5436465227) (lf 1103496268653133856) (lf 5436465227) (lf 5436465227)) (node (lf 925797) (lf 8781623044573571514400) (lf 925797) (lf 925797))) (node (node (lf 99516071190661) (lf 1080980466318344203) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833321) (lf 8634040095779488186420) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531272257522401300) (lf 7674638242969750470664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023607) (lf 7969930297422576746566) (lf 2023607) (lf 2023607))) (node (node (lf 85232590957989897410068490) (lf 8855256894083166552088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991257) (lf 9150611983537613340730) (lf 991257) (lf 991257)) (node (lf 1558297154224275482) (lf 8191075026037589147668) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408153))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (node (lf 95119098552453) (lf 7896026211044618059816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1777863) (lf 1103464381473275916) (lf 1777863) (lf 1777863)) (node (lf 1892455) (lf 7305676349792728727578) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 819754097288069172) (lf 5435957257) (lf 5435957257)) (node (lf 8633913991695816810634) (lf 9150539918246993887276) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 1103489672254357546) (lf 14966972615) (lf 14966972615)) (node (lf 16175194287) (lf 7969849217236121141290) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517438318590189256710) (lf 1080989263955099748) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 8855473082258443518004) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 6272586616372495335436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248936159)) (node (node (lf 1279039888305635340) (lf 8855401009271242670104) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732412989545260630046) (lf 8634040113371674230868) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305045) (lf 8191291198819703324692) (lf 15101305045) (lf 15101305045)) (lf 3309863))) (node (node (node (lf 221195) (lf 125353386082315) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 8412670153098246389800) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 1103466581033435156) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081639) (lf 8191246166121964421146) (lf 16712081639) (lf 16712081639))) (node (node (lf 1543675923) (lf 1080962874132037643) (lf 1543675923) (lf 1543675923)) (node (lf 95119165653132) (lf 8855464070661142249516) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948559) (lf 1103500669518282826) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 8781532981377116962864) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143619768329) (lf 6198808653873847435288) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691307031) (lf 8265096208204882935862) (lf 3691307031) (lf 3691307031)) (node (lf 48934106603545) (lf 7969732107153134878732) (lf 48934106603545) (lf 48934106603545)) (lf 17249018081)) (node (node (lf 4228128799) (lf 8412490002516081475612) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 9150566962934502342742) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 7305631311597431685142) (lf 122610245099727) (lf 122610245099727)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p27504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57602c815c812f01f404b407b80c201ea425c86910b520be434882e8f9b21c43e6484790da40823c1c86d0f051fe6436884c8fef1fe43fb47ed8ff21fb23f2c7f90fc91f463fc87d0908b211c422483b908e20ea414c84710512126429884a903f214c424478790e61e1a3f8c7f1103d20fe41f88509063213c41847d5909e1f52007c86f001d1ff643787fc8faf21bc3eb470790be1c1a42bc85d0e0d1e1e42b8706801f1e1c00747838f06003a430c05b10c13fb608180591fd9413e0fd904ea0ab039c01f88028b2b1cdc2ca4fa381123e8a7cec0891f393e7e0448f9e891b022c24640ad810a02b2055c08501550dd63928374851f018c147448f8116123a249c08b09250a5e03182968527018c149429180c60a4214ac06305290b8e04482e285b7022416d42dd81120b7216fc08905bd3da60448f6885c30224170454d8e4615320b6c06102d905ce030817282eb01840ba40a9810a02a2053c085014d05c6030817082df01840b7465d8e4219722a9c7230aa5153e391854e8a971c8c2a545518e4615421b9c72506e50dde392837686e31c941b84f65810e3d920e5c0870395072604381c8839f021c0e74f8d8e4a3e327b0c0631ec1414e1948ffea0a31a4c13747dd80c206643ee504f80fe04040ea81baa09b1934017504b81d2088a22bc06508ad412636a90478ef21dca3f7c83f0fdd204e3f888129f2b010c7ca407b808201ea3e0c86d0f8105e607f817902b9411603183270cd60a52821c02d0879410611b8272a07f114c2b9503d81e20ad418c834a9ed702247b550018d0e400281dc5b10c6540e607c903789aa033a5e4c55b17911e6e3cd8094a06b143c31950338b3208a203dc19b00f51ec642787b09fcf1bc42794fe18f121e4223cc3fb08f121861858fe0901f21bc407480781ea1e9e0448317019d124604584908f4703d406740bb8682033a035c0bb1fce057a002c0bb0f461e9c43688610f22201c0358005088112560458494a063018c18c80cea05f141c067502d81860d2a815c031012940a602b8442a04f02ec3d1886d102a13ca812c50d019d408e02b800500d51eae3d580ba88f31a8423c4f778c1e3dda810c7a3017501c602b8070a03f02ec3d1886d0f2201b242cc87110b21c1a80ec6fd0695406e02b829f006a01a280cc05700d5405e02b803700d5405630784f4a0271edc3e247ff90c21ffa406c7f110191f1e3f7883f0f8d1e6e3cd80ba8f4b0f0c05d87a503753dde05d84f51eee1e8a808c05701a60244035900f8f2a1e7a806c51f0bde16fa7edc0631fb5402e07582f706853fe604280eb05ee3fe23fac8670fe927564ea811b023e28524eac9d50246261a804c577034215b2803c4530aed3f6e18c8fda906b21c441a486790d2219a411c871104540161428392a007147429d4fdf81d23f7a800c0ef033e01ea7ffc4d7019d3fde0738ff69ffb08d433082808f2b21843ca47e790e61f9a7fdc3ff09751e76437879c9ff30124053409383f6075c05d80930f371e8c436879a9fef021401f80a69feb1e9c05d4ff38176110c3d38ff190c2201a7f7c1030f531ea405d47b790c21eda7f3c7b710c21e9a3d4c7a91f1e05727efc08503da3f7a3d9c86d0f651f6e7f387da9fdb08040ae4feb90da1f6a401c05f00f51f0e43787c28f1321b440147858982017410280bb0f461e9c3c28789102a201c27885ef08811e963e1886f0f49073604381cc8fbb04140b647b98f72213c3ee4fe98f663f9e43687908f5f21bc3d74279811209e27c3c08b1f0d3f9611787df86d600ec127478b8f161f7a7f1c325072d09e619082de84e309c400b827883a3021c0e84fe1846a09f20e8c10d03a13f7e02380a69fbb018c1928fdb846e0a3a7ecc063064a08dc1484fd78d6e2c227eac08703a13f4e3bc86db0edd1d3e39184290bca152a2cac7230b2a1d3a120c24104861c727e8c169072d3f3e04d84ba9f9b06e40ee4fcb82763f263928fc8905b210c3c6c78d1f951e3e416878f10c61d227e5c8670e913f261aa83729f8f06c423085729f8b0ec45574fc3876a2aba7e0cf89005d3efe02482729f7b1c8c29085970bce04f42a64fbb8e3e1d3a42dc85b0e0d3ee628686fe9f6f1f3c412c869104920ce41988730f953ed639a876e9f6720ec42387ea9f6320847d7c87310653eb62df8fab8e0e20dc434885a9f5321cc4164fa787aa0f5c1b182dc8fc721a43f14fa5805200ac3284fa3848e0c8c16e4fa18e66160c0ad855e9f3f0c8416d4f9d863e0b727cdc5e5086a12ca7ccc5db090a12ca11dc23b04720f627cbc3d507b2022411c832105b93e5602f80f1057601ea2bac4050ae93e4e04584d9080a12527c8c8091f1f213c3dc4f8d86ae0dc27c5c0c7019600ba7c4c23b047a1c727c3c4db09293e1627180ce9f07042c2994f818bc212da7bfc105029d3df62f084ba9ef702fc1134f798e3e1cd43a74f7790da20527bac12f04ae00ba2bac08b09b212322b7c5750e2615ba313c6270c461d5a7b9c52b0a5a1c6c38683711ee309b412d802e9edf1c347b6c5e90ead3dae19182de9ed308fc16d4f678bc21d5a143c71b0e260a1c1cb44fd89fa14440674f65822a072a5f6cf6517da15f46004f658b02161c5f04f638a4a149c0174f61847e0c7c14b4f5f8bde147c2de4f5d87520ef4531858114bd3d6e1d483bd14d5) (q (ReplayFast.packedGroup 6 0x39246d481db1ab925761ee891e9217021404480871abe392c0ed8daa8bab022c04385290c021752470c08b0112420a469c8d30d7e1ae44b948d392ba1adc4b148c7810a02241d488e1077a231c48588d31a93097417f4911810a021c6a48dac9157021c4558911037208547274d499a9236dc0ec8d729b5b36b4727490b8116022435e86c712162462776c08b010e14a42e9490780624064807884c8fbb2414011816d02ea0214043917722f2408448387530fb9242e3dc89148fbb07d43ee81f6920f022c7de808911c21c9409d83730eae45ec38c85e90bba1acc1d4808b0112021c4858911120e243448c858708ea3bb478f83c31d0945ee04280870bc608740fa48e187520ed44705179804605b48bb8175010a021c8bc87dd03ee1d4c890891f011602241ce83a5120623441bb837304ba1c6446e86b30d7a25e28bcc02302da45dc0ba8085010e07c40fa813b0ea6448448f839d120545de0428087033a06840f851758daa1bfa6d6cdad03b635826a4c1d503ae3522482c02302da05d4482892922e71cdc2d187771f7524161d48904a2e30c7c11f8290a2df0c6411b82af052145b63a88245848a091c38e516b8ea20d8c38e824707b145a67af85810bde459e41a88410c29459611b82b305213cce14f822d049d3ab609f83769d573aac30586111d593aae799860f1d55458e07582f3015545861e781c8a2bf0c5c178915d84720b6a8adc02b22823d8c0a7515981de010c4015157889600ba8a8c06122a143a629490e8a2ab4524067808707b1454e31a8639173d3a9e7538440a2a301942b7514f89c21db28a6c04d02a5452e35084768377080408181ba8123403c0484129807a04a2367c6a10d9d45260448321019d451e2ee81f680d70164035514580a200ba8a1c77b0ed94506324913f8e861c7289ec09d05f944ee0868174a2730f3c1a6c32107d10d161a680c1068944de2f480a503f1383e1be8e0ea26b146c2bd853aa26704ec1b9513182860dca897c5290b9d055e08381c882a3055c00a8150a25b1f34420512b8a461d3a894c5230a95449638f9124a24f03b428b51258efa1d5a891c7190cb9448639b8fbaa23f1764291854ca23b071488dc35707b144662918550a22f09a41ba511586ae0dca889c5db014a07140fb51118e8a0e52887c42f221b14842a7510b885e154a81ac7812069442603c81b4a20f14842a6510586aa0dd2881c8650e9116962d2854aa20310d432e50ff8e8a05a41ca50fd84d23e3287dc2d107b143e62be90f78a7643d6414886b0e9143ce3c08756a1e3176c24285cca1df177487450ed8e8a05a42d08570a1d7210430950e9838a173a873c1470aa143963228643005d1c0e3818748a1c7161c29d8539022e10440fc84bb041a139c30b40bb867602ea870c7090ead437e3868756a1bb1b7c06750db843e033a86cc14906e9435e09e854ca1ab0ca437550d382460782868c4590a95433e1e490cd8fce1f2a865c2d10d5d43263908756a18f0b441e950c586a20f22861c76907a9430610a81dea17f135428a80cea17b14742e050bb8e7a1dd285cc0830996211a85bc08501d2033a85ac5db0ba542ce02580a8a1630f0c1ef50af892212541ff8f7ca0f303dc83c50ad8f3a201281bc0f7206d42ae392872104e9035e32386ac812b035c24e8039012942a606b849d00721e6a853c5e303f13f8601b84431d4f3f8480c4d779aee1284753403f807e02a22ffc5ff0a521732852c10d0391171e2e38f64a1470df40ae50a18dea0d22318c5b10c5718c43a9862aa13f041c0f281c8a13b036401c84a1012941360e481cd022a17327a5c64f20993cee79d84c3099a3cda79dcf4b09823cea33ac6710cea1c7284dc6510e3942663928756a12f1cfc3b650958bf618a2204c409080e1c72819c0f520651e96040830d0f49424e2f084b2a1231b743b6508f8dea1db23edc22d20361f6c13e508d86aa0dc2845c1010719407607c901ca1130c6c1f44071854a01c2843c73d0ef617ec3b850858dc61db2841c6d50d61420603080cea0ff00c480c507d861e3fd283dc609044d41e630e8226a0ef17943ab50758786080c0dd507386e609d2838c14f02ae04241b8506f8c8e1aca836c5930a421d3a835c3f7088141a60828174a0cf0184829438d80760dac0934385871a0e1438e4f8586523e123dcc6410d6509fe1bf8fed0f7209fa82fc51d20bd41963088218a0c71be43ab50619f1209ca82fc7ed0e0d04a629b8128a0bb0fa4194876ca0b70fdc22150598e7a1db282bc10502d9412e19480cea0571ecc7f65029831601a2810c0c507d1405620184010e3940461028846a00301a47f48fec9ffb1ddc7bc4f758ef63d9a439c77b0e7a17ec3b6487181de0694020880290df07b4825439982de1d141c9439187221c541cc486d8f2a01b23c2c07f0f091e6e03e879a812703540494869827e3dd242fc06120012176261901488f3020c23c485b80ba3ff2429c07d2021214607a822682f307f40bc484f898240a2426c07d205501b602b806c80d3015c034406f80ae01ba0ddc07f037509f602d827c812b01f404a41bd80fe06f20dfc07f037d111602e844488870174221409180fa024223bc08308ed110602e8440888f0174223428180b60a0213fc05b04fd059602c816482bf01640af416180b205820b1c05902c5) (ReplayFast.packedGroup 6 0x722908ca270d7e28b2907c08b0592257c067495981161df44ac81c8a41b0ed45174db982460d4486781e092b30b2406782271b621ae44ac4db1876a259a4acc959116e048c10a8db10caa36e2905d161240348043ab5209876a25be61c86bf1865257e4b786b70d72257a4b7c9590d7e25ba900c7090ee13aae17992090052071c171832324021de48fe4ddf8af2377c30586111d5614dc6df4ddf9bbe3cbc3068ea8a413022c8fd802f058e033a903c5870af62d0a902c90124070ea446f52018dfe47f2685ccc10c1e342a52ac3bd14a947fe5b28a55075a2c5a6efc5371bbe18346dd51fda3fa2d5c35b8b58a3fb1afc35c8b62a3f723d435c88f890db037c43650a78bc6429a3d2c2030f4947e606f91d4a1630c348585029806640a28fbc0f50451003e02d800ea2e70efc8b94e498bb6392272ec7231cb93cce01a8f32a3eb0c6c3d150a3840e428a42ec0e310b911e6263847890b70c3c42d48538062214a2d2c5df0b4947c62ee91f0a3d317648f451a18bd246822c8c73d0b2143a62ee90e882f301640bc484d81a621328f9c35707a52fbe3348bee8b371dfc2cd50218ef240827d1c6a71f453ed63bb8fb49ed30c7c7b451f1838a17428f7c1c50b9e1c6c1ec51ed80fe020486251eb8e2a0f4a8f4c1c5239d479e1ae83928b4f169c7dd51e587b6460a8f1c5a10add3a9e014801504e90016002800100123a9a8f0c2370525477e38d83969fb70d5c1ea42af855e3f6a222c3f708890a060b99069036909f626e83230d521baa116c22d053a09f211ac2350501477639e85290c0215b2897c601225d476e3bd8770a3b301340aa51d7a3ae476436086bf179947668eb8c310d8a2f528ebc6b70d761ae45e74adb95b61b0c5fc4d9b9b36349c0be8d189a23177c2a64bf79b36061c0c78d1085770aec078834a97a72fdc2098bd2812300c404851d58c2213d28e9c22d062209f201fc0e7007d474611c8272a39f148c2e751cd8c9600ba7cec23f1f390246069809100d1472e122871d0d560b8a8e4c19101b601a284bd09707d1471e32684830d59471607a822304520d2c2f190f2a3870b4417d4bef8e221c2c38b82b704820c6414845838afe160c2c28beea38347044988581125947062c3857d128946fe2f481f8a37b17942a851bb8a3a14e28dcc8231082185a8dbc5c9039546d6299871ca3671de43ab51b18412156c0af51af8bb612da855c0650022007c8558cce801f020411a800ea35b1d141cd51ab8e2e15420a6c01d002205542d4814c8fb7019403087170e2215da14fc29f0fb546360e2918c876f1cfc1db400790123fc47c78ff5000e057a8d4c7170e2215ca8d3c7251ed9469610a88bc81270c2403f8092a347121435651a1814a12ea8cfc0bf02ee08a468948859ffa46848d1919f0b6a1a6c1d28884a3473ff48cc85b50d36464a8d0cffd017e007400881770452344c8d091990b56054a8d0c69b074e0eec462519f8b6a22328cec4970879344e030805f1a25466e28d8538a3331ce48ca4fe187ee3f8214dc29b053e350268dc1871a35344e6cd8d13031206046884d1380c2366c02f8d1b02fa344a6cdc191031606146cd51978bba1d5a1dbc06300c20f8c1ae839a875709a4891837087430edc1d08885073e22221d0c3a1075623021dbc88d118a0edc46f519580c601841aa8396a327464c1dd83b31181464e44483b11109464685582fea31f1c5c38d8248a31b0d741ea518b8bba07e2436c4f110da20628c4c7ff102145963379164a1231de48485187895a0ffc246518581ea089c111861b0361460e39f876ea3030904147517f814e3db4055517d8402040c0b251798a5645de206871c861706640b7428186160a028b9c3bb076629628a8c04d0cb944862cc862922a213f2868c3bf137d429e0fa90a7020e3f52837d0b7215d16462fd877b0b2218a429090d10ad922b6456906f130a047c509506f8236048c4e948ad935e281408e8b30914b41bc452811f115941be08e811b11cd3eb60318291004a033a419c35303723eb20efc5bf1066077a810c6db1fa71cec3b64fbd8e521d2272ec5211c971d1438e4e49890a12e26d9c64105961aba6d6c7450ad936ae1ad813706e936a60c881950c2d366605282fc9ae71084219802e9ae3012c0564d61811602248374d5d80621e6a6a3c085011209a417f45a38bc2168a4b9c73b1fa525764818123117d244604580870bba1742486c5b51f75242e4858d590932354a485c49b093a38ca482c15b1c0a0644694459f8b3e44822cdc59b224122be2f088ae8b47022c04285a290af215c414853891d317a425b48dd8b5a1532453c5d7114d231e03c81b28b47140c25b41d983b224441e18085010e168c48848af8116021428484b6914f022c04385f70ba10766044890b114e075c0ec8db2914f242c04280891a8e07546b847dd8116021c2ec87dc9127229c457888b0246224a457c11d023623a2453c883114e047c45748ab8a3615fc29d47e58fca20aa3eec5230ba5168e4b983811b3237a40ed8d4c85db257446387dd120a008c0b68175018a0fa42d19173117e021404485d5129a06e417683a5073a23744688d4912050bb604280871ac202241768e5c8b47008c0b68175017a247c2d191210ea61dfc7768227115624324aec8c7120a008c0b6817522e625724b9c085010e))) (q (q (ReplayFast.packedGroup 6 0x5fa002c5db0eae0b340e3870508fa120404585090c5218bc0028055817e02744c0802e800b1c841e7808b129e088c02a805f00c2018c032814d126a05dc45a8123192e322c63e8c85191e30f4649820b062213342ad80df00091df6390895e8e0b176c23e87050efa43248fe4909877a295a3becc890a120724014801d05c61e9c19186fe8e0b176c23e84810116071c166875712b205fe4a7802f0a16027431784bb01ea24220bdc47d01161c140bf817b074242946448ddf1bba1df43bb83b5073a0e445cd477d969e1de4233c6b716a10e8623e84810116119c1d0895111e21df435b89548efb1df41da895687430b340e385db074200bc21c84ba88cf0b340e385db08fa1204045893d129e00bc4c08d0b08ce260628683410976242602883008df310ac32e44a58d720ed46114467983e1afc61341dd823e048c4c1417f8e0a11f4240808b02f6119c13090a5191235746ef8ddd17ee077425286f90a0a19ec4c3827d08ae1a3c113846d08d606b4510817f1b36275435b89d68df32ccc37c87e38d6e2cd2252c1dd04c235745fb808b08fa32246ee90a508ce12943f185050cf609f434782270eea1c4439f865d05e211b423581ad130224220bfc46d08d634646f28d4b1b8637346d38de31b7a375c02b80d3062207fc0bf84d10ab600124c3c45d08d615ba3f1c1dd04c235745fb808b08fa32246ee90a508ce141433d827d0d1e1dd485d82270e7e481c236846b0fc50776130808b08fa32246ee81dd08cd26161da8bfa83bb141451384e723fa07746ef90a50d721ddc49cc6b7186a0e8c1c88ba083bb06dc908877712de161c0ee479b80c2017c8cf81ab11110e8616681c7129e00bc07c826b060109863cd83cf08ce129423e808b0a0a141c33d894f04fa00445fb806300c2017c49c826107220e8411381aa92731974388877491fb23e435b88fc916f1adc61a479b88ce141423e8507241d119e2ed84bb116e119c215879a915b1b347aa479b9b7e289a233c8b70bb612ec240842b08cd1bee37d865b0601119e6ae8bf71912429420885cb036e089c75589ed08ce22b439e8db9127228543cd4939942a4842456c74d0e6e1ce40d788ad13aa28b41ce83b30af626da233c4110efa36ec19f89870d7224e42338a1522e626124c3c4111272119c50a9173130d22b635c88ad145a16242bd89dc9d5747f46dfcd5d0df636ee18082391b6b1a6413a49ed9aba1d44045916d1d560b8c18b83010d0e09d2233c1af08ce06aa49cc5790b0e16240d789eb0d7227b245bc5db097612040e382cd1272176c25d842b059a071c2ed84bb082206dc240808b085a2fdc01780bf044e47ec45a8123142a08546df860b1b7522d645a86b9116d24e6045842b085a00bc49ac9390d7224d250ac123142905ee0bd88a9991222a20eec123042a185c89681dc921336d44844eab848a0b8c32880c90e3a044c0174ddf847e0c7c1714db78ee61dc439d827c9b6b048c10a8db507d636da6dcc5870af6301c35c8c0e9abb00540e44c8981820b8c01481c898771cd43b84bf7820e05525dbcb65175f0ea458b4a2396320ea45b348a988fa176c4544a2197ee27644e7c581139d285629f882b0fa2284e10a81dc930316246cd490993020e8c4c547e3835a1f8a454c08b1bba48020bdc7050bb611f4240808b05ca071c1e883cf059a1d5c0bd894f005e141c452c42d09751e6e35b86b914510e0663a8c790c1e318a0bdc7210e121c7c24b801100c2018c0aa839b02f612948fd890900ca018c02f80550e3e0e043cd8123117a0e8c454479b992e322c6468c85191e30f4105803906221334069879a8703018c0308c6d18ba317c6338123070222a20bdc06500c6018402f80550e3e125c4ac817b1426229450a8123121325041d18908942b018c030805f10a622a46268c47070230fa509cc971926322c6428c3d0986036410583111ab905ee6368c3b18ba31c463a8c7918be319c105817b01be133407f855b062201aa4acc72123f51c162e581b70bb611f424082c30116023417a82f3095a12a4051809d1bba1c1451187511912253c4ac8a13175e285451090d30f961ae43f390c5176d342e35b86b9184132264a886b70ef22552511c08b0eae1c8449e894f1426288c5d7cbe90d722faa511c1b70e420b0c50a8a230246288635c8a20944737740ab82271902322c1f78c88942b288c6dc8bb894272d3435c8b4e929f0b24067493d929e1ae44a847058116377417a808d0b961c1449e8a130e42256632e87190e2225648e54a13836e0b0c4d38a150d72284c6ef8bae944f2fc45134cc39a16182c3088cc2942b2ec450a8ddf86a2433c8604ddd8642458400e80ce97e31adc35c8bf2944f2fe435f8bf0934f2cc435c8b32927b022c0e382cd02aa00bc49c86b9126a089c4d386b712791c1617a85cb0e0a1c8432e87190e22289c8e5832112b128b66de8ddd0c1e378a513c65d0c7e091c388808b038e0f3c0aa802f044e269c13e8774934f018402f868d0356464a4acc3230ee91f8e6cd87cf936a0ea44d3470585e60bd404681b705863aac4ac8029003a071c086810705c64524191831f044e377c38287e30d6e1ae43e78a288fc7289c35f8a2d0f9f1de437f47058246434c3e787cb0fc620943f3853b0a7e1c141b683c90caa0e441ce8b6892b305549058959241e) (ReplayFast.packedGroup 6 0x26c26f1c69523f9375e0dc90bc9b871cd43bb8c3b0eda0c8426e8dc185c600b424a4d5d8a5a00ba4c1c7170e2215b23a6c74d130600140bf8d5c9b7f0e546ddc10d039524f65b386b716c905fe49e817f1b7636f61da86b717f936ee49e83b502fe36ec35b8a309b7705fc49e86b702461c847ba8473185630746dd8dbd0e7a30447af8fb1226936f66da87749b770f8c6dcc39d175936d633d827c927b05fc3778d4b08e61c847ba893d0e7a1cfc5fb82150d6e2d248b48b40927b24f43ba83e313092fde1d48b12930b0ea435b8b18927b1c8426e827d092a18fc35b840b0e3a0d741d48b188ddf1adc5b3467d8e7619e43ba867d07c60a3a0bfc7211eea24f44c287211eea24f490687211eea24f41da87211eea24f4091817f1852306c6dc8db51b761c54388873d0eb20f543cd8c0f17ee17bc4a886ef1bcd36ee3ba872109ba09f424a863f08161c741ae817a9b7336dc6dac3e302f524f63908473169e2d945038215127a1cf46dc8db5217536e61f18bae9b6b137424a917906ba2eba6aec9830e9a366a49ac6b7126a35720bfc17f16c5369e2bc856c9b3747f449a92089abb1ae45ac4d4b8d6e282268cc495004245220f1c21503c5261e347849500320b3416489869a1703e41a549878d3609d480e830093070014403c71f0e6a1ddc3b684dd092a102c20689828e9b0014239880709f6137452a87530bc212ac37f82f1067e1a5484887110e7a1cfc32e89870e99323e0178365183f14b438e4bf18e6a424252ad0910ef24382527c105072d28b652783bd16a5289e1da8c1a900f00140458495004202ec403498791521ae41ce83b114c9260e39a8986900f201c002849507fe103420589830e42197417a8a030ea6129c37f89870e2a1d9c1ea4a03a0c612ea4c1c2cd000a125400c8db51305261e38e83cb0ee1260e002849500420b240458301013a033a49ecb47169e2d948b48b3e9273039481348a987620ed455448a5877a2942403c005092a00ac0e5474da3fe1d3450589f1075a280a3a6c6b9168a2d345ad8b3b042a45a2313c7810c5d0c2e3bc9200800b022c240847d0bb6001405280f1914a0c2c40381c30e9a03c445480a5011624e44c3808b0472260c49e804d00a244dc8d086270d721adc38f877c9273022c49c872114431dec3ab4983847209ac49e49399152260c0528301047224f412f893881e31d34045848108fa176c052830b100e070c45280f1060208e449e826b04be24e435c86b713db0ec4550493992721afc4eac3b1153d24e61d88aa681e31d34045848108fa176c052830b100e172c0e188a91bbe229418b80f10f4e0b8c07a80f9226e12ec08b89ed082206dc4ea916d0eba1cfc39e913b08561ae449c49d585861d5c6db872107b62fc451083c70d721fa435b8d0b104a275461a4a218d721adc5de4a158d722efa4f6c42b241127562c3853e8e9b022c240847d0bb60294185874d100d261e1808983862e1e9c17190db0a16005c89b863102a5201e0fb81f50b9e14c440383010472013449e48079152201a3a6c8a50616176c23e84810386260a39bca5516c903c638f875711520c5c3d382e301ea03c400b916d226e054c3a687390e6e0a0614081b2930702944c189870601260e0458982930f22a405287a701f212ec21591fc930708e449e826b23f922a600f80c905c50c2e05285db08fa120404581c5059a444c87481f50b9e042c18587130e363dbc1ea88a900c60e5c3bb9205076a25d61ce891c915300bc8fa804d0601229623e8481011625d445280a50bb607dc0fa85cf02163dbc3c088a9130204e411448a9915224f24bac08b090211f445280a5038622a4171893d062e0c040288505234122a600f823901760c02452c5db038a173c3bc8f6e8fc71f8c5994005800a229445446fb8df61d5a4afc2390cb9229602a85db0b9e14c438b870d0902022c4ba91b312be1ddc452893492eb12042ed85cf0e1a1c5c02a91b30a62022c45291fc92db1cac881495f8bb6437c2e749598a1a4522454c00500aa176c45485ce914b1e6c452893c92ab1c3418849518af6048c10a91b9226924f617188f9819200ba454c8f90e2e1c4c38683110ef21ddc904893d0eea0c84454493d927a482247cc5310e2e1c3447c848101160c443bc91fd0f362294017493d864622a617188a584721be2188c5db0ead01562ed85cf0a621c6c38b87130e1a0b341ea875700aa22943c0877f0902022c4548311005e1e6c49ac3b5116f1ae445b48a9841600bc3cd9208914b0b343bc87770902022c45489850d720ed44a088a517e922a61f187770ec2120404588a9126a1e6c0aa802f00c6019433c83b51ef6255c4bd88bd234a25b409186cd1b8124d635c88fd876a22d61ce8ba291530ed40bdc39d175501562ed85cf059a14c438b8055090205ea452c79b005d05ee04588fd005e1e6c8fe40558bb6173c3868757059a0b242988781011612042ed805508fa05ec00880ce8f3710e4135865c82f7022c0aa802f1ef61e6a002c17b0ef60012382c3b517f905fe1da8c38829b05fc16681c708fa00143c0877f0bb61204045870502991df61da8c348e0b082c188c6b7076a25ea105c3b512e905fe0028781059a071c2ed847d0902022c47e814d929e00bc285809d1149001645485db08fa12040458757000a1df416681c70bb6)) (q (ReplayFast.packedGroup 6 0x1540008005016a03c423389370d7224ea078c0b500aa0f4400040b580aa1c0c02a87050001015600080a50bd2022c240847d01e1000602a8005000205fc05a405580aa0004381405580aa176c0028001016a05340bfc1dd04c205fc0f042618d6e22ea0bfc07f00fa434c3e586b70fce47b4492414d8e4246ca05ac07f00fa23ec45c893b1242434c86691ec80ab001402a80b50d721adc4b040b592e21afc4ad40558bb61de402a89550b9d015600085db011611f46448ddd0615000600280010bc22c740a680550a1202d20a6c00101f31c847ba40558002178458e800500aa02d649a83a111f50156000805500421784164862714aa41ba02ac14d00a9000605a800101f205fc347800083c31adc49f41dd8d6e23fa05ac68b000303e400084d3095214144c38d9a800303e413081e101f23e4c00286ed000229542528495013a3fea000c0af0012000405a807f00fa125c25784ab1aca35a46b68d6309e620647f887950ffe110420a85550ab635ac6a687db02a208946a28d5b0c1e077447947db815e000403f807d02ee068c80c8d0e894b03e401082c90116295406743a1876a25da0f0c0f903c209864038d9a83c303e41e781e10ea60984015849509ba1dca130c0f9039507861e7830a81f30b34002807f00fa022c24085db00aa071c07c87210eae098417a84ad0146197401787db10ee21f443c887510f6048c0f083819f6e44d207cc055079e176c23e800500fa022c1c084a904c21d5c636887f129e03dc07c8c6307de31aa130c26100a90e0602a81c70bb611f424082cd000a022c43f802f129e028c4c084bb00a20c0407a83810eae098613083a0870301f438f838112a612948fe487f90fe1ae44404b0d8e7a1c72513c7410cf1280e23591a09363125426984ba92b320b430a47e3842a459a3a5c3b518651bee2f2843721cd0f263bb8c3a841747ec10586b91b610f1e7d983c881970b2401090910ee212541e5840b081a0ffc38e91550eaa027428684ba800b00147c983c70bd2029406586fb10923f540fb81f5041a256410e81a7033215bc233874b0fc6370c6de474b88e62fac5f28bdf22d2370c5fd44678e96119a4acd14d02a60c0400b893d862e0b8a424c02900560b8c0668494907b20d4875474b876a370c3a588b70d6e1a4c6e187eb87622aaa3a5cdc312de1a4c45444678d461fac8fe874b0d46377c0528f93136220f4424851d08ce161c41d8fbd0d6e2d7a41ecb47169e2d7428e858710763ef23a5cdc312791bee00280cb0e051bbe5138bfa8cfb0ef452546258e4202942f486fb0ddd142e0148fd481970f1c002867d161a0ed406543d18c4a032a0bdc3a91741032e0bd867d059a0b242f480210e961c841e880cb0eae142c35b83b313dd1d2e0bd8807116d05ee0bd8625876a19f2285c08b043a44dc2858139025a189401783ff2341142e045850b0c550f4616682c9014a00840458a02819717a43908757059a0b24052802101162c7441e91a109a61254205840d12b20f443a5871c80430084065417b82f619f258ec71f0efe1d5a4c2c52b005d05ee403898510ce05ea586c005078e1c1605285e90e09289e35c8bf4940f05a48f1450b89a6142a501c83d2342134c81749a787522c324c2c2c9014a17a404584dd04fa125439d8021081610341ff91a112b20f441e7871d0ea236da4acc1f501ee033a382c30b14aa0f3c24a8d1903ee07d401580190e03086c0a944f989f2142e28580ce8197032c24a46ef8e4202942f48a028cfb1c0416682c9100e1c1433e88670bd21c843ab8779130a1bba433c3e310cd20ee2f4883a907b17a404584250872125401780c3038207dc0fa812d045119f62f487211eea02947c98b4716662d945a7851d0b0e10ac8d084d3092a103433e8b5d1f7a20ee432886b1046211487147058bd21c843ab87791b691c068fd808b0e0a1c048fe47eb8ef63dd4384876c8e0317a43bc8a550e021d3605d86fe8e0b47ec2f484dd092a0ffc8d091fd0e03256418543c7800a1d341e387030e0220f416184731b861c1435b83b514611c1635b89a7037243143f5883b217a1c124d3c3b5178d20f64d3868f1079269e35b83b5183920f635c86b718291c06002874d078e20f43818dc30e024832433c73f0ee91c066e186a31bbe3e4c1618473134e06e486287e90fd6219c41d90bd0b822fec28c87010a3e2f7c39e8da70e91269e5e18bb1178a147409189a70a7620a44358fbd0d7e2f045dd89b18e7618fc33c49a78b0e15f45dc8873176920f6002874d078e1c0c60c86bf18261a3c51347038d461de48238321212d1a8e26e83231b810f1e3a680050d461a2c3f180050e9a1a8c6e1868b1bbe0b0c23987031092352c16186b7164206e485e883d0fda0f1c1e483db069e0d4c58c873f072520e639d86788e072c7c5b28b47140e20e44d381b9106e20f43bd88670fda2d3c1e485870e05269e58f8b47140e20e40dc883d0fda0f1c1e483db06a61dc439f8b1690931adc5a446a3858611cc4d38de30d4647f241ccb1f168e375c50346a38ef240844d886b9163a2d6c5a28a0516aa06e428e86390e5242f441b8839107a212c42487ed06a61a8c1e38b150d9647924d8cb1f16ae2d945a38a0716ba06e428e86350e5242f441b883d10ce212c3f68fbd069e0d4c1e3857d0b162c5c1ed8b3f21fe) (ReplayFast.packedGroup 6 0x26621b2cbaf0f9d008657e85e90d2200840e2847d0ec60f541eb871b0e320d9404485d311f2028421c915103ed11f623e91f0804310ac0104897967e0f4a41ec06100be06c2064c087004a22a2010c69100420b4c0648901076e480a1d1c0f7127d00862f4869105a6256c06480a10136007401083b7074612cc27388b902a62d7411481b71a26225445088970b0220f245cc5e9004212cc030805f05a6256c45c8fdf08d606c2064cafd0bd2256c064808501421c543ae805507a522e623581b28747255c1d1890e85a700b400c864316bd03262f4895b117202140508b21176d015602a80c905a62eda45cc7170e3614cc32e81c11f2d1a46217868f0d2120f680685ef10791a465ef85e7029a1a4429187dd23d207142a885d3026a051c47c89868d23179c0a6898720da1a4237dc9b5074e2c6a348c5e70df62f3458286908df7179c2a586fb11711a4649d8b1d0bce053434885190a4a149c5938bcd12b605c42a98b5d08de11ac0f384b308e62d3c47d89ad136a2c6c4828b42935b2f94395874910ca218c41a8fa91ebe157c588815b135923ee47d8b4b0bde2d0a47dcbe50bde23ea5f2c3bf13552d3e3488af5169d2f7e1ab814906e52f563458986979b179c38b871b0a4a44047cb81e912b52f061ea83d701122cfa5ddc08701120f5a5dcc52116192ede59f802f038222a2348c42f0d212ed60618606968f17bc6084b3f86c60d9401741ad810e02140fb40e7843607e407381ac91e70d741f1873f11e51a462f38b3f0a4607142a88aaf027a2d1c1ce83b307621a444c74bb1845207d25a3caaf175d2cfe3478b3f168d2ebe1da839d076627025afd0510cb92d1e49d83b5073a2d1a5aec1f303ee03a41144b4796f61aec5d54b3f92762bf43bb869313630ed44afc39d076229b24adc9b1097124ee2f3872106ba0f8c39f83d312760b744ad824492770f8c1ae83d312760334191886712be181c2b1854a92bf14844af4b3386461dba47cc1c515fa12043ad876322d623e47d3493b86ba0f8c39f893b0735257e38d895e964f1c6c57e876312bf0f4c02a80cd0c0d256e38d871307c623ca45cc8b908d63e6a45cc8b912be256c8804b218e420d8c322871c930f261c35d86bd0d6e2b4a4c0c0591fdd25de4bb8c190d7a2bc24bbc6b712ed21e64c086bd1fad21d643c8874963b179c09e85ad0aa52c162bc85528f970ed43e54afd8e423db257ac6bd0d6e2bda577c1b70b812b461ae88f2955f0d741f183d494ab0d741f183d2945b309c3618af493ab0acc8f349a787fe124a4c3c9870d821b0c568498797aa1b24582498198721b0c58349778d862bba4b8c82f106d22ee3bb88ba92c3258436186bf15f9258661886c71609257e2f285510e46022c06680c308f6134c25d804722fe029c09a81e91f1645ac3ae8fa692b7125401690509173179421a855100421c64322840d1152125408384d31172072a4aac16d0aed23ce47983d292a71d0c4a7c64b0e3924ee7ce83d291ff0ef452648b98bca022c37d802f07fe12ec0f4855091530f641ea832105b921f62ef90f290f31aec43e4877873a2b023fac7410e390c2e2ec852300a201342a841e18fea1d2202ac93b05b9001628f8ad680031a2c34a877904c2001402a8001176e1d2c47f80050ef2098431240558ef20984002805510ee1244252833f11522eda065c51b17fd0016345877904c2078400088790d721af445c40018ef20154010808b00021d5c52a830b0e120f940658004927f17a47e741e180aa12440f086b90ef209845f888fc927719144af4937876a2c1a39bc8a90e6d00062f4800091f70efc4d648818b0e2e5a40fc0e9014d1c062f088fa8ccb207c33240558d16015223ec5db08ce11f40e288810b9e1c5c38d8f9707aa1974190843905ba1c0400f9148926b1d0c1cb49218b961c7247fc6c7160d1c0604d81f50e0207da02ac05511fe24841da89350d8e2c1c34b83b1148124d6619869713a924963a281690ae1248602a88ff12422492284c5090c5d249635c86bd16021a5c1d88a3e924301541da88ff90f22ac43638b5691f7142431448f39f3a479a43cc6b910f122ee39a876c91730e7455d4807900e21da440c5dd23dd21fe205917690fb1af456a487b8d7a1aec55648798d7a2aba43bc8770d8e1b14568487795fa1b245e64875960e1b245eb48078d761ae435e8ace8fcf2ac43648b268fb7012405441dd8fb6077459b47db876a269a3e5c39d17351c16269862882ff28b41da817e81e303c45054415882a30ca381c6bb0d722f42313c0ed015118961da8bae895f0e745bd40558d160152255c3b114f1129e1de8a48894b134c26e86fe88cf14c40e385ce8743134c247426187c61cfc3b840558d2a098402a83a10d720ed420ac6c517ad0e86130805507421d2a1e8cc230af6301a1d0c3b50d762f42130c05503c22d5c3628b268417101426c848e83c31aec35c8b2483bb0e745c2417f87622a7205aca59074a2c6a000c68b00020154010808b02fe1d4c25784a705fa0bfc19f8ea703ba02d40e590910e2a0f620eed1eb0ee105fe000817f07b21c3c8d9417f80aa072c0158a55092903c61d889fa80ab1a2c02a40b58176001419486fe80ab176c892847d0002022c18583e50416001605d913d019d0006002800100aa02d431280f108ce24fc35b893a816b)))) (q (q (ReplayFast.packedGroup 6 0xfca30cc6dd21b907862ef8b830bc22ddc30c8623041a1dec875862103c2424487450f384ba3e320f0c3db0e4e1d9c39e8735171a2eac2be86c117521bfc19581e107e543ae31186190bc22ddc875877b1232245c3b98c3b17560efc4de8221019e1b7487446218c4618642f08b7721d61dec48c891723ea033c11089bd21e61d9c3109102a2270efc5d55103877e3eec5d550f38ef643ca875c77b21d60c6c19490f38dfe43a2875c77b0ee61b7c874c6c117513ede28e811d0a763edc7e650e78bee18ba871c2150c2943865c1857d17192f5e03c81690b4206c25a7cb4f18721b045eb4b4f8d6e2d3a175c087010a0baa86fc085011612e27efcfa71fbd2fde0b383968f8b06ec2ad87c50f6e45f2445c8a30766240a3e5c3bf076a222a37dc7cb17ed0d961b286faa1b71d142b950d38e321c441ca50cf85060922862c7c30f2519de33b871ca14f0d847ea4fef805e07045e04b278a56103a4c6c745164d11f623e83b513193b261368fee895712ac5954d8b846e25da6bfc1f903ea04cc6bf4d8786aa450236cc6d9218a1bfa369c6d30d5d307e3a08c1e9aff021c0174bb1874a2b02285c08701120f62177c50b05b50bae05e8bb085d3022c85342e785ce3b746c582eb1d950b9e17482e705de361a174cd7f05d23b221a1c0bd018a0d0a864c133038607da4afc1c312bd392e2948e4aa15f033485750c5862e0c7435750bb862e0b6a857c0c3068505b6086816ca14f0ffc0174f3b81fe057a264c4c91e754256205848c82230184088898502e941be38d8372a0a305bc1cb4bf18e4230c43908fdf17e12d8655283b116c1411e0b48977222240d619282908f8f040483a87c721610e667e58355073130c61aa8e4a97cf1204259439987320e42065cc3101962f9a7f7cf711f623fba817cb43203b0ec4548467d876a19f27fdc39702221c727f7c13306e53f7e3a28c1e9faf0ed45194fcf8d661b6416d4fbf826600ba7d8c35906b600ba7d3c35f1f4d3ea62948b209f4f0d840174f9d864e0a427cdc1e703d206d247fc3b511fd3e4e6d5837506b200ba7b7c7450a5a0d8438e4eab8bce3d8c01781350a99379e7ea81f691d302944744de382d20e426eec13b06ed375e38d83929b4f0874315447d9b4e45cc23e498da2e60ef44c649c193820e941d38998938327041dd8a6c931f0efc1d483bd131d370e54383b1166d3706084810b0e3936f606182289b73086c0674db78bd212e2590c5dd0b992bae86d80cf0132429a4afc5310b9d02d645c895f016922e61da88b895af2c841b8499f8a5e123a23dc4b7215e11ec7c3499d933a15f42c5899e933b2b5c2c2899c95bf0ed4596457f95be2bac2bf89a49b6b05b42b943658e8e0efc1b24db1838a174a6d3d1731369366e280851522a935b61da8b169ad70f8c4b94d6387522ada6adcbff06e135362d890349a971dec84a4d458efe34662d98fba9a270f9436f876e9a1f16bc7fe4c898a0640ea002c51d000931ae3638ab49863147428f8be296670f9459983d2984f08e47df48dd827a2372609c7410e3a2ebe32491cc92a7254c0174ab9838a0f521d7c99d075e2ae237dcbaf0df530362c99106904b147c4124bff84aa098c0174b219f2e07941b949778e8a3f4249bc52b228123ce1da8b4c804325dc49b8b21004223cc5dbc3a915752c864bb893716412cc61d483b516292c8601086bd075223cc5cf4b07876a2cc24bbc937004225dc57ecb010d7a30ca57acdb916cd12be2578b2a957f0ea455f4ae78d8e1ae45834ab18c0a1db2516c7791ed924de51689770d8e1ae449b8ab093b7162c2be89da945b1c940108a2d0ef23db44034a2d80422582412c73302b617bc41285be935b02848df496192c21adc35e86b915fd25de010869512ee258435b86bd15fd25de34a80210d7225822cac7770b2925c63bb871f1ed923ee2da8ffc91af10a458e482592e2157a3e7c605089e15ba348c4db0c0d13de27b902e829b00b429940c987ca3ed419191f280ab102422b4021935a00840e28b2080431a445ea8afd0eee235c0108bfb077a1a4c541402197aa17a40a6897711ae2f542f4814d145a01542c3802080ab2f5457e87770bd2053443c402191ae00841db83a9122d008646b8bd515fa1ddc0108357019217a40a687cf0e4201547c68f9704b606dc5db882516be30343618ae691af235c5ea86910bd2053447d48d797aa235c2f4814d12ed235e5ea85e9029a235c57a4bcd8752243a46bcbd515fa1ddc0108357019217a40a687cf10f21adc35e88d700aa2f347cb8375077e04ec4d14bcd8bd2053446b858706ae1c840db8825179a2ba2412c51d104a40325f8c52b1ee12fae11c8f8c97cb1cec3b74bdf84ca3e325e6cf7316192d7e2958b0c904b209441b4b4f8d762f62593c52b0e3920964128adb0a752c861ab8b119f2e3e32582c14504da0dd256dc11706e521564228854948f1b2c45d49ad8d1e008249fc42b09651f9e26d848e804300843f38021076a21d243dc7830ff6105a3f3c87b0fcd24ee28e85be815707cc0fb80e9015523e60b491ac85a71c8431f913e80ab19143218bb68043008402a860121d101562f4814d10f210ac2f482d30f9e256c04280550d26295447c4905884a197247dcadb0d6e1af456e48f9936222e61d483bd148d1f3e2f48019014210e44ad447d8762) (q (ReplayFast.packedGroup 6 0x2d0410e8123143927762c589dca35b047c4f7519f889e138c2b651998eaa36e406780eb03f1464e1d88b5aa3131d543a88511125b088431948eb8e3e1c8c5f68c1091631c8c392892d1162048c47551818c8e1aba8bfc2d105b209ca8bec64722ef1b84357516d867a0c028b5c099060145a633c916907061c728b4c3252301125620585c50929459e6e0802ea2b71c8c1cb8ffb1cba05ba8a8c157216945362f284350a953f7e7ef802ea28312148f8513f89c6136c06b4e05840207ec1028e04a27b015c02c805d1a4544b629091298e8a05a42b951278e4617643ab51258bae178c0e5511387f211dc8c48416a20705a40d8492192420f62369c6470da543d62f385509baf1c4c6eb4bb38dd6138c3b843d786460b8a161c2c3036e0f0c1eb8bb29a4f17942a94193830206440c98d26a1df091416d50eb879e4132874c66b0521439e1228f9e9bdb07fc6f650e187f6131c22143c586a60f1286bc08100fe357a864c4c5099e3632832c0e320c93fe67fc82f304910c7e11f831f051d43164ba80430182200a086c10d02dd430e0208152a16303bc114440589b2101422b50a197de45bc32e50678bae17dc2e74171820a05c2382c327052917d62fa87050b992c2e1d483b5161540ee3a084530cf1407e0b481b2a01b050c1bb4fff8bde18527f3c4bf09e53ece7d8802f025e0dca6c5c3551b16411a7d7c1430b5a153a6c3c7170b9e174c20687e6933b136c246457f933a15fa36bc7251b0d129625286d70d593ea624585cc9b4f16c46d34f7980a20ba2254c4a9224d3cee3008fa88b7f3ecc2df4db785ae0b240104db181ca3f9a6b6c057203d2e36120829292eb0ac411b828e83ab00cc08081d501b606f48629018928b08242ab8f3a91df133483548e78982156483548e381120c7c06742df898e0fec220424785be0b6c12386ac91bf3a7474b855b1bf120b632086ae8fd31b54357478d8bb2473a1dbc78d076e0ed41d888cf0d26259c35f869912f51e3647d8d6c876f0edc46f8d6d07521e321dbcd6d076e23041de878d91f624021dbc97500c601841cb871b1ada0edc47385ad17190ede475889b1ada1a6c480872b0b020edc471897500c601841cb834f0e360e441ed805f21ea44d408b81ab105a226c395858111de06dc1e2878d0fd123be44d820d1ef618542f789450bba23ba4a2c5ed0bde25125c6c06100be06cc5c68f7a9adb464c6b68889077e1a6c4804d6d87660ed434d88a09a8b191c8654d1990123e3c0af4895913616342c0857923822e3444a4bcd8e2a1c4c0e290c321dd25d65e6888512021cfc4ba4bcd876a0ea439f88de971b179c86b49578372403246ec5e711b925162e788ee921f05540d848c98e7a0194030852912ad226e44d89451192243c3a291951719255e300857692630d443c348f180c601841aa873f072d232646483a912ad226e4648957113623244ab88f11a3223244ab8931034e35145e649319a3215e446489570e56018402f81ab022e050c498851b0a7620a443588c90e92255a6a2c06100be06ac7e58f7a9a3323244ab8d1911370efc44d4d1980c2017c0d981b1171a04ec7bd4b8d9192255c478c3b511e123265c6869b1191344e3bc918298772194411919a971b0ef41d883a512ae23c48cc890e96d73f2413a4b17840642c2264c5ed09912b5e2ee90c8941f1de468949bd814a36da4b6c5dd1b611a8e35486a288f71ddc23d495f8bba257a48bc5d9225116462ef85908f531ce46a246e9805a456a34bc0590f511a1618e90a0800f0164003462386f6474a2dec537083116ce3bd85d721cd135e1088fb688f71cd43b683291875077e0ef8d0f22250a0612e837083c31cec374876e83bf26f423d8bab076a0ef41408b1714d216c40f089bd03be246403c8511036606d4833812f210e05d223dc77b09ad0a0643989bd03be0ef453485b100f20a020f0c9bd03be1dec81d89bd0ef6078458b83b50b6507860f08873171a175c5c9851f0bc6283c2ef8b830b7a077c48c89170c6216c42f685fd050201dc0678623035e045c097853b039620847d7847b0b7d188e0cd817506b60dca2dec1e110e6077c3bd85790c66177c8708f79175507863bd81e10b672eac26bc7351a3107860f09087171a077c3bd85b10c6618ac2eb85df0bc617842f68b93170643845078b770a3e25b44118835237614ec2df85bd03aa126475c41e183be1dac31841df8ef6246448b81e10c46077c3b691db0652135c5d586970c521a142d989bc8d2f03dc7ff468582ee135c5d5862303be476c3bd876d06520fa434b86850186088c1d983bb162e29a41ab8f8d04ba2b5a342c3290dd61a141dd8a6889af188c0ef91db0ef61db419483e903c2246448b83bf137a088406784d70c52069c88a8d6c83bf1a5c5d490e9175617ec5c685f71726147c30e85fd03c2083448c8917077e0ed44de8b17043a088450780cf03be06dc23dc1b916d60f947ed41df972617b40ef808d0d8211ec5bb50e98c36188c3bd8fba96671dbc1918b3307ae044c0e546978c461dec48c89170d2e186c874876f0c32088488189bca1d31a5c30e85fd0ef6246448b876b23ea1bfa34bc6230ef6246448b876d23b6424419480cf044226f41df83bb17561a5c5344d11877e26f22d4c5a91a21437635f8b9e8dbb143c37f46238e12078451046218666) (ReplayFast.packedGroup 6 0x1c945f18b43180e17e44a4811f13c21ae460788950db212946dc48958e3e0d243908c070a171afc608437d8e3e1c8c3928b67235a2ff20b0cc4501ba31140b08c9c86930ed444a81170e3e1c941de83a906920df434c80b5116a29321becb4114ae2f5c58c4349876a2254048818f0e421c941a486bf16750d261d483bd022e1d543a887250b42341467383490de20fac1998337033e05a42858d0d19da315c3b58329205244841be8793162603a43ce84eb109a31da45ac1690b420d2244ac3b50e3e1c9423e8699112a0efc45a48958e421c94449c3bf076a26ba342d19f1a19188e384870d20110e7e8e0904b1a190df6384870d1a1a1dac2b8856d0a16138484043498e121c347e34161a05203fc7f48160853f104c52440918e3e0d24048829f06fa0ed480e437d86d61c24387871f057a0adc64e8397198a0ed41bf8b8e853f1c24387871f0e4a2d0c47f83a9056e0e5c587409186fa0d24311817701ea063c38f87250342067c6828c5701be00cc0488b4311fe0ef41d482bd056e01a466a8cdd0f260a7c3eb83131e663434172868481230c6c0c787210e3e1c941b58cd5057a402c57a8271016a31dc09182e5071202441528cdc86fb0d24311817701ea063c390872506fa06840cf8d0518ae037c1cf836b19aa0af457a827102460b9417b885318ed0e7e67687210e121c3c39288ed073e2c3c1c982b7063240c452684bd055633548b79165046e09d432f8cfb00a23f8467a439f8e3e1c945a183ad06f6293415b8cdc86fb1c24387871f0e4a0e541cf8b43161e0eb41be82b714990e7e3878709072a1c7c1da8b8f06fa0e7c15b8a908c47063c38f872508fa0af4311818b112a0dac1df8b428c471c7c39289ab076a27821a4c18f128a0a6415f82bd056e2f84819889301ea34148e08cdd18ae33540c580df20360dac3c887931fd61f5c3118f3319da0b9418d91f50692473c1144be1928a0adc15e82bf053203d40c781170e121c3c0bb89770b4234148e08cdd0362315c66a850b01be406c1b587910f263fac3eb86231e6633b4172831b23ea285c1a4437d86fa336c1bf8ca4928b045c38f872508fa1684492c7090e3e1c9423e870f016a3f4403191cb12492256622846f19a90df61be837b193d063e08b8579031e251456f8c01112a2f84492c9250e3e1c9405a822702d203bc0d849258eaa1c24387871f0e4a1c340d6821b016a05a487f8fd1124a15cc19284df019d2f86600818f0e3e22c63928af517c205fc2c3901c912b30042bc871f0e1a4704458889512912f8638f87230e4a2f845964cef8b92181a06ec0df01ba3392664c0ff02c132f666986fd199130064a2818f0af21c7c3928c01239602d2653cbf5049a2a1a600cadf128a08740c7872511fe17e25f4c71f0e4a02d256fc9450af2045c56f81b497c3481c59c4adf928a063c2bc81170e3e1c940d78adf15ea05a405a4af58e3e1c8c3928a7b17c60ee45964adf8a6e11b457a818f0af21d543a886330e3e1c9456f4af588d232e256fc46919e6287e308817e943b18446694a1b8e421c8c3928be914fa09345974945831e0f8638f872508f9063e0c783e1128a047c1da86990e3e27bc38f872114331afc4f549458e421c7c392894516b61a644d4c6bf16cd251639287210b1623ae47589ae916b1afc4d9418f87c21c8c39288b507c21c7c391818f076a2762475c6bf0d3226ca45ac18f13510f862bc811700f20f840da460d8af2330c3068cbe8c3b012c39087231976310c019806f0f221e2416f861d0df632f2306c60d0c22341a37dc4ad0879187616f83f507fe11042608cfc87c3045c30e8bd707c21a6438f87230e4a077438f8725116a161c37d48b5916a1afc459c71f0e4a2bd230ec71f0e461c9450d83e10d321c7c475861d0e42161c35f8c068c3b1c7c3928c03076a2ce222cc0df202d0f8610e86090d321c8c39283e10bf2116456f45f98e3e1c9450f43e18af20f8430e87551a9515ae62683eb1895116650e86bf0e421c946008b3a87c315e43aa87510c52118c3aa85790ea218a42818459019a087403c817705321c24386856b0a6e313c67b845d006615b4677806f099a1e443c487b305be11044a28cf107ea329c24685cf214a44ec1f091cc8ad71d542bc87510c521c2438f87230e4a1c3422e856d143511662bc821d23a61d543a884590ad618a422e88b28ad7462403c81170c3a11c434384df019e009c2b5845688b315e410e91d323121a64385871f0e461c9422c88b317c242dc85984ad0bf2138c3568a1914372b7c5f14a198e4246e450c86b9143546e63908725024647f2459d1d30eaa1c243a887230e4a1c34314856d09fa23b44598123125d2f868c4821d23a61d54385861d2372033c26d84e3096e1ab48f24a1d8e461c9450e8be0a3cb1c848eb51d3a38222c28dcc027237111663aa875100ca11641fe862909be42dc8dc80cea39f1d543a885f90a0218a28e6c7090e1e40128e5c70d0bf6249250fcb430e3e1c8c5f18123143d285e302909092bb1454496411b8e3e1c8c3928b3713b2046c50b4893822e1d543918725035a224a45ac71f0e421c9445a8b5a9287045c3aa871f0e461c940d6895d1285142e387850aa3831c24386806100ca15ca2b5c56b036146e63aa87210e46004c04584b70879142e28582ec9803048c50c4a1d9802))) (q (q (ReplayFast.packedGroup 6 0xbdc669819120321e543cc881902a62bd4668415385ee064480c87910f82334c1798cc713161c8c39286ed0fe2217466b84db02a61e5c24b91a1014613cc0aa91b7098a320c6568cd9209e1dac1e18cca8f2f1c2c24881d58dea1aba0a9c5b90b9232b40fd87230e4a40640ea87910f2e320c3e087d5008e05540a981d320ca06f466a8103033a3272526c2e506760cfc37e8a1b006e10444c587550e461c9437684bb149a31d463282f1129e25e480c87990fe2217463c8adf09c62bd4639848d0b72172463081f503f607548ec8c5c95eb12647f34adf8e1631ec35784c50fce13cc24c8c72949b262c19f82e5006e2934669909d0f3e1e540c89018949b00dc3918725129e4064429879303a6076c3ce91d9213a324a50dc0370e3e1c9465a8cbf2016318c84e879f0f2a45cc80c4a198e421c8c00b904294171c84392834101761e9c042827705fd26d67c7879700dd262e392833f00521c7c19d83e10d020a444da8944849b1c7c3918725049a262c2bd8581166d262e126871f0e4a262c50d424d8e421c7c5058a1b0afa308c1268a9c94171c8438f87230af6160465349458e121c3c38f8725128918364fb860d02fd27de38f87251a0a330c0bf49b582ce02d24d5c3950169262e2be8b5292ff45c48b782fe92f300b400c9190929f1c7c4a1494b86f202d24a3c1a3128b0e5c05a49438e4a45ca367c30f0d9d01ae035800712670034220492f925e085c10889f6925f264c10a897e8227044c0e44923842a3f323fac5210fe9240e11381b491db05242f381ac91d704ec0d648d38bb6142a468c085010e451a461c8c30afa161c4a348c3925e160449948b5876a230a459c0bd044d225628d857d0a751e161628784909b02140448d488f0b022c0428089010e023c6c28d5f08ea06e449146d99ac2234a21ac5e5086a437a342c5e3144109de009802504ee09d2317c74708f9188e0b7839480371f7400d8085004e008c0098025029e054c2ee8d7e84ef0cfc13b461d8ea60baa2fcc08501120bfa186c30d0d2d15ae35f86b712d6087c4bc4565810a022417e450b8856437a1cfc8d10762240a1bec1d704310d26044808722350cb612e8ddc8653179421a91ab22010af639d894e857300ac29781c9216909c613882cd112d09c601781c71781087e044808b0f71077616891c302c30bfc07580a88243191412c9100823f097417d411d8c02416208dcf8d222a01348bf40efa2e22fbc35740dd8b022b7a048c0ef076a03bc1b580dd031e1c7c1d8811f19aa02442d08a908123024408b80dd01de0ec408d811d03ba048c090811f06d632d41f68ccb0636334c071818f19aa1d540fc80eb024a250c38f8161129625248cc84bd0b6201e460181ab188a083c30783891ada335c6628f850626336208fc11d0122045c06e80ef0762046c08f81dd8e3e1c8c3928be302c2370a08fc1170eaa048c090811f03f1048608b871f0bf205844fd411f8e421c9408f411d81de0ec406e8091031e1c8438f81210b42301c54886990a15046e077839d01ba024408b871f0e4a2e3c08e80b481df0374048871f0e4a046c0778b4282c31c243878fd102d20ad40d5412199ce0fc466040ef822e1c7c39280ef023b1684884411b81ba024408b811d036a1684392809101ba0ef408d872116761a6435f8b40823b0ef403c811b822e1c7c3928a4d01df02d40b485a1035d037606e83bf0e3e1c9423e80ef0e421c9447540ef876a037604881170eaa1c8438f872501de26d41b5811b03f2037408e8cd3023f0bdc15e8270823b024407787250e3e26d41b580dd08fa1c7c4f0818f022e1c9438f89b502361d540fc872113d61b1c4d2833f226e0bdc1be8cd50b32048206ec091022e1d54392871f01de26d408d81f90e46276409289e1031e11f41b2829906f2047408f80dd00d21e443c487b3199205846608cbf1936159465d84c1088218741fb8cb882c31d543a8871f07e2339c6728ca30ac618bc674860f13cd047e62183f11895047608e83f108de339a08ec46f198103be048818b0312063c660846f188502460c7871f0e461c94048834912861b642b580ef06fa058459b89b502fa062c08e8a0b023e34142378c54823f1c7c392811f16a613bc27581dd2162315a0eec71f0e4a2cac3aa870d08be11bc2328c4b187e314462791a10976158c1fb8ab503ce31641968c410b9e1e145a5411f8e3e1c9410f847d06ca07742cc811e82c30d242b580ef06fa1c8438f83b3143104864f384eb1399047e384870d19ce47041cf86f10d0a033a08dc71f0236047c091898a81df15ac36c83490122063c08b871f024203bc3f58bd7116503be36c85a1031e02446828ce70de2343436c91c1031e02441a4856b0242250c08b871f073a0ae40b083290246086c0779103142104864a1871f0e461c9459b8b670c460344110821b01de03a45a98a0b0b4204846828ce718ae31dc2758333066a01b4807884c8c471c9438f8b67120216846828ce705721bc41948d0c873f03346828ce70de20e7a194c3291f0a033c27086228ad71b6444a81170b421a6449242b999ce0fac67641dd8e121c3c1c982b90ad505860bb836b0db20d2404887090e1e1c7c391872503ba0e741d881611b85225638f87250d3211f20b0cfd102d20acc15c81608db30d244a180910e421c2c3a8871f0e46) (ReplayFast.packedGroup 6 0x282c0078cc119c6012c1f68d0519da1bdc81c909680970de4384875101be330c03484e309be1e447f5876f07123374686885b19f5003e38f824d1161000e000803504961d543a8871f0e4a0cfc1a082ff0006139c06f800f20321e443d9804b07c2015c15580d318ee04ac0598c630c66287a059c3e1043a02ca095c71f0e4a27c41da89fa81671c9438f80b506f20f84273824d012231740cc822718be079405940d381be00d480c87990fe21e4c3d787250b4216c41db80d318c6069c0d08c5d18be03fc1c640d381be1bb442e83ed18f231b48a484bd09b611942798c73093231ba059cfed18c1015e0e9833f00960f8400180df000200d400790190f321fc43c987d70f5e139c033898b0eaa1c24387871f0e461c9417286ed016a0aac02b841115ea12ec639807118ba055400b868112fe411c2028397033a11c2038c7210e4a1f7c1b5800b14a20a7c095405783a61c7c391872518de1e5c62e87df06d602440058233046204ac52c851b0e5615f442b404b8006037c00782e50946241a007c71f0e4a0cfc8b940038e3e1c9419f91730e3e1c9419f847d0002092c17f898b0e461c9419f834105ca000c00780b302aa006402783a101a6241c429907f0f22012c8b086fd197e075c658404b892e034c03e80570eaa1c8c392870d0dfa33ac65f847703fe075c0258cb10d5246dc6848d07062a1344423400f834e0664038800f0167074c42983a0801f1c8c39281550022013c00740718e121c3c38f87251355003e3aa87512292089c2808c750c52034c48384db08ed000e000824b05fe015c4c5834105ca000c6498c5d0dee034c429907f1932074c3c8800f02a63202007c1d300fa075c63f9161191607fc18a88472172134464891b7192d000e000824b05fe0cfc1a082e5001e000a00fc559031d003e392836b055613fc46087a680071c7c391872518ea214c0e981db197e089c1b580910556296452585b10afa3412000c00101be0cfc007801f05e225e4390872504ee000c19d86ed00e20f840bb80b3031a31bc80b87990fe213cc25e84c121561e8a0c6c00f003e0bc419f8979000201c41f080b302ee037c39087250dda014413a823718ce1bd463d84c508b613cc63888190cc23fc43ca9023109d02ce3908723092e02cc080c051087902ce24b817701be015c3768c6f0932405c63987910f321fc437a878918d2020438586af18f62b7c10584c5061e31e463884f5108e0fdc2f9844080e30004273833f001e007c17889790e4a262c3aa870b0e461c3417280b3097601c424d84a119e20f840bb885303a60754025407181be1c7c39280708167037c390871f0e461c94028843d092e01c2000c33f001e007c17889790e421c8c172894f0002014421e84970a0a31d4069890680031c84392801f04ee003c001833f067606340008c750dee31ec26884cf18f242ac81b4001831a02cc19f898b0006007c4a7800f05e225e41728101120e214c24b81d3000211dc37b90790926340c2688d008927132c24e8cf888ef33cc24e8cfc831b003c1d0833f129e0b940698907001e06341d0c6fd18e9063624b833f001e007c17889790006262c38f872506820b9437681010002063424e8cf319be1bdc67c9173006240643c887f90d9d063667e83e102ee214c0e981538a1e089a000c7550e461c9438687e709260e8402580010b9e074c84f88530316324a080c2f10e160752025c7e7092600040e485ce803f054c0078c650062034c19f83e102ee40643cc87f105ca214c0e9890700060d0437684a1199a116c66784c120f613d2007c00f0f4a007c17b82f30dda012c05286f508b60634666404b801e01943d2801f05ee0bcc001833b0dda0404051804b199a063427090b6831b331c38586af19b2082c2628cd107f21f22080c00f00ca1e9427380030eaa0d0419d80a908b612cc26c90b6801f1bd40074033808e0552007c7a505ee333c260801f05e6331c001833f06820cec3768cd90f821bec66886a107f6003c24b847709e5003e50c90b308ca1a040f381ed19aa0a446568c83031a331401981012032003c3c946fb80961c8439186fa8f830bdc1798cc719b21e9466784c1003e0214001871f067e0cec3768ccd07ee1f2466887c100c6331433089431fc11f063e084db0f451f2624c8af50d4211de40b880f08ed1f0638487510ed91e9617b8153865632f200fc2f70656037c65e4003867e0cec00180db01a632d48058c628007054c37e87210e460cfc19d82e50006334c679900b05e201444a78c7512f24674483400382a6262c3918725067e0b9400187a5003e32e4637894f10a6074c0ed91d9191901c68b98906803f1c84392833f00a209d411b801f0e460bc44bc843d092e262c172894f00e247644838c5d006640643cc87f10f8101c63908723067e25e421e849705ca074c4298c670f8220643ca80708f831bb427984bd14151e963918725196a3334632819110a6074c0ed8c830f2f013c0aa400382a61c8439182f7199a012c00186fb87fe1bea001c15305ee333402582f3198e020465a819100ae262c39187250dda334425f87c12032000c0198c8302aa07a40e98cad0f4a07ec66587970f921eac0de830f0b7633643b58cd68f2f12fc3cb47c1897e1e643cbc7f123f2119466a41538dfa0cfc19d82e50dda104401b8a1b149a)) (q (ReplayFast.packedGroup 6 0x60c0fe81db8ab2001a0ebc4c120b50756320865c834b136c677416582ca3e4416f419f8ce619da0ccc7670d4e1c720cac76d0e221ab2003c0070881063e2ac806a831b091417141878f7a203422341539f22058a095c55b088d049e178834681bf15640c3816281bb1bc449c40d389863dda04cd0152289024611b82b1052101b606f806c80f7136c24a406f813207e2034c3711f92012e026814e807716844634035806a34bc0c28e02806b065468d401f9f4e4442007c7450ae1000619f8001003e2fa41bc87090e1e00ec0078397188e018450584bd09fe1bd462d8313006a137c26d8c5118a619841fd844310161e2c1168235188a0bc4624403598aa315c3aa87510e3e1c943148c590c1605fa007c6fd007600d4000801f18860cfc4c5834106761a0462b8be907c21d54385870f0ea21c8c392870d12fe45c48b780850096312462281b1187a2494007836b21020e24314821d0bea31341e984e309b6072c62d86af18a6310435083c3163d00ee00f8001067e0f840bb803518862fa4384870f0676069c0d08c3d072e018c50584ff0122117c628803b188a1a048b7403b987a0dac01d8c3f01fe01642ad8c59230a136c0e98c530d02049c04183fb05221eb41158782803f1c7c392833f016a01a401a871f0e4a0cfc23e846f003e067c0378c8101a6330200fc46f08c20cfc392871f08fa01a4384870f0e1a06bc1cb85730256007c02f8a0b067e0de4034834109fe11a4340897f00f6037200fccd5193a333c00f8c8280f71c9438f847d043a003c64a807b195103763aa8751007e089c38084db096501ee07f836b00761c9438f847d02ee074c0f3821d024e003c3d6902b196501a602f803513161d54384870f0e3e1c8c392870d067e430c0d2819b0352353466080b5072e04ac65a800f0ae6113c50540358e3e1c9419f894b041a0cfc034815307c206ac19f800102a60f840bb8069187e1bf462a8be900f600d4031898b0e121c3c1a0833b072a0374337897f0522063401684bd0b42115a06ec7090e1e01a419f800102a62fa41f0839502ee30fc37e8c55006a018c4c5834118a213040c680dd006906360fe80e30e461c9404282f3006607a462481d3188202040818fed0d2e1edc18787d318b608647c2860f18b1054e237807a8257010c02d406980f600d4000833f00d22fa41c483ed189901ee19f83e10dfa1d4410687550c6601ec01a8063067e04ac0a98be9071206320a9c71f0e4a01cc02d80b502d2054a0c6c751041a1d54319807b067e1bb46768d0513ee07fc0718a0b097a137c27184db19f611a46868cff00ba33d418a80830932409a095c20d00f600d44c587230e4a0cfc1a0833b035e01040aa805b0bf2037417980a5041a06bc020805b0ea21d54319870b0e121c343768681052200b450c86f50d5e11842b9812b0fce40c425e81531a0a33ec6718cf51a1a33fc07183f70f91054e38f872502fe003c50e412b8ea208343aa86330e3e1c9430640dd867e1a044bf407b841a0cfc1f0812b0365016e3908725046e09d201ac20d006a0cfc0008c4700b63374384870f0e3e1c941a080b5072e01ec0378c8501a7034c0bf405b8e121c3c38f8725128e11f201ac20d00021d54384870f067e0d0401a806101ba0f845f48a0b02560e4c6a684bd018e016c38f87250dda05fc27f8c5501c6183c62c84db1f0a11946298c5b189e020c24c8313041e409a095c061067e0004505820d0e3e1c9462b806f09fe287c62a40dd806a0184106871f0e4a0cfc1a0807b00d201bc06e8c9502fe184450584ff192503761068035067e0d04034806f00c2056438f872502fe282c06980dd09fe024206ec7090e461c9406e867d0e56146c84885ed0f1e157a06ec0c70eaa1c8438587090e3e1c8c30c90911a1a135426d84df08d212cc67d883919ea19845e98c2e81a71c7c3918725031e0374038c57b1b8501be03087550ea218cc2808a0a80d31c7c39281a308f9019e0fe855902c5015e26091d4806b0cfc4a2400b81020c32001c5fd2121000619f83e10e4a1c8c4c580030016012c179808500021c7c19f834106760b940bb80b5055601a40d0908102d200d40e981e7043a003c6718c95196608bc3ef908b0f621f6201ac4bd055600d43aa8751044e1824280862909be019c859849700de21b43c987d700ad019e033847080d31c9438f80b50e46012c04280670e121c3c1cb903100d2461484840698e4a1c7c05a8379055605dc01a81e70d020a44037822b0f221e4c3d987d70fbe31f47f68c7e809707b4019400b80161d546a6871f0e4a0cfc23e400b80060bcc000803500ce262c38f87230e4a0cfc1a082e50dda11f4155817f02ee002c019812b0356018450584bd09fe01bc3c987990f5e1f5c3f8805701be13cc24b90b3042a32040388cb880170cfc392871f016a0de423e817700020aac00182f3006a019c17281d3014a012c00581ab03d201a411780d31956326c4da8fec81a70aac01a871f23921e4c3eb8251049e0ed4059c6c514f101a66578ca1196e036c800400b82ee0aac01a819d00de1e443c98feb0f5e1f5c0348c870fbe002c1c6406986f20aac11788610fbe3214640838907da322a02bcce11fca324a025c33f0e4a1c7c23e817702fe000415580b500060bcc042803500ce1c3c3a8833b1f3606cc1ec806102d2) (ReplayFast.packedGroup 6 0x131437884f49807133c0c3400b840e002a600c559030d2fc60cd8bef820a05ba5f6c5451f05182e3bd91db0c5a182c3144be9a3b21e5c32e40fb844203ea4edc3b513b52f9e4f783b316cd2f8e5f68c2b182215ec5fe4be19ec20b02327c64f059e1aba101c1831cdd07ee0fd820103fa081c72741fb97c207ec1018dfa97c337b46f44bdb97b6381c0fd8df497b708040fe8e5897a706140be8d149793367c0c58d1e978309741bb47018e022d96856909c96c701fc8084b578d3a117c7fe43cd879a044a5a9c72320ed2d3602f804122cd07c609681f096032c0435f8b0881bb131406e41d183a207c25a5c41d130907468c581d0968702944ad4b37966e2f443648b00966f1b1c3628ad495cf2b9c57e4b33a27e181a595c2cf0c9e433a58fc73f0bee476a589c2cf049116fe8a68717220116262d6824e8427084c2c48fb6821316840b481af203e16fc03c80290a5a04240f690469277161c801403b82d200ea3f1c7e312752c2e2f690ec95eb10ac0ea4adf87ba0f1254cc6b70d762ca2526c02b00320552487c74514990046008801d00be243a2dfc169035e407c0208154878b06e428e85bf078929d673783c31db929362b982df85be0c944a7401f818a3e9c00f4a4b9cde1bc47474a2384a6097c017401f8e8a3f8c00f4a1f87ba0f1250ec6bf1651286e53a86bf14ed22961da88a494331fac5b34a1788d612ca505d193154526ce4d986bf135d26ce4d989970766295a4d9c3b1077626ca253c3b5094d27de5a68215140927c61da8b248e971afc35b874a814f10ac05349e78d2602d24f0c5290c0244bc39e90a50ae1272e5d086b9175127264e486bf139512be58584ae9313279410a89888fcb1f941b649db877e26ca3bec77d16b126be4d78a51076626524d7c3bb076226ba3a5c74b1161276636a811c93a3224c4f583b316b51c3e38a870f0e3606324e7c605229d27360e485d28e8304c40a0802e85df07ec177460b81ee414a0f6c7410c1504ae266812a8307038c0f640678306019a02bc0e300ad1fd639187f48573120415c4925898a36c2288c5ad1249110628884408e031304835438987121c0225cc77909710ad618c82b491df0bd461344d38b2e44b2254c4d3095115562aa88ee91c7018c47149c78b26443a373c77b0dcd271639e8a16936b01f486b46e9804e1ba24d5c3e51665262e1b08ffa8f8f080c3e349858bb62f9a445c72518611f2e3e5888a92ff263c4e049798bc232224aec0e921650df60268fc085df03541be429385260a441bc83030d2d01be1e780c11faa0bbc083806e92a717247c3494f8e26477a49fc5e10a0624fa4a5c46d08d2468214ac3250529251e0a182dc928b179c09e85ad221521ee35f84168c7b18d431e887a8c07180c84849438a462372492c1410862153a463c28b049122c64588b63124a2d9435f88c6927305bc3d48174924b1d1c39b88b10d2647f2483c73f155e0d741f18dbe918f1a3c5ab48c18b3a15ba43ec72310f914263c085e10a1122c634a86990e6d21b654c83bd18510c2e291830b20c114fe091853e90c3288c1ce83b517592176851901320e9216e15890c490a73ecc09f8fc8909f12143a986b30d621c5c3af85cc8d6b033c30186e30d6a1d4c0ca46b58ba2173482687130e2e219c3ba91390d69205e37080d690171cfc82847f9890a4544298814f009e011c72447e78bca152a3efc1c51151083e1ca8397064a083a3ecc325052d1f5e0dc821107ba3f3486683c48f8306e41e247b186aa2fc23d6cd8b21191e961d88a448f471afc51f47999f92423409f90408f1f11ac07d478b8c6a1cbc38340a78c8209140ea8e490472012417a80a68dcf1cec2fe86e70ed9003e0078dad02d6455a116c4cb04591e0e4858e308eab005c014814e8ea305140998bae856b0ad4148470da0ba1dc2380c32507d11bee269848c8def013402481f68d9f042c4c246a986aa1b5c4a94677a1ca09a432e4627808e189a339ceb5093a35e2319c10703950a7e14f912306e9183e298852f1ee118363928fb10e39182e2d0903e8beb1b5439e87790edd17ce35982ff09ba461a170c02d05b60b8419191c68b771214841458b8c9e09122c1c4b120c51526014801504e5140616882fe89c3449451044df8f023d9a227c145089d13660a2821889731b543b744b79f620dd2251c437237912561aa813f06e9124e1aa83712222099c0b5802e88ef013402181b088af0d544bb444f84ce0862220c2210c610fee1aa828086d7160c1b5858b0b1a2f6a1f0c08b09b6033a1d0c2b122b10dae2c1836b18050e362818f7c86d7160c2c48be2868f0d1c6d2818b1a490d1e0be81851a2d0c4e18989e713b215ec4f0431586ba429a189c31313b62742189c587139d0c364e289c70b0e273216fc7130e360e520c9c77b000625740674035832600d216ec597220d0a7e213843b0a923e4a13bc35b0266445a128c5db2131093e2148d26849b005409980aa84970b443594245890a1aca076c26702960dd2053c0a7018203b47cc82dc848302fc1d180f71ef212da11ac753046712cc25c80ed014d08c638c8711072507fe07081fe845f16ec5e4422d87f2452a115c08501423fba10cc35706e901b601b806c834306840b74127862e049a107c241052107fe1848ff483db13040fe81830ab207b4004806a83db))))) (q (q (q (ReplayFast.packedGroup 6 0x37823eac4610f431d142b991a90e360daa3cfcf9d206a45c47aa8f111e4637947788f450982039410380ff01020a4a380c7b50ffa105a06fcf9101bd1b46197833516111b36040807d010636120f5c53103d5036606c80e31af51a867b185508c3f0fdc02e436b931a3f7a189c36b062516f66218e9e83d707ac7ea458f80860ac433d82370cd61a0c5b5831f2302163a2abc5bd0ab22f8c2ab8f051e821bc47a345bd80b218442ad8f531d1a3d642de8f0e8c233cfc73e8f451e0616f603f80dc8b1f163c36b454f8a9e0ea41d28a908b1f163c1d483a50d722aa22c7c58f0d722eaa2c7c3bd0d7229a22a7ca5f077a2e3a1c7c5590e01043e24b81d3007d017602e84cf1fe501be3a1838680730ac401c91e10e7e01ba04bc7410a9d01be0378097056208dc01c82911f3a40d48b891e1056a11bc230846d08d2010c089838704de09d432b868b071e182406680c506f2017c16f890f072a181c7d38917130a103c0d282fd007e074c3d0810f07d638446f587c71bf221c46ce438f856208dc01c90351f3a1dd21c3c3550729044e347839506aa09d2037c2b1046e00e414880cd018a3e7481a91e100de010c02d805f03360e3c1c3816702d22dac87284f0812f0ac411b8039052203340628f9d206a4784037804300b6017c04b8b6b0cae044c1c7838702d213c629884198eea0eb66258606822701bc158803923c2010c11b809716d61a2c7ce9171105a194c81a8291056a11bc230846d02ee11a416f854f187e044c70b8e1d1b3a3854710803d07ee14dc20c87fb10021e2441881d70b1e0ef454286cd1505044e07281130ffe206461383eb1c59044e1f58112858714dc01e84188227367c7128e291c4600f41fb85bc812f0ac411b8039206a0ad403788710336025c087c3ed07e2384a04bcdf907d637ea01cc113021e0ac411b80430cf609d4037866d16d6050c438828d208219ac33486830d0211bc230846d08d2016c02f8039012e021417b82f510a607b48c0830d05860eb470d8df91c3a184443643ad87e238047018c311c0d0b0e16183ad09e20fc470344f18d4238f46188e3a875b0fc46fb42c39c2238843508e18812f08dc158804300de19ec13a811300be025c06bc08b061a214a04bc113021e0ac411b80430cf609d43368355072a0a34820866b0d02035c1f182bb012b377c17e403986aa3f2c03b86310e3a171c15d82e50aca00e2049c08505f900e63048fcb0cbe05dc02f8853019e0fd418684bd212600fc04b80951c02390c70d8e371c6637cc6ac805d0072024a04ac09501b2038c6a740958f3e13c440c881b1fe21f5422182ef1c5e355404a8e348227043c02182b10cf608dc13a866b0cd21a0c03786810cda11bc236846900b6017c157828f1fba031406681ed0586044c1b7861f0a6207841d64113856219ac7ee866d0226187e2f687748227017c021823708d201bc158867b04ea0a3c062811305873d8c7d7411380be010c037810f056219ec335831f230219a432f846f08c211b423487f102260b0a0f0c77b03c10b0e3048237051e0c0c06680c504ea0abc02d81af18823ecc38d840f092217843ab861f1c82387c3688e4682271fc411b82b1051e03147ee80430cf609d418f91f30cd219b402d805f058607cc38e811320cd1b4607284c50de2309c40e883f0da11fc6037810f00ee11bc1618227035d14c638e81f38a6207ca0f6c1ed0a5635721d6c6071c8a390470f8c311c8d0b0e11b82b1051e03147ee80430cf609d418f82af021e19ac334868300de1a04237846108da11a402f81af188e08747d9871b081e07b41d681a505861e867138e131c5230c471642c387d638746f58d9d1c2238547ae853705850eb671583eb1c3d07ce297802e821f0ac411b80430cf609d4820866b0cd21a0c03786810cda11bc230846d08d2017c42f819b16d64454620831f055e0a3c176871b021e3ec48c080cd1f5e05d4593856d0bda0bf41d6894b0922170c2e481f2875b445401f898507420eb43c1c6bf0daf1b5c5d183bd14c91b5e1d483a515450eb636b86b917422a841d68c348daf2ea45e18c1915be2fe2306cbad07ba2f1a1d0c3a1074a0ef450843a193e60ea44fd406f8562010c02d823710b6200c05e80c101221d0c03783870cf619a46208bf1126e2d32037c0430562200c06080910d0601ba186c40b0dad07ae01581150c19025e4858783061a355a037c85b00860ac440180c101221d0c05e90551f2a0e8402d823700be025c230867b0cd219ac820827506aa31441ca810722d200bc374852f03d601bc17e409780860ac440180c1012219ac230885b00860ac440180c10122197c07980d120aa3e541d0846900b608dc02f867b208209d417283551f92314c1fa89370dae1ba4292840b03a646840fa846f0bc61e8404b890b0f060c362508e3a812f025c1868e3f097e1e7a186c36b06191e866a783f11aa11e7e3cf87a11fe21fc422184f11c7218446ff4c5390b6010c1588803018202443a180bd00b608dc3348b4c98a319ec6204c4f82b207f470282091cad31361f88eb298971dec3b74c0198020572177cf031d2e39ac6c4861105dd31262be85871511311e158804310e23102622cbad074a2aaa25fc4c1098a12fc79e4c4383063c1a620c23720e530fe70d83eb1c4d30f65558333148930c63788be2984f) (q (ReplayFast.packedGroup 6 0x8dc32f866d0cf619a4335827502760dbc06b81ff097e2f6c0c380e502ca3d4479e81831d6d061e2de8f1082cb020c02c87ab0d2e203408190e11d0102563568094825345bc18c8681057501ee230800b01a211bc1588871007211a4021823700be0594336867b0d0219a413a807b037e40f41b786cb02b2016c11b80dd051e3f7406280cd23e607b429883ad03d606f4627812881bb131409d865f02ee0de406b81ff030e037422390e103ae156479540dd81ba39e473983f903cd07fe04385310c65079e26281791cbe39e473986f101ca1f2206ec4c500b201fc100810301ba1a5c0e9c0e31d2d06fe1588237008619ec13a80d10cd21b2c01c815900be0c7c03780d70d5a0f8c6ef418790123fc47c788191fda24940bc407b80160ac411b804302ca19ec13a836f01a204ec097904105ca19a4340866d0cbe1184236807702ee11bc438803902b211a402d805f00f60224093831f11de2d341bc806f01ae0fd48b088e3097a03fc22188091f1e3fb474380671ca503fe07f8f2482bb39d47368d6921523a0a03dc65f0d9608dc8c0807b010e14c40e5407b837e01ec100815c80f73a1c7308e7b1cea1564267871d088e01ec40281871d05057602c807f0206074c7738f251d621c7403d8f37099608b440888130f6e1eac0ae80e106f20abc78041d3899e057c2ac8f2d1dde1c741fb807b08863d244028187901e08b20afc18702bd06fe7a08f531e5e3a246278559088a040c68c4165856200e40ac82370086478481a81650d1609d439f83868253016406e8128837b020403f8e6482cb010c11b82b10072056406891e1206a044c00590d310e20ad423784610522243c16f80cd018a0de48b886cb08da05dc234805b0e7e1dd41c38b4d075a103c4c285b90b9206f40b284aa837b05640fd81af037a0fc472941138e72044a0dec05900fe040c7f687b50f7a1edc3e1880d037e06f426781bb03fe3ae20decee707863c620ddc059099e156483581ff1d5106be74c83ed1ded059681a815903f60164262816502f201fc0818fed05261ef4071880d1d363a5c4738e9482f339ac1018e4c82cb037437883bd119904a67828f0f03063a72087c80d0aa903ce1d48a3481a3216c02182b110060304048874301e6034406180bd06f2002c82a8f9508de21c401c815908d2016c11b805f08c21a0c33d86690cd61e84820827506de0e542989169169a3d8c20583f50dd2074c08783e315d5043e33586690cbe181c18984b505fa1ab46ef83c1079e313c0878165010606bc0948f5502f23cfa0d7cf351e4e05e6184805c82cb3ce47a787c51d0904a602c8499025243847a283090c2104a64028ff10f8620640dd89251d1d043e7818efd1e1e3c247858e6f093208ba07fc0591e02363479b8eb10612132c0fe90a8801711bc2308039046e0ac4021805b08d2163c15a91e1206a3e7414880c501823ed48c1877b0ef21d4c2a9800b02ca081c8b8880302b21cfc1c3826f05fa2dac329817706060de40bc80ff1ba637643f884e709521fec2638dda81ff081c07f815d0f6a1ff43d7810f07d63bfa087c537007a04a4087841a82f30a4406680c11f3a1e7c7a28f351bca145c1fb80ff007a125c380815c82cb0564021805f1e46373c77c8f170a6e05943ea8be282cb3c8c0ac804300be11843d08f1d0ab20cd453d400b8562163c11b9035056a002c0bc816508c23bd20b2c17902ca002c23482b10b1e478411b90351f3a460c3a985530ef21dec7da80430522031401c815900b6017c23684611e321e84618417982f2059400582370b1e0ad4158917123c240d47ce918300860a4406088030072056439f838704de0bf423487530aa61de43bd8fb5018a0de402d805f035e11b423082270f42074c0f38be30de239ec6ea87c71dcd05e601c800b046e163c15a82b122e2478481a8f9d2306010c14880c11006056439f838704de0bf43bd8177035e11841138dc91db6074c0f380ff10ba39aa0b2c00b046e163c15a82b1206a118478183eb1e35002e11b858f056a0ac48b891e1206a3e748c1804305220304401803902b21cfc1c3826f05fa11a43a985530ef21dec3ba8fb516d605dc06680c506f2016c02f843f0f420eb40f9800b02ca3fb40bc820702ba03f407f90e5005e36bc2e4840e82f3373473881791d46079c1134165856211a401c82370b1e0ad48b88291206a47841bc804316d63e747da873f0eea460c3bd877902b20e1c13787530aa60bf402f805b018a10fc3d080cd075a002c2dc86530f6a1f0c40787fd02ca3c546e68edf07ee03fc01e8479082e3c7c24b85c9007e39c40e98201037905963dd87ef0f6a203c1588469007208dc2c782b522e20a4481a91e106f2010c5b58f9d1f6a1cfc3ba91830ef61de40ac87530aa6017c02d80c5087e1e8406683ad001616e4181820707be0fac76e8a7508f21724784400b899e194c02180c1100605dc5f18559001605941fb906b100a20243fe8f8f0586058c1038dc482cb3bcc6e38ed9040e03fc66481650f763bec3f785c9162e39a2005c4cf0086030440181770de21fec2368dd11dc63c4c07f833700151fee2ac865307ee41ac40288090ffa3e3c1618163040e11b46e547f18ab21fec3f88f171dfe3b94798820701ca0204260806a8ff733240b182071b9d1fc61fb87b50f7a1ff440682c311ce) (ReplayFast.packedGroup 6 0xefc446407d923a0e9c450406780ce3ff203dc2a11a7501be1508d3280d745fc8f940678b5e221202ed1a30e2e43c202dc63b0c7901662be919a80af0aa469e40438d5a1acc19190ee80730c84387400da2e2479a005c36121fd002604380ce800f0ac4021805b046e017c2348039001611bc068817700ee11b42308007060602dc05c809112ea197c336867b0d0219a43358379208209d409d836f001a07fc004808505ee0bd401f8869092e0fd4186805700b215640a9844280b30164783830f1db5016618283091dd5015e05c80b100ae016478183051dd1015e4048ff11f1e20647f68a4b09e5002602f8043046e0ac402d800b01a211840038303012225d433686690cd619ec13a813b06de00e40ff846f02ee01dc2368681001a410417283790cbe02e405b887108d2002402b805d1e8a3cd46cb8b6500b1017602e81031fda30043da8f291b1e1e7484e405d9d0239dc1c78d6e80af02e405b830f06120174033806b0ab2015a035ce6b024e397a033c1031fda30043da87b70f3a1f4c17781271b064274770405d80ba3fb43de87b7101a1f4c02c82ef024e3ba202ece6f024e398a02cc1d721c23caa02bcc0302c500361bc865f017202dc02d823703fe0164187830900ae049c7808f0b001a39b202cce8b1eaa00347a140579dde3984773800d82063002004c0d1000e0c0c0488975056208dc021867b04ea017c06b4007856208dc00390350d0240f400680d100160ac411b8043000e40d433d82750276050c820866b0cd21a04341865f1fba0de41c1838b08da21c400485ed0c62118401c815923c608240bb846f08d2016c02f818703fe024c43483f500b200fc24b855702c61ed43de880f101a04ac02b8f3703d63c941168ee680b308dc33d8275028619ac33486810d06197c1bc85ed0c6205648f1820902ee016c366805902ca015c06e805d09da2f8c06c4059899219ec82082e50cbe08240bb805903d6057407f81030ab6057a006c00b056208dc0218007206a19ec820866b0cd21a047ee838307160c9400485ed08c211b4068807700b6017c4778127030e02542729154800f00e40ac82b1046e010c0039171063e19ec0378274800f00242f680070cda19ac3ba400781a2118401c8009041211b4005817708de0ac44388469046e010c02f82b523c20a447ce8379018a01ac00684c300ae156c003816301ca038c3de8e9b021e3a5202bc05701ca074a02bc4c3041201640f38e8102f2394472f86f10102034a006c177040206bc00683f11d61003626882090ab6001c0b180af01c21ef43db8eb9101a06ea004c46108da002c068817708de0ac4438803902b211a4021805b046e01ec24b8067001a0ad48f09171052240d40898057001206bc07083eb1d4101ae03e81e902760bf4137400981060354035800907e23c2a035c3ed1e3100262678559000f01ac004800681ab3ae47548eb1099e0fdc0ed408383fa081c750405782b20b7c062887100ae07f410381fb037a3a9408385c9037d015e1bc887100ae03940718e9b1d2e3a5406f88e680af13144388159121e0b7c06680c506f21b2c0bb804303ce06f402b813b027a09bc13a8db30d16124417e81e902f21bc404185b317c5020e1f88e5480af05dc262837903ce056402c804300be00fc03e89b502f2211c34b86f1102a03f427a860900ae181c39f8917070e476202bce571d1a015c73f407d820e06fc0ab802f122e47cc526400d80160344158804300b608dc02f866d0cf619a413a813b06de07fc03d849700ce1b2c158804300b611a401c800b10e211bc068817708da118432f866d0cd208dc33d827502760dbc01f80d5098a060c0fe818f01c641040068379063e0abc1ec8094801b01640f3807d0f561a5c406800d088639e424d8d6480fb01f40418d6683cf01fc4c0418f80160ac411b80430cf609d41b786690cda016c0c34183830635dc0c3c08b0e3a102c5a64183893612646ba40d5892e03547548ebb0e3a04a433940d583fa03546c690c91b2636442ac815f0e3a040c2e38d6881ab07f403e80d503063cb479284cf031d060e03e8497093a187c7a08f370e3a04a62e284db2129019e03d849708c211b4068817708de0ac40058871007211a4021805b046e019c336867b0cd219ac13a813b06de00fc0948f571eaa3d0c75e8f311b2a1c742ac81fd07ee035424e80071e9a12f42e29094825304a40c381831e6a12846cb41879e5212846c741299d5e12846be406788c211b400580d108de0ac4438803902b211a4021805b046e0ad48f09171052240d47ce80c505be019c100407b88c211b400580d108de0ac4438803908d208dc021805f00f604a40f3818703d640d47ce82019e420fb475e41eb82ee08dc33d866b04ea3d547a18ebd1e1a3cc406b855903fa03841fb8f4d098e001a0f3c00b01a20ac401c81590086016c11b805f208a0a3c7ee91e1018a0334336867b0cd207b413a836f09e1061e03d812908c2002c068846f056221c401c815908d2010c02d823700be05948b88291206a3e7406282df00cf061c0338f2307de3afa033c37902ee06f40338107037e172476081831e8d06fe18a83d31fa9019e072815903f606fc03384c11899019e02c86971fea040c3db8e8100ce39620dfc08100fe399a0dec15921a6103c39f8b4c82cb0de40bb815900b6))) (q (q (ReplayFast.packedGroup 6 0x312427945578e4219047b7455582d6083a2a9c2911f3a36ca2a6c7db05f9011602281b08a7b080c32182f689f7143427d80ce8187030c11344c7898e27745ee453b876a2cf229bc5d70ead14c6016801904e514ae3c684db0a2b148c2ec89cd020e174a289c1fb0e3913fe35c8a4089fb0f9c27b44f98e46148c38e44f789fe144c06744f5814612d2279ca7b0b0229f2278c3e7019d09be00c826e821b0d541cd810d1fb5106e0a5841a886f179429281fb078210dc2a941d386ba074a276c07d03f1138609c82b489a3410425e44cb8dce07840ff44c98bf60f7a20dc137005d07fe2d8877b03fe106a06fc5d701bd131e2c2857d13a513161b08bf687bf1dec1ef413587c64632008c1350021130e1da8b3a88171cfc1f1840b120d13061da8a04897f0ed45ac44bd9316414225bc51b02461f9429d44a98372060a24ac263092912961aa8fc90943081c1b8449d876a2d5224dc52b066d1266083814e892707ec0494491890608d20dfc357089e43ec0e081be88f3122c35644758bc242620afc5e902bd0f1e16283c688db36ec1cd41538ef21b540a984b8888f181c38640b98daa17d425c90490e2a1c4405c83d4888b17bc28f8832878f11d428f81b9078e1702221cb332041054e0a980b6887f06e4412441b925a033a20bc521066d0f7e1ef876c8817034456843f98e760dbc38e40618aa20184293852504ce095c017433d86720cf406743f58e761b843ba43f38c0a033a1f8c5e7223e15342938de683c30f9c0f043ef82ea06c21f6c0a51bcd03ae17d82ff01d60d2a0e5c1cb0c66152410c401180221a82004c01100110fae00887a087c3004429841f3802207ca1efc0110c150dae008836a81af004406b40978022025a0f6c01103d90df6008837c8787004451143c180221d0200fc011003d0ede00884b6871f0044307438b802219da1c1c01107c10e06008849286f30044367436f80222eba19bc01118250cd60088750801f0044007429f80220a7a199c0110d51064e008819284570044115409980220262195c0111ef109c60088270864b004487243158022323a187c011112d0c260088fb2860b00446dc42e980220ba2181c0111d910bde00887b085df004475542e580223ec2161c01109f10aee0088f92856b00447d342b1802213da157c01117fd0aa60088b3e852700446b9428f80221e9a137c0110dd109160089148845f00448aa422d802247d205dc0110175082600890b6840f0044434420380223dc2100c0111ee5033e00880ce83ff004427e402f802200ba0fdc0111ec5069636a877921960b4438c871121060f640d2876c83e31c9426f41e7802217ec439859d0c3214540f341eb80220d5c39e89c50bf6421c2ce8a0f1b3645540f3c2210c55076e3268b5e83af0f8c0e9caaf021a0e520dfc0e1219506f62fb9067133e174205fc0110ef21b5447084850b7602fc0dd82cb01763ee435a41bb8daa12142dd91a3048e1c440d7c321097102fe00880cd018602fa07ec6d50bee035407e90490e261cfc3f4913920cd063e82685d0830f045c88241838bde1f8a0bcc34f15b505de38a871906b212e47cf87e882c71de47b687090002017c6cc823902c6059617183d706421dba0b1c0110ef23db400085651b321c2c36a84a50596409437f415f814a26f40fb847315dd05762f8911282b3029417f400380221de400190bf0e99054e1908247024e439a05bd083016e1fa20a6c719226504ae014814c824f1c4c84a81292109044e0568d7100920752087c4850ed61ac2081d0f122821c5c2ed8485048a43ac2e840ff802207cc7d4802e81fb175c2fb87170e22173435280d481cb038438e40e3876a22c2070c0111e95037e00885f7114e182c06a40dd844216ca06cc6e11a8903562fb914281a700446ad40d1802209545ff864d0a6102fe24486b48173069435640b78c9a2672058c6e11fa502be2fb877b0c5902560e081f08127108c3f3407d802205147df407b81ea0c5c1a5406180c20dd2033c5df14410196156807a80c7176488c40618e36154202fc0a5060100763bd8be4802300741de83a90022231434c869312361afc489401180fa018c030894f00be00442d888f1076d004603e806100c6253c02f801d076a1cfc8ca83b700221d3c2d288e5085e1b1447a401d80fa019c0318061015e25ec00e8901073a24744a7805f076e16c4008874f0d8224aa02fc06500c2168486d401d80ce01f4032806100be00744a485a123c6024c41e813b0bf63dea02fc067016d007603380af12f601f400e85790b5a16c44a0889b0a36017c0588bc10d86236a02fc06300be0cac19982c104ba236a00ec067015e25ec03e80bf00c6018402f883d0366045c0a1813b041a2504113851b003a025431083f311b60cac12e82c0815f019c0578699016f233c1d288f1123902c6033807d003a045c09d853b234a20ac3fb83f2815f24041d88699119d01f6033807d015e0efc1d988f1120102be033807d11420ed44788888812b019402f87f3104614f420884710a1e140c4bd892b0d86104c46d83ab12cd0076392806300c20f6c1c8891d07ba249c88a8fdb022e04ec0db8633117a23244a4801d11360e04509401d803a1382049c06100be16840d9401180c2017c00881b281231e0484c4083829241bc87a4011843a004203ec07d0752) (ReplayFast.packedGroup 6 0xaac1528ec4900b20142bb48099a6a0a7469d4805833a15b2256c4ad05fa1aac424449b983e126c01748018d721adc55047ff80420b648f947fb809e022c1ff866c8feb03142e8466d85ca19b23f9c08b09061b3213fc30704fd1f4e8e8829a85470c8c16d429b8d5e1ac404580e080af015c14d8d3705463b2a02bced100ae3b1a3d5c4b50bd50ab60268f890e3a0df4321827285430ab415082a51a810ab669e82ad1da11e363c6837f06f638a23c6ce0f1da51d460158019029d1b9e838837689470ab415582a51d85013e027805106ed034e25180d28c4b1c64207448f94ba056c53d43ab94562efc5d183c5182d0b0e1b88373009a3dfa0e4c879076e2d3a0dec3ab04d2064e3a88376831f178439f88af0b76064a06ac73f0bae0b0c2fb80d5031e137424781bd00560722161c3e3163d078639f80d481bb1b9c0f082c301ba033a305ca29037230522b7c73f0fa502a605483a90ade1fca054c56f07521fec31282650f560ef4534860b01521e32312c3a90ade1fcc1d4860b075215bc5cc87ab04ca18943fd87ef1706161c48c83bd14d22f0434390f3050204fc5d2834f05ca1ca47de91530572218c3c3851d172518961d4856f0c4a1fce1de869314d118962b783a90fe909961d4856f0f561fcc31283bd04ca29a23f9c3a90ade1fcc86e8ba88fe715bc1d487f316ee1ed43fd47f3875215bc3f947fb8ade18923facb9f0d8a2dda3f9c6c50d162e7a2b7c56f07521fd43f983410add1fce3a380b50d2615ba193c3270edd15be3ff856f07521fcc0f8878c8b53050c83785a88967140c03c84710d0e101425947f1877a298a2b7c7ab0ff615bc3f883b707521fd61de86bd0d2628d23f8c3a90c160ea43f886b9172d1fc63d583a90ff615bc3f887470d72245436b87f517820cb4879828110ca045c09f8a0d16d21f3449182e505722e423f8c56f0fe21fea2b7c7470ffe1adc2b788608fff1ae459847fb8fe60ea41de86bb0d26296a3fbc6c514b51fd61d487470dae1fd43438fbd17391fd64408b808fe70ea435c86bb16e51fc63d587ef828616223f2c089010a02f4062834b86960bf23f1c5d7144102be2eb80ae8fb7161c30b47c78a3620ea1dbcd4704d20edc09f812f071610943d343b784d20dd41db871912090ede1348d4706ea0edc38c879a8d1b17944a3456f8d1a02d204ac0a50bd21cf40b18a2d138a283c00087c7060a13ec6cc81f9012a08e417441eb8f021cf42fd81eb0e190446088856e8fab1d1c4f347d38ef21dc23e4c2691bb91f1e2fc80bb22d6033a374c1b9143d0f5e31f86e880731c541eb80390edd0e362d8867b085624fc281838d080a3fdc23846a18d422cb42c08b2e868309a46a383ab06e2108421982e4824310d40908437229902a63928bc121e6097419f828109be04fc180834101510d8e1b182cd0f8b18cc1ec42779a8e09a413b91170e320d64149865c8f4309a421787a08123175c04847c3953e1afc55347ab8f56263a3d3c2e506e119d631f87f4884f19d42bb421184221e9a03dc05f00f60562041c08311da109c18147bd85fe24f418047bb884e0b92387cfdd063e47ca174d1a105d223a21a0c0c106821c3c17d47b79f4a2c323dac779234d1ec63bc90988f5f164c3d746278c4e1bfa3d7c7150c32112c17247ab87521a4c68883bf0d7226e22d7c1fb059a463a194d101086a16bc19447a7842e28923d0cdab0716197438c80ec89471c6c25146b58e7a1ad20dfc349037d132639e84c8879b1c541e6440188022fb23cfc77913b10f2e39e89ce80730f2c01c45f38be61aba120c09b04810cce392833280d30d54034430b8e460c2a077c2b701dd1e761aa90468717351c1c54271977609c2187cbbb061d0c0e18186108f1b272c35f86b7173d1d4602790708e9b10741c64743813a45b2295c25d17820a041ac874320e2028c180852b05fd1d0e0ac805f0a570ce417141578a2a123c0ab852a879b1c6c1e690668e83405421ec04f0879144e39d85128e5b1c6c2938525055e0dd2289c36f0a2519263248b5e8e17227c35c889c866f3bb429483368e1323b4310842301051c0620d82af06ed128e1ac841b09460b92117c3e5045d1b3617286cc8de3275c44a89de8dd31cec1f046cf8a4a080a366c3090052034a004c1f71b7a002235ac59909911aa61ad82928d4b466c4fa463b8d4a18ec5bf46a58b0e16045be46a18b0e15f459c4697a10e43544394677836a04140d946738b264432336c41b06e518f68f98db7019d18ee2be8b868c5b099c09f821889430d5c25091148c0b1ca4302462b8862107c17246218c22098c12a860e8c3f104c42b46198e360d6c6da461186e20ddc0a282e48c1f0b9403e83728c17182c55d86b91579182e35e86c7173d012e1b883730a92012a304c5ad122d1816395872d171515362a682fa8be30ea486843cd8bee0f348ed426584ca377220bc723082d0b762cb85210bca024c1e082dc878f0d4c1e345d3809a44522e8c23705210f7e1da83de8b9b20b43dc85c98dc612322c7d1710b1d043639f83e314aa45c408645c79b82053a1efca99116107e6024804d03f107fe0ff85fd07bd171638c820e8b7b05a446045bb87ce1b7c68945b983f6152a2d9c1071f2d16be32186450835169638887190e2e1c845f7820e8b1f0a4418c82fa8ab30304066851689e7)) (q (ReplayFast.packedGroup 6 0x213412e803f06e22f04069813f0d9a1fcc412811f05e61074312845d0969047e0698079023d034e0078495067200fc243825d06e20d6c38a871b17823e3419f872507f602a47ba87430d2621343a382bf01a61fe4263833d07e6415c2b8433d844a045c3a38605062605c43a4803510ca0cf441186bf0de1131e2db845f07e62552069c03f001e09741b8835b06b22f041fd80a9109a1794380836b01a6120c50b4495807e121c007825d06e21c6c5e08301023e028c234846f0fce41c219fc00f07f602a412e87250daa1de419f86ff0b060c02243c725001e0fec0548f7504ba1d0c4268009814a017c0ac8339059e002403e8483084710744de40098bd200248df433d89ae270a01fc699007d047e00783fb04ba2f8408f403f801e00fc12e8ddd084500fe007803f067e003c01f825d06e21c645e083fb01522134211813f0d9a077419e44238d260efc211403f801e0fec12e8301007e047a0f4c357043243ec0f4850083bb121c37186ac808f0774023850082c3058435986af00321722249c3e90edd11e6392843b1771103e80a91b4801f1a4c007440b8eca2674356436b8296124c20d42af83e6103a0d9c0e1036600ba131c29b0112038423c802e8467170c3b641db8ef21b540ed88a10dfe1c4485d87e883b7228437d8846801f1a64343800f10a605ec1aa873f03b6003c119840b04c60acc8ad42638e7e3e941574255826e052c392802f202a16e2119c1db02f6003c39f835508160954131823300460abe159905084670d543928233005619b2109c83d0835076e0bd85c1001d061e1aa812f0aa20dd201ec73f07ce4012007c96102f6003c7c6873f07c62752007c17b06aa1c9424a840b098e076c0c3817b001e008c034400f8e8e05ec01e825504c6003c39f857906aa1c941b582af0e2e05ac2b885fb0425131e3a3803d092a131c363857e801f1cfc2bc80df0626180429485d5001d12560bd908d092a0acc22b449582f600f424a908d04aa3f2409783550e4a182c46188691025182e39f810e8aa3059c262800703610a8e070810f0e3a00b47c1410f81c200bc43f82a2807b00f4409810f0bca1542087c03d0286043a2e0c1431f91102e846817a84671cfc070871d22b60a0c0fd403d82f600f47e5810e830f204c0aec7251eea188201ec03d021f0efc40740d1920e2abc0e38068807b05ec24a803d222a04bc7c6834906aa1c94205403d8d0e05ec24a80d1007a204c46285e1021e21940ae410f9026208c41a810f04661b0c5f98c150c16061a119cad915da27fc8dd81b9082242f42398232821f20d441186bf0d8e043c56e8af1030f42f48dd8473082208ca01ec17b118a00f40aecfbd02ba30b43618afa82bb1afc3638b02807b204c24b89610d3e21944358823106a21140c388bd007a206408b8fc8807b1b0c56c8aed13fe14748dd90030372438c2e0803d02b9061e435884510ca20d441187cd0e5a223435f86c71062043c56e8af10c2e430485e91bb09ce02342398411096903460bd873f12c222bc068882910d63ef43a4872b15ca1b0c60440d1902625840bd818711921b0c5f98c0512c60342464c17b11aa2b640688ae2830f1afc3638add15d22364068c89501a2061a087c88d0d7e1b1c0dc8af081a3121412a82a3092a0d5439280d103e6059c86990f121ce043a457c49506aa1c940ed85d50d990f361e680af01be0dd4389909f20cd18862f488850c41226e7b4917c82f705ec457889a918b231435f86c7158d231656286c31779230623584651f3122f661086c315e522be35f817a8aa310a42a8479f8bb2164c4f041538ef21b5439e879f02a522863bc86d502a7054c3b644d7875226e45068b8109ae2e420bdcbb70d8605ea44dc6c7157d217e2fb85d710be03fa31ec2410c7912461a4814b0922106a418c88d042a1cb2081c1030ec60c42406c3a71349017602e8c168f7718cc454474d814a1d32029c0a300a5154686f85508e5b1b1c35f8af68427203410988308b73052c2dc443b88761eea2a8c72d0aa1225e5d183a713d5223635f86c7140101562048f8b00a9173e48881f30b9d22265e98bc88c4b1c6c312488591d60baa310c62105c319340d9c2e1103501d603a82210365103e245840e91031afc3628bd882c3058417d403f807e2f82434c86d0fe6168c43486cd04aa1934151486d84c63ab2423c711108d21a61bb8371027e1c6c38a871910d10a8e35982a30d5921a639287f30085203e40789a30d7e268242fc5d708cd09fe72a8e931c0609fc74d485d874e2eb21d7c3af1601205640a885b8d821afc5e84853a0da204a424c0a910f1108e4e486c10d8a27a2069c42301a50b961ab82e505c22092248c42309222d4a423cfcf0d5920fe01585d90916273241ec48b0a2920ce39e86e315610eae1d58bf484271b0c35f89a1158a2b645768af3042627fa406c80d101d20c64d18a01158e2b7457b821315e1209638c881b05c920765fe8bad146230741e28bc69037120c359481997e6400c60a4489891217fa40acbd90d8a30d2409c8130d861b0435f8ace9027204c57f86c9179d204e36286c715a50ebe36186c71869001630283af21ee146c0028ae090232c2435e8c38901f1b0c36389e8901b1b0c3638a2918422ef45f982131829186638a846b08ba1862307c61104ae099c30748099012) (ReplayFast.packedGroup 6 0xd6400281bb0bb21f7410989cd0ff601820ddc4d9069e00140dd872500ce00241c682e508e61cb420c8515171e2e545d38a110a3e255c31a8faa8a2b0e94222c2e514da111454b44d9800a136429187dd107e137e076837104ae19b226cc38d226200244e04445954a2a444fd8635088911ce31b8a9c88332a8c20bc3a517450f363628a1a871b1c94033800907521fc41de860514c227cc52f82150b0217bc4ac41bb84d206ec1b842e585ca2e3c3978ba685cb1cc43998c0a800b0b94004800501520f320bbc1431381001600282e5001205dc34e42e5800a00241c6841904da0b94054868b082d0b9610f82e488331c6437c44178de609ea205c2a313810f1e054803e871b1634002800902ee102c151c3bd036506ee10f843b03a9029e6078c290af62fea002c009000a029c151838d078e06ec1e6c7590c410f1e00480a7000a0a8c59b838d815206ec1b5c3bd06531b5c189c3a90fed0a8e34f80a7800a1a2c00482a30626029c43c4313801200fc151c0a9014e1b9a0d9c41714861b2453b40d3885e0752002c0d300121c9400281b30e120d3405486f1078d0976054860c83670014069837300121c940a181b30c320cf20d9c34d0b190016002817b075d00161b98005025e06cc12e80a90391097610f82e104062bd20d9c03f01a606cc00486cc800b09741b981b301a60c4c08b85f10d8600120d9c0090d3a0dcc0d982a3065210d412d836a85470dcc0698143001200fc1de8585083217c20d9c3730286052c09b800905460ca421a825b03660cf2151c3730a8215e4069842f02860024392833d0c82075428a871d08e61c9c01f874910ca20d41de841909b1034e069837300121c94196813f06e24744139823d0546137c3f4880685471a7c069c2a3071a034a151c2a30b1902be45380af079a427c1c790668b1b02a443a42a38ef61c9429b868b00120a8c205c40b1762102c1d286fa881729e43648a448547034c1b9812f0e4a087c09f814305461c9c08b83bd0012102c51c8a3d1476147487c440b80121b0c7ad40d381f20f743bd87250a6e19043bd83730e4a0dc4026851500ce1d442e385cd08161a8c06945858b0a16342c089908b0b2a242c289928e131864384476194e61b04542475995fa0e943638ac08e1302a431086f18742153c37887088e5b29c41d28b6c8e1310fc1d28b6d173612a62548b948e032b0437dc6c916f51bce40883a50d862b02378c43f074a1ba62bd8b9a8a571b0c295408f87420d14047854f074a15ec5c246e79eb61b0c3608d628d9b0ef42a884171eb51a7e004869c878f0f1c522427b84f62aaa348c4f3153a2a442bd8a86816702cc5514637874a2e6a310c0a915521af4522408f95f22e6c612808f179518663bc86d50a0a1bfc857860720920c6c84b434d8daa228438887e90d5a0d3434890488aa32a5c54e8a910bde15421e3ca97155227ec5488a6d14e20f1c53c460d874a2eaa2a8ca97150e27ec5368adf14e114ae5d88a44823f307408f8b47185513665478a951ebe2a6a13dc6c31489023e13d808f1b0110fe5c283a5150d109e2a487d2807f00fc56a86c11611106636186c113361b0c36089fd15922adc5668ac3087e2b2a20bc6c307f71b0451b43dd80120cf605489c0865b00244e08009131d0bfe39d88730bf6109a15fc14b082d07862f48b4281bb229c0f080dd0dc20352004c68700110a5e399851b0c6e215a004c69b00110a0630988550de5002634c800883270d2410c84d9026601f43ff82d90ec20a6a0aec529161901061a491f304e20b241588984801f22dc4b74009801243cc00783af17be00260c980410aa200240ae832d0a55097619e86c308310576007855100821ed443c8009808215443928f7502ba17a4442825d065a1d0c00440a18bd21c9438d87150e320d6c1728043014212146f341938aa21c24020c6990aa2003c392862107f60a045e0834f022e21347ba860d057e01041db886d0d9a0ae40c986bf186e2ff45d68c1d07ba18d4398905e83272efc5158c1718460a5c86689228083188439285511eea183415f8281178209741fd86e70326028c17f8619096a12ec13e8040857f1e7c15f460d8aa221341fd800f0c1a0edc3f7886d0d9a0ae4312c3ab08bb1afc22e43ab982e301c1d585ef1845183612e83fb0aa2003c19e860d0d7e225a306c329037913262d184c888bb30dc6088bc717fa30d45d683dd0a3611721eeca31178e18345d687c118390eae1ee83aa852f2efc5d186e9182d01063aa873d0ea60a5c3b786e707d20c6c02082c08c43003c34983ae835f1de413c81af0b9111ee23d86ea8c3f1774468860101fd182e39286848bab1a6c59b42bf9782045c140825d07f6003c2ca900d02960afc3d745c987d212e22e1cc0717ea44d461143dd977e0f745d141ff8b6207fa2c1c2af005d145635986ad0dca45720abc15710fe14522bfc69b10290ffe2e683ff0f71154634d86930d32003c40a44d78536172435944c78e7a26ac41980ce892b14b43db44878bba2f340e283d91b0e0b341f0445d86a61fb43c543278c6a146c30f4297852e1f641934419901a2b0213ccf6b04f21dba19fc7110eb21ab219ec85d13dd0ce616d8f9f019a1b9420c42bf917e228c494891f0fae253208fc60d1039034e1a68772807f1b243618bd8801f1a1c00783fb0152)))) (q (q (q (ReplayFast.packedGroup 6 0x3774050872504ae099c07f4171800a0cb43e480e6823f001400e8943065903fe2ee8043232d039e073858c81671a440598a7081230d145548691148a29c461e809081cf0074002832d027606bc0ba88d10bba002439291b301fe05c407381530d3e191c08f883908c20fba055c6f7015505c607f8725000a00742ee91b300121a7c39d86470dc2047c0b840ff800a007407f832c835f17740e1824c82a71b9437180ce81ff04ec4688038816729b453c8aa315222a1c554835308260a5a00cc3dd000a00742ee87250d0a465c30e860f005a00ac00c804381fe1d7c13140398e4a19041819197091614bc19f8042803b0014004801d0f6a00e40a982650166105c0bbc6c5074a2dea0a9c005065a04ec0a9801d069e0dca01cc01d0ef20014196813b02a6445c134871506b20d3c01c82fb06761bd42494153803a00143da87250d0a054c132887482a7054c1a6401d800a0cb409d81770bd206b400e83ed014300ac307401d803a02841d741778142205400ec67b01420074004878318890076002832d02ee028409d85e9035a00740e441778d3e0014196813b04ee00fc050c005065a04ec054817706e604ec2f481ad06b60fb4050417780120dac002832d0276002413b82a2823b182c00240b18e061052030c3cd00c22a8200ec21305c20c0a002c0050e7a00743bc80b10c021c32058c01d0d020074002811d016202a400481770d1a10fc23980a9154a29b454b87310a3a11120bbc01d000a04740f5817702f317ac3d84177816202a400e8005023a07ac39e80090e4a14840a18b8d02ee031417688b31252247c45f83e903b105de002811d0b2e050c88689470a4202c439281770a2218ac20f82bb092a00bc11e8b0c82ef0a7c32c8478823b00743bc800502ee047436f873d0c020fa43b8417780120cf4058c01d0ef2001439e85c90bea1b54058831b0a0a1bfa058c7790e7a1c9445085c90bea1b5405887b0820310f40808374823f1b8418f9180803b002408f8c45023e00740bb817b02f2003a0bdc7a1064d05e600e8177023e002410986bf083105de08f817710b5047e0048f5b077a047a0bbc3410039047e004801d06820ea4079c6bf14c901863608a1a803b002400e8c45003a0024295401d80123d6c1de80090d8603ca002c00500c200744b987790db61ec41f480b181820cec190854d05fa12c437f401d816200740028177001e191c37091a31029007600280b1003a05e408f867b0d7e0eaa0bcc0b1000a01840bd8178803b0014058877b08ea00745a740b18012001433d838c803b1dec23a873b00121c9432386e10162205c29b801d025215d48b4417b8e7600243238d610dc2205c357864f063e19e422d845f089a245c20d824f0ae905c622f867880c30014340800502e2018443c4091858a3b72030c0610122002400281710e761c9432386e1113619e433d844d08c2117c0bd91a301660d1415083a50a3d05ee323873b22ee0ce416a90ef005214ca0b8c67b02f5058636187a280c30024002873b035e01842d880de80c31cec3bd806104f202a41a281cd02e206e41d08bb106620e940ef8b6d02c22e520dccb09178e28c461c8c1d058a06e41978e5a835f018419e4091800a1a0404840cb8fba18fc21d84f88123032c048887882ef19ec0024171868a29145548a7113f630f454b8161858a06e472d40cb800a024439d86e10c8e002444d867908b6117c48b9177067208e41ac817706e9024605480050e7602440d786d281230014370873b0c8e226c33c80910cbe00241a2845b08be118448b9177067208e40148359039e0dd40658f5d00ad032e004814302e208944978585006a09fa048c0a900c31b8400e83e906424602002c16100c202a426c8779012200145c28b8f16da2e6c50885150196094425440cb81521a2c24f400580c2058426c87790122032c05482e504a2097400286b907550016002806102c2136404882e5064f0edc0de42e5815200243458327142a2f12065c0a900122aa42a882510d7629e2048c0a905ca002404880cb088a11ce12e868b0d721062222c0a915522a945368a7113f62a5c31c835303721c1c3f68a1e82c300142c087b10bb221f43bc8b5302c201843d0800908e61114381825c888b29c42228aa28b0301840b0800502f31e84007416181520186004872500c205843f184d9017e1a2c0bc872d064e127e5d186c516f50c9e17283530dae0e945528a91150e1a441938a7882f313640b08061017e1a2c39287e3075218ec24f85810c0a1d24362886510c62dd45b888230c6a146c44a81790f0d16063628b6e893f18ec5b98b97141a2e745c48b811f7a21944358823108a466c24f82150fb5147e28a8b8487a30f445fa44d9800a00240ddc3410d390586030800502c206ec1a084d90c4914563748b8e89b300140dd834100120e3222ec2b109690e3636b86bf1eb506ee0b08061000a1de43d886d50bd60d3c28281ba842709a457a4161871a0584030800908ba00141a7821288bb117420c438d82c21c940028f7509b20d3c1c644d982c21c947ba8213071b0ea41c686c50d7e2de21c6cba10d822dca109c21300090d3e38c87150b920b2c3f442138daa1dec28781bb8dfe0cec2e487110fd20bc41b841618e4a00147ba82690c820584167826903aa351c354826906e1018626c871b06b6) (ReplayFast.packedGroup 6 0x2014204811c80730b4439283571f1a445413490570aee1024803804e803b00141ab8041008600e400c873d000a0d5c1a480090e4a0b34164801d011e18b40a1812f023a0de41fc8b5f22f2102480a8643100a0fcc31983d50ec63e3417a87570bd612d4286869c811f001402182d107b9010e00c873d000a0d5c1a480090e4a010c1ec808f0a52071c00e82ad1f19023e00283570082010e00c873d000a0d5c1a480090e4a3e3488a804d04720de48e8871d055a19042d9403980321cf4002835706921c942fd8039008618b42ce80df0142079c04783d881433d946dd8570811f17ec439877b0e7a0b44166808f0796102434b86710629023e088856c808700e400c8005069216441ab8725058606f47c6911504ae099c1bc8499029e0bfc87d8494807300e400c80050692175c35a4039800a0d5c01c80418f8a445201cc0050032421c1ab877b069216442fd88730e4a0f3c7d18b0d007211042638b10807308040254019800a0d5c1a48725003200e41b88ab9038a17745e683d904761bdc1f081f30b9e25b43b186ab1eda121c3ef4039803200141ab83490e4a023c059825704ce07cc05085db04a200e41fc802b08ce1d8c1384039811e00640508043000a02cc01c82510692099c12b81f306ae1c9402083e50eba0ac45a5804e808309c420e8040814300e402180a90161023e02180a900722b9a025c0090095010e01c8019000a0d5c392808f05a243ec1e981c70206028413380428143011c10c408f800a006401c8009016615242e9804280d71b543bc84f70dfd010e002835706920024392917f01c20f4c359829b0ece248201cc019000a0d5c1a48725016609a413680391f2e071c10180430bb6120421282350ead010e3458039016609a41e34039800a0d2400c80b3071e0d5c39286410e3a00e42ed8757090a0cfa01cc005003202cc136825b0012010c01c9115025e25fa021c005016609b412d80190692217c3928357071e190438e804304d202b403583d700121c3c1a280a1011e445483489c1025e098c0a9819901721e3438040b98352069c3c7408f8d221b4404740a1801202cc134800504da096c00c834910be1904387801d131e04bc18482630526054c157807708be3d741a282a1036501ae1e987671059010e2ec912700861d6c23340398daa098a00cc019001200141ab83710072028403580a901b20072035c257000a113c1ab834900121c9487d81bf00d607043b3802f01c221fc12540a1814200e4004800506ae00641b883490e4a14c405c801d029201f47c182bd0d3902e6010834900121c9451687790daa02e41f284f70dfe42bc303848d0329036609d89c080731a2c33d800506ae006400e800906e2052409d82690142270408b8605007102863058019801200740028019014203641ab87c501fe02a407383491f1a23bc17883dd040e07c43bc8b530e4a0d5c282841d0dfe12d443f876701d9039e002801d06ae1f1406c80e68237002408d411d825e04fc01740d98d160286004800506ae00743e2801906921c94050811f0e76047406c8363059202cc477833d025e081c04c887f08b9047e050869e823b02840028357003a1f14073c0ff17d6039a07fc00902360012050c67b003205ec08e800506ae00743e28f8d04721eec16b804d00120d1407c83490e4a27040978309084a471c24180ff033205d43b582b1080e12d440f80a10da20e842a783a511be08545cd411d8012001400e801902f60d5c3e28f8d04721eec30280f90922045c01cc3bd007103fe3198fda80731a443a48865104600e43618a85152a24ec54d40ed834a0f540db80a70dde03b435c8c231456301c0c18c1681db28bc60d8c0f030630a2053c0a70d720f42050c34513f62a4454e8c3d042a237a00cc00506ae0d2400c80a1003a1f141b182c901da03fc3d88973204204742f540ff800a006405080d901522d3a076c35706921c9407681370a25039e1ab8009039622a200cc00506ae0d24004872500320284316801d0f8a050c097836305a200bc07387b10bd643f407f87c50592143c2d8863307aa04742208631019e21c42248470823b1da43b5800281ff1de44d3874107fa143c31983d50ece1da437f863109ca08b2073c019003a028400283630c5a0d24097802f0d3e10841c540a1803200fc00e814302f2007400283570f8a02845f587ba814300240028357003a1f1400c813f025e00fc1a487250daa0b6407080a1005e1ab4857828f10fe18cc1ea87690881028636a87790db900fe050803e81673e3400240a1877a00240d940399476225451c401da22a001200cc00506ae002488a87c500320074002835700123e3488a87c5009a1a2c8e84019800a002488a83570f8a006400ec2d106790066004840a800b001405087b5003a1774004803904a202943bd8ad7110a006409d913700f6095c133802f0902108a00cc0190073001401c80a10f6a2122027cf89213500e60508005003a17743928f750622221442782e1001200e430891d111de013c72440a181420074002832d1e7602cc10585a123b902ce00e8005014218044af832d0a521cf409d88d10bba1c9424480e71f12187c0fc821b060a054c3ba8321029a1aba050c009023e05c4050811d0165039e0028ddd065902ce05480b302ee1b5a050c0e7000a0074196813b11a2)) (q (ReplayFast.packedGroup 6 0x1a040038005007200243d64039806a1a0400280350b761de41aa80070e7e002439280391f921ec40a1812f027e0dc413485d104ae0e4c1cb8055033a066c020804300a209443a0847109fa1bf42b24051800e001439f8355001216ec2e88397033606740a187250bd6023c2009015009d010e3bc80050e7e0d5439284750e8202b2020c8e10daa01ac8af829a80730144004803901222b9a01cc005006a00e4028800901da152439f83550b7617441cb806322ba1c94021804081230ef404886c709fd024651f86bd153d018e39f85f701fa037c06a81a10a1100e60288035000a001c39f835500121c9407685490a62018c04885330e3a3e2402786190071024600385c10009018e00485310a9200141aa873f0e4a16c40c788a1009e16a429940518d1600d6002800706aa0024392805100c6115c324828d012200d42524091800e0144031800508ae05a4145800901a203b413985a108ed018e0288005000e002407680d700c63f2412b8267025e1f9405c4063800a1cfc003805101da035c031800901ba0d540688019027e41048e8893522fa06740cd83450206024405382a080c700240a1830b0196018a06bc007000a039c076826900a2095c06b8009102e003c081c3bd01ff20043e140e781da014400380050e7e00640a1813f01fe039c7c140ff86aa02fe16980be81cf014407680090cf614c2068c67b00a102e60f98332815f0ac425d40518012001400387ad00121a74028800506aa001c39f80090e4a03b47ec825b0ba209b41c38f9d018a03340b3877504060c941d6852f0e3901a634882e707f6290a028c0090d3a001439f8355000e0e5c00c819b033a04fc262872500a202bc076825b00aa096c002873f06aa1c9432b865b07c211c405e80c711a6145a028c725000e006409f80050e7e13141aa80ed04b601540a1805106820e4c1f383970336067432b871d08e2007405882b1130d014632c840e803b087c0874007800a1cfc1aa8009000e00741f18aaf14aa01444b9856f22e218042364051803a00141a48aaf000e0d5400c810700a20afc068405194aa2abc1f1873f06aa00243929171073636ec725860110ce098419186a704fa1d4c2ff86ea803b01a43928005000e007402880ed04ce006439f80b90cd2171a05cc3550cd23972034c01d0d020074002835500d20b0c49a4069800e0074076805104d2095c392800506aa192400c86d9083501460768009000e007405c854900a201a400240b98cf60072028c0050e7e0d5433a8521017e052c02840679116159c513404b8c8e1b8481d401d800e001439f83550012019c00e80ed046e17447ec80c50172012c00c8751070102e61aa853d02d60e5200ec00900ce45c400380050e7e0d5472e8521048600741489035018a030418c876f0ea6039c05c906d0a9902e6002800706aa39741218009017241040a58c0c8173001400383551cba190c20d80b881cf001439f8355000e39741218521003a002481a876f0ea60a4406283770b260952033c007000a1cfc1aa87250032039c3bc85bb138a03b41c98397058639745a9823d00ce0b8c07f87b104d2151c32880d9081202ec4c182fd0ed6189a07fc23d009a002432b827281cf00240dd80e681c300d407040e78032001c002873f06aa03b40268397058639742908657017d014602886728173271c003c0050e7e001c1aa81d6800f0064002873f06aa0024392800701da013405c814f0b8e0b0c08583970cd2083a05cc04d0b761de439f835500121c9409b8b5320a2019c2e8823702ae40841378f8b0c0e177c3d84041914201048d94067829604dc3bc872511c2038484c85430e39001e00c80050e7e0d54392800700ce03b402685c7058619a449a4067800a006400387550e7e0d540048067206a02ce5f7839480cf006400480050e7e0d543928067021604141074067800a1cfc1aa9050806b022404280bd0695001e392800506aa0064059826f00ce1e840a58137017203b412b880b0cda001c05e8d6102de088c01a870a817302cc00c8137000a1cfc1aa87250a821c74334880a8167019c3d0869e80cf00640a580050e7e0d5400487250172019c059874f0e2e134407640b3800a02cc033873f01ce148c4b087170dc245f47b4833910720b542ba824681cf02cc03380050e7e0d54392871d0c8e2582059c69f00cf001403382250172006409b873f06aa1c9407f80b304de0b4c31f85230a8a039c0768203097a001c0b780351122221c44f888311321e1444740ffa29a16fc21a86ce8167006409b80050e7e0d54004872501661c7429280ed04061fd425e40eda11a0012059c00501660062033c72500cd039e10f820303a902e600280190e7e0d5439285410e3a02e432382d312c102e600480b90d39036601280270ca102fe004872520c102e6002872506aa1cfc00c85410e3a02ce00485a48163008c0138532815b143c23840a18e2e0d540048725097a0b7c148408f8a0a11c2021c0bf0c3101063bc86d50466420a01cc0090e4a14c432881db0d3900760048725033e3e7200ccfc9000b00141ab801922660cb200cc0190e7a00141ab83490e4a010c00e85290c0200e41ec81c7008244544028409094101061ab83490e4a05b47c691150aee10241be4039800a006439e801d0c0214a4021835706921c941668039222a) (ReplayFast.packedGroup 6 0x2a61da8034814f0f9c1429183063a0b02050c73f02a61db48c185fd09e1000e3c0873f0daa23842dd80030ed9026e1de831300121d1c36284ae81331afc4304035806a2d643608b24812f00243ce40398c9600e2049c64d03b90246326881a811f149404940838192001203ec5e907d901ee18d91c480ab129c25540518dd62ecc26e84e30e262c8201ac6c5143900ae39185210e8a05a42698511041e008622582b4803b134c3378976800f19ec003874700aa00744a2802a803b001c00e81d500690076003874700aa01f4010801d000e1084219868b0d2601a400c807b00a101f6003874700aa10cc210802108220074003868b0d2619f40348019056a25dc03188ff18761d2203dc2b512ed0086003868b0d26008200cc0190b1d00ae003868b07be034c0154069877a22d202bc5210b2e025a021c2831625003639f83e3001a2952015c007005600d634583de8057001c0158057000e00d4349867c806b001c01580630d160754208874910ca208c8cd83b516821b04591402b83aa00742ab821f0c8200ac01a85570c82087c390804302b900d601a829280cf1dec34b85fb079616f2031c72b0e5214ea02bc69300a100ae5ea80070e8e00ac02ac69308f900ae02a864103aa087c00e80070e42018c39f83e707c61a2c349804b08b610cc2108465056a1c740338a0700d200a45f4805f00560e240d8402b868a0754208800700ae00ac39588fe80d3190410f872105b60f841ff40678ed604a4356406380aa044c32081d5043e0074390873f09721a4c2198421056a1c740318dd722e20d142328747077a01a2031c21f056a190439085571c9623e48b884d680bf0ef42794055800e1d1c349847d043e0754219801d08420ad4349868b068a118c320804b02261c8407d873f0fc61dec0a9871d024e1ab2028c67d0afa23fa027c7170b89012e234865c80870d7c14940418cba163c118403f88ca197201cc35f118d00ae3a48865104600ac3b0853f0d49008601083b9036500ae52b86c1149100860108ab30d922ca2013c46908ca06d433b879680431b043618aac803b001c3ea4019a2e20a2407540078682423400340158e8e0012003c747000e2bd40544007800e0ef40048328800f00241de868b03650016392800506aa001c00e8043002a0d245578a550382006422782cd06de126c39f83e31f96074a00ccaaf038204d41f183490e7e00843ff86e1102e0fd43b7830d09b626743a9822b09da18f40c94015808600140038fcb004e17a41758007004e17a43da801d000a1cfc1aa80090e4a00540528019026605141fc803900f600ac0fa83371fa900e609983550e4a095c03e8099061a26f2015c0a50bd201ec02f815903ea0c5c68591a111d2172c2004019804e001c00a80a5000a17a40218fcb0e7e0d543928377222e44dc0fb82570452030412080f515ae04546cc80390319005600380270f6a001400e83550e4a00ac3248015003201f414580ed0a7a012c4b0402b803a00140038fcb0e7e0d5401580190266051405c828b20a100ae0038005003a0d540048725005604cc0a480408057001400380270bd2010c7e5800906ee00fc2a48050804f001c004802b004e17743d887e5000a0074003802b004e0064099814506aa1c941fc852f0c1d009e00e8681005600243f28005000e007401580270e4a0d54324860e804f0074340802b0086007400280071f961cfc1aa80090e4a013c0098027017a031c4768d470162040440185170b6e1c743338470809f00ac00e8005000e03b41348257003201f4186881723ad01261de89948057001c01581af0092001c2ee801d000a0d543928337028a3f22024c007000a3f2c021802b0bba0bac0d7801d06aa002402780ed00320514024404f86aa0b4c2978302805700ac0128009002603b4139803f8cf60072015c01d000e00141aa87250056192401f90210db6006419a807d0516019a00ac005003a001c39f8355002a04cc29680bf06ed00ae0028355000e00ac00e80090e4a00640998041828a0fe409580ed0cf609ca015c0090292179c86c80830a9200aa00ec0050e7e0d54004801d07c629548b88392803b01040038009003a1ed434e4049a082202a020c007003a17a407680051f96142c00c81330081007600e80ed000a001c7e5873f06aa002439280490ef216ec2e8801902660e5c82889c500aa018c12b87b102ca07bc17e80bb004e013c2b4908e80c7015400e880680ab1a2c024c00900921a72028cfd516b9012600e80ed000a001c7e5873f06aa00243928043003204cc02080c5018e18742e886eb072e41443b685690cae1c72020c25b04d21cfc1aa80090e4a14f402082ac8087182c003404197de028200ec0ed000a001c7e5873f001200741a483e3155e043425c81c10a7a1a7200ec0ed000e001439f801d0ef216ec3da909911c21b542ee876d00d6457c05b401d800e002400280ed003a1a7201cc7250bd2182c7e5873f06aa002401c9137014a379c0fb811504521c741d180f501ee12b447440398bd20bac2a48de7013601240a9842680573f54055401d8c163f2c39f83550e4a2c14134825b0c82087c00e83e10e3a0bdc0158133022a0ce45ae85e90b9900d616785f2800f001439f8009000e00d41a483e3155e3e3488a890714aa479c0e38237027e02e48b84035806a))) (q (q (ReplayFast.packedGroup 6 0x21404487390e3e08a430e87e500360bf47dd867f01221bd48b786b107320e5c06c8076812b1ce404a877f0b4d02563ee8595012300941aa80c7018a008c39c90510c0e43a445d407d86aa02547e4809104ae423200fc8fb0e721a5400880a100fa3f24846825704ce0d54055871f0ca61a0c0488379003e1c743078403081a19344de91d6815701f439c80a106aa3f2426f802d0b56107c7dd87530b71028600886530d2a26ca03ec0ab0e7202842da869500221c7c329807d008a061c8468fc90a6204fc08e837d23a204ac4b0858b102501f6008807c8157028434a80110b8201f603e83b10171028634a801101420eec03e40a18ca6203a04ac355014202541ba8549015341447ec862281430d548468fc9028a04cc8209050812b1d54048c0b3206a293c828407d8d7e1b1c521406f80fa128c0378d3080fb0a9c14e82ab1a7101de2b0838480cf0d7c03b40118d361a64001800900221afc5f340118d36000c00886bf0d3225f2008c0110f52000c34380670d3201f4053888080cf1a64033407d8d320252033c0ab00cd004634c801080c70d741b089bd014a392424184e100f900f601e82b080231a6c04880110006194c05480110122028434380090d7e1044001865316ce2ff461b8c1117c618d428d872f00c6003c32a8079178e0d4449884b710961f84518883706da029408b8e4902be3072031c00300c5028634d86bf0122004400480030ca61a1c61b80a10153005401c800b075d028631a800317fa2d9c3298be31822146c397919b104224c45e383af00f2003a04ac7a900c7194c1d740118d32004403180430123000c34d888080f30d741f190c680ef094c59540638006194c34c869b075d004600886530006235c2ea40578142019a022c45700121e6201cc1690e8a2f5c2d0812d027200bc1bc844b0ae500561af80ac8007005401c8003076a1b1c1de8a328073000c34c83b5017100d620e809109060bd4165845c803b0ed41de8a528023235c0694003802a00e400a8011000601a400e87470d8a01542f084ca80070074329874700221a74001805e803f1d141aa837104ae3f243a882c307023f641cb401d802a00443a3847d002200d4329801f00f201a400e85a102d202542dd89c50212033c05d80e900ee0c040d88ea723b100760b4859709a600ac00e845506be0ad402b83c10089007e01a8681006a02a403c87470022141433e88ff0a36026c031874910ca208c29c841100d2017c2dd873f0daa007c32791c701de02ec262847f09ea3e2a054c723006a01e42f291b280f3004403c405f8d721cda01ac015006a00e6008862e806b004432987470d3a00d422985a102d244a4487894f051600e402f85f903da0ac4039842d08e1017e8468078807311dc0028274806b02a484686530e8e004405480350072017a05fc7c70e9100e634e85ad0b121794214874f21be1c6c21b8039047e0b1c49a80af17e20ac404e80d1019d00d60548034813f027c09c807303a206aa054c0110e8e02a405f800500bf017c3a388ff02fe19f4395851b0e9221944358823108a038c052883a817f004432987470d3a02a42c48143028209d435c823922fa1cda054c747000a01e63a380598d8a0152019c7450b3a05a414385fb0ae1007e3bc84fb22e9004600880330d32002406a80d70bd22f5c01d812d0272086c00f802521be118c174401f8b4205a400f87cf019d007e00f844b121d004634c800901ae01e401980110d0e1a6400480630d7e02a405f85e9014a032c3a48059076a2d445a087c7166901668bd821d0a061d342598f810cee03240fa82e91b4e03ac15a8b2b12a500ce06e80110d32002402c86bf13b6002e00585e10b321322005c00902122f5c45980c301be0adc159830105f61d0c01982450015037e004810900f2037c6f1822d0581016606e80110d0e1a64004806301ce178435f89db0b6212cc20880bf0e92219441183b51682016459a40bf876a02fa053c0a7050a1cfc2f085a303fd029e3bd873f0a0617842d88079098a25e42598629044210742fe80eb014e0e0c1048f8081d7094c19583c3010a3e02073c0090d0e018c06e80110d32023c3a4886510d6208c42280e3811e1ae435f83b516822d4450488b1166a466c10a84110c2e3ffc2738f991691037e3a2800917ae13148ec408f876a1a82008c0df0bce03740658429011e44ac86f801103c1034e2f38079163a16b446e813d0862107c38b871b0a4e06b417783c30506092416085af22c6034a021c4290c12010a06fc00901ba037c89588c10d72038a06fc00901ba1a6406b80438bca10a486f80790b5a16242a5808f02621c5c38d843707860a0c02182c11ff2256a06ec69901a9035e35f89da81ab0024054c6530151034e2d6813d07e1004604785e908521d3c1278011028e056416781fa8023094c12f80110785034634e845108e1032e2328a02819304e44d6409b89e60ee435040998e8e001404c8747000a026a060c2d10a02028c04e8091010a0aa4187822f02a611fc35840bf966a15f45a040b98d7e1b1c55940b1a22a046c1ab87c481371a6445c40358172026c00383b5077a02c401a4049877e012205cc09b0012001c3a3908d0dad02de05d806a81631a6452840ad850625da055c1690b3a01d43bd80a0813702ac846809a81571b1425380070d32) (ReplayFast.packedGroup 6 0x2400a401f80022cc200ec08120f9006600088b8802f000405a4015800225fa009c001013100460008364801f1ecc3c4855b099a24cc8d8400d806e406422c80db1d21002e066902c800f17e41a14003852a1c147da4001800e000447d80048003000c000800b001a1a3c034839e801b23dc1d888ca80171a4c001800111ee0ed434d896a800f001c005867b06aa00240018007043e031c06280bd00463eb4002873f1ffa202c34483970ac6006a005c0030f961a3c003c003000222741d983bb11ee00244654003801e000c0058007001a3f24004804d04b6005417b400b800e000c0058097005a1294022400b8002000c004800b000e1ddc2cf4007800e003e00186830009001e00180050d1e000c0038004801b42340014007800623ec0048001000e002e0248aa3077627aa003c35500121ce403e8fc9026e02a484640038016000c01c87a9001a015402b800b000600e43d480010d16001a006c00b000600e43d4800101f2001e4528a0a8007000c01c81690e8a004c0078721001619ec2d0804f000e004432e904704d60082003c5a10d1619ec0b4865b08b644a400c894e8007000c33d800e8007003c005868f002e001c00180550d1e1a2c02b40038006004c05285e907ce02ba003c013001e005c008800b0d1e00e4345803d004a09ac00390a10039001e00780130016005c001802504d60044003868f00722514345803d006a003400ec39102ce00bc00f8040801b45c46cc800c802f002c007868f0d16014c01e4007801e1a3c00580030d1600f400980cb0081000e007868b0026003c0058003002e00a43228259002219ec347804b007e10bc215846302fe11f401e815500aa009c0d884eb10a225740b482f922e2001a00dc47b1175000e007867b0072003c390800b00061d140b490470b42013c38d8361225200ac2308be90361000e005800f0d1e00f40018040801b05fc01e805509d600742a982911f3a1cdc2ac88ac8007004c0058039001e1a3c021800d0e7e00f40298003007613140198073064a006c00f865c80671cfc26280330a0e0ac411383e7036a08c45f4403388e2101401984b517d20274481403b801a1cfc14890351f3a03343ba876f0c0e00ec15c801a806b05fc04d8071205d000e01c800f0d1e1cfc001800b008200f2003c007101240bc6e180f112a22962001c68f001600f40098003007e1e6c00d801f806a007a02bc6c10079014e005868f08560102021c00b0072003c347803d002616b409080418d82015200ec01d16c100f602d8a1880771d4c13580a3004a0c0425d831b1a15006e15a801a8007000c3908643009e195c0b381a3033a014c0174003884a000c21c801a8073002c23e868f001d00ce32083250cae028c3de402180420faa00ac7210e2e190c00a40258022010200dc02f02ce131481a8394802b1d1415a8555005d004632282590cb9003e0058001114a003c00580011415003e005800111f626ba005c6990d26003c005859b0002006c4e8400b8d26002c0008011004a12fa008c00f00660054005874700020b743438bd7007612744798011022e0834394858721ee256428c8b0a8067002c000889280171a4c2bf800f00021a6c4e880150072000434d800f13a2005416e800b0025003e34c869300021a6c3be869b001e000440a80258d8227c2008cb0717e9003e0198013014e004c01986870d36000401280a511ae016402f80570e5e003c04780bf160d003e34d800f0066009446b80010d362fd400984970d0e017c02b805900ce01e400888410086027c89b812d05d200bc01e841d00c5010e2bd820d043618547ff81530bda0172008c8230e5e2d6c4b4896517ea170c2bd851b0021009600980330d0e1a6c00080430efa016402f80570e5e01ac260808f160e1d2428d886510d643dc41188450246466c4fb84110c2e3ffc27380251f321d2a035cb5b14562fd44a88123042a15ec27391351056208c3e8884103c63ffc0468c17235e121435b8c3280bf127461740598986301a02bc8f3184500ce34980010d36274200dc1690b3a01d4019877b00ad004e000805f00262294345805f00260164361805a8027017c009800114161a2c009805f00361b0c50c405f8d261a6402f8001097e1b0c7e1405f8d321a4c00983ae80b70ed44844059877a3f5a012c3b51689006e3d28ab480271a6c00080130d1e1a5400d40138d1e1a6c0008012803727b45ac401382c21b0c7e24011823204941b4919b00b62162001c42508720ad2000c013000a004c0088003073e00440098001003616c4012818f00b100960088013000200942f08058804b006c00080130022194c265869c803f1adc39b40018026004400f802500be01ac0098011003e0094000801a80d7058c02c405f9ad60032000c05f0b7600044e280b680031cfc2dd80010c0602da000c73f0daa193c3bc876d0b76110c5da860700d60a44113809309aa136c00084c521061ab47c582f30e2e14448d980270f550096009800318d6004400980030d8e1e9200fc003002626a4009801100061afc3f5401b8026004423e401380261ce43bb890c8027007c06280850046004c04387390022194c0508355069202547e4814f00361dfc2cd89390bc63eec828807d072a07d4335861b212d006e04a80230026009484682731f92053c1aa80bd0116)) (q (ReplayFast.packedGroup 5 0xdec0168a5d0a6a157a007c0090022085c0028777001200542cf80390022065c00e87be801b002400a803909d600440c8818b030a0034007801b1c11003e0048011002a00e400287770b3e00740048015007213a427780050e4a210430a85ed0792008c6fe8da100f63854183800f1bde01fc1028d6d006221bc6a9402389d6006e036803707ee1e4c3fe887a801b002400a803909d213bc008800516ae1ddc2cf87251c1638bc6d18dff00da1e4400688410c2a17b41e4807b1c2e0c1c5b18df1001f041c84f81e500490036004801c801715740ad855b1156299c53288270c6a1992003c0050082005400480450b5611bc23584650eee00042cf817316ae000c02185790e4a001c2f683c9001600e40088347022e003430b8da903023492006c8411046006c89a800c80170194023807b0016008c69d8ed71daa38340c8800f0069008e1528d251a860dfc0c0855b136d001e0028041002a002402285ab08de11ac3bb80010b3e05cc00180430af2001c0328009007200441a38613022e210400ec823001a22ac00dc6bf14fd003635f8a8a800f00140208015001201142d5846f08d611943bb80010b3e05cc5ab8003008e001c3658fb507b6003401c806101fe1afc8d38251016229945378a9314fe0f144fc400d80121c9400286cb1f6a01ec001800b1012006c00682a51a4a350c1bf81810cc226ea006d13d1a763b5c76a8e0d1d9a036c0c884cf03fa00743ca800c8037005400482f10689001e02080430af20a0400480150072001400080030eee167c0b9804108d611bc02391f7000e008c005cd2d054a3a42003c009002a001400080030eee167c0b9804108d611bc023800b068a1c9400382f1232e00fc30380270035011e69f8ecf1c360a940234007800a010400a8009008a11bc23584650eee00042cf817316ae000c7c6837106ee1c641ac835b028a001c0378d3f1c36011e0c28010800f005400287770012002c8448007007e3ed42c1831d00a101163478004808700143478043002a0eec4f186bf13c9009e013826706ae0f641a48083002a001439a877700121c944b8911d0382038407281270495010e00480430002298a021c009074e0042020cffd000900fe39a8777088d005634a8004802300444ca803f0d2a00544cc40118d1e004201fc6bf00730004535803f007223ec555403f874e265a01ec00111f900ee00089b0805700ac5b3403980023d6a01ac7910019005e34980168067190c32e402f8d32005a016cb0f0012297a00ac74700230054008402b8e8e00a60008860804f086406081e9008d00960a8814f009a3e32011c2111311008600086d6802b) (ReplayFast.packedGroup 4 0x28001073a002c00180090d2a00e4347800e800300140058001000e002434780f2800f00140058695000d002634d8005801a1b0c00280110dda007400c40058d7e001435b8013003e1b0400d80190012005c13486410f3600543d3401b8d7e006c002400d80060034014401d8012002c010401b8d2600ea00cc00d00561afc00286930031003634a800c8033002c00c40178016006a009c001003a002c1ce8017001222c2008c01300210086009827a803f004c2b5401d80262eaa00dc01314f100660098a58802f004c5544015884a00ca009c0130e8e001400180168023000443b400580420024002400f8d7e2942006c003005d002e1d28003076200040058b1b0d2a2c6435f868f1629002e14c8018800f1a6c01c4005803e00f45ad4003800a343c00288fb000a1a0c020804300020114003800307760e944dc80150d7e26fa001c0050eee00242cf85ab0af20044001818102fa123c00583a714bd002e0048005226a208c42086150bda291c00540038af2002400280030eee1cd400a859f02e616ac2328b5708de44f4008800d1a3a3484691800f022e445400d85ed0e19006e0c4857900121854421882f0036299c5468a810a6a3e8200dcd29022e15e400483670cc2198c695876b1112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27504 : (runProg 6 (evenMask 217) (s27504,get4 s27504 0) p27504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),Z4934,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5799,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2439 127),Z7197,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3959,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5152,Z943,Z943⟩,⟨Z1902,Z6110,Z1902,Z1902⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7382,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4306,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5301,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2064,Z6662,Z2064,Z2064⟩,⟨(R u57 Z2940 57),Z7713,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4736,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨Z2248,Z6960,Z2248,Z2248⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z802,Z5036,Z802,Z802⟩,⟨(R u100 Z1741 100),Z5840,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2493,Z7247,Z2493,Z2493⟩⟩,⟨⟨Z291,Z4042,Z291,Z291⟩,⟨(R u28 Z975 28),Z5180,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1937,Z6186,Z1937,Z1937⟩,⟨Z2735,Z7456,Z2735,Z2735⟩⟩,⟨⟨Z458,Z4407,Z458,Z458⟩,⟨(R u71 Z1169 71),Z5337,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),Z6756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7790,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z579,Z4778,Z579,Z579⟩,⟨(R u28 Z1397 28),Z5496,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u100 Z2277 100),Z7045,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z5069,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),Z5966,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2538 121),Z7284,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4126,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1017 u92 92),Z5220,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),Z6334,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7487,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z481,Z4582,Z481,Z481⟩,⟨Z1224,Z5387,Z1224,Z1224⟩,⟨Z2166,Z6835,Z2166,Z2166⟩,⟨(R u121 Z3058 121),Z7824,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z631,Z4811,Z631,Z631⟩,⟨Z1447,Z5577,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z7081,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z5094,Z903,Z903⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6038,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2632,Z7338,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z4256,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1074,Z5277,Z1074,Z1074⟩,⟨(R u71 Z2022 71),Z6474,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2862 127),Z7660,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z517,Z4683,Z517,Z517⟩,⟨(R u121 Z1277 121),Z5410,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z6923,Z2219,Z2219⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4874,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1590,Z5758,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z7166,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z723 7),Z4949,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5808,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,Z7219,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,Z5158,Z954,Z954⟩,⟨Z1911,Z6126,Z1911,Z1911⟩,⟨(R u116 Z2703 116),Z7389,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4330,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,Z6686,Z2070,Z2070⟩,⟨(R u121 Z2949 121),Z7719,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4748,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1384,Z5475,Z1384,Z1384⟩,⟨Z2255,Z6985,Z2255,Z2255⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z809 u79 79) u96 96),Z5044,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u100 Z1749 100),Z5848,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2501,Z7261,Z2501,Z2501⟩⟩,⟨⟨Z295,Z4062,Z295,Z295⟩,⟨Z982,Z5188,Z982,Z982⟩,⟨Z1954,Z6218,Z1954,Z1954⟩,⟨Z2761,Z7463,Z2761,Z2761⟩⟩,⟨⟨Z462,Z4416,Z462,Z462⟩,⟨(R u71 Z1175 71),Z5370,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2121 121),Z6761,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3020 57),Z7802,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z587,Z4789,Z587,Z587⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5503,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2281,Z7055,Z2281,Z2281⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z5077,Z859,Z859⟩,⟨(R u100 Z1792 100),Z5982,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2547 121),Z7294,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4162,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1051,Z5259,Z1051,Z1051⟩,⟨(R u7 Z1992 7),Z6358,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7508,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z485,Z4614,Z485,Z485⟩,⟨(R Z1232 u96 96),Z5394,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2180,Z6892,Z2180,Z2180⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7833,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u79 79),Z4853,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5717,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z7121,Z2336,Z2336⟩,Z3449⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z908,Z5098,Z908,Z908⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6054,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2643 116),Z7345,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4276,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1079,Z5282,Z1079,Z1079⟩,⟨Z2038,Z6522,Z2038,Z2038⟩,⟨(R u127 Z2869 127),Z7669,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z529,Z4687,Z529,Z529⟩,⟨(R u28 Z1291 28),Z5425,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2228,Z6927,Z2228,Z2228⟩,(R u127 Z3256 127)⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨(R (R Z1600 u79 79) u96 96),Z5768,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u126 Z2394 126),Z7173,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z770 32),Z4964,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨Z2472,Z7227,Z2472,Z2472⟩⟩,⟨⟨Z268,Z4008,Z268,Z268⟩,⟨Z966,Z5163,Z966,Z966⟩,⟨Z1921,Z6146,Z1921,Z1921⟩,⟨(R u116 Z2707 116),Z7418,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4344,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),Z5319,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z6731,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2955 121),Z7729,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4759,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1388 u92 92),Z5482,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z7027,Z2269,Z2269⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z819 1),Z5054,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 Z1753 100),Z5857,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2505,Z7266,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z305 7),Z4086,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z999,Z5204,Z999,Z999⟩,⟨Z1965,Z6274,Z1965,Z1965⟩,⟨(R (R Z2769 u118 118) u125 125),Z7469,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z470,Z4562,Z470,Z470⟩,⟨Z1195,Z5376,Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z6793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7811,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z596 u92 92),Z4795,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5547,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u100 Z2286 100),Z7068,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z887,Z5082,Z887,Z887⟩,⟨(R u100 Z1797 100),Z6002,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2556,Z7300,Z2556,Z2556⟩⟩,⟨⟨Z334,Z4184,Z334,Z334⟩,⟨Z1058,Z5264,Z1058,Z1058⟩,⟨(R u7 Z1997 7),Z6378,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u63 63),Z7584,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z489,Z4658,Z489,Z489⟩,⟨(R u57 Z1242 57),Z5400,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6906,Z2187,Z2187⟩,⟨(R u126 Z3200 126),Z7839,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z651 u79 79),Z4861,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1490,Z5741,Z1490,Z1490⟩,⟨(R Z2345 u125 125),Z7147,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3458⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3875,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z912,Z5113,Z912,Z912⟩,⟨(R u100 Z1866 100),Z6074,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2651,Z7366,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),Z4286,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5289,Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z6606,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2888,Z7684,Z2888,Z2888⟩⟩,⟨⟨Z543,Z4711,Z543,Z543⟩,⟨(R (R Z1336 u92 92) u94 94),Z5455,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2238,Z6934,Z2238,Z2238⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z699 u94 94),Z4905,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5775,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2403,Z7181,Z2403,Z2403⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,Z5023,Z780,Z780⟩,⟨(R Z1736 u36 36),Z5832,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2484,Z7242,Z2484,Z2484⟩⟩,⟨⟨Z287,Z4020,Z287,Z287⟩,⟨Z970,Z5174,Z970,Z970⟩,⟨Z1925,Z6166,Z1925,Z1925⟩,⟨(R u116 (R u100 Z2711 100) 116),Z7439,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨Z450,Z4356,Z450,Z450⟩,⟨(R u71 Z1161 71),Z5324,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6744,Z2083,Z2083⟩,⟨(R u121 Z2962 121),Z7777,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z573,Z4766,Z573,Z573⟩,⟨(R Z1392 u92 92),Z5490,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2273 100),Z7037,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5063,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5869,Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z7274,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4107,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 Z1006 116),Z5212,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1975 u118 118),Z6318,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7479,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z477,Z4574,Z477,Z477⟩,⟨Z1209,Z5383,Z1209,Z1209⟩,⟨(R (R Z2157 u46 46) u58 58),Z6807,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7819,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,Z4807,Z609,Z609⟩,⟨(R u28 Z1409 28),Z5568,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,Z7074,Z2295,Z2295⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5086,Z897,Z897⟩,⟨(R u100 Z1845 100),Z6018,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2596,Z7306,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z338 7),Z4244,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1067,Z5271,Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z6398,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,Z7635,Z2855,Z2855⟩⟩,⟨⟨Z493,Z4678,Z493,Z493⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6912,Z2198,Z2198⟩,⟨(R u127 Z3242 127),Z7850,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z657,Z4866,Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z5750,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z7157,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3493⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3935,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z916,Z5146,Z916,Z916⟩,⟨Z1897,Z6090,Z1897,Z1897⟩,⟨Z2665,Z7377,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z370 71),Z4298,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,Z6626,Z2058,Z2058⟩,⟨(R u116 Z2921 116),Z7704,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z547,Z4716,Z547,Z547⟩,⟨Z1341,Z5461,Z1341,Z1341⟩,⟨Z2242,Z6941,Z2242,Z2242⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z704 u94 94),Z4915,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),Z5783,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2432,Z7191,Z2432,Z2432⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),Z4937,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5800,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2441 127),Z7198,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3976,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z945,Z5153,Z945,Z945⟩,⟨Z1903,Z6114,Z1903,Z1903⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7383,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4308,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u100 Z2067 100),Z6670,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2941 57),Z7714,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z553,Z4744,Z553,Z553⟩,⟨Z1378,Z5469,Z1378,Z1378⟩,⟨Z2249,Z6975,Z2249,Z2249⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z5038,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1743,Z5841,Z1743,Z1743⟩,⟨Z2495,Z7257,Z2495,Z2495⟩⟩,⟨⟨Z292,Z4044,Z292,Z292⟩,⟨Z976,Z5181,Z976,Z976⟩,⟨(R u54 Z1940 54),Z6190,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2745 u61 61),Z7457,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z459,Z4408,Z459,Z459⟩,⟨(R u71 Z1171 71),Z5364,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7793,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z581,Z4781,Z581,Z581⟩,⟨(R u28 Z1398 28),Z5497,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2278,Z7046,Z2278,Z2278⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z5070,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),Z5970,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z7286,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4128,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,Z5224,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6338,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7490,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z482,Z4584,Z482,Z482⟩,⟨(R Z1229 u96 96),Z5388,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2169,Z6864,Z2169,Z2169⟩,⟨(R u121 Z3059 121),Z7826,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,Z4820,Z632,Z632⟩,⟨Z1461,Z5581,Z1461,Z1461⟩,⟨Z2323,Z7103,Z2323,Z2323⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z904,Z5095,Z904,Z904⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6042,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2633,Z7339,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z343 7),Z4258,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1075,Z5279,Z1075,Z1075⟩,⟨(R u71 Z2023 71),Z6478,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2865 127),Z7662,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z518,Z4684,Z518,Z518⟩,⟨(R u121 Z1279 121),Z5412,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6924,Z2222,Z2222⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4883,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),Z5759,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2390 126),Z7167,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),Z4950,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z7220,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3988,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z5159,Z958,Z958⟩,⟨Z1914,Z6134,Z1914,Z1914⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7391,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4332,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5316,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z6690,Z2071,Z2071⟩,⟨(R u121 Z2951 121),Z7723,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4749,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1385,Z5476,Z1385,Z1385⟩,⟨Z2258,Z6988,Z2258,Z2258⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z5045,Z811,Z811⟩,⟨(R u100 Z1750 100),Z5850,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2502,Z7262,Z2502,Z2502⟩⟩,⟨⟨Z296,Z4064,Z296,Z296⟩,⟨(R u28 Z984 28),Z5190,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1955,Z6234,Z1955,Z1955⟩,⟨Z2764,Z7464,Z2764,Z2764⟩⟩,⟨⟨Z464,Z4546,Z464,Z464⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6763,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3021 57),Z7804,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4790,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1402 28),Z5504,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2282 100),Z7056,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5078,Z864,Z864⟩,⟨(R u100 Z1793 100),Z5986,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2548 121),Z7295,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4168,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1053,Z5260,Z1053,Z1053⟩,⟨(R u7 Z1993 7),Z6366,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z7518,Z2825,Z2825⟩⟩,⟨⟨Z486,Z4615,Z486,Z486⟩,⟨(R Z1233 u96 96),Z5395,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2183,Z6897,Z2183,Z2183⟩,⟨(R u116 Z3102 116),Z7834,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R Z647 u79 79),Z4856,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1484,Z5736,Z1484,Z1484⟩,⟨Z2339,Z7140,Z2339,Z2339⟩,Z3451⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3863,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z909,Z5099,Z909,Z909⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6058,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2646 116),Z7346,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4278,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨Z2044,Z6582,Z2044,Z2044⟩,⟨Z2874,Z7672,Z2874,Z2874⟩⟩,⟨⟨Z535,Z4688,Z535,Z535⟩,⟨(R u28 Z1302 28),Z5427,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6928,Z2233,Z2233⟩,(R u127 Z3257 127)⟩,⟨⟨Z685,Z4892,Z685,Z685⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5770,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2396,Z7177,Z2396,Z2396⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z771,Z5015,Z771,Z771⟩,⟨Z1729,Z5824,Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),Z7239,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z269,Z4012,Z269,Z269⟩,⟨Z967,Z5166,Z967,Z967⟩,⟨Z1922,Z6150,Z1922,Z1922⟩,⟨(R u116 (R u100 Z2708 100) 116),Z7419,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4346,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),Z5320,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2075 100),Z6733,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z2956 121),Z7771,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4761,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1389 u92 92),Z5484,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2270 100),Z7028,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z821 1),Z5057,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u100 Z1754 100),Z5858,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2506,Z7267,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z306 7),Z4088,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 Z1000 116),Z5205,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1971 u118 118),Z6278,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7473,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z472,Z4564,Z472,Z472⟩,⟨(R u32 Z1197 32),Z5378,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2131,Z6795,Z2131,Z2131⟩,⟨(R u57 Z3034 57),Z7812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z597 u92 92),Z4796,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5549,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2287,Z7070,Z2287,Z2287⟩,Z3422⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨Z891,Z5083,Z891,Z891⟩,⟨(R u100 Z1799 100),Z6006,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2560,Z7302,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z4196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1060,Z5265,Z1060,Z1060⟩,⟨(R u71 Z2007 71),Z6382,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z7601,Z2852,Z2852⟩⟩,⟨⟨Z490,Z4659,Z490,Z490⟩,⟨(R u57 Z1248 57),Z5401,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z6909,Z2188,Z2188⟩,⟨(R u126 Z3202 126),Z7843,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z652,Z4862,Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z5745,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z7151,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3471⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3881,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z913,Z5138,Z913,Z913⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨Z2652,Z7370,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z4287,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R Z2053 u36 36),Z6610,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7697,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4712,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5458,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2239,Z6937,Z2239,Z2239⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z701 u94 94),Z4906,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5776,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2408,Z7183,Z2408,Z2408⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3692,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z795,Z5025,Z795,Z795⟩,⟨(R Z1738 u36 36),Z5833,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2487,Z7243,Z2487,Z2487⟩⟩,⟨⟨Z288,Z4022,Z288,Z288⟩,⟨Z971,Z5175,Z971,Z971⟩,⟨Z1928,Z6174,Z1928,Z1928⟩,⟨(R u116 (R u100 Z2712 100) 116),Z7440,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨Z452,Z4358,Z452,Z452⟩,⟨(R u71 Z1163 71),Z5325,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z7778,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z574,Z4773,Z574,Z574⟩,⟨Z1393,Z5492,Z1393,Z1393⟩,⟨Z2274,Z7038,Z2274,Z2274⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5064,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5954,Z1758,Z1758⟩,⟨(R u57 Z2521 57),Z7278,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4111,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1008,Z5216,Z1008,Z1008⟩,⟨(R Z1976 u118 118),Z6322,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7480,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z478,Z4575,Z478,Z478⟩,⟨Z1212,Z5384,Z1212,Z1212⟩,⟨(R (R Z2159 u46 46) u58 58),Z6813,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7820,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z620,Z4808,Z620,Z620⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5573,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2310,Z7077,Z2310,Z2310⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3837,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z5091,Z899,Z899⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6026,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2602 116),Z7332,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4246,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1070,Z5273,Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z6414,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2856 127),Z7636,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z503,Z4679,Z503,Z503⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6917,Z2207,Z2207⟩,(R u127 Z3243 127)⟩,⟨⟨Z663,Z4869,Z663,Z663⟩,⟨Z1553,Z5754,Z1553,Z1553⟩,⟨(R u126 Z2382 126),Z7162,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩⟩,⟨⟨⟨Z188,Z3939,Z188,Z188⟩,⟨Z926,Z5148,Z926,Z926⟩,⟨Z1898,Z6098,Z1898,Z1898⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7378,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z386,Z4299,Z386,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),Z5298,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2059,Z6638,Z2059,Z2059⟩,⟨(R u116 Z2922 116),Z7706,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z548,Z4722,Z548,Z548⟩,⟨(R u28 Z1346 28),Z5462,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2243,Z6942,Z2243,Z2243⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z707 7),Z4919,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5784,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2433 127),Z7193,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z4946,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5804,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2444 127),Z7199,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3978,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z948,Z5154,Z948,Z948⟩,⟨Z1905,Z6118,Z1905,Z1905⟩,⟨(R u116 Z2701 116),Z7384,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4316,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),Z5307,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2068 100),Z6674,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2947 57),Z7715,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4745,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1379,Z5471,Z1379,Z1379⟩,⟨Z2252,Z6976,Z2252,Z2252⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z5039,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1744,Z5845,Z1744,Z1744⟩,⟨Z2497,Z7258,Z2497,Z2497⟩⟩,⟨⟨Z293,Z4058,Z293,Z293⟩,⟨(R u28 Z978 28),Z5185,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1951,Z6198,Z1951,Z1951⟩,⟨Z2757,Z7458,Z2757,Z2757⟩⟩,⟨⟨Z460,Z4411,Z460,Z460⟩,⟨(R u71 Z1172 71),Z5367,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7798,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z583,Z4782,Z583,Z583⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5499,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u100 Z2279 100),Z7048,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z5071,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),Z5974,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2542 121),Z7287,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4130,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1032,Z5229,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z6350,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7496,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z483,Z4594,Z483,Z483⟩,⟨(R Z1230 u96 96),Z5391,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z7829,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z635,Z4849,Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z5582,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z7119,Z2332,Z2332⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z5096,Z905,Z905⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6046,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2634 u52 52),Z7340,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4270,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,Z5280,Z1076,Z1076⟩,⟨Z2024,Z6514,Z2024,Z2024⟩,⟨(R u127 Z2866 127),Z7666,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z519,Z4685,Z519,Z519⟩,⟨(R u121 Z1280 121),Z5413,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6925,Z2224,Z2224⟩,(R u127 Z3254 127)⟩,⟨⟨Z679,Z4886,Z679,Z679⟩,⟨(R u127 Z1594 127),Z5764,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2391 126),Z7169,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z4960,Z758,Z758⟩,⟨(R u65 Z1704 65),Z5811,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z7222,Z2461,Z2461⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨Z961,Z5160,Z961,Z961⟩,⟨Z1919,Z6138,Z1919,Z1919⟩,⟨(R u116 Z2705 116),Z7392,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4340,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5317,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z6698,Z2072,Z2072⟩,⟨(R u121 Z2952 121),Z7726,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z561,Z4752,Z561,Z561⟩,⟨Z1386,Z5477,Z1386,Z1386⟩,⟨Z2261,Z7017,Z2261,Z2261⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z5051,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),Z5854,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2503,Z7264,Z2503,Z2503⟩⟩,⟨⟨Z298,Z4082,Z298,Z298⟩,⟨(R u28 Z987 28),Z5197,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,Z6238,Z1957,Z1957⟩,⟨(R (R Z2766 u118 118) u125 125),Z7465,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z467,Z4554,Z467,Z467⟩,⟨Z1186,Z5373,Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6788,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3022 57),Z7808,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z594,Z4791,Z594,Z594⟩,⟨(R u28 Z1403 28),Z5506,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 Z2283 100),Z7059,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z879,Z5079,Z879,Z879⟩,⟨(R u100 Z1794 100),Z5994,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2550 121),Z7296,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4179,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,Z5261,Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z7573,Z2826,Z2826⟩⟩,⟨⟨Z487,Z4644,Z487,Z487⟩,⟨(R Z1234 u96 96),Z5397,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2185,Z6901,Z2185,Z2185⟩,⟨Z3103,Z7836,Z3103,Z3103⟩⟩,⟨⟨(R Z649 u79 79),Z4857,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1485,Z5739,Z1485,Z1485⟩,⟨(R Z2342 u125 125),Z7141,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3452⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3866,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z910,Z5100,Z910,Z910⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6066,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2648 116),Z7348,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4280,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u54 Z1086 54),Z5286,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2046,Z6586,Z2046,Z2046⟩,⟨Z2878,Z7674,Z2878,Z2878⟩⟩,⟨⟨(R Z540 u79 79),Z4702,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5429,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,Z6929,Z2236,Z2236⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z689,Z4899,Z689,Z689⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5771,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2401,Z7179,Z2401,Z2401⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z774 32),Z5017,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1734 u36 36),Z5825,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7240,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z4014,Z270,Z270⟩,⟨Z968,Z5169,Z968,Z968⟩,⟨Z1923,Z6154,Z1923,Z1923⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7436,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4348,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),Z5321,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z6739,Z2076,Z2076⟩,⟨(R u121 Z2957 121),Z7772,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4762,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1390 u92 92),Z5486,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,Z7030,Z2271,Z2271⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z5058,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z5860,Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z7272,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4098,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1002,Z5206,Z1002,Z1002⟩,⟨(R Z1973 u118 118),Z6294,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2771 u125 125),Z7474,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z473,Z4566,Z473,Z473⟩,⟨(R u32 Z1200 32),Z5379,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2145,Z6801,Z2145,Z2145⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7814,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z598 u92 92),Z4797,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5555,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u100 Z2288 100),Z7071,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3424⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨Z892,Z5084,Z892,Z892⟩,⟨Z1805,Z6010,Z1805,Z1805⟩,⟨(R u54 Z2579 54),Z7303,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z336 7),Z4232,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1062,Z5266,Z1062,Z1062⟩,⟨(R u71 Z2012 71),Z6386,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2853 127),Z7607,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z491,Z4662,Z491,Z491⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6910,Z2194,Z2194⟩,⟨(R u126 Z3205 126),Z7845,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,Z4864,Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z5747,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7153,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3472⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,⟨Z914,Z5142,Z914,Z914⟩,⟨Z1879,Z6082,Z1879,Z1879⟩,⟨Z2656,Z7372,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),Z4290,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5294,Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z6614,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z2911 116),Z7698,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z545 u79 79),Z4714,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1339 u94 94),Z5459,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2240,Z6938,Z2240,Z2240⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R Z702 u94 94),Z4912,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨Z2429,Z7187,Z2429,Z2429⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z797,Z5026,Z797,Z797⟩,⟨(R u100 Z1739 100),Z5835,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2489,Z7244,Z2489,Z2489⟩⟩,⟨⟨Z289,Z4028,Z289,Z289⟩,⟨(R u28 Z972 28),Z5176,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨(R u116 Z2714 116),Z7441,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z453,Z4362,Z453,Z453⟩,⟨(R u71 Z1165 71),Z5334,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7781,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z576,Z4774,Z576,Z576⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5494,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2275,Z7042,Z2275,Z2275⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5065,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5958,Z1763,Z1763⟩,⟨(R u57 Z2522 57),Z7279,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4114,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 Z1009 116),Z5218,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1977,Z6326,Z1977,Z1977⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7482,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z479,Z4578,Z479,Z479⟩,⟨Z1220,Z5385,Z1220,Z1220⟩,⟨(R (R Z2161 u46 46) u58 58),Z6814,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7822,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z621,Z4809,Z621,Z621⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5574,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7078,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z901,Z5092,Z901,Z901⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6030,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2611 u118 118),Z7334,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4248,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1072,Z5274,Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z6434,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2859 127),Z7639,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z514,Z4680,Z514,Z514⟩,⟨(R u121 Z1274 121),Z5408,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2208,Z6919,Z2208,Z2208⟩,(R u127 Z3244 127)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4870,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1554 32),Z5755,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2384 126),Z7163,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,Z5150,Z938,Z938⟩,⟨Z1899,Z6102,Z1899,Z1899⟩,⟨(R u116 Z2696 116),Z7379,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z387,Z4302,Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z5299,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u100 Z2061 100),Z6654,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u116 Z2923 116),Z7708,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u28 Z549 28),Z4724,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1347 28),Z5464,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2245,Z6945,Z2245,Z2245⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z710 7),Z4926,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2435 127),Z7194,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4948,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5805,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u79 79),Z7201,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3984,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,Z5155,Z952,Z952⟩,⟨Z1909,Z6122,Z1909,Z1909⟩,⟨(R u116 (R u100 Z2702 100) 116),Z7388,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),Z5308,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2069 100),Z6678,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7717,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u28 Z556 28),Z4747,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1381,Z5474,Z1381,Z1381⟩,⟨Z2254,Z6978,Z2254,Z2254⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z5043,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1746,Z5847,Z1746,Z1746⟩,⟨Z2500,Z7260,Z2500,Z2500⟩⟩,⟨⟨Z294,Z4060,Z294,Z294⟩,⟨(R u28 Z981 28),Z5187,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1952,Z6202,Z1952,Z1952⟩,⟨Z2758,Z7462,Z2758,Z2758⟩⟩,⟨⟨Z461,Z4414,Z461,Z461⟩,⟨(R u71 Z1174 71),Z5369,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),Z6760,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7799,Z3018,Z3018⟩⟩,⟨⟨Z585,Z4784,Z585,Z585⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5501,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2280,Z7049,Z2280,Z2280⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z5073,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),Z5978,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2544 121),Z7291,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4132,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1050,Z5232,Z1050,Z1050⟩,⟨(R u7 Z1990 7),Z6354,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7497,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z484,Z4596,Z484,Z484⟩,⟨Z1231,Z5393,Z1231,Z1231⟩,⟨Z2175,Z6889,Z2175,Z2175⟩,⟨Z3071,Z7831,Z3071,Z3071⟩⟩,⟨⟨Z644,Z4852,Z644,Z644⟩,⟨(R (R Z1471 u30 30) u61 61),Z5584,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,Z7120,Z2334,Z2334⟩,Z3447⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z907,Z5097,Z907,Z907⟩,⟨(R u100 Z1859 100),Z6050,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2642 116),Z7342,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4274,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1077,Z5281,Z1077,Z1077⟩,⟨Z2030,Z6518,Z2030,Z2030⟩,⟨(R u127 Z2868 127),Z7668,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z522,Z4686,Z522,Z522⟩,⟨Z1288,Z5415,Z1288,Z1288⟩,⟨Z2226,Z6926,Z2226,Z2226⟩,(R u127 Z3255 127)⟩,⟨⟨Z680,Z4887,Z680,Z680⟩,⟨(R u127 Z1597 127),Z5766,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2393 126),Z7171,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z768 32),Z4962,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1706,Z5812,Z1706,Z1706⟩,⟨Z2463,Z7223,Z2463,Z2463⟩⟩,⟨⟨Z267,Z3996,Z267,Z267⟩,⟨Z964,Z5162,Z964,Z964⟩,⟨Z1920,Z6142,Z1920,Z1920⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7394,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4342,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5318,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2073 100),Z6715,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2953 121),Z7727,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4753,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1387,Z5479,Z1387,Z1387⟩,⟨(R Z2268 u36 36),Z7021,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),Z5855,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2504,Z7265,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z302 7),Z4084,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z997,Z5202,Z997,Z997⟩,⟨Z1959,Z6246,Z1959,Z1959⟩,⟨(R (R Z2767 u118 118) u125 125),Z7467,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z469,Z4556,Z469,Z469⟩,⟨(R u32 Z1193 32),Z5375,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),Z6789,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7809,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4793,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1404 28),Z5545,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2285 100),Z7064,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z885,Z5081,Z885,Z885⟩,⟨(R u100 Z1796 100),Z5998,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2551 121),Z7298,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4182,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1056,Z5262,Z1056,Z1056⟩,⟨(R u7 Z1996 7),Z6374,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2849 u63 63),Z7583,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z488,Z4650,Z488,Z488⟩,⟨Z1235,Z5399,Z1235,Z1235⟩,⟨Z2186,Z6902,Z2186,Z2186⟩,⟨(R Z3120 u92 92),Z7837,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z650,Z4859,Z650,Z650⟩,⟨Z1487,Z5740,Z1487,Z1487⟩,⟨(R Z2344 u125 125),Z7144,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3454⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z911,Z5109,Z911,Z911⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6070,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2649 116),Z7349,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4282,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,Z5288,Z1088,Z1088⟩,⟨Z2050,Z6602,Z2050,Z2050⟩,⟨(R u54 Z2881 54),Z7678,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R Z541 u79 79),Z4710,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1322,Z5454,Z1322,Z1322⟩,⟨Z2237,Z6931,Z2237,Z2237⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z696,Z4901,Z696,Z696⟩,⟨(R u32 Z1614 32),Z5772,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2402,Z7180,Z2402,Z2402⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z777 32),Z5019,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1735 u36 36),Z5826,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7241,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z271,Z4018,Z271,Z271⟩,⟨Z969,Z5170,Z969,Z969⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨(R u116 Z2710 116),Z7437,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z440,Z4354,Z440,Z440⟩,⟨(R u71 Z1158 71),Z5323,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2080,Z6743,Z2080,Z2080⟩,⟨(R u121 Z2961 121),Z7775,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z568,Z4765,Z568,Z568⟩,⟨(R Z1391 u92 92),Z5488,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z7033,Z2272,Z2272⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z5062,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5866,Z1756,Z1756⟩,⟨(R u57 Z2512 57),Z7273,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4106,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 Z1003 116),Z5211,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1974 u118 118),Z6302,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7478,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z476,Z4567,Z476,Z476⟩,⟨(R u32 Z1202 32),Z5380,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2151,Z6802,Z2151,Z2151⟩,⟨(R u121 Z3047 121),Z7818,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,Z4804,Z599,Z599⟩,⟨(R u28 Z1408 28),Z5566,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2291,Z7073,Z2291,Z2291⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z5085,Z895,Z895⟩,⟨Z1817,Z6014,Z1817,Z1817⟩,⟨(R u116 Z2590 116),Z7304,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4242,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1064,Z5268,Z1064,Z1064⟩,⟨(R u71 Z2013 71),Z6390,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2854,Z7613,Z2854,Z2854⟩⟩,⟨⟨Z492,Z4666,Z492,Z492⟩,⟨(R u121 Z1268 121),Z5404,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7847,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z654,Z4865,Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z5748,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z7154,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3911,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z915,Z5145,Z915,Z915⟩,⟨Z1894,Z6086,Z1894,Z1894⟩,⟨Z2657,Z7376,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z4292,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨(R u100 Z2057 100),Z6618,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2914,Z7700,Z2914,Z2914⟩⟩,⟨⟨Z546,Z4715,Z546,Z546⟩,⟨(R (R Z1340 u92 92) u94 94),Z5460,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2241,Z6940,Z2241,Z2241⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z703 u94 94),Z4914,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2430 127),Z7190,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,Z5027,Z799,Z799⟩,⟨(R u100 Z1740 100),Z5839,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2490,Z7245,Z2490,Z2490⟩⟩,⟨⟨Z290,Z4036,Z290,Z290⟩,⟨Z973,Z5179,Z973,Z973⟩,⟨(R u54 Z1936 54),Z6182,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2719,Z7443,Z2719,Z2719⟩⟩,⟨⟨Z456,Z4364,Z456,Z456⟩,⟨(R u71 Z1167 71),Z5336,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7783,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z577,Z4775,Z577,Z577⟩,⟨(R u28 Z1396 28),Z5495,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u100 Z2276 100),Z7044,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5067,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z7283,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 Z1015 116),Z5219,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1981 7),Z6330,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7485,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z480,Z4579,Z480,Z480⟩,⟨Z1221,Z5386,Z1221,Z1221⟩,⟨(R (R Z2162 u46 46) u58 58),Z6834,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7823,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z625,Z4810,Z625,Z625⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5575,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7079,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z5093,Z902,Z902⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6034,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2613,Z7336,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4254,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1073,Z5275,Z1073,Z1073⟩,⟨(R u71 Z2021 71),Z6462,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2860 127),Z7656,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z515,Z4682,Z515,Z515⟩,⟨(R u121 Z1276 121),Z5409,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6920,Z2212,Z2212⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4873,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),Z5757,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2386 126),Z7164,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3951,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,Z5151,Z942,Z942⟩,⟨Z1900,Z6106,Z1900,Z1900⟩,⟨(R u116 Z2697 116),Z7380,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4303,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5300,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2062 100),Z6658,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2928 u118 118),Z7711,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z551,Z4733,Z551,Z551⟩,⟨(R u28 Z1349 28),Z5466,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2246,Z6955,Z2246,Z2246⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z713 7),Z4931,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z7195,Z2438,Z2438⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27504 ok27504)
