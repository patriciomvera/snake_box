import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s18152 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870487116922908) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 8634112166567665778764) (lf 102816082665643) (lf 102816082665643)) (lf 14698569875) (lf 3408183)) (node (node (lf 80999653353768227677749252) (lf 125357748158536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 5534689829625983565832) (lf 12550824099) (lf 12550824099)) (lf 15504023779) (lf 3187075)) (node (node (lf 10537312403) (lf 8633995055385167888428) (lf 10537312403) (lf 10537312403)) (node (lf 15235375299) (lf 7674737328758622568468) (lf 15235375299) (lf 15235375299)) (lf 7315693645) (lf 94567060602924)) (node (node (lf 720662262378037388) (lf 1053944574903140410) (lf 720662262378037388) (lf 720662262378037388)) (lf 129207314784459) (lf 16577716415) (lf 1026937272601968724))) (node (node (node (lf 1204363) (lf 11543248940) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307602444) (lf 1026937270790029396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12618104422856248672278) (lf 3342663)) (node (node (lf 1433745) (lf 128657088397396) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 828750301493461000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 125909249589412) (lf 819740903416971292)) (node (node (lf 12282224791) (lf 1026915280557473836) (lf 12282224791) (lf 12282224791)) (node (lf 125908377215173) (lf 936849887898239002) (lf 125908377215173) (lf 125908377215173)) (lf 13577312605488510795824) (lf 954865384644313146)) (node (node (lf 14966579355) (lf 117655797940288) (lf 14966579355) (lf 14966579355)) (lf 114912724033677) (lf 3293449) (lf 125353386082400))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 8634103167064992415834) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3391835)) (node (node (lf 5435957261) (lf 983136) (lf 5435957261) (lf 5435957261)) (node (lf 4094124077) (lf 7305766411889671651336) (lf 4094124077) (lf 4094124077)) (lf 9076870067985174806694) (lf 11543830572)) (node (node (lf 1515681) (lf 954863184077553718) (lf 1515681) (lf 1515681)) (node (lf 98531217785703672605851654) (lf 8781587015776552484896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 135255098540210) (lf 126452897726528)) (node (node (lf 11476967587) (lf 918844283200045128) (lf 11476967587) (lf 11476967587)) (lf 16040845519) (lf 3277077) (lf 10469507100))) (node (node (node (lf 9740205138888510980100) (lf 12483166266) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 125352379547748) (lf 62126769446957) (lf 62126769446957)) (lf 6241755165) (lf 3457387)) (node (node (lf 10403094675) (lf 837764092986343468) (lf 10403094675) (lf 10403094675)) (node (lf 1441187619047702576) (lf 828750301761896460) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 109412288176133265261412394) (lf 15704612970)) (node (node (lf 8043492070650799079562) (lf 1053942375879884854) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899512329) (lf 8191291214212866113584) (lf 4899512329) (lf 4899512329)) (lf 206716307161204) (lf 1035937874786959432)) (node (node (lf 1026915284114751620) (lf 8043735291414593568844) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114912791167120) (lf 3162407) (lf 85769960554524)))) (node (node (node (node (lf 155659) (lf 1026906483659112476) (lf 155659) (lf 155659)) (node (lf 129205167055019) (lf 1053954471044661324) (lf 129205167055019) (lf 129205167055019)) (lf 12544308438262509879364) (lf 3506491)) (node (node (lf 112710479093893) (lf 13422755912) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349489316) (lf 7305577260705321746440) (lf 12349489316) (lf 12349489316)) (lf 15772475619) (lf 3416479)) (node (node (lf 14295474325) (lf 954857686519414828) (lf 14295474325) (lf 14295474325)) (node (lf 55531042021443) (lf 7305631311597431685142) (lf 55531042021443) (lf 55531042021443)) (lf 62129856929895) (lf 900819990092513334)) (node (node (lf 2214846491) (lf 1053952271081603136) (lf 2214846491) (lf 2214846491)) (lf 8043708269824413548682) (lf 3195139) (lf 116557293224020))) (node (node (node (lf 1597587) (lf 117659287601196) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 116556286525524) (lf 97318390243469) (lf 97318390243469)) (lf 9076798001593970114710) (lf 3391821)) (node (node (lf 1695883) (lf 14362214486) (lf 1695883) (lf 1695883)) (node (lf 1531963) (lf 7674584199774221926408) (lf 1531963) (lf 1531963)) (lf 7449927719) (lf 954848891969896476)) (node (node (lf 12416376981) (lf 1035922480349102124) (lf 12416376981) (lf 12416376981)) (node (lf 125907840311429) (lf 7305658338692754096160) (lf 125907840311429) (lf 125907840311429)) (lf 974947) (lf 1053944576715079738)) (node (node (lf 1318945) (lf 8053850176) (lf 1318945) (lf 1318945)) (lf 112713499443340) (lf 3244301) (lf 9329049696))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 1053962167626055770) (lf 12819243183) (lf 12819243183)) (lf 122060489179290) (lf 3318163)) (node (node (lf 3288604689) (lf 15301804132) (lf 3288604689) (lf 3288604689)) (node (lf 4094009373) (lf 7453376393276635529224) (lf 4094009373) (lf 4094009373)) (lf 8121098343) (lf 12483387450)) (node (node (lf 50031738724379) (lf 8486466144289054965814) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023060679) (lf 7674737338654227218470) (lf 127008023060679) (lf 127008023060679)) (lf 8121147495) (lf 9060614208)) (node (node (lf 12013854883) (lf 1053952271081799752) (lf 12013854883) (lf 12013854883)) (lf 62127843434569) (lf 3277079) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 14227767360) (lf 1138699) (lf 1138699)) (node (lf 11879694508) (lf 891787500862357512) (lf 11879694508) (lf 11879694508)) (lf 53332690001999) (lf 3482023)) (node (node (lf 14161207443) (lf 837764096744439852) (lf 14161207443) (lf 14161207443)) (node (lf 1441187618913386528) (lf 828755799320117260) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 130857656139978) (lf 1138808)) (node (node (lf 1286173) (lf 1026922976333267002) (lf 1286173) (lf 1286173)) (node (lf 13490512009) (lf 891820490707484740) (lf 13490512009) (lf 13490512009)) (lf 1007725) (lf 954875280517398604)) (node (node (lf 10846928735012479320070) (lf 963882478497087564) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 6107603027) (lf 3162411) (lf 8043699236229295472668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486529180390187106332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 981901273442500692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14295916741) (lf 3408193)) (node (node (lf 7527046280383705464964) (lf 126457528238156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 6493929528659879837704) (lf 1499191) (lf 1499191)) (lf 15772442787) (lf 3539325)) (node (node (lf 14295474325) (lf 963864886311043116) (lf 14295474325) (lf 14295474325)) (node (lf 112713432342723) (lf 882806692101259286) (lf 112713432342723) (lf 112713432342723)) (lf 131407411994831) (lf 981884783385329718)) (node (node (lf 4228112411) (lf 112158239719488) (lf 4228112411) (lf 4228112411)) (lf 8634058124478159274122) (lf 3318163) (lf 117656804786262))) (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 1026938370301657174) (lf 95119165653132) (lf 95119165653132)) (lf 1745097) (lf 3375445)) (node (node (lf 1433759) (lf 126458467762266) (lf 1433759) (lf 1433759)) (node (lf 94905178115550791936065562) (lf 7305676339897124077576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 127008828350631) (lf 85770967449628)) (node (node (lf 1319063) (lf 837769593765707830) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 8191147090228696973344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811091) (lf 112159514787904)) (node (node (lf 10625612834976808796176) (lf 125352379449408) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 6375989323) (lf 3211535) (lf 125351842578443))) (node (node (node (lf 188423) (lf 12214796342) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 126451891093600) (lf 16040452267) (lf 16040452267)) (lf 6241869909) (lf 3490145)) (node (node (lf 11879456909) (lf 15704391786) (lf 11879456909) (lf 11879456909)) (node (lf 35738356211759) (lf 7674755336560062316552) (lf 35738356211759) (lf 35738356211759)) (lf 7584129097) (lf 13691314252)) (node (node (lf 102815008792731) (lf 8412697182392592056374) (lf 102815008792731) (lf 102815008792731)) (node (lf 8486466157489704943750) (lf 7453277332776530870314) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986798647) (lf 918844284206678088)) (node (node (lf 1351717) (lf 8634103157169387765832) (lf 1351717) (lf 1351717)) (lf 62128917192777) (lf 3195163) (lf 774704902110019612))) (node (node (node (lf 614411) (lf 15301640256) (lf 614411) (lf 614411)) (node (lf 11879678096) (lf 855780694075883568) (lf 11879678096) (lf 11879678096)) (lf 1004422578034032798) (lf 3252619)) (node (node (lf 1220629) (lf 94565516705836) (lf 1220629) (lf 1220629)) (node (lf 13356277955) (lf 936849886958714892) (lf 13356277955) (lf 13356277955)) (lf 1071985919098699946) (lf 900814492802809900)) (node (node (lf 15944730714125) (lf 954865383637680186) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829174317131) (lf 936859785516154954) (lf 58829174317131) (lf 58829174317131)) (lf 14020074998952721350716) (lf 1026932874555457612)) (node (node (lf 819750800901554310) (lf 981896877006602316) (lf 819750800901554310) (lf 819750800901554310)) (lf 14430150867) (lf 3375405) (lf 918820093944234012)))) (node (node (node (node (lf 1597573) (lf 1053928082765594652) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 1026937269984690260) (lf 59926672416781) (lf 59926672416781)) (lf 1761367) (lf 3547567)) (node (node (lf 81605370723245044590002182) (lf 117661971955796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 7674521149379438624776) (lf 105015642742935) (lf 105015642742935)) (lf 125909316706469) (lf 9060483083)) (node (node (lf 10256777031044682629126) (lf 94565516967980) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 125908377182403) (lf 7010483408616565243930) (lf 125908377182403) (lf 125908377182403)) (lf 16040911023) (lf 100064618807350)) (node (node (lf 10805829787) (lf 116555749425216) (lf 10805829787) (lf 10805829787)) (lf 100344827939109294114947084) (lf 3178761) (lf 1053962168632688730))) (node (node (node (lf 2483200005) (lf 102266795671606) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 1053962166686449754) (lf 3288719399) (lf 3288719399)) (lf 104576584825608357357961290) (lf 3490133)) (node (node (lf 1187857) (lf 15301640288) (lf 1187857) (lf 1187857)) (node (lf 104466155454618) (lf 8191147077034557440008) (lf 104466155454618) (lf 104466155454618)) (lf 1108016365720846502) (lf 85770967580700)) (node (node (lf 1319061) (lf 900819988549009462) (lf 1319061) (lf 1319061)) (node (lf 47833655337027) (lf 936849888300892192) (lf 47833655337027) (lf 47833655337027)) (lf 2023603) (lf 119855827861568)) (node (node (lf 88521290514576) (lf 7822338331533634011208) (lf 88521290514576) (lf 88521290514576)) (lf 14027448523) (lf 3326223) (lf 128652189499498))) (node (node (node (lf 1237127) (lf 119859250413626) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 1035953266137808996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6510321741) (lf 3457381)) (node (node (lf 14027202705) (lf 7822239236948668891180) (lf 14027202705) (lf 14027202705)) (node (lf 12819325087) (lf 6272586616372495335436) (lf 12819325087) (lf 12819325087)) (lf 59930565173291) (lf 15301927012)) (node (node (lf 120409073885339) (lf 8634103147273783115830) (lf 120409073885339) (lf 120409073885339)) (node (lf 5436416071) (lf 936849889374634032) (lf 5436416071) (lf 5436416071)) (lf 2023607) (lf 981894678989979720)) (node (node (lf 11611185285) (lf 1035937873511891016) (lf 11611185285) (lf 11611185285)) (lf 114912724066449) (lf 3391773) (lf 837755296893321244))) (node (node (node (lf 1663115) (lf 983104) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 5534653800828964536328) (lf 1466531) (lf 1466531)) (lf 1585320401323032608) (lf 3449251)) (node (node (lf 1243039678052057092) (lf 900814490990870572) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 13624729795) (lf 828750302298767380) (lf 13624729795) (lf 13624729795)) (lf 7315742765) (lf 94567060471852)) (node (node (lf 33537319477269) (lf 102262098362426) (lf 33537319477269) (lf 33537319477269)) (node (lf 120410416455883) (lf 7674737355146901635140) (lf 120410416455883) (lf 120410416455883)) (lf 1958111) (lf 981901276059746388)) (node (node (lf 58827831877675) (lf 8486529206778466173004) (lf 58827831877675) (lf 58827831877675)) (lf 14698602707) (lf 3522861) (lf 8486457122796149047324))))) (node (node (node (node (node (lf 155653) (lf 8412697168098940895260) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 1035940071998275660) (lf 129204361732267) (lf 129204361732267)) (lf 8043744303020015894674) (lf 3359035)) (node (node (lf 81000833945388945089052676) (lf 126457259802696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 5682263782215928414216) (lf 12550824083) (lf 12550824083)) (lf 15772459235) (lf 3219847)) (node (node (lf 117108525670547) (lf 918828889500385324) (lf 117108525670547) (lf 117108525670547)) (node (lf 8338874188302428700867) (lf 828747003898052630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315693613) (lf 94567329038380)) (node (node (lf 87971467575444) (lf 1053944575440011322) (lf 87971467575444) (lf 87971467575444)) (lf 120410416439491) (lf 16040845503) (lf 1035944471588290644))) (node (node (node (lf 1335435) (lf 109962706092076) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 1026937271326900308) (lf 97318390292645) (lf 97318390292645)) (lf 14430134423) (lf 3162443)) (node (node (lf 1695889) (lf 14227996756) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 7305631303900850290696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15369535652) (lf 837755301926486044)) (node (node (lf 14429905047) (lf 1026915281094344748) (lf 14429905047) (lf 14429905047)) (node (lf 125907571875973) (lf 7453340374375221149722) (lf 125907571875973) (lf 125907571875973)) (lf 958563) (lf 963872583899070522)) (node (node (lf 12819095703) (lf 119854284357696) (lf 12819095703) (lf 12819095703)) (lf 114362968260804) (lf 3326217) (lf 125353654517856))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1026940569324912730) (lf 7449468967) (lf 7449468967)) (lf 120410684874907) (lf 3440987)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (node (lf 4094124061) (lf 7674701293364533772296) (lf 4094124061) (lf 4094124061)) (lf 7584145509) (lf 11543863340)) (node (node (lf 1515657) (lf 8043744286519220420662) (lf 1515657) (lf 1515657)) (node (lf 98531217821735768159698950) (lf 7674737337554715590692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 991349) (lf 126453166161984)) (node (node (lf 12013838499) (lf 954873078608461896) (lf 12013838499) (lf 12013838499)) (lf 8781650092566125297862) (lf 3162391) (lf 109961632350236))) (node (node (node (lf 13490004101) (lf 12483231802) (lf 13490004101) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 1053968764158951526) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1826911) (lf 3285391)) (node (node (lf 14161191059) (lf 7379535393577343860780) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047702560) (lf 7010483400919983849484) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 109412288167125515646877738) (lf 1106032)) (node (node (lf 8043618172539944263818) (lf 100063612108854) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5436416009) (lf 882809992917844030) (lf 5436416009) (lf 5436416009)) (lf 1007723) (lf 1053952273296474184)) (node (node (lf 30239724199971) (lf 954875277631717452) (lf 30239724199971) (lf 30239724199971)) (lf 114912656949392) (lf 3227943) (lf 8633977032190565351452)))) (node (node (node (node (lf 548875) (lf 1035913683048071196) (lf 548875) (lf 548875)) (node (lf 129205167022243) (lf 112158240014412) (lf 129205167022243) (lf 129205167022243)) (lf 12544308438262509879316) (lf 3522875)) (node (node (lf 112711552966797) (lf 116561923440716) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349489300) (lf 7453151213295266594824) (lf 12349489300) (lf 12349489300)) (lf 15504007363) (lf 3441021)) (node (node (lf 1220741) (lf 954857687056285740) (lf 1220741) (lf 1220741)) (node (lf 46734412161093) (lf 6494019608349008805910) (lf 46734412161093) (lf 46734412161093)) (lf 13503521126143666798638) (lf 918834388870463542)) (node (node (lf 2214846487) (lf 109959216431168) (lf 2214846487) (lf 2214846487)) (lf 8634004080183119200394) (lf 3227907) (lf 116557561659476))) (node (node (node (lf 1597603) (lf 119858310889516) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 981902374564741206) (lf 792728653582860428) (lf 792728653582860428)) (lf 14430150857) (lf 3457357)) (node (node (lf 1302663) (lf 14362280022) (lf 1302663) (lf 1302663)) (node (lf 34638576050203) (lf 828753600028393480) (lf 34638576050203) (lf 34638576050203)) (lf 6912794663) (lf 954848892238331932)) (node (node (lf 1237141) (lf 1053936878321745964) (lf 1237141) (lf 1237141)) (node (lf 125908377182341) (lf 7305676353091263610912) (lf 125908377182341) (lf 125908377182341)) (lf 974931) (lf 102263910432826)) (node (node (lf 53330676293663) (lf 1035953265466703936) (lf 53330676293663) (lf 53330676293663)) (lf 114362968211596) (lf 3260685) (lf 9060679776))) (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040468655) (lf 119854821408858) (lf 16040468655) (lf 16040468655)) (lf 120410617757850) (lf 3375457)) (node (node (lf 5436088337) (lf 128658296356966) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 7674737322161552801800) (lf 1564735) (lf 1564735)) (lf 7584145481) (lf 1105984)) (node (node (lf 85231410240267290920763402) (lf 8634040096878999814198) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023044291) (lf 828759099868315690) (lf 127008023044291) (lf 127008023044291)) (lf 8121147479) (lf 9329049664)) (node (node (lf 15235080355) (lf 109958679756872) (lf 15235080355) (lf 15235080355)) (lf 53331750395977) (lf 3293463) (lf 10469900316))) (node (node (node (lf 106507) (lf 14362001472) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 891787501265010696) (lf 97318457409680) (lf 97318457409680)) (lf 122610245099727) (lf 3359091)) (node (node (lf 12013756563) (lf 900814488306450476) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 7453250294686092181516) (lf 1597507) (lf 1597507)) (lf 130857656139946) (lf 819749699509993516)) (node (node (lf 18143888236565) (lf 102262098100282) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490495625) (lf 936856486981271620) (lf 13490495625) (lf 13490495625)) (lf 1007709) (lf 963882479503720524)) (node (node (lf 10847144907794593103878) (lf 981896875395989580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6107619411) (lf 3195179) (lf 918820092333621276)))) (node (node (node (node (lf 1106053) (lf 1026906484464451612) (lf 1106053) (lf 1106053)) (node (lf 8633913991695749628042) (lf 8634058127770183745620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 117112149942421) (lf 3440961)) (node (node (lf 7527046286980775231620) (lf 128656551526476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 30239992635415) (lf 828744803935240200) (lf 30239992635415) (lf 30239992635415)) (lf 1876069) (lf 3383707)) (node (node (lf 14295408773) (lf 8634058105779951190060) (lf 14295408773) (lf 14295408773)) (node (lf 125907571876035) (lf 936849887629803542) (lf 125907571876035) (lf 125907571876035)) (lf 16040943823) (lf 981884783653765174)) (node (node (lf 4228112407) (lf 963886874261880896) (lf 4228112407) (lf 4228112407)) (lf 1679437) (lf 3482023) (lf 117656804851798))) (node (node (node (lf 2483101701) (lf 128654404042796) (lf 2483101701) (lf 2483101701)) (node (lf 96768634421388) (lf 1035945570093285462) (lf 96768634421388) (lf 96768634421388)) (lf 14363033800) (lf 3391829)) (node (node (lf 1695903) (lf 128657491050586) (lf 1695903) (lf 1695903)) (node (lf 105015911211163) (lf 7674611221371986198536) (lf 105015911211163) (lf 105015911211163)) (lf 135805726941383) (lf 1026906486007955484)) (node (node (lf 12416376969) (lf 954863182198341686) (lf 12416376969) (lf 12416376969)) (node (lf 8412670170696942895236) (lf 8781442900588476366880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 111830139851395718072385586) (lf 116557292929088)) (node (node (lf 10625756950164884652048) (lf 128650377510976) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 7449731147) (lf 3244303) (lf 125353654616164))) (node (node (node (lf 319495) (lf 12482773050) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 128650377511008) (lf 12819226791) (lf 12819226791)) (lf 6241869901) (lf 3514795)) (node (node (lf 14026940557) (lf 15704457322) (lf 14026940557) (lf 14026940557)) (node (lf 35738356211743) (lf 8191291192222633558024) (lf 35738356211743) (lf 35738356211743)) (lf 8121000009) (lf 14228185172)) (node (node (lf 120407194837147) (lf 8634058111277509328950) (lf 120407194837147) (lf 120407194837147)) (node (lf 1646665) (lf 936849888971980842) (lf 1646665) (lf 1646665)) (lf 7986667575) (lf 954873081225707592)) (node (node (lf 11611185315) (lf 1026930673720262728) (lf 11611185315) (lf 11611185315)) (lf 53331750363153) (lf 3244315) (lf 774704905331245084))) (node (node (node (lf 1155211) (lf 15435874368) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 107764488560708) (lf 3959873587) (lf 3959873587)) (lf 53332689952801) (lf 3375481)) (node (node (lf 46731190509573) (lf 94566053576748) (lf 46731190509573) (lf 46731190509573)) (node (lf 13624713411) (lf 7674737324360576057356) (lf 13624713411) (lf 13624713411)) (lf 7584194667) (lf 954857688062918700)) (node (node (lf 33537051025429) (lf 963872582892437562) (lf 33537051025429) (lf 33537051025429)) (node (lf 58829979623499) (lf 999913478834339920) (lf 58829979623499) (lf 58829979623499)) (lf 2023663) (lf 1053954472319729740)) (node (node (lf 1035923583015338118) (lf 1026932871938179148) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14698586323) (lf 3391789) (lf 8043735265026314502172)))) (node (node (node (node (lf 1204359) (lf 85769960947740) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1035944469373648980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 47834326425623) (lf 3162439)) (node (node (lf 1187979) (lf 14227865684) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 7305604282303086018568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369781444) (lf 9060614155)) (node (node (lf 10671546515) (lf 94566053838892) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 7305631313796454940698) (lf 117111747322053) (lf 117111747322053)) (lf 7584211025) (lf 100064887242806)) (node (node (lf 12819112095) (lf 116556286296128) (lf 12819112095) (lf 12819112095)) (lf 100344827939109294114897932) (lf 3211529) (lf 119856096477274))) (node (node (node (lf 4630683653) (lf 12214337590) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 119854284406874) (lf 4228259887) (lf 4228259887)) (lf 104576584825608357357961242) (lf 3359063)) (node (node (lf 1140957193) (lf 15435874400) (lf 1140957193) (lf 1140957193)) (node (lf 104466155389082) (lf 882806691161735176) (lf 104466155389082) (lf 104466155389082)) (lf 1071983720075411622) (lf 85771236016156)) (node (node (lf 1220745) (lf 918834387058524214) (lf 1220745) (lf 1220745)) (node (lf 47834058006599) (lf 7305766425083811184672) (lf 47834058006599) (lf 47834058006599)) (lf 1859795) (lf 119856096297024)) (node (node (lf 2617548835) (lf 8043699260418551283784) (lf 2617548835) (lf 2617548835)) (lf 13893198023) (lf 3178773) (lf 128651921129578))) (node (node (node (lf 1368199) (lf 12483035194) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1035953266674679908) (lf 1450033) (lf 1450033)) (lf 6510321693) (lf 3506533)) (node (node (lf 1543675923) (lf 8043600165833586163756) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 828747003226963980) (lf 12819292319) (lf 12819292319)) (lf 61030076604459) (lf 15301959780)) (node (node (lf 102815008776339) (lf 1026920778115612726) (lf 102815008776339) (lf 102815008776339)) (node (lf 4899528713) (lf 7305766433879904206896) (lf 4899528713) (lf 4899528713)) (lf 16577781975) (lf 981894679258415176)) (node (node (lf 15369347237) (lf 1053952271484534856) (lf 15369347237) (lf 15369347237)) (lf 114912791199944) (lf 3440925) (lf 837755300114546716))) (node (node (node (lf 1155085) (lf 112163608428616) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 6124949611188743929864) (lf 1466515) (lf 1466515)) (lf 1859683) (lf 3473785)) (node (node (lf 1243039678521843716) (lf 900814491527741484) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 14161600707) (lf 7010483405318030360596) (lf 14161600707) (lf 14161600707)) (lf 7584194661) (lf 1035922481624170540)) (node (node (lf 85837127663781805736280084) (lf 102262635233338) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 129206509478091) (lf 1958079) (lf 981901276328181844)) (node (node (lf 90067113590792198824411146) (lf 8634103159368411021388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134467) (lf 3178801) (lf 954848890426392604))))) (node (node (node (node (node (lf 286725) (lf 981870488190664732) (lf 286725) (lf 286725)) (node (lf 102815948431523) (lf 1035940072535146572) (lf 102815948431523) (lf 102815948431523)) (lf 1744981) (lf 3391803)) (node (node (lf 112710479126669) (lf 128656283091016) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606373) (lf 6124985639985762959368) (lf 12416606373) (lf 12416606373)) (lf 15369789635) (lf 3375485)) (node (node (lf 14295408787) (lf 918828890037256236) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 6493974572352735019030) (lf 1613893) (lf 1613893)) (lf 7315497005) (lf 94567060668460)) (node (node (lf 86321998758028) (lf 102262635364410) (lf 86321998758028) (lf 86321998758028)) (lf 129207314800843) (lf 135255903944894) (lf 116557293158484))) (node (node (node (lf 1597579) (lf 112161729380396) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1053958868554301524) (lf 97318390292621) (lf 97318390292621)) (lf 14967038103) (lf 3195211)) (node (node (lf 1302667) (lf 14228062292) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 7674566185375712411656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892455) (lf 85771235622940)) (node (node (lf 7896026205551422750854) (lf 8634112148975479734316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377247941) (lf 7674737332057157451802) (lf 125908377247941) (lf 125908377247941)) (lf 958547) (lf 102263910301754)) (node (node (lf 14966579351) (lf 119854821228608) (lf 14966579351) (lf 14966579351)) (lf 936861435992506508) (lf 3178765) (lf 126452897726560))) (node (node (node (lf 11074183301) (lf 119858981978166) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 1035947769116541018) (lf 11879702699) (lf 11879702699)) (lf 122060489244874) (lf 3473755)) (node (node (lf 3288473609) (lf 128658162139236) (lf 3288473609) (lf 3288473609)) (node (lf 4362575917) (lf 7305793433487435923464) (lf 4362575917) (lf 4362575917)) (lf 8121016421) (lf 12214919222)) (node (node (lf 828750302433935496) (lf 963870382258569270) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 127007083520195) (lf 882806693175001126) (lf 127007083520195) (lf 127007083520195)) (lf 958565) (lf 128651921014848)) (node (node (lf 15235063971) (lf 8634040106774604464200) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 3211543) (lf 125354795368476))) (node (node (node (lf 13490069641) (lf 13422362688) (lf 13490069641) (lf 13490069641)) (node (lf 11216124826914795126800) (lf 126451891175526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332690034775) (lf 3342703)) (node (node (lf 10403111059) (lf 8412553061706957799468) (lf 10403111059) (lf 10403111059)) (node (lf 11806208975238779502624) (lf 7305631306099873546252) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 131407411962027) (lf 1138800)) (node (node (lf 8043618171440365453450) (lf 900822184887844922) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 114912455614661) (lf 891817192172601406) (lf 114912455614661) (lf 114912455614661)) (lf 1007707) (lf 109960223391816)) (node (node (lf 56628540137507) (lf 954875278705459276) (lf 56628540137507) (lf 56628540137507)) (lf 1728595) (lf 3260711) (lf 7822338307344378200092)))) (node (node (node (node (lf 286739) (lf 85769423945756) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 963886876006727764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12544308434414017740820) (lf 3350935)) (node (node (lf 6346382602072256233604) (lf 13690994764) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11946721428) (lf 7674512142180183867400) (lf 11946721428) (lf 11946721428)) (lf 15504007331) (lf 3473789)) (node (node (lf 1745045) (lf 8043744281021662281772) (lf 1745045) (lf 1745045)) (node (lf 55531042086981) (lf 7674638250666331865110) (lf 55531042086981) (lf 55531042086981)) (lf 13503521126143398363182) (lf 954863185621057590)) (node (node (lf 4228128799) (lf 954875276826345536) (lf 4228128799) (lf 4228128799)) (lf 8634058124478226456714) (lf 3260675) (lf 1026938371845161046))) (node (node (node (lf 7158066364012550996100) (lf 11543511084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96768634470564) (lf 8486529212276024311894) (lf 96768634470564) (lf 96768634470564)) (lf 1761493) (lf 3490125)) (node (node (lf 1433735) (lf 14630518874) (lf 1433735) (lf 1433735)) (node (lf 94905178124558541550665770) (lf 7305658325498614562824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 61029808136231) (lf 963856091224653852)) (node (node (lf 10805764233) (lf 1053936878858616876) (lf 10805764233) (lf 10805764233)) (node (lf 8412670172896167502018) (lf 7305703374689027883040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1007715) (lf 102263642062906)) (node (node (lf 53330676293661) (lf 1053967664244621376) (lf 53330676293661) (lf 53330676293661)) (lf 6376005711) (lf 3293453) (lf 1053967666459263076))) (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 125351842578528) (lf 11745452199) (lf 11745452199)) (lf 999919527894007962) (lf 3408225)) (node (node (lf 9731940489) (lf 15435956326) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244535) (lf 8191246156226359771144) (lf 35738356244535) (lf 35738356244535)) (lf 8121016393) (lf 1138752)) (node (node (lf 85232590831888008332066826) (lf 963870383332311094) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7896134315035445444742) (lf 7010555475006696325162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8121147447) (lf 9060679744)) (node (node (lf 12013887651) (lf 109959216627784) (lf 12013887651) (lf 12013887651)) (lf 62127843418185) (lf 3326231) (lf 10469965852))) (node (node (node (lf 221195) (lf 14630469696) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 792721503199559712) (lf 97318457409680) (lf 97318457409680)) (lf 14967070935) (lf 3391859)) (node (node (lf 14161240211) (lf 954857684640202796) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 7453277316283856453644) (lf 4765294659) (lf 4765294659)) (lf 130857655943338) (lf 94567328645164)) (node (node (lf 18143888236557) (lf 102262634971194) (lf 18143888236557) (lf 18143888236557)) (node (lf 936859236700815496) (lf 999906881764573252) (lf 936859236700815496) (lf 936859236700815496)) (lf 893021) (lf 981896878281670732)) (node (node (lf 127005875298467) (lf 8634058123372137234508) (lf 127005875298467) (lf 127005875298467)) (lf 5839151171) (lf 3244331) (lf 8412634117704157593628)))) (node (node (node (node (lf 1138821) (lf 1026906485001322524) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 981901274516242516) (lf 1417261) (lf 1417261)) (lf 14295802005) (lf 3506497)) (node (node (lf 385041) (lf 13691125836) (lf 385041) (lf 385041)) (node (lf 34638307581975) (lf 7231799291609604079624) (lf 34638307581975) (lf 34638307581975)) (lf 6778560549) (lf 109960223064075)) (node (node (lf 1237015) (lf 981879284283686956) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 7674737329858134196246) (lf 117111747289283) (lf 117111747289283)) (lf 16040943791) (lf 1053942377423388726)) (node (node (lf 6375596055) (lf 981901273039798336) (lf 6375596055) (lf 6375596055)) (lf 44535388872717) (lf 3514795) (lf 119855827910746))) (node (node (node (lf 4630585349) (lf 11543642156) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1053959968602800214) (lf 1433647) (lf 1433647)) (lf 1794139) (lf 3424597)) (node (node (lf 1695919) (lf 14630649946) (lf 1695919) (lf 1695919)) (node (lf 102816351084699) (lf 7305703361494888349704) (lf 102816351084699) (lf 102816351084699)) (lf 135805189808295) (lf 1035913685262712860)) (node (node (lf 1237129) (lf 100063074844726) (lf 1237129) (lf 1237129)) (node (lf 8412670172895966150788) (lf 855785095008075808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023651) (lf 116557561364544)) (node (node (lf 10805829789) (lf 128650914381888) (lf 10805829789) (lf 10805829789)) (lf 6375989319) (lf 3260687) (lf 1053968765970890854))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 128650914381920) (lf 16040452263) (lf 16040452263)) (lf 6241869853) (lf 3375461)) (node (node (lf 10805715081) (lf 983152) (lf 10805715081) (lf 10805715081)) (node (lf 12819325111) (lf 7010429357724455305228) (lf 12819325111) (lf 12819325111)) (lf 8121098313) (lf 14630871130)) (node (node (lf 102814874558611) (lf 981884781841825846) (lf 102814874558611) (lf 102814874558611)) (node (lf 4899528773) (lf 7453340383171314171946) (lf 4899528773) (lf 4899528773)) (lf 2023655) (lf 954873081494143048)) (node (node (lf 125905692565667) (lf 1026930674257133640) (lf 125905692565667) (lf 125905692565667)) (lf 101553901283135817486237712) (lf 3277083) (lf 774704905868115996))) (node (node (node (lf 1269899) (lf 15704342592) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 114361558278224) (lf 1499315) (lf 1499315)) (lf 1585320401457348688) (lf 3408249)) (node (node (lf 1243008891726479364) (lf 900814489917128748) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 14161584323) (lf 828747003763834900) (lf 14161584323) (lf 14161584323)) (lf 7315742821) (lf 963864887317676076)) (node (node (lf 51129237069845) (lf 8634058113476532584506) (lf 51129237069845) (lf 51129237069845)) (node (lf 99739700883462732043010058) (lf 1071971072872398928) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023647) (lf 112159515082828)) (node (node (lf 1035927981061849222) (lf 112157703012428) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14295916739) (lf 3440941) (lf 954848889352650780)))) (node (node (node (node (lf 1335431) (lf 100067101294636) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 116555749523540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 52232641372183) (lf 3211591)) (node (node (lf 1187975) (lf 125358553464916) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925158) (lf 7674539163777948139528) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369781412) (lf 10470088732)) (node (node (lf 12282159251) (lf 8486529189186280128556) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 6494019610548032061466) (lf 125907840344261) (lf 125907840344261)) (lf 7584210993) (lf 102263910039610)) (node (node (lf 10671579287) (lf 981902372551442496) (lf 10671579287) (lf 10671579287)) (lf 114912724082885) (lf 3227913) (lf 119855828107354))) (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 119854821277786) (lf 3154468903) (lf 3154468903)) (lf 104576584816600607743361050) (lf 3490135)) (node (node (lf 2214731789) (lf 15704342624) (lf 2214731789) (lf 2214731789)) (node (lf 102816283967642) (lf 891813890416492552) (lf 102816283967642) (lf 102816283967642)) (lf 1108012517094375590) (lf 85770967646236)) (node (node (lf 1515669) (lf 8043735279319965663286) (lf 1515669) (lf 1515669)) (node (lf 56630687899719) (lf 7305793446681575456800) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 9060483136)) (node (node (lf 2886000675) (lf 918844281589432392) (lf 2886000675) (lf 2886000675)) (lf 14966972619) (lf 3195157) (lf 9060679792))) (node (node (node (lf 1630343) (lf 125356808634426) (lf 1630343) (lf 1630343)) (node (lf 35737416622125) (lf 1053967664647323748) (lf 35737416622125) (lf 35737416622125)) (lf 6241820749) (lf 3359083)) (node (node (lf 1812111379) (lf 819749697698054188) (lf 1812111379) (lf 1812111379)) (node (lf 860289795624386718) (lf 7010456379322219577356) (lf 860289795624386718) (lf 860289795624386718)) (lf 109412288176133265261609034) (lf 15436144742)) (node (node (lf 120409073868947) (lf 8634112154473037873206) (lf 120409073868947) (lf 120409073868947)) (node (lf 5436416069) (lf 7674737344151785357360) (lf 5436416069) (lf 5436416069)) (lf 16577781943) (lf 1026930675263766600)) (node (node (lf 125905692565637) (lf 1053952272021405768) (lf 125905692565637) (lf 125905692565637)) (lf 941365585509941392) (lf 3211553) (lf 837755300651417628))) (node (node (node (lf 42334217707533) (lf 116561655005256) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856883) (lf 7305541231908302716936) (lf 12550856883) (lf 12550856883)) (lf 7181475939) (lf 3506553)) (node (node (lf 10537312403) (lf 7896125292435443646508) (lf 10537312403) (lf 10537312403)) (node (lf 15235342531) (lf 936849887495585812) (lf 15235342531) (lf 15235342531)) (lf 7584194637) (lf 1053936879865249836)) (node (node (lf 85837127663781805736280076) (lf 8486529196882861523002) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120410282221763) (lf 1827007) (lf 116557293027412)) (node (node (lf 90068884478223274941366282) (lf 1026932872743518284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14430134419) (lf 3309873) (lf 954848890963263516))))) (node (node (node (node (node (lf 548869) (lf 981870488727535644) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 1053954470507790412) (lf 129205167038635) (lf 129205167038635)) (lf 46734814781461) (lf 3473723)) (node (node (lf 95118293049477) (lf 13422690376) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491669) (lf 7231790284410349322248) (lf 12416491669) (lf 12416491669)) (lf 15369789603) (lf 3391869)) (node (node (lf 1286293) (lf 8634031084182186917932) (lf 1286293) (lf 1286293)) (node (lf 42336097181763) (lf 828750302432985110) (lf 42336097181763) (lf 42336097181763)) (lf 1957999) (lf 837769595577647158)) (node (node (lf 87971467526284) (lf 109957605818432) (lf 87971467526284) (lf 87971467526284)) (lf 129207314768067) (lf 3162371) (lf 116557561593940))) (node (node (node (lf 1335443) (lf 116559775957036) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1053958869091172436) (lf 95119232770189) (lf 95119232770189)) (lf 14430036119) (lf 3260747)) (node (node (lf 1433739) (lf 125358687682646) (lf 1433739) (lf 1433739)) (node (lf 1515703) (lf 8781370829800298774536) (lf 1515703) (lf 1515703)) (lf 7449927751) (lf 900805696441352220)) (node (node (lf 10134659209) (lf 1035922479812231212) (lf 10134659209) (lf 10134659209)) (node (lf 117111747289221) (lf 828753601639006240) (lf 117111747289221) (lf 117111747289221)) (lf 1007735) (lf 1026922978950807610)) (node (node (lf 14966841503) (lf 7516979264) (lf 14966841503) (lf 14966841503)) (lf 114362968260748) (lf 3195149) (lf 9060614240))) (node (node (node (lf 13221666949) (lf 12214599734) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 1053962167089184858) (lf 11879702695) (lf 11879702695)) (lf 122060489244826) (lf 3490139)) (node (node (lf 5435957257) (lf 15301738596) (lf 5435957257) (lf 5435957257)) (node (lf 4362575901) (lf 7674728314962298044424) (lf 4362575901) (lf 4362575901)) (lf 6913040457) (lf 12483354682)) (node (node (lf 1269787) (lf 8412679167994082541622) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 936849888703545382) (lf 127007486189767) (lf 127007486189767)) (lf 958549) (lf 128652189450304)) (node (node (lf 11476983971) (lf 981894676372734024) (lf 11476983971) (lf 11476983971)) (lf 53331750412361) (lf 3227927) (lf 126454307012636))) (node (node (node (lf 900799099506311300) (lf 13690830912) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318457409680) (lf 128650914431082) (lf 97318457409680) (lf 97318457409680)) (lf 53332690034767) (lf 3457393)) (node (node (lf 12013723795) (lf 837764096207568940) (lf 12013723795) (lf 12013723795)) (node (lf 1441187619047604256) (lf 6494019602851450667020) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407411765419) (lf 1106040)) (node (node (lf 8043618172539877081226) (lf 954865381221597242) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14027399367) (lf 936853188446388286) (lf 14027399367) (lf 14027399367)) (lf 1007675) (lf 109960223457352)) (node (node (lf 56628540203047) (lf 954875279242330188) (lf 56628540203047) (lf 56628540203047)) (lf 5839167571) (lf 3309863) (lf 7896125283639350624284)))) (node (node (node (node (lf 548899) (lf 85769960816668) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 963886876543598676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12544308438262509764628) (lf 3375425)) (node (node (lf 7526974222789667537028) (lf 125358016593996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12349374612) (lf 5903633718300100444168) (lf 12349374612) (lf 12349374612)) (lf 15772442819) (lf 3506557)) (node (node (lf 10537312389) (lf 963864885774172204) (lf 10537312389) (lf 10537312389)) (node (lf 55531042021381) (lf 855785094336987158) (lf 55531042021381) (lf 55531042021381)) (lf 16040943847) (lf 963870384875814966)) (node (node (lf 2080595991) (lf 112157702848576) (lf 2080595991) (lf 2080595991)) (lf 8634058123378647646346) (lf 3293443) (lf 1035945571099918422))) (node (node (node (lf 872488965) (lf 125355869110316) (lf 872488965) (lf 872488965)) (node (lf 96768634470540) (lf 8634103164865969160278) (lf 96768634470540) (lf 96768634470540)) (lf 1761481) (lf 3178833)) (node (node (lf 1695879) (lf 125358956118106) (lf 1695879) (lf 1695879)) (node (lf 94905178124558541550665754) (lf 7674593206973476683784) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131407143526599) (lf 981870490002604060)) (node (node (lf 12416458903) (lf 94566053969964) (lf 12416458903) (lf 12416458903)) (node (lf 7822338331541218279556) (lf 7674638256163890004000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007699) (lf 109960491499584)) (node (node (lf 53330676293649) (lf 125351842578496) (lf 53330676293649) (lf 53330676293649)) (lf 5302214727) (lf 3162383) (lf 125351842578439))) (node (node (node (lf 73735) (lf 12214730806) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 125352379449440) (lf 12819226795) (lf 12819226795)) (lf 6510321755) (lf 3440993)) (node (node (lf 10805715085) (lf 15436021862) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244527) (lf 8781541966586139164680) (lf 35738356244527) (lf 35738356244527)) (lf 8121098341) (lf 13422878792)) (node (node (lf 85232590957989897410068490) (lf 963870383869182006) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486430125394151096454) (lf 7305703380186586021930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986798679) (lf 9329115200)) (node (node (lf 15235113123) (lf 8486529204579442917448) (lf 15235113123) (lf 15235113123)) (lf 62128917192781) (lf 3162395) (lf 6862963500321660567580))) (node (node (node (lf 352267) (lf 786496) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 1071944680097038368) (lf 11879694480) (lf 11879694480)) (lf 14967038159) (lf 3506547)) (node (node (lf 7748434236364146507923) (lf 1026915279751872556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033746499) (lf 855785093665898508) (lf 5033746499) (lf 5033746499)) (lf 129207784521898) (lf 900814492534374444)) (node (node (lf 33537319477275) (lf 900822186498523194) (lf 33537319477275) (lf 33537319477275)) (node (lf 1663051) (lf 936857586492899398) (lf 1663051) (lf 1663051)) (lf 761917) (lf 112159246516300)) (node (node (lf 127005875364007) (lf 981896876469731404) (lf 127005875364007) (lf 127005875364007)) (lf 5839151123) (lf 3309867) (lf 918820093407363100)))) (node (node (node (node (lf 1204357) (lf 1053928082228723740) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 981901275053113428) (lf 26941055131661) (lf 26941055131661)) (lf 117112082825364) (lf 3522881)) (node (node (lf 647215) (lf 13691191372) (lf 647215) (lf 647215)) (node (lf 11437512784544503578646) (lf 7305586267904576503816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 107598678076771388835266596) (lf 117656804573195)) (node (node (lf 10256632915856606773254) (lf 981879284820557868) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840311491) (lf 828750302701420570) (lf 125907840311491) (lf 125907840311491)) (lf 16040911055) (lf 100064887177270)) (node (node (lf 6375858207) (lf 1053958868151468096) (lf 6375858207) (lf 6375858207)) (lf 100344827939109294114947140) (lf 3383707) (lf 1026940571136852058))) (node (node (node (lf 1409392645) (lf 11543707692) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 117655798153302) (lf 3288719403) (lf 3288719403)) (lf 52232909840411) (lf 3473749)) (node (node (lf 7600842271574581133446) (lf 14630715482) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 104466155454634) (lf 7674638242969750470664) (lf 104466155454634) (lf 104466155454634)) (lf 1108016365720846534) (lf 1053928084040663068)) (node (node (lf 1515671) (lf 900819987475267638) (lf 1515671) (lf 1515671)) (node (lf 8412670172896167501956) (lf 891813892027105312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2023635) (lf 117656804573248)) (node (node (lf 10805813393) (lf 8053981248) (lf 10805813393) (lf 10805813393)) (lf 7449731143) (lf 3293455) (lf 128651921064042))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 8053981280) (lf 16040583343) (lf 16040583343)) (lf 6510321749) (lf 3391845)) (node (node (lf 11879587985) (lf 7379517379178834346028) (lf 11879587985) (lf 11879587985)) (node (lf 12819325103) (lf 828744804203675660) (lf 12819325103) (lf 12819325103)) (lf 1925227) (lf 1106016)) (node (node (lf 120407060603027) (lf 100063075106870) (lf 120407060603027) (lf 120407060603027)) (node (lf 40136939708425) (lf 7674737340853250474026) (lf 40136939708425) (lf 40136939708425)) (lf 2023639) (lf 963880280480464968)) (node (node (lf 15369281699) (lf 1035937872975020104) (lf 15369281699) (lf 15369281699)) (lf 114912858317001) (lf 3293467) (lf 819740901605031964))) (node (node (node (lf 1400971) (lf 917568) (lf 1400971) (lf 1400971)) (node (lf 1532083) (lf 114361558327376) (lf 1532083) (lf 1532083)) (lf 1585320401457348640) (lf 3424633)) (node (node (lf 10182981046450943836164) (lf 8633977040986658373676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15235326147) (lf 7010456383720266088468) (lf 15235326147) (lf 15235326147)) (lf 7315742797) (lf 981879285827190828)) (node (node (lf 18143888187405) (lf 981886981401952314) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 7674737351848366751806) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023615) (lf 963886877550231636)) (node (node (lf 1400875) (lf 112158239883340) (lf 1400875) (lf 1400875)) (lf 14295916691) (lf 3457325) (lf 8412670146501176623132)))) (node (node (node (node (lf 1597575) (lf 102266124582956) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 116556286394452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12618104422856248672326) (lf 3227975)) (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 6125039683181291503624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 125909249589412) (lf 774704907143184412)) (node (node (lf 14429642899) (lf 8634103141776224976940) (lf 14429642899) (lf 14429642899)) (node (lf 112713432342661) (lf 855785094605422618) (lf 112713432342661) (lf 112713432342661)) (lf 7583965233) (lf 900822189115768890)) (node (node (lf 12819095707) (lf 117655261069376) (lf 12819095707) (lf 12819095707)) (lf 112713566560397) (lf 3260681) (lf 119856096542810))) (node (node (node (lf 11074084997) (lf 112162400469046) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 8486529214475047567450) (lf 4228243499) (lf 4228243499)) (lf 122610245066907) (lf 3359067)) (node (node (lf 3288473613) (lf 917600) (lf 3288473613) (lf 3288473613)) (node (lf 4362575931) (lf 936849886690279432) (lf 4362575931) (lf 4362575931)) (lf 1108016365720617126) (lf 85771236081692)) (node (node (lf 1319049) (lf 954863183003811894) (lf 1319049) (lf 1319049)) (node (lf 98530627489893313900199942) (lf 7674737335355692335136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1728691) (lf 125353654517824)) (node (node (lf 11208532131) (lf 8633995070778330677320) (lf 11208532131) (lf 11208532131)) (lf 16040714439) (lf 3227925) (lf 94568469331996))) (node (node (node (lf 1188959098322862084) (lf 128655343566906) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416605713) (lf 1053967665184194660) (lf 35737416605713) (lf 35737416605713)) (lf 6241820701) (lf 3441003)) (node (node (lf 1812127763) (lf 819749698234925100) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 7305604284502109274124) (lf 35738356162593) (lf 35738356162593)) (lf 109412288176133265261609002) (lf 15436177510)) (node (node (lf 6862900449933387776138) (lf 1035927977907241014) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 44535120437257) (lf 7674755358550294872112) (lf 44535120437257) (lf 44535120437257)) (lf 16577650871) (lf 1035937874518523976)) (node (node (lf 15369281669) (lf 109959216758856) (lf 15369281669) (lf 15369281669)) (lf 114912791199888) (lf 3244321) (lf 85769423683612))) (node (node (node (lf 42334217805837) (lf 119860189937736) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 7674476113383164837896) (lf 12282388627) (lf 12282388627)) (lf 7181492323) (lf 3539321)) (node (node (lf 1220755) (lf 8043699245025388494892) (lf 1220755) (lf 1220755)) (node (lf 14161633475) (lf 7305793440084505690132) (lf 14161633475) (lf 14161633475)) (lf 7584194605) (lf 1053936880133685292)) (node (node (lf 88521223397517) (lf 1026922977138868282) (lf 88521223397517) (lf 88521223397517)) (lf 129206375243971) (lf 16577847487) (lf 116557561462868)) (node (node (lf 90068884532267570048622602) (lf 1026932873280389196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14698569923) (lf 3359031) (lf 963856090218020892))))))
set_option maxRecDepth 524288 in
private def p18152 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159421c44978a8a125a0a5c06d029507f603781fc829b01b40a6414f80da053a1a0c05506810206035808086ef01c41bb433f80aa0cfa1a1c055068507ae02981ea8233014408c411780a2045a1bac07106e9020e03580828d030f3c5bf440d8a8e1032207c547081d102e2a3840a855b159c156443d8aca10f221dc565087519c62b28b968563159c15842af8ace0aba204c547081107fe03781fe8cd32e2c3e94665858a2df2329c6890d0d18a634486288be71a242f945d98d1217622c5c6710b1516fe33885be8c471a045f845878d02161a30cc6810c45185e30c86168c17186430545f98c3217e2328c6530ca1191e32986468c7b194c31e46398ca618e2316c6530c59198633486608c5719a431546598cd219622c6c6930b191976349865c8c1b183433245898d0616222b8c6910ae11a2e34785708d0f1a1c2b846858d0a15c2337c68d0ae119ae34585708a6719bc299458d8cd614ca008c58d0021162e2c580108b13162400845878b0e00420d8c0c3009e06c230fc0530c3d2fb606f805117d9302e2b28c0a978f01dc5e34bc380ee2f0a5e2c07717890e2603c8388812701cc049409180e602420f8c05b03e10e2e03c838a871f01e41c741f580b607d20f9c05b03e5084e03b8212841b01dc106420f80ee083a5cfc077173d084603b8210869f01741a7412580b20492047c073011d0236039808c80cf015c0334b9380ea2e4a0b0c07502c1057e03a815e82cb01d40b2434d80ba0d325dac2f9176906c60d8805e9823123c01642598a2a09625ffc031018a30445ff45f78cd217da606c0c517fd179e0c88053052a30321a8c05d06a1173e34085ce8b1f00442c785e6983b036c08b4c1580520cd25f7c1bf03c116d602b803f00cd02662da809897cb014c60a466387ce2e822e0c6630b81189630d85988c3f08f45f245b38d0618921c6c079071916be04c8bef0231001e04c85af0b661a0433885990c3e0184003833e872301e41c841e9852a07a2317c59d0bd90f5631783d48b7316e404c4c1b809e046260cc31709412fc62d780988b6f16dc0f54beb8222105a336c6890cda14ca019c04f0066017a324c2a7053d07a60278bf10c92179c0f4800d000a2faa5f8c04f0b42172c5f84c17842a099a60ac0df031e01bc1558295029630342e385d28bdf19242f746218c1a18822d8c5b10131304e018804f018605ac0308c118b7a03d2601cbdf05d106c660181b0981f16742d44c0d81be045a0fdc2ab03f5302e22783eb08ca10ea320c05b0c81302603781fa8c0b1a2430245ad8bde19242d64c0781a208a41334bfd80e603441148bfc97bf19dc309458f8c92163a33cc5710cea1a2434345618a860fa422885608b2b165431c4641848e2f7a1edc3db08ed183e34486408c07180c349860e8cef19e433b46338d1218ca602c1070515165e17085970c0516f62de86830b352fee0668bfa8bd31a042f445e38ce2178a601c5df0b3b19c42ce4bff80a62ffa600c6930c052ffe018805e8b4f1a0c2d34ba18a6615c45d0866a97fb010404645eb8d0617aa5fdc073007a02325fcc5b301312fde338861e97eb0bbc20e834297e723440fc886097e3017c00181168bfb17f404c45c78ce2171a5f7c5c70ce216ca2fec5b51776045a2c8c5910bf9170e34085c297c7017c04c8be30b31175633185d497db063c08b45d18d06174230dc6810c35058e03a81628bcb027c13345c98b92198c2f24beb822e017c2e186810b312fa60d880f50bba2f9e34185bc8b6f179c04c85910b6d059e03a816697cb06f40f4416781ca059a5f1c6810b5d2f8602d825317bf06fc0f8466780b6094c0df81f28b27164c33341cb80ea059a0e4c1c9039615022b0c40b0c7215842cac5950cf9183e30782e297bb048c1504bdb810a0eaa5e4c14902f5107e5e48602867b153c19e841e97b309d41454bd7838a00b22cbc5970c1d2f5623b854707ce193c31a840a97a7070402081e08bff0b8c14b860f0d2617fa5e8c277021a0a2a5e7c5430ac12f362ed86358cf218d2304c6470ca618225e5c6310c7f1a4c31f4bc98d2619ca31dc6930c752f1e0e78251041d2f16127820c9787093410743e3864a0e8a1edc6770cf2193a051c3db01460f8a5e0c54707ce10225dfc1c303820af25dec2b9057a2ea603b81c1049e083a502c2f9175127e603c83bb05f20e422fdc5fb13f2130c2678a0493f3282c2628a028bf727fc4fe84c913f1178613285e10d0217ea5ddc6630b912ee613b8288976f02a4057802c838b070c0e28540976b01741dd834c87830f0405b4bb381c6100a5d8c09d015606e25d7c26f175b02c40dc4bab81fe074c0164ba980f20eec1c44ba78ae20b8434386890c212e960ef81d700592e8e229856506e613dc21c85710c7e2e863498684973f071c10644e18aca13dc1b984e08caf1a2432b4b9d8aca114c282821b173715c42fb86690d192e662b2845306e610f25cbc44f08752e562a1854b0ac12e4e0768160972314ec29b84bd096e09540f84b8f8a861f7e2a685608fb71f7c15f82c70fb51f7e3ef82c312d52e364cc82c512112e2e16382c911e11f4e3ef82c50fa52e261fa83f700592e165c28b8789f223425c2c1db10692e0e2b38273059a0afc1564b81889e159423283eb08712dfe27e8459072d2df613084ff04352dee1e683d113ed) (ReplayFast.packedGroup 6 0x16416a827d054917560ed8c75051116b602d805904ea0a822d5c05d00b614ce24084bc867b153c299833c83d7090c0f541c98a22122425b414b85e60e22006c1c903e100161558217000a052c001800d0b5900162eb85d50bde16ac0fd8005010116b611b85ac98a70c042a0437986f211aa626c0cd00cd312631a86128c8b19843224c158abe150259ac2a717b10cde1fc8445066e10a2203c531080e125a58fc48109352c6624e849b009231da1cdc66f0c560e6a58bc27b020a0a32340c45905461a0226ec50908fe137257dc08b045d2bd6189832300592bbe00b8c148bbb01e403b85dc8dbf132436f4ae3893a14f41444adb80f201d4224462d879e18b23efc53f05151eb664984768ee31dd426787708f2f1e6c26787968f3f150c38d46db8a861afa357c07300ee1aba26cc6db09b21eca36dc4cf0db51d3e039807502220612392c5050e3730c4335471388ae150c345866b0c72313235fc6790fbd1a8e1b98438822b01e403a811482db0fa4205411587e6112a010c713022a2bbc3518021014a049405382dd0e3605b435f471b8d7e01d4226879f02922c7a0b6c12f025205b2389c1150d461c6c166874e8c0f198430346ff859a1c2a35bc073045e026c13746af83b608c2350c1f91892137a336c66f0b261482300c53d051917fe2ff87b909fe1bfa2ffc4f309f21c0a26cc4cf0dc9073e2b381ce852f0a5c27d84f50f710a5e3d684f30f6505b6039807502da1c9208ac297026e04c40958aef0d46045456d86a0822b1a8c0528021024a0a5c09b8131025610b4577811515b6136214bc021014a0494095844d052d05b60b68afb02e22b8a14bc6a315de1abc16187130a9a09cc08a80a7014a01cc16e873b059a17fc14b816d055e181430044d98a9a09cc2a1856700f201dc35586a507d2114415f82cd052e1804302866d0ca62e0c23d84d90d6d1c963928b1895b705240398075162e2b6c0bb8af495f306f42c34af78cfa2e3a383c3e1074d113603c8075089917fe15f854d04e60b342ff46a38e0e1a8c577c07300ea04ac09881808e0f04dc3834add98a619aa56acc7308111c9657b817715b905b60b5816d15a91c1e38e8707014a029c16e8aef0e4911361fc846d08992bbe0b48ae1814a026c0dc472580e632cc57082cd0e492b86577816d16691c9665980730e4a06b4570817102562be2659c075162e2c7c0d682cd0e4932c612681c703e5010e0218090839f13e40fc868518020ab20e6c1cd039e1502657c541039e0af2656c0530376161a655c0d1044a0242654c19f0566057a653c245044632960e0820c992b066c64a49d789a6133c4eb49d38992133426289d299470fe462b4ca188fa125a648cc91016e01d415e4c9f8a8632765c782c50cf118961628261174d0cfe312833e8b7b03d42de8060993710dc1ba45ad842e16b264cc1bd0b5b02042d68c08992f063c06f814a992b092416e4c938ca21a2a648c077049e02da2d7c0510b5d18be3178c08991f085c646c1bd1811322e024802c9913122c643c55d0a81129e1db84a7068132162138c83833a0394092433787760cda138c45708ea19343198355081d09a613880a104d13206045818697ab15bc5ea4c7f87ce102a63ec3f9088d31ee070815e869f0c7424d433785f20d3a196c32d00320cda63cc043073e31de179832e98eb14f42504c738c721a2a638c44f08ed31be1f9841698db076c1464c6b84ee0a32634c08b18cf05640c24c658abe0a7a631c66f0cc2138a630c3250941317e231844698bb120c2744c5b8702111262cc64d08e9315e0ac844698ab121c0164c538c6a102a628c1070519313e326864f0c66313633b840b0a562f3a625c487090a00b261ac45b1869312632e8684988f102c20480f1060a061c1d581a9078a11e2616c45118592f7e5ef82e2988b04441464c43840e13aa620c13d030530fe2b88527179d30f63158644987709dc15b4c398382083a32fc6770cbd30de2c082b8986b01b4035817d858e06b40be4c339816190c618c677179d30be23e84e2985b0fa421e4c2b8aae1612614c0710766188a613c1770101309624484e8984700d41ab83410c4b18940304c21807a023a235c46b183f0fe42224c1d833a03940af443f887e2e4a60dc0eb04ee057a211c125084a108c22241b185be06340d84c1183260a5408b4425884a04922c7c1e104f20a2a259c58f03d512462488c10895f12bc25985408c3f01cc0c242fd85fa0bec2a045c9852a036c30f85c9022d303e13a8288872b00bc1af839500c2303c04146b789de1ada609c483093517b62f685c70bcd2df615581910295174e5be85d284af069c12b45dd891213ba1e0c1b30106169c2ee425784ae0f025fac48309dd2fc62df85a8975f2f9c07b4bab975603d22f0c1c503c112a611c84a90a3a17840f54bab8b8616ea1eac62307a92e5e13b82bc8c7b185c2b845338c7a14ca5c5c5bb01e90a4606f81890b5216942e385cf022e052c14882a905b92dfe04085a916fb16fc07a47d38c5e017a349c5710c2e0b8a17bc2f705ea1502316c68b0ca211d2151c62d0d150a6e14d8539054516de02985b68d23042c5d541fb80de07ea347c3b117e91a3606e8c128d13035c5d7468783163072341c18b1835017e027805e80c3013c03044e38ac6138a26fc56309bd13762b184dc8873)) (q (ReplayFast.packedGroup 6 0xf1c1e0439d832600cc02b839c8743015c035839d86b229fa19ec39d06790d8e214843286c3062c06485ae8677171419d85b08037015c00d816902d632a454e42a981b616bc31184190b760aa219dc33b02310d760c9860d06b90cf6057809d07b90aa61f680f685230ba423c82258ca2185208bc03700d6036c0c5861d017a16a42d285c70b16188c0f1811683d302bc04e83a107b9064e1ad80328133065420e81188067026402e803306a602bc04e836307c22dba019c1410065032e13082c505d100ce04c824300ba00cc1128b2d0196064c02e8353015e02741b183dd167d064e02e8290819701740188ae50176064c06585a901020854056809d04cd032e02e8ae5017600c4065419380ba2b9405d80591612016c594803102d20cf41548b3b032609040f442a9803602ac0af82a9015a027402e8ca91656305c02d805d165206f411e80bb0fa63022112c24300ba01640198b0901b6016c59480990156006c60682390b3217a42e18c11167608940b4836115ca0cf4654815f16560aa4647436184860264019805d044a05a404e8013011e0a461b18361167e0e8459e422580ba016458480db00b62ffc59440338c1a0894019809904860d4c02e805b00b2135c5a48b1516ba1674606403389ae00cc112860d0132090c078805900ba2c5406d80c300620d4c056809d003e004c1338c8106c22de402f832f0b3610145d74033844a183404c824306a6017402c85cb09ae2c5459285d3192e0aa402c805d162a00c42ce805900ba2c5402d8b49018602b4055809d00662d0c1338229194e08545798b5701022f941488b768ba7036c01885d28b970264121835306c6006c055815f0552017402d8b490b96090411e8b7719522d5a2e5c05900ba2c5402d8b49018600c4056809d0b3a00cc5a18267042a08a41118af319322d5a2cec0db006216642cd85c317ce1a0c07b841907db101421942258c1a026412180c30156027402e805b00b2006c009816902ee05ac26b8b49162a2bcc592818b011a057c10a82a907da2ff41128b4316ae00cc0dd823d0c5d0fb600d80ab02be0aa402c805d162a016c5a48b5d07da30340f4859916ee17a46548c8d16ad135e1b1809887db017400d8239048208f45ad8ca9169d0f261e386b08197167402f409980ae017402c8a9704862af41f681411546062c06d81190b8e177c1a984d71596032c1e381b302d205dc04c8a7c878f11cc0f240998196015c02e8059152e062c06d81190b9616445dd805b155a02740268013011a08541e38ab10f4a08941e883c9156a1a6411c8098878f032c02b805d00b22a5c0c580db0232171c2ef85c50bd6016c55680ab003601bc11e81bd0b5e30241e382a90366057c0b58a9a8f4b0274009808d042a016c02e8057155a089455a82390192099230ec1770c39162603781bd0b111e0e01b861d817a020a1e0c17707810f4e05e83d287db0d4c1f680af013a0f7420c861d08651b7624d868f8a76105a30ec6e709a6133436c86dd0a1b0c9458f43ed80ae017455e814115462b2c1f684730dad142e28784c087db07943d584d50f4d090e02e805704860fb4285861d027a2a22285c3ed0486017402b850a86bb017402b850d158a0d74565450b8a162af230ec057027a0d54543450d86b2143221bc35515290fb61b0805d04860d6c5b4813d15fd090e1f6824306b6015c1a9801f00260cbc20a80af013a32d41ee8a8c84871a5c09e878304860fb434b835b00ae0e4c1da80ab00b60164026801b151a2a04542839d07422a2c17784ab0d1e18742d98375086a10dc54181610f4305040c3478386b20fb239bc1f917051a6e02e80590a7614d4214469786a602bc04e83e100ae1a5c34d835b157d1a6e1ac869780ae017455e836316dd000e1da804d032a107434b80c50472188c2d785990006017a2ebc6e304c21b2a25fc7910e6e098437a42718ab2175a0b6c45102d9090e1f68271097e0d6c02b8243027a142e1aa8aba84871eac1a984150866133412143ed897e142c02e8057027a0fb2285c4bf06a604f428544bf80ba015c25f8a890c1a0d8c580460d86a6135a25fc35b097d090e26987a504861e8225fc05706a6135c65a8a8c84e30d4c057809d00ae079425f827107c22a32138c4bf00ba015c138813d157909c609e835300ae12fc0f2805b1556007c009835509562aec20a84330666090c13887828b73120424e45ab8d7a06b43a6450d86aa2b1a25fc4bf027a143225fc35b03ca0d4c057809d00ba0f8458044bb897e14d425d450d83ca0d4c1ad850b80ba2dbc26bc0af013a0f820f2c05d00ae0d640f283ed86c62af20f2c36303c90f4e0bb8bf0867b0cf458d817115c90cf60bb816b15bd090e2ad85aa83cb0f441e5835900ae0174566869b14d2016c5568a6b00b22a5c1e383d306a602bc055804d003e04f40a08a891546036c0c58cbb083210cc238843507e6105c12185fd17f216c42dc8293052a16cc3068ac10b062b3c285850d09ae11fc0f2833d07da162c1ba8037159229f41cf838a8487016c02e805704862ab265dc05700ba016454b818b01b6016c55685af0487090c1208acf0b062b0265cc08b07552fc60418bf101ed32de2d7842d0d2d32d602e805706b22a22659c45708ed31de02e805706b22a8a63ac4fb0f59308e1768c228bdf05640c145d780b6) (ReplayFast.packedGroup 6 0x27ae2b289ea94ff194c30882e887330f3c03f839892bb15242a6895c94bb299c27f892c9203240450385051255247e179838e920313f427f89008cf319e427f84fb123d19e652e85031255197e52e892b0cbe140c33c417b88b605ea53eca7d08a6113c4fb4a7d947a11644f8448d8aba12342a04a7b94f628f422a880e94f7113c22d880694f3025415b4a6b857a0ae4127820e93e70f6c5e7493f8ab615023f6c93f08b2116c3f6493f93e61184404493d87e6012402284168b6f16dc10747f5927a113c49f47f38fe6113c22a87f48fe7284422d87f2944b11445124a6987d2296e1f38a2a9003117c4004a25861a172a2dbc4870b6d27f62288457147127ee280830d110520062288457100127ae1f4888293af0b1434549d588a2117422b89ea8c8b07dc32249d3894612741948c54939f06b4174497d8aba0a82221c4430a81220e2a38ad481270104049488185fe314a3f5c3c709791fa63f487eb0fca11643fa47eb88b611844f147e988ba115c22f87ea811f010404747d3835a1a4a3d5c25b04591e9627b84f513fd1e0e16582e08edf10040ae8446880f2f3c33a86570c66101c204440f98e6103a3a9c55b096d1ac617c83bb07150e4617f80ed176e0e42353cbcd07b91a662ab854087730e441dc83aa8d2f004c3b342b18c120ac2343c54b0e351a0e3078c588cbf2e3c4b043d987b202da32dc3fb0059192e6018bce8c8b13d4617463d836a02da2d3c3010721138e16a84e28a4719d433e86330ca2311a271c5590b090fb631c865a875f0ebc291852509c6191421e43af8d0a169c31f83ae873f15241cf83ec8c5f0c7458f461d853e03960ce80e502c118562aa84b681b30364137460d835a20622e9c02d050617361fe85408b970fa46168bcb0811172631f864a8b8f18f417245b7838212822d9cc4907b916be5ef8b8e83bb0ca40ee84a08b4f158c631459d835a0cf22cac4f314c10916122826e8b13004c353453180261d4a0bdc1ad02f513962a58c3089bb071c126821289af0d9c25d44b38ac613d438d44ab94ce13ec52f400584760012212c1a508490cee27a833a822f0b0c08b444180a616221cac4c513ad08fe01b8c26818303041ca41fb847e07ea21fc0370c3910de27a8ca087db13cc26e43dd88ae31fa1e9c107166900f601e8c4c8793068421f43c789ca2f1a1e0c24d173d0e361c6838b07e60bcc20b43af8a6210f21d0c159088e14fc15e433f879e11d214ec595172908760df81f080172e6c10e400784fa0a72000c0070002002c19f41f5837e07d21cfc65f179d0e76241849c86eb14fc150436184ee0ae21aec46d18f90bbe22882ee86b3133c264897c86770c34650433986720cec27e84fb13f50cee19c8a5d0a02281a19cc4f309ee13d44fe432f920e13fc51242ef88be11743f4423989a208e2154c4d10996135452d42438aba120425b424191121324441423d910208e626a88c883d7130c26884cf13b107a64ea89d3139d07960668c2083c707040f041bb87e6111a0c9c1a118f5045e22a8bc881ef150417b8097891a00b204ac1c7178501c6247837f09d100e601880c500bd00ce25681ea8027016402b80130d2e00cc01c835b02822a3a01cc03306b6090c009805900ae00e453c8177035203c41a980af013a061c1e483e1153100e602b801300b200cc01c8359153100e602b805906a607a421b401b88a20fa420440138066090c34b819306ba045c1ac83530282036c0568057009a007c00981e306660cc4202842d0726025c0f2860d15a22a9453f807105de006c04a80c9156e301c55484ab007206ec259401b83160bbc1d7807101b602b402b8239156e301c55484ab007206ec65685b70b76090411e80f71586006c559423983160bbc1d78071015e02ac02b804d04720d8419d841d0b660ce456941e580b6015c55781e914f5025e0098353003e0cc41c98333080a036c02d8057006e025c1e98a9e812f004c1a9801f06620e4c057809d00ae013404b83e11549078e0a080db06a6016c02b804d003e004c0f2806b006e18345688aaf154a0ebc177818b02ee02f404b8393065e101407b82a90b76170c2c381e30d0d0cf66498478812f00dc03580db031602f404b861c83cb18340f2433986ea10d423841e586a6050406d805b00ae2b445578aa514fe0ebc177818b03ca2adc19c81190b9a188425583428673050402b8aa50316016c557801308321074569857d08662b0c1928cab0b922aca0f2c18b00ae2b441d7807100b62abc06d804d019208e41b085fd083a0a54569857d1585045e1ae81930d2e050412180db006603c41a980af013a016c02b801f00260cf408b832f0712101421681e5155e2a940c5839d156e0ce411c80c914fe023c0c1844115a60ed420e8cb6873b045c009835306ba007c19880af07160cbc21681e509060cf40c980ad00ae0e7c53f8c0709390796019839d0ede1dac20e81e4873f004c1a9835d003e045c057832f080a0e2419e81930d2e0504019824300ae0ce41e0839d87960f343d34339806e10d406d8aa5031605dc07b85bb0b86173c04c814d15a6110454e411786a60d7419e81930d2e050412180db0066016c02b804d07260e7c1d0839d07822abc552818b02ee02f43c180978b52169c2e3833b0232025c19c81168783090c01b81930d2e05040608c770316))) (q (q (ReplayFast.packedGroup 6 0xd3e25f839f04ee008c5658b1f1592007400f8705028e0f8c27180130dea1bbc34d834e89c7152c61944bf873e158c13b802315962c7c564801d003e016c02e814707c630ec2bd84bb097e0b143a4874d09921d0225fc01d1596007c1f184510a8e27ac3428571060a18fc2fc849b09460ee4605869b03a201ec25f8220875f2e9c1658c3a873f0e7c45e839f0086226c1cf88ad073e223402189d5075e0e7c4f184e3120220b44f1854315ca1a0c437452587f62e92271c54304ee24044fa8919134e0b14342863f1422051c5418bbd12ae0a342a680f10ac10e7e1d7890100860e7c45088b3106621d42b2854304ee2c24011804313aa0b1464e868b0cd62b4c38a863918622b342a5895d164a252a1cfc3af1202010c4ea8563073e20ac4368543193a0f4c422439f8a4a0ebc480804313aa0e7c4458043104e21a41e783730ac6150c162866d0d0a141c284863f09aa227c5c0887d13c222621cfc525075e0e7c412837307d20f3c21c84630c222a0c27185b7028e0c142e5461184ee041c1468bbd028e28443218677171e20721cfc3af12020e7c2b188670a86010c4ea82c5193a2b4c41f439f86e60ebc29283cf00862754546839f0c2209dc0118107051a2ef40aa887310d61b2c5d284811651184602189d512022b441d785630a860b143b38c9d15a620f2292c563075e150c480804313aa14944d18915193a0f4c4aa45258ac60ebc2a182771612008c480804313aa14944f28785171a0dcc56686530d0a19d431f8b81141a1a641f28b99028e2a0c5c789408a4b158c1d785431202010c4ea85251206263c1628c9d15a624ea292c3af0a4a09dc08383d3051a184446e4525875e09dc292810707a60a3449a8611977a15340a38c310c862842292c04313aa240456883af07d2158c2a182c5193a2e8c569893908ca10bc4a643af875e010c4f1890113aa295c48d8a1f1352151c13082c50ca61a14308863f159e051c3c18360875f0ebc5248563075e09dc58480231202010c4ea89f1122e285c3ce8a4b134a0f3c2a38acd0cda141c2848107148a0a342aa84b703ae150417d8aac875f010c4ea83af0aca09dc4808043144e24b450489b50a8e2a6c1628107051a07445d389d917390ebe0218615121618543de856504ee240402189d51336279c13082c5020e0dcc1468bbd028e0ebc0fb8c3b05960b845d386110a4a183c5cc498b84c221a230ac8370a8e1ef42b282771202010c4ea86151316264413082c5020e15c414685f903a22e9c33289d9859607dc61d498b90f21d9e1b985470aca09dc584802312020b143408685060a18fc5588a11159a2aca30ac7bd0086275405188970a8e159413b8b090046240456883cf13161d9c3368261159a141c2848269162a27645028614962b0dcc1e78b5e8f7b010c51482771612008c083828d0f7a2c540eb8acd08ca2ab451b8b2987f61a62592c55b0a820f941fe83fb08162e94078828c8cdb0984162866c8d070b143428ba70c7e0b2c5928a108873113c3418438962b0fa42a389b7125e2c545054b25828e0d8258fc277159205545848023159a126c24e831717492c6e31f843a962b0b145d14b09821e077c146490d933a0b144864521879e1482580c323093d2bfe0a08c4095e711744fa4ae584c221ba1dec1bf09790e2e1de838a93c312044f047538ea62b7e12a81f0854b048c1524ad58902127a569c56500862754541814712021a2c4f58647060a19c423185b709c527861a4875293ab27544f04ad187d20dcc315c30b079610241cb862b0c6d19c61f48670959f27dc5628a3d1732295251cc183030a033c0484a1187d22e624f1c5650ac628e24f0c9e308b2113c4f049e393c6114c5084ac995922ef424e49c38902321a4dcc9b908b2270a566c487090a2ab2484c46d19451a6e29e8487056e2ab42be869a865f0cbc27984f91211284e2b2856314252b2e00c808906520ee2564c53d090e29aa563c45708a228f2562ca3d07d2287a383c07300f2026c0548706958728546058a0c8b9711442e54ac1804e100c5474abb954a0ada55bc44f142d0f8e55b8aac804701d40118a6a8723113c1f1404387220cac18c832504ee0444145828d03ae050402143e398161194341439184ee044414584170c3e0a341fa83f707e6075c0ef8bbd005a2edc1c8809d028210c41f0818707c60242558c05700ba02740578ab0956f02b41074ab3893e051c5de4ab187be0db215dc2b9057601dc5524aaf80ea01dc15d43f187e21a62556caa5005a05545354aab88ca28da488c91718162442021c61f030e060c0218155013a00b2554ca4908ca28d2552c281050600b230fc0750c3d2a765cc8c0b13d12a6e533826112592a662b285631491254e2b2856312a529e633f8c3e87730ee41d449458a9615344a242a584fa0b542ac8a790549138e13e84e305aa156454ac2b7078e15022dbc53f09c60b5415b82510a7e16dc15b462d88b218b2547c281090e1502546c4650d062e02480c90109ee2a2e27c84f312052a261e783cb13b5244e4898a4709f22452489c4f309fe244a52eca5d09f213cc4974a87950e13dc27c8904950f24b42828a08950b13cc27c8918877f12f425c83bf069917d60a3843c85cb09842fa86130cca08840fb807b056e061c16581a905c92a0e13e82d505712a0613e82d5056d) (ReplayFast.packedGroup 6 0xfac507401d85ca01ec13b82710046087c172801d02220a345de8147085a22bc27188a6843f087c172c27705c9025e245809686ef1234016430982b20ae2172c30905ca133c45f4315862a105a187c049066200ac0f0430991820b9601182e502220a345de81470612159422784e307a610b441488430a06151464e886a86130b94088828d177a0564269843110fd0b96088828d177a056454c8043028e15141728a49136a24b422782c50d0a18fc605842d14690b96088828d177a0564172844f116d0b96088828d177a051c1728837085a151443c84bf11550b96088828d177a056445b42a587f6122c49f40438a0613d449640238046010c03dc01d1171010e0118043003a20ba021c2a5003a008c44e84570a86007402189ad0c8a01ec2b08c9d07a6256203dc15900f62a0c31c8af712b101ee13b815912122ef403d8a2e8087115c00e82e507a6150c2b184f9058a19bc2fb80430c7219ac64e8277061225441f4840b01e20a340e8895b0cca27643124309921213944a342e5803a21c2152c023043f0074464407b851a03c41ee4023804620b4172821f00f6242401189e30aae0c2443782a5099e294a152c68308fa140c2a284cf14760fa415243099212278c43782cb0a0615142678a3b08a21962172c023043e133c50e421f80f6242401189e30aae287c51e8ac5158e087c52a847d09ea246c2a289a9054b0d8461d814703ee0b1402186850c8e197421d85b709bd087e0118a1f00f624244d482cb14aa13d4563891b13c615143128a56804701ec01182e4812b18fc3384023812a008c26788348047007404a8023187607dc1b0814708ae24242a281690a06133c1e182c5054a291c2b289eb0d1619bc1868309061e125432385f7043e086c616867104be119c04183770c321692152c2c50a06115c2a285630086327434286470cba18542838c2b08c619c4152895487870f6404a402389a2133c49584cf04ee1314269861107c6240c16a82d705b209dc01185570e02237449388f90a9a2e3c1a483d7186219d42e586430c66051c616867100360dbc231830507851846484891489a30b5422b89090a8a133c26889b3058a291c2b2865e89a3133c28182d508ae15142b183d9193a213a1ecc4cf10ed0f0e1ec8517078502563088c3b0c6e24bc2ab80950986134449488fb06921fac25d46378c2230ec0fb8361028e242454c863714ce140c22b89090a8a26dc16280430d0a191c32e86150a0e30ac2318671149518de4848a9910f2140c61d81f704ee115c2a282c50cde17dc31b86648c2320dc30888d48c6f074462846118a060b2c4848a9908ae151431288788b9709dc30882bd0a76025425e42e5914a01ec48482e5099e172a172c8a500f60a9417245b788c6141c2c242e5904e21042a2890905ca284c2a6871b058a1bca203c27718a10b9628184f5120d01ee172827100f6278c00e8645080e16dc1e989450c6e1a0e22884cf147518de2a2871b058a133c48c45b7899e269a203c07b11810b9603d8a1d00f6133c50f407b84e209dc00e864500f627541e98107051a2ef40a384070b6e0b9454c88b70df20fa454e8aa90ce116de37a8878880f09dc083828d177a051c60283d304e200743228637059630ec0e081e100821e82172c5b70a8a153434d80f1051a0744203830d05ca15942718c9d11f90b9647f89ed0ac6327203dc01d0c8a09c413b868307a6041c14681d1177a051c03d86f505ca16de4a986f685cb09dc1468bbd028e074422b854505ca20ac27184cf121d0b965c78677058a327417285b680f7115c54c8879116e1be44888671185a302c554807b146d1be62a286470d160b1441b46f788ae151437b84e3099e253237bc94311b60b1434346f58dea138c267899e8deb133c4d1469b88ae2f3c33a863307ba102c29783e9121a1c4a341c01d0c8a09c413b83d3020e0a345de81470c6e0b2c61d81c103c200640448049077118de50985450d061a6c31b46f3899e266234dcb8f0cea183c2678ac28c6f18dc4a089330c4a2362341ca171216266c514844f0c490e7e1cf843687db0fb419d467987da10da336cc3d072d196631288be8cab02240c34439879e0cf21d2c465087101ee1b78261058a15142b885f9044201ec332866f0cb210dc26d8305074a19b2322c67909e613e427a89208c6f115c3fa461588fa137a308ccaf14d5172e22b844f142916de2b28563148d15862b2856314810e961e283a4897f302c323804287b3054403a83d707b23242094c129025e060a1ecc08507490f5e1eb83d887c70dcc186801b0b9618dc0a386610c8a0af21d7c2f706610e7e31f8654869f00ac560432f84aa003200ec01d04e3056413b8bbd18a1010e2b184f913ad0076021801d114200741cf82710f322c7a138c271003a0e7c3dd8b1e84e3159400e89fd0a8e12fc13886fd0f6e1c543a284ff193900761cf8043003a0d3c1978779163d0d3e1cf8043003a1df458f432f803a0e7c021832f0f122c7a197c44f065e158c2a18b1f04e21bcc3868c9d0e6500761cf801d069e0e7c3ca8b1e869f0d3c37b8b1e869f115c48985470ac62c7c3ce82710e22327439c401d8ac60e7c1a78a85003a1be458f401d88a2151c1cf827700462b2c25f801d003e1e9c39e83e304c20b141d744bf963e0e7a1a7c39f069e13cc27c8701163d)) (q (ReplayFast.packedGroup 6 0x941b9807900ee138428e8b5081531b3415f890a814b236c37480a90f721dcc05284d50c5e1d8a054c6e5004a01a437484d5059e1abc05484c911b617fc2b28543014e026c13680df04c20b14342866f121630042fb81f904362e0c0e8837106ca1c2a1b8c4a30b720c743b042cf886a167422840a98dd2132426a80a90df5037e39887430c5e1cba054c8250c5e1bc2052c6e90f7213243da407d80fe2bb2034c77b11b6009421a80a7014a026c03c807512121abc08683a704da0b7401082971216187c03e8069104a1bac34f8373059a0524591407d8d4a1bb2034c07900ee07e403487750e2e0dcc1668b54804b009408a86d4804b009436a89090dd2150c05380a5013602a446d86af04da0e9c16e8021039e0a5c48586cd0d8601a60fc807900e601a403b807504c201f437f8b4c80fb07e45a88b1d16162b9c5a68371031e037c03e82cf059a17f20e7c7870eea1d2c39587170f721c0c22e82bf04e60b340e743a78136029c357826d11b624240398077054e0f4c1b287750d76241c381807f15d10d9615380770d9a0a5c3948261121607e45a5429791b61b82054c71d0ed2117448487270ace1b7c14b86e90a860e9c329864d06ca117403c80750892112c23183e508ea220c1e7830d0f6500963748073004a02a43b8879b11b613541dc831d0eb50e9e39f82bf0e4d0d963a386e8815301d403c844b0a7614dc22480a9013601cc1d3873d0af20f8436f8365096d10e622c84388e8f1ea426787a28e770f3c23c459784c2165a394c6af0d85177638189070bba1dd238ec6e90f0e133c3c046df8dbe1ba220fcb8f083e2e0a352c6a50e8e1cec398871d03f2177603c807300ee01d403f8aeb15b20dcc0a48728852f177414b477b864a1cf23b8c7970dd11da63b886e88e7f1ba439f84cf0e951c9e3748727099e1caa2e3c2bf0b8d1146228877b08a61da22f8c5390a7a12da2e6c21b03f217342f8462589fe1892486cc011705242e48486c88e0f116c1618567035a29fa2cec707063a1cf220ac45b0b390cce20a8332921301dc03a8b96920f1c0c3dc81f90e55224e2aa84891125240e29c82888d1f0c943478c6091ff158c27b84610ca523f601483ff0663112c198844491f71ff422b880e8fef116c22b87f685770aec1028aba857700b40ae82ba91b701dc03c8bf491b3158c279879e91872ee43798045040d0d7e063835e916712242754207840e082c0f048ad8a1e13aa450c48b0a811eae15f82cd17060b840fb87aa8327112c0c9844484370b0410d48938a1e12da0d3c1db0b7106860d081a6910f155428784b880ab013c0288055152d10fe0bb8037017a0204282843e8d470fac351444388860af2436c37d060521ae12882128b2f2e0c1668596908b151c22f8652898720fc46488d50986233a41fc83f118e1324461483f898a133c46646df8dbe1b92417c4bd065e12da415c1cd041920a62df80fa900307345e2402f805e01821c5c15f049b005c12642af84e60aba198c1a102bd09360148330838f071c12681f086a30eec17c835085e70bcc1c547f588be1e7a3f9c46518e11eb622d87ac8dfb18dc01680ff05151a0e15382750dfa1a0a180c53b088e112c180838a8fd70e1c22247bd809219e2341c2a70d0518262368c1e8877182421d47bb89fa224a3dbc4f309ee2252280ca5f0a022822100c209040200723d3c19902bd1e765988b2d083a2c123ccc48309d51e562448c428d0313f434044218a7214dc0ac8c3718ad0fbe06d83ef08410cfe22c833e8f0b0524605478388ae27ca3bec55700ba01641fc846d08511de602d80590a7a14d4150476d8aba16b20bdc2c702f51d9e04583a88e9b20043f9423f817a08fa3a4c54518e917f602885fc86bf0d7c01a80608e8b06b422d84768e831d0453384fd14111d0627984f714151cf6039807907511ce603a807908951cce08e82a08e032a9401680fd02aa0ff43804725890a0c6424d445188a211743b64005817e001238ac9b908ae11744de47118aba12f2081caa50205172e19585ca82072e24081802c83ab121c0ea849c8e0b00b40aa82ba8e03047c077465983be196237ec1bf09a11be60fc84e08def09d4644421b83f2086a315c31907ea105a05ac1c101690e5e1cb8a1f08b2279a1cbc45708ba27da151c3cb08ae18ac1cb852f05450cf628283cb08b20cf233cc0790cf1069e0d382b88deb05540808184891b055c24645e581621792379c27705151a6e2a187248cf30bcc01640b5816a08322afc6790a4b157c29246838246134463281f384a607ca33cc2751829198e1be83a28cbf008c52d8a168207040c0aa80ef030704c40c14659974a18dc080828a8b9b197426f42f185e218da2afc55f0b9918f624e853d090a121c1468639820200b231bc27904f600b22e5c3190b95185655a841d1521184612a81f28b9704442d745b788b20f2c23c45af962e0a3413c802c8b4b0b3415f85ae8b0f044414741b582a606d40c145618abe0ff413f85408397061c0c281b5039513462af8bdc898f022c1d344bf820e0a3a000c055000112560db863c84830904443448d8802111a233c3e908a2087a1fdc55b09710e7e1cf8b9887c7131c53243c389a6133c44342e58b0e2e2a16cc3e907ce2672138c6790035087e58d868482a30b640a882b880f7154c331402387d2) (q (ReplayFast.packedGroup 6 0xc4061809116ce063404c809f1626060c01081870082026c31b807302ce10945b98c83084e2dbc1da841916722afc061815308461ef41c18b6b016e0d5c11a8000813f063406d80f517d216ec16f85c316b230443208b4681332bf455f803100b2004c04c4091805e061c3798bd9051e2f845a38afd157e00c4145816900e6010404d809f16b230342cd8be701ea036c06e8b13164201640b38c830c6e18241be80b9012100be09f802e81732f645f08b47044e2d4c0de8215013e2d640bf8b39019215ec2548b74813f0924603409b8de62bf4050809f01a2033c0668b5916722afc01880b902d22f640d8809a8173033c59c8afd019a2afc01880d116b202e437980d51626307459080dd02d6062407a8be90b820b7c2cf8b67181a068c5a340d5819e2ce457e80cd157e00c40688b590172027c050818b15fa036c3798bd90516306c590816b17d20b7c04dc2dd16cd026655f8169005e03540618b3880eb026c0b280ab053218da01ec0f117b200f40668073027e2ce403a816900d6074c5fd407580ae036c1b5836916d62dbc01d80f50b76186c2e1811b01322dd45b9825716ce304410e8b4680d7015c07886f3008201cc0b4816b03ca2c8414586fd007a05941888662805f04c457e8abf00620a3c5ec81690de62c4c06d802f01ea2c842dd85c10b86173c2cf806b168e179c6068b67192a2d62035cbe1038e2d9c5be8b52805f2bf4018816901b603d42e0859f0b7e16a42dd804f051614e429f828f17b21bcc03a817f15e201ac05d802f0102020c10a805f01f62d645b58ca70c820c1c5a98af9168d03ee02482f106b62dba06acabf15fa2c4c06d85bc80bf036c05f803701ea16ec2df85c30b52020410b8b53078220045a38c1116cd00e601c8135157d00e6009828b051e07645ec86f3004218dc175827b06a6074c01c840503b62bf4018805f16de0d5c5b58679065a2dc41c984c7183a2c8406a80f982622ce206acafd01ba05ac21280f516e616ec30c83b080bf00c4009863705d609ec21382f1190a0be4092813116d62c845b881a516720c2c06e8b7302d60ec407a85c10c4d00e657e821506a6035455f8031007203ec07c816901b603745898c1d164100e610a835301aa2afc01885bf0b8216a42cf805f167200e457880bb010205a40b887a7164100e610a835301aa2afc114803916b1017e2e0859f042a0d4c06a8abf0062030c02f40d5807a03545788b39047e05dc01b88290b51010e021892309f2297a1f4c3e90ace2b72301c2cd0c0614722e4c31d182516d633885c90e89035606a85b488770f4405342af88be05241f4843b055d19b622d87d28cbb03bc04b464d88b21184406451d859a0aba1cdc8450c9a151c18583cb069a11e40bb839a8a37146c597851d1681146e28f851b1665196e0d68748866309341984621828e317a26ec53d0a7214fc0e684dd10d612e20b2c0eb02c9112623283cf08910a661be88fc82fb116c0be4005832200120d1c29903450d2e2ad834a833b089c5e9402f817600ba0b3c19d02cd149613a85248547151c15145a38a8e1a1a1ccc54314f10d5622d8398821304243d04253808a2f5a0f3c05306aa094c0f38be286ab18842d1805e82370d5408d43758a6e0dd22e3c5670b8d02a60d680a88c3b116439d43db87b62e5210ec255043918462a38adc84fb1564541827d05aa187210fc4550292087a303c48118c11806163866a8bfb0fcc49e85e08bdb0a9c37e810b17b10886164807f08c22e6c11045e38a1e3092199c047066505e6323860f0d1619340bc84768abf09d42af45dd8d06303a2e6c46d07f2316a0c9c3f30702064c20b459d863a128a299c4e70fa20afc3e744e7858a0b043ec440f85920b0c47442f180ba0bc21a6c547081d0d0e17e834c84a70ed420e83428347068c12982dc87630ec464d44e1808a01040c241fb837a17b40fd44df833606e405082dc81c7038c32d42ad89be181c156437784ea1bdc1bb43e39896076c25042a981c20582108c40107fe2e920f4c1e90552084426984cd14b108461548a6109260aa41f1407180560834108825100e1009e013801703c113662b382c30f3d13460ef8c6a88cf043c23344b78c6e0a3225ac601093d0c9e19384168963120458044ad854e303a1a5c48b069612da253c275054e134223ac3490a65119e0ec8c6a88a31844275444988a613dc1b9866d0d450bde02d82f6820309ec0808c6c8303055415e8227030110561f3830d08ba10221eac017020228e21dcc113127a31aa1d4c1d902260a321d3c8fb08be116c50f4395958e2adc50f437187460ea4069808c86cb15942a3846684cf13fc284847f0b9907ae123826683d307a41ca81eb13bd0d0605081f085ef06fc09042cf884e049214bc1c70c8208c2148c483094109b6244888684d712c425a854084370e4c50241cf8912139c25c412185ee322a019c121053d003e25683b717ee178c1a0800f0065057e2b1815e833f0eb41ea415f8aca159c4ba411b85da129a08bc0490669037e08d80ee81530b1c22d8290814f0b1c20a40a5857a067c15b409b81d6057a034c1ad022d009637484d9004a1ba446d80690d5e02941c9809b1212177435d854307a6073a04dc909004a159437488db0d5e17fc05284530a8602a4342865d052e029c04d86c904d6037c0fc86c281bf) (ReplayFast.packedGroup 6 0x1bcc39180db857e0b3417140038d96017402d805900ae2ec43568b07166e2c9c55082c70006192a06ac0350d96007c0d481ad085e016402b86ad0183041c0a2403588ae016402b8b9507ce19d4319840b01e203ec1f38457172a19d4319840b178200ec078867d0ca21064055809d00b2015c0638479006a0d7c2cd8be7028a06e40b480c101ea036c06e8ad702fe2c0a063c0c90f0500d602e805900ae2a4c20e8abc803f1b2c00f80d501d6043407580f10d2e004c34a805d00b6016402b85310dae115c62781070b1206b43a28b07166e2c9c55080e708f20ed40ca82ed006a1c2406381e6823304443ef841681cf004c02d805905361de416580e7058a1bbc3b68c0f03b61d7c262875c81cf004c02e805b05c6184c33b8711179e15243af40d58156027407380130e121a5c2a680d50a6206a4055809d00ba016436b81b90f06118c602853f0a720d8a06ac1a9003e0c1434b801302321c242168b8f0dae1d5c06a867d07e619443f987588233007c182805b00b20dd406ac0ab013a035207cc2251965007e067801e81cf0f4c0dc401f8026007c3ae86970e1215345e7867d0ca203e40d4813901ce10b436b87570fe61d641f98417064a1d4430e876481cf1a5c00987090a9a2f3c33a863301ce14c207cc0eb01f2043429840f981d603c434b80130e1215345e786750c66006c206875907ce1df43ab40eb80b2015c0a2401f80261c2434b86cb00b2015c00f849301d60ccc07c80fb8352051207cc0130de6169438f40eb81d614c400980f9085a1d5a07cc69700261c242a6805b168a0164588829516c62f3c339829300ba2da45398543083a106c5b6858d098a160c2c0847b09821d7a075c69700261c242a684050d2e004c5e786750c66039e00d87590efa10ca06acbeb0371033e2ac85ac819b0fcc18d84168193152c2a6870e818b0b0416187d4818714f429c853f097a0cbc2f840bd8092163a05dc4e909de0944415409f864a1b7201fc487037e1272010c021078608f4463402191aa08e44444011837e00fc010809f002102e66098206813f04ec59a409b86e6289204cc5450a8e288a048cb89082d00860df803f00ae0244093813301320a2c37980e704ea07c401086fd016209541a581248133049c04c4091837e02440fa81f30ab2020a04ccb3503e902460df83690276050c145827515be17c2046c55d010709d4324408187d6265203ac2c307d101ce03c80670bd901be2a0806d88020ffc016406b92c626dc166898480cf0bfc37b405f8a761972029c7e50fe21f9c17785a280a3235441b826110f100f62098bb280732d8420e8b5c806f19343f7845b13e900c60ae802f880203ba008c34100cd0016247838709e1000657e80010de600bc60e8b2101ba01b402c8bd9051e0a2c01081c304f600145ac8bfd194e19045788b53168e00dc0b881bd00a6004401882eb005a01245b582ed16de1794167403181ba01b41724011806e016410a81d90c6e0bac2c585a9010208fc05d803c800b0a2c14781c3005e1bcc5ec802100023074590805915fa00145b3803903b22f8431b8b4705d600c400880c5019200f60288abe8063000457e8037006200ec5788abf16d6026c047831100cd0046029821501ba01b401e8af1044e2d4c0de84410022166c2e08c0d01ea2afc0358051825a2ce201ec0dd02e22dfa01cc28b005e00145b385390a7e0a3c57e80010de6307459080dd00be20045788b53006e05c405f821716fd00161478afd00021bcc0178c1d16420374036823b032200e402f8af1006e05c405f800516a60f046528b4704a2014c5ba80f50b7616fc2e78623185216a40a683b716e2020c21a821b16dd00e614780010de600bc57e8039183a2c840c880dd007a2afc0968b3902d6032416f87d917d20aac01b8b53044e2bc201ec68d01f100be00086f315fa2c4c02880db005e06a40468073019e02445ac8bd9051e0a2c020805f011e14f40e1827b042a089c03a8b53164201bc11b818f007a2afc01880c5013207ec1558b4700b607d40f884a504aa2dd4275809f0b3617142d8806102320edc1d9835308322dbc5da8b70813f17ac2e881ff029e136c21a8b7113f21ef45b78b6b076e308a04cc0c5006208dc53a8a7716ce2f845a381bd181a16642cd85a10bd22f9c2c88c0903fa03d41328263058613cc0ba8692812302340008bfd051d02361478afd15e200dc0178b1301b60004379808d042a0a2c13d87a7164205c40488b59017e2dfa048c02f00021bcc046828b04f61e9c5908bd9042a2c4c111829716a62d1c04c81fb16cd023657e8af1006e00bc58980db00021bcc0468b5901ae07ac5a3809916ce30442e28be701ea05c45908199012102660cd824905ba09d42ac82a0811b2bf4578803716261bcc04681c1078232945e28b4701622d9c14a8099164205c406d8bab17d90266000809198360a2a046caf115fa00bc00086f316a602340b88b210f4e03ac145408d842e02fc57e80371626036c5bf405f8002010404d808c805f2bf45898b3900021bcc5ec828f051614fc29c802f15e200f40a2402f8316036c53a8a77006e05dc05e80f517d2027c2df85a90bbe0204041843f03660854273845900be2e9a000c02f030e02445898001051e00f457e4091826a0006145827b051e070c0178b3917b205a43798afd157e))))) (q (q (q (ReplayFast.packedGroup 6 0x68c264835909fa26ac40880e71239068e4bf881312422964282854909b1067e0f8819083271fb422d844f0636064c401419191720d4c0e481af0fee067c4bf87db14b224840c885670a921a6a0cfc4c906b226ac408891d0ace13fc0d141918fee1ec44bf87db0f5e26bc4098a2114b224842b381ad0a921e0c325879f179e097412f82190cea19f433f85d90ca2185c0be847905c606440cf41af84da0f0402e40f988560c6c0c981af099226ac4088a3f145a06b407c41af902625fc51881af148507c60128275075220fc136889303da047c13541c9913a079c0e48025107e178c03381fa83cf1fdc22f88088393079c0e480250f8a07ac43b81fd149a07c452141fd853207ee13a8b35054e049e093828883e306b407c842f146107ae27988c483cf0ce40e4c8b90f8a07244bf87db0ace1c4c0f2c0f1166907260e185631189070e0d18870837b0e1c27441b98a2207241dd8c2481eb03d461241b183f206c20d9c453137906c61b983eb02920ac421e41af8292138a0d5c2a7033506962aa80970a81068e22d81ad0a860b1c1cc80a70c2e147c174419b821a2f62009c41700260fdc1fa81d903a600b2050c0a1175906662aa850f0b0906560a383908193151406440dd8cfe185c33a860512de272c4c380dd126d027e04f8965058a238a0c7c285017902460b082a9004e31aa001c003012101be001806e80db000c036405f8006017a039c00300e5063600182528317000c2f64189800612da0c1c003042105fe00183e281c7000c07140978006025a0bcc00306ed0486001812082ef000c3de417580060aea0b9c003189505c600185d282df000c382416d80061c020b3c00309290596001863c8207000c0814153800619e20a7c0030a4905360018658827f000c2af413b800618da09cc0030b9504d600185ae8267000c1eb41318006274a07bc00301ed04b60018af4824f000c348412580062e9205bc003016d00b6001802c823f000c5c4411b80062e4207dc1ad019503e623283da81eb2ed426040eb828e0d72073c2610e0d03761668b8305c207dc12d826115f623d206dc8830a561e7a06bc4650b6903560458767030a0dbc2fa40cf854e177204ac465019e05b45ea863102de0252067c17302f219c2064c2cd0c4903060458230815b07440fc8664815728142f1409f85820afc47540318506047c01840058ac6221404f8483000a02ac21983f908da173458c8444813f02ac04f846d000a10ca04fc1e90aaa143c0568584813b000c03687eb0059001604e80ab07e604540868417013e032400280c103d1001600185550912143c2a0828105062a9433c8005056a112a064c0ab07720272060c09d01560434001811507e6105c195862b154a2f44635813700622e9204fc10d01560fcc2168417013a15ac2b1898913ba27144e48b950cfa0304328809f064a10844df87e3035a2a2423c409f813e0272060c56313a202ac1f9810d082e0c1404e85690a5a19d432b80c1092d027e00183f3082e045404f862b06562a3c552802d0a82057418040c780061242056c0ad013a09dc0558577018e12242a083f907e610ca063c0030aee2224056809d121209dc055883f09060e740eb81df00dd02be2878794815b158c44240ab8aca21fa04ec56710a9018600183a118ae0814036405d891222b202dc003021e18e202cc0d70489015e0ed8ae28027004c146404d8222004c622403b88ca0b0c10f40138a7e105a004c4f31741000e00182a700261b3c21886d30d8a031c00486e70076041c635854d179e19fc30b86750c0a1b2c2eb86c70f561b0201dc6e700121b8c36582610d82076c26786d88073022c1194009818e1b1400186cb015e02b404e805b07ce041c373826f0dc62e5433a867d028218cc32886d707ba115c204803b00120b143608c810da20f7c01c833e80131b2c36b8b950cfe185c06486730c76154c20c8169002602bc055805d00b2015c026864b05c206bc16682d10d8e00242f7861508e22ae2004c00900c1032616981ab05cd00262cc859b17ce03d400483ef08d2188a02dc05b085e1e4a02dc6c5085e2e3c36b87910cf6164c02d84c90f1d016e02e805b099e1e3431784bb0ed6141c27e8520818f1b1437380c9019e031c21786ac818f1b2c163854d018e192a067c0c90d961b9c3628b8f0cfe185c36b80cf058e273a067cb8f0cea18cc36b845717820c14067403980ba0164231879d08e600e458640cf8d722ac426784c90d6618bc35a40c98dce1b1434e86cb0dae115c0d68b8f0cfa194423c851f0dc5031e0d686d6818307446354035853a117c5e0401f857e1472001c0350d96031c36b80c9003e1ddc2a58b950cfa194406086a9035a000c3a240c180b2015c0608777172a19fc30b81a902720f4c379870d01b61c8200fc42f003d0326218801e818f00d400f84310f1100d63658035018e007c05680ab00ba016402b86d701920f4c08381450de606a4217872d05ba1e4c15f8b0f16ca0b8c20e80f881931b5c3658035018e007c02c80570d7a2ec42d582c7085e0514171879301e216ca063c0ab00b60164165829b0e320b3439686f306c203c4083814705521af43be87930dae1a9c0bd40358dae033c01a400380ba2ec459b8059160e107400140358d96007c01a80d5085e032438780c7179e19fc30b8003020e) (ReplayFast.packedGroup 6 0x1f2443a80fb1065097e01f8677172a2e3c421409f800a10bc04f425d83be12c204fc03f0422001411d862f034e0414480879f013e158c40b409f813e234211dc105007e095c26788c50476212212bc105043e153446885630f3e094c463425581860d1409d425389ea2342121c7cb09921f1a11fc827019621a210ac5190971041600287e9047e085431784cf020908fe10a84c9047e115c22f880a847f286c22d87f88477153446c422989e61eea10fc03f109d085610a87fb08b6287210ac45708be2032108c54b0a9a25320d5c34903aa12043a981aa840f152442541fd83b2042c635412784ee049c37941e78ace158c42f41b9837207f2074c54901d1039e0738416821f0a24147810f0275016e02d813b051506ce1de811a8357156c23a41058fee079c50c4005800a0862074c54b0a9a2522073c10501cd036e28386a0813f150c5e782110ce900de22b879e800b00140d38020800b00dc00280db004a0084103850d01d204440d9862b03be053414281251472085409b802f02aa15340d5809f0f3d07960eb811e8367009409c8ad4835708fc0d989c682b70fdc09240e981b600dc010850d01d200dc0d5815b0a9a081c002879e8357208c16487c282b700dc10a40e98f86118443d40df81be1fbc229880481bf118422a89ee806f037c0d380df01b6120411e890109aa00fc07489190356269c4ab8a53006e0792074c0df01b6120411e84d5007e03a400e80371202056c2938563179e205c4d98a070cfa06b432885b682b719a42a186530cea2e3c46e893512761f5c0d6833c81d3135410e80df01b6120411e8901007e213c45f8895106a218422c82c10db5037e26a84d3118d034e0868c6a811f034c04740dd82b6037a06dc021034e036a00dc01b1169036e06d821f10f9036e0108481043e03a412181d110ca00fc00e8229003a027c10380050a86036c38a86530ae21e7c33a85f90a9a08ec33288d681b7007404f8207000a0e4c24d80dd060a115c06d42438b72008211dcb8f127103a601f821f040e0014411883d0f861534074421f80421354121803f10ee08ec10f8835193e213a124c249057e0b14473424991e20b044b5424587fa0492121cb850b71037600e8937137a03745c741ab803a294c4d38957123206ac4bc421d8ace158c4c04207840e276c27c88f8842b00fc41e420789e613fc47b41ff85920b1c41041b184e606c20f2c563193d06e615f82c511c906ae0fc841e82d300fc42440e985921fd201fc1ab007d023624c81fe80d30c5c24d403385b600ca01fc55900d200940468219007e120c1ce8c1303ae0c4c1038214819f1e645fa8513071100fe03484ad0ab209d4067808d007e15041f281df03ae009403781db0436088411182a707a62cd413e816901e2057c308879f0a96226201fc1df09320a9c01f408d84ea033c2ac8069004a270c04685e311260e7460981b900ce2ed40c1831d0711023603482751386009410e808d13aa060c256408d80d2069c10e890104ea270c1f28025019e09142568183011a0b2c16a815f01d208e412181e50c21090e2a1866b0cee2e9c5ca882713162832074c069048a12b404682d504ea270c0128183034e087448083e50a86057c0eb81a7004a0f4c0c58b3503d60d14078866f04861844330850711da26544c689670df2265a046c06904ea270c25681df03ae0724074808c848b033c219421d80d2033c31784328437086c264821c808301040228186827f059c0c340cf827e033a11cc2c5057e207a10dc239043504fe03480250902158409f84ac846f08dc26487b711a108de11b8a6309ee280a11fc459089e26ec26a89ee847b0c9424d423b8ac6234207ec0fd005d08e627984ff124908de27984fd140108ce1198a1d08b22792119c45715e508a611484d5104622140fc885484532fcc41a4227913e132445140e181c22ef2111c22310ed0896012849f096a07ce24281f284471324439403f807e126a110c21f099222ec22b889e843f22fc22b88a2843b2e1c41a421b94c613e449342198482135426688cc842f0b044104215854e067c09240e78e4a009424d853b0a6a039a108c5630ca623fc5454207996211420e4c025025a05cc24d411d823a115c22c888a823b072444d403f804a00fc08e817283ff10442a0403f8a7a14d401f413f824a121409f41f3890e044a01fc2a1053e00fc0f941fd91de0b044b441f188ca0b1c3d641eb8a6605a416182c911c10066015801903c106ee637838b0375072622b845d1119068e1f9854082f30d14201826a8227044c0d14169858e14ca073c18d082d01a603480e5885e0082034c4c30392039c26788bf1152039c1ec82a70a9605a42ae80e7099e00940f581ef03da01a416a8361177230ec04180e502ba230c0bc8c3880d30a9c13a82c70aba039c267802510c207c40fd8bd90032122c61880f100de176c03488b483e321842b3845b0a8606bc322871a83d70b1c2a5845b0a8609b425988d08393039c26783d30f95070e282822083470414016419f84fe1cca017c157005d064e0a3815909c6290a0c8c5190a2e02da073c3d301cd05e60ec81d301f1039e0738025107e0a9c5dc86f3008a03fc0bc827d1502070403640f980da05e2073c8b901ce231c3e281eb10ba159c0e140e7804222e40c88193033e150c0d780f90bf6)) (q (ReplayFast.packedGroup 6 0x285c3c28a1e856b25c44b983dd12f50ac629e813b06521282157c61f08da027208eca0b1452277c08e8a56816710c41f980b318dd0aae27784e90a2a3292065c295121a1a12035c25f0d26032c03542a38a8e19b2150c30d073d037e5338a0b12c628dc497881b01be292c0d88984853f1abc0b9429d8ace158c4c1429b934a01d44cd42978a6a15cc2744295858e0afc3ee40cb8ae21a4c30b80cb11d20b3446f426380d6098a144c50509fe282a0dec15307e101de03c8077018e06f40164281818e08342a0802b17650836063802d110213a42778515041908562268214814f0f3c05340b1850202c4479420f94d601fc15440b185020a2203fc0b1041e0292005c07f00150a3e4da82c71031043e087892f09f6248a059c0b30661097e147825e82a70cac0a940b3923e0bcc059838c85272b6c0368446851f0b04162896c84bf23a415f88f280e3123c038825e819b122c0664289858e1f52141c1ad0a3508865bd822085030b2416287e084cb09dc09d807104c909fe534861084d715942b3897684cb14f412f813a84c728a44b1881b14960abc4c2425f86fe13ba12bc38508d5043e27f850314c1016e08781d303b2016a062c0c5081e1f72129c12b085109263928124829b076c0a6424798da076c122c53d093908ee3e384cd0f9908de123800c8437086c46942338d322ca4122422984520f2c1e88894845322fc1e6888c8443277c4e083cf1399070e2a381c280f313ac2768079018d07862878798831b01140e28541031a12140f0421f8a8e10e210ec2fd176e0d0a0d9c53b0a6e06ca10dc89706e622da10bca510996295a0b4ca5d02d21d0210ac60906ba0df40ab802c82d3077435781db0baa0a24085816882cb18ac0b241398ef6043409c41dd83b60a340ee853d183107760ed86af051a062429e81dc8203043408042118292007a0f9c1db0d5e31ac0f2c0ff026106ee24082108373017c2aa83470a2e13020c9c32503c901863a7810d023e01846028141190106060ce817b8aee0ada0adc7450c4205ea025c31f009500de16c803682730c9409c811f02b6105a080c6af03b60404636862b065604ea0bfc281040a05d615e80a5055105a618b813a826301a4092813082cb049406a40c1808a078a05ec119017901660eb8c50807300e402c80c0823304643a7831901b5054e18c813a829f2f840e38c3a822332e40a984c6817b161c08880bd02310536357849d0a7a2c240b2413998c21dec0f9868e82032c5c08084a10a7a0ea2030c53f00c1037614180dc826301a409840d581aa01363a7804c807b0bd401e4069890a01a204cc5430131047e1fa8314809f013c5f1411d86160a8a08dc53b029d044e1418180820b14141aa41018d5e05fa07dcaaf02e9036e0a6810e81ab1d3c09c40cd860614dc25e4047808e0cd2059c0b30375027e1d483ae810314fc18a806184f2044c193813a806f02044c9400580c200dc002809f004a069c0ed822309460b1c19180db048502b641a84c91061027e01b809f003a08e410b8852813f07fc3df82c50f810186030821f023a0186261809f019a04042a680370ade001401f8025015a22fc4688877057e218413b8467020e101c0e881d3086203ec45188a9179e0f9c27286750c86193c32b8061067610dc45a8895060a0352030c5ef18ce06a4043847708c60182080c03710ee0b1c3e540cd813e293401b8005007e0094066897f04ee04044098107003a119c63581d301f622a40c982bd033a0612080c2c7135d033615f89ae813f133c01b856f000a00fc01288b9019a041c438809f057e217413b846718d6074c07d88a7172a19d433e86330c1e19442aa8431113a0f9c5e08305020222bc0ac806f18d20c02080c46501aa0cfc44740fb8692156c0b6811b1141033626787c5058e21c2056c01d0491027e00e81b8806f041400280370992047c08080cd007e150c42088471096213422b81a704ba027c2b1866f003a207407d85f7107220ec0568c50820b047c00280370992033401f81051095047e0668037023b133c0b440cd842a047401b84cf000a086c088811f1172113c22c88af019a223a10dc11f006e047426788b908b61f1210ac11d006e133c08f889d099e115c45c41d589160d1418883ff10d9047e08e854d006e133c46c88c4823b001401f81d5023a04161908ad50902009412e81d701f6047c082411d823a07540d3809f003a079a108c55500dd047600281d50c5e047400280370992040436d41d5806e13244658563000a040445d854d004a08843cf832108b60134121410189e6232c317822881cf155410a40db83aa0404096817e806f087c06d80e7000a22fc4688563006e15b419c864504a610c40458a21171e148c1f3842f115100de2a68431117e00dc45140db81ce1534002821b0862084431780da842323442b1822081cf0014073843104ad039e073809f0a86086c4688563048622fc22d86be809b044402681e5882e077c0f240db8466086c0d3801d043a1e7c10e8005007e150c294854d0422258446e893101b62782110c2210f3d089601582fb0235039e0028321044a075c0ef8025023e039a10dc005047608dc10d81db0b3908ee31781a71201027e002842f013d04162aa854081f7009412a409f800a08ec04f862f034e2404082854304be184c3358563117a) (ReplayFast.packedGroup 6 0x13453e826b01922352026c06b10f2003c035803b0aaa013403a810703ba0232055c0bf007502361ca80c480eb01ac43c803b034e01ac46a806b001e00ec2aa8a7d009a09ac03a404d81aa04640268285011900ee01d84c2809f214443182bf0c0500ee01d806b04d604e41ca88790272013c055403b8076130a064c85110c623240648836807701ac43c800f020e091c035803b14fa031613580ab91aa01d64288863114a20dc16680558a8e189201dc06b001e0354080805503a200ea035c005017e130c035800500ea1554244850f01a202ac26040758986088c007800501e601544ea807504720b242a186530cea2f3c5c7820680ab0354080814a808f1e94280401f808e045c146400f803e1f6c00780df12c6261440d89b714ae01540a3814906ba292a00fc0df10f2037c08a800f018a054c14d829d052a218c0be8099074e15c43058851026a03ac00f417d885600820a9c4890a1e03441fd411581be054c14e80c509020a543e688d309e605f408a88c103b612840ee845b0c0e0c14078834d114905f60a980df11a613cc3e686e9053a03142408295001e225c2308115118206ac0ed84a1111206f41cd88a482a702fc06240df81be0312068c50f038e22ca062c0c511aa054c068816b809e130a068c0c510f2031414a8153119e214443187cd112e0b34139846109fa130c0ed816b11a6230423f8509055a06b40fb8231045a034412d868904de171c1258a6e82d703cc0a9c0c511aa031408ac269106e230442888630f9a014443c84ff059a116c0d685c714da137c53840c5801e10bc10c400f822a0a540074037818a283a007c11502d60e9c0078037017e054a01bc037034e003a0b5c03702d30404218802080bf04dc02f4153853601ea09ac851026a1f320a1c143100e114c3f8414388c211544f8413590f2084445b4115801e037e00280bf8912143c27581c704d901ee04c829d11a6214443188ab114a232423e827300f502d612e825481671e6462e81c7039d00de05980b5006d02ce05a800f0aaa02fc1f98115021a31bc06f85fd01660a64193813481bf04542408153034502fe05a814314ba0a7405f88790272037a0adc269106e234c43187cd00a222dc0fc81491639050e00280b5835e003e00780b5000a0a541d38008820b1d044da8a271412295453382cf043d013e35781e503b90026027829d11a6233c42888631156229446a847f04e60f9c2a38008801f003c26180f383b60e7205ac00f0202130a02ac1ad0c05013e027894f0a9e257a027c5510aa628ca007c4c3001e013c12281d103be01c446d8264809f013c0e8805500e3001401d4055809e003c13d82790a7a0aac0bb849a809f003c1ce80370a7e03cc39c8153021a31ba007c4c3020a01c400780f1009e0014241805501d207ac3f48075179e1e7c33a85670a5e18cc205885680eb0b0c41a8505112901c62618105016a003c078810b01fe050c038800502d201d2038c8db00e20a0409289028287041400780f102860a2403ac0750a8e22920a1c00f01fe042c08280b5000a120c46d82811206075c15581c916310416086800e81e7001405f40cb914a225c028883703861f32062c30d13d102fe06280ca816b04f4007c00f051502a6218830f18dd028646a88cf0996222201ac8a3115200d43e5403b80762352037c8c91156218c44b88a507ce159c4fd4037800a079c4698879106e0e9c27c8036801f130c007800500de04e4027406f800a01bc218804e80df0014011c8c110f21f340288889045202a2007c0230906003c02ac38105560e72007c16b0862003c027c879016a2352007c243004605ac074854308621fa41a988db090607ac5e786750cfa19fc33b85d90c52194430b81b108c60a340fa81d703be0aac0c1806f06de0d442238573028e320c3cc81f7194a08d4050810503e230d40d6815b02fa192c11f80f308f20b8c05f8143075a065c02a804f17f22a8c54f800f154d0416433887710de041441041f1917e20b4423859710b506c60d8886710ee0cfc43741b18e8a22fc446885b09fa159c300416b91b6120c134802301460e740eb81df00de05042b982190482085c11d88790506235206fc8b7118223243e688ab0a8a06b40f840cb906e22dc3e68455116e234c3e688ab10a2218c0d88896806f234c452885110c607e42a380ca8047130c0f5828d004604e403580371496098c5558a56806f02d447984ff006d02d646088a50f9a20dc43180510a8e13fc383406b800a014e2e48218804707440f580b50046037c01dc8d3119e20dc431805104cd008e05a828914f607ac241814b05560dbc01b802300d6206a01bc26b134a266c3f089a112da26a401b85470075008e1448a7b04d607ac035880700a6203c3ff8023079e0e92035c26b114a151c534827f0d0a01ac0b5863f035a10f451e40b583be075c00284830556052c58c81c9182600a405a414b89060aac6098725016b052c05a80ce859f183452a42898512241427e892e859315942b38858858713fc27e8824858318ac00c423f847e228a15dca1f061a27da15ac50f00ed0a5614a87e1058625b214dc4ab09ea1652019c559006501d603a8295053625b203ac26b074e19ac03a868a85370e9c14d87e080eb18d432382b500ea1ff43ff83dd101d01d615d807514560f7451e42bb941e))) (q (q (ReplayFast.packedGroup 6 0x3e0008277001231440ed801d00d6003c15b8799019e2fd42bf8880801f0004484800904ee314402c8b0903b6003c00d8289112e20dc45288d5116e21e4460801f058a151c2b2862c803707dc0008277001231440ed801d0906242402c8b09001e07440748bcf0cea17cc3198223015a126c33283050036089a007c2c10205002e07f810b00590026000800f0012002c0bf82770aaa242407f810b012e00b411285408013003c004800104ee002c0158174801f130c004c0090002002c48481e48017003c0008009001602bc00280af153207cc43c8a7b11aa1f3446488c1003e0b1c32d400b8aaa0004635814f04ee00e401a80270032070400584890a1e150407a84310805003e004816b001d007e45b88ab08ca2302007c4c3003e0004635827703ae00dc0028a6b0162051c00788a50f9a22dc45580d71181003e00788f2806f120c01b849a801f26dc4d089a5133626a427f800e806f002418e80530141007e0048139098500260008009008209dc2aa801f02fe05d40e3890901fe042c016809705fa12f200fc00100120104057800504ee31b40238c6b03b2074c0a781d10de6050c54c85551212014404c865f003e10cc025804f00b60d141a3802d00c212e429d80dd08e2161416588a5116e017c15e8147007609c404d82bb006e264404a866c80bf31ac0ec82770de62424159805e80c312bc076857b0571016e0028a99008e013c025843303a215540d984bd0976025c28c851701ba02dc45288b700ca0db409b83c504e203bc15d8195006d0146484801304ee31b42aa8431013d013e04c89b113fe298440a80a7149d012e1478104803f09dc4848aef003e0bd407b40418012000413b804102ea012c015c0c1000209dc0ba81c70aaa242406980ff0216025c2a08bb300560bf4285820e809715540008277090200e42a080d3007a0d3c148820e808300240008c6b0002053c01c8035038209b4005c277001629aa01cc001029e155413b848103ae15041368a6b00fe2e4a004c039001200040fe80ff0986076c14f849c8077205440387f10ffa0a8440c4039800209dc0048c6d098500be09e8bb8801701fc0484009800209dc0048175021a07dc01780b10512050c41b88a50f9a22dc44b80510a8e1594005402f84ee05d4085810d000a07dc01c81d101720c140174039873a130a004c00104ee31ac04984c303ae002403f8bbd000a0584014838f04d2086c41b87cd112e014403e403584ee0af405280908013000463581d100760024241849b060a31ac0e880390af600d43cc403b8906126c1908219004500e663581d1187600d60fb802f8a86088c01a8243015a13240ff826111222e74458400f88ca0d92004c8b70aca032a000c00f020e00ec004846d091a0004304837d06f211341fc8557005e071410a81770caa02240db83ab085e0f82017c10718a212fc09d81410ca90026007800100760024083861f005e016c64080610072074c0ec802d03aa10ca017c00f0076041c30f81b50012000401780410042012c0838141180a163c0c780c301120d9c1d5404b804e19540c3804b012e2fbc042834701ce02da025c0270aaa19540c3809717de02140c884c08083003c083861f001200043178193086500be00780010076041c30f800918a200bc01081070c3e075409d808900c6012a017c2b1062e128a004c4c3001e00ec083861f000204c4034827b02ae00bc09480da80030004004800f020e091c07240018076003c004846d0c120dbc1fc842d0aae041c020804f000a2404358825f085210bc09b80a3023a0884000404f80ba20040cc4041801200ec007846d0c120fe4216855700821ac4214842f026e0084602853d1631010601d800f001211b424683f90aae041c30f81b504ae013c0e282af008206dc0b380810b0a093c275853d02823012027c03b001e002425f842f08da155c09b83368013003c01d81070c3e0024027807500b610cc261855500ee074c0ec806d005a025c1a2882e80ef003c004804f00ea01dc26185550866041c30f8c510a7e14f406184dd068a0d1c0c48087027e08ac11b80e680ef003c01d800900b6041c30f807b011a31442f1850f04f20e1445980770406021c09f405b820e187c014827b02ae016c09480fc811b01d4261407b83a607640374075801e0534004404f82d200260278075001200141cb825f150e01ea004c00f00b201d401d81070c3e10cc00480b504ba06ea004c04f000a01d41cb825f001101d601d800f020e023430f843102ca0082027c04f035e130a027c075001e00ec02c804e811b055c1ea40818a2a144c05b404f8906041c30f804f08662bfc0ab812d052204941c382aa80b309e402c407588620084007803b017a2bfc0ab81070c3e092406a406f813a15e403b406b8aaa143c059404f8906036c1c383ff052e02ea026c233051900ee007810700d601bc01d808b190206140d48147009e21e201dc06f001e00ec2aa804d00d609ac087825f00ea026405583950d0a3004428886310f220dc39b88d280eb041c30f842d0862047c040828d004e072c0448bef012e0efa037c03b009a01ac03a809914fa09ac46a886310f2225c45288c111920afc186806f0d02054c10d407580ea01ac007803b020e10b43a780bf00260c1446a8897118222dc455844911a501d6035887900d6) (ReplayFast.packedGroup 5 0xae2002c003000209dc63680e50011000e0048557000209dc4848003057a004c1fc815d000a04f40c68bb8800b000413b80090aae004c1fc854100060af40ae800d000a0adc165842d006e2424268817280270004006800504ee000c15b82cb001229ec54c842d000a006a006c00104ee000c15b82d70012155c00b83f9001a15041368012802f09dc4848175006a003e241804c8007000c1658001001e00145d480b114ba034c013400f838e002400784890a1e0fea007c001121209dc0048557001e04f400b853b009a130a00bc0010012155c13b85410027120c26140038012155c000827700060fe42368a950b09000e00083610012155c13b89090026068423783c9055205840488541039a31ac00b84830932169c0e8800506e2000c0104013800200242ab800f0b0a09441e38013187200ba009c009000209dc59485571212082c0b8810b009a0392007c27712122ee437980450382038c0f18541031a120c0704009800209dc004800f18a20c240ac8bbf09c215f4149400f8012000413b8909003e003c0e981d900da004c0d280290ede15f407d40138026130a00fc01f000a004c0158023059600de02180b1004d008e0008023003e004c015800f029e30ec61c81e3033a094402484330986135c1d5402f827a31aa015c0130002002413b80d3077217f40f1817a8047004c00f8005001e074401188d3112e232445288ab07da1052011c0010012004c0078bd1050e02a200fc0010026007c0098001121231ac08580ff018e002413b8023056e13bc03c857f0885008e0008c6b021603fc10582b50985004e004800104ee242400781db03be004c5de815d024a008c1be831706e1009e46988a50f9a21e446085630545008e00781db00260014004800104ee2ef40ae81df03ae0724011402191a6158c06540138002003c0ef81d70012242413b81830906150403785750edd003e000802f18d50026004800104ee3144007802703a6119c0a889090026022c37a811100560804099802080570adc57d82d701b1004e00481070012000413b8c51001e009c0e98467029e242437980130866130c2aa802b057a05540168097068a12f2015c201033a00ac089815502ce04bc0dc402b8aaa00b404b83450982145c09f40138de6074c13b8909002610c4126812103020422013c00104ee00240078c51003a007e0a7826d0985003e0008277001231440ed8059029e05444848269001e0074241802b003e08f4013402b85ae082412c4027890609dc5848909026201a424d86f502de31e42bd8c5c803f0c7409983a317b60dec05b400f8012041c007401b906e229446a805510f1)) (q (ReplayFast.packedGroup 4 0x4004800500162cd40e981d901fe009407c400b8012000c000800b03da003400c8bef002a062a006c0090016000400181ed000a09d40ef80250375002e000800b0005001600082750ab200240028b35021a03fc001800d03de074c03985e30426004c0ec800f00220a9c019843306da005c35b8132802f00040018009000a00340f782750ab2074c0ec8b35021a03fc0078011086601cc2f1821300260db406c808f045d004e35b82f6801f05e410e400d8002002e59a82a704ea04ac4be4005800209d4153803302c60024001800b078200140858bef03c200fc0ad400b8012000c000855904ea0014086810b00162ecc01e806705fa0332005c27513861782001c001054e156413a80030012199c041812b0515000e26180010ab209d415380050216067c02b800903a2075c0018070801312b40004005966a0002001c8db04190006000890904ee0024001810718a2002c2338c6d03a60012005c001121209dc0048003020e007400780e4800b05b4152842f03d1000e0048557000209dc4848003000a0fe4236800b027a094c17e8126801707f463581d308da0fe42ab827712121bcc018802d05fa04dc2144005800209dc0048003000a05d463680e4800b000c0048557000209dc4848205000a07f400580e305fa094c0d082a90afa) (q (ReplayFast.packedGroup 2 0x42ac82a70006242416a8a8317721bcc13e8a81000e05740df810b01f232c2001c00104ea000c00282a5001200940fd4009800a039400082750006001425383c100ba07ac09182a70336270c25683e507f2004408d815f0e9a17fc5708145085e03c4308878b0d561cd43c3877f0eaa150c21d40058006) (ReplayFast.packedGroup 0 0x107a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18152 : (runProg 6 (evenMask 217) (s18152,get4 s18152 0) p18152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h20 h28 h52 h64 h76 h84 h90 h94 h108 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s18152 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5029 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,Z5743,Z1051,Z1051⟩,(R u121 Z2128 121),Z3574⟩,⟨⟨Z268,(R (R Z5132 u20 20) u84 84),Z268,Z268⟩,⟨(R u121 Z1279 121),Z6731,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2535 121),Z3866⟩,⟨⟨(R u90 Z472 90),Z5264,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1704 65),Z7153,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2789 62),(R Z4242 u120 120)⟩,⟨⟨(R Z699 u94 94),(R Z5581 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1905,(R u127 Z3256 127),Z4568⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R Z5776 u120 120),Z1102,Z1102⟩,(R Z2212 u44 44),Z3651⟩,⟨⟨(R u71 Z321 71),(R (R Z5153 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,(R Z6783 u28 28),Z1391,Z1391⟩,(R (R Z2611 u118 118) u122 122),Z4064⟩,⟨⟨(R u76 Z525 76),(R Z5300 u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1752,(R Z7357 u28 28),Z1752,Z1752⟩,(R Z2902 u64 64),Z4382⟩,⟨⟨(R u71 Z746 71),(R (R Z5623 u96 96) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1963,Z3357,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5092 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),Z5824,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3735⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z5176 u20 20) u84 84) u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1509 62),Z6849,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2665,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5470 u120 120),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1788,Z7482,Z1788,Z1788⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4450 u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5661 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2023 71),Z3417,(R (R (R Z4908 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1197,(R (R Z5860 u120 120) u124 124),Z1197,Z1197⟩,(R u62 Z2368 62),Z3806⟩,⟨⟨(R u65 Z418 65),(R Z5222 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6936 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2743,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨Z647,(R Z5503 u120 120),Z647,Z647⟩,⟨(R u52 Z1834 52),Z7724,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4496⟩,⟨⟨(R Z913 u84 84),Z5709,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2081 u112 112) u120 120),Z3498,(R (R Z4989 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5036 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1064,(R Z5748 u124 124),Z1064,Z1064⟩,(R Z2157 u44 44),Z3595⟩,⟨⟨Z291,(R (R (R Z5136 u20 20) u84 84) u124 124),Z291,Z291⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6741,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u121 Z2544 121),Z3875⟩,⟨⟨(R u76 Z479 76),(R Z5274 u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1720,Z7195,Z1720,Z1720⟩,Z2826,Z4322⟩,⟨⟨(R u7 Z707 7),(R Z5594 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1919,Z3319,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5064 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5786 u120 120) u124 124),Z1114,Z1114⟩,Z2241,Z3672⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1447,Z6801,Z1447,Z1447⟩,(R u52 Z2620 52),Z4082⟩,⟨⟨(R u76 Z575 76),(R Z5305 u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1757,Z7416,Z1757,Z1757⟩,(R u57 Z2939 57),Z4408⟩,⟨⟨Z758,(R (R (R Z5636 u96 96) u112 112) u124 124),Z758,Z758⟩,(R (R Z1975 u110 110) u118 118),Z3375,(R (R Z4664 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5096 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R Z5833 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2345 u110 110) u125 125),Z3756⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5181 u20 20) u84 84) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1520 62),Z6863,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u52 Z2671 52),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z609,Z5476,Z609,Z609⟩,⟨Z1799,Z7613,Z1799,Z1799⟩,(R u57 Z3020 57),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z5689 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2036,Z3427,(R (R Z4917 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5117 u20 20) u84 84) u96 96),Z194,Z194⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z6001,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2406,Z3830⟩,⟨⟨(R u65 Z428 65),(R Z5233 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6972 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4184 u20 20) u84 84) u124 124)⟩,⟨⟨Z652,(R Z5515 u96 96),Z652,Z652⟩,⟨(R u108 Z1853 108),(R Z7741 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u62 Z3181 62),Z4516⟩,⟨⟨(R Z938 u20 20),(R Z5723 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u57 Z2089 57),Z3517,Z5004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1074,(R Z5761 u112 112),Z1074,Z1074⟩,(R u108 Z2164 108),Z3615⟩,⟨⟨Z296,(R (R Z5143 u20 20) u84 84),Z296,Z296⟩,⟨Z1341,Z6753,Z1341,Z1341⟩,(R u121 Z2551 121),Z3879⟩,⟨⟨(R u90 Z485 90),(R Z5283 u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1739,(R Z7249 u28 28),Z1739,Z1739⟩,Z2863,Z4338⟩,⟨⟨(R u7 Z719 7),(R (R Z5606 u96 96) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1923,Z3326,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5068 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5804 u120 120),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u108 (R u76 Z2283 76) 108),Z3707⟩,⟨⟨(R u71 Z330 71),(R (R Z5167 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1472,Z6822,Z1472,Z1472⟩,Z2655,(R Z4094 u112 112)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5428 u120 120),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1761,Z7441,Z1761,Z1761⟩,(R u57 Z2945 57),(R Z4428 u96 96)⟩,⟨⟨(R Z779 u12 12),(R (R Z5641 u96 96) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1992 7),Z3384,(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5100 u20 20) u84 84) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5845 u112 112) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2354 62),Z3762⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5187 u20 20) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1558,Z6869,Z1558,Z1558⟩,(R u52 Z2678 52),(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z628,Z5482,Z628,Z628⟩,⟨Z1817,Z7637,Z1817,Z1817⟩,(R u57 Z3033 57),Z4470⟩,⟨⟨Z864,Z5694,Z864,Z864⟩,Z2047,Z3443,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z6497,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R Z2449 u112 112),Z3854⟩,⟨⟨Z440,(R (R Z5244 u96 96) u120 120),Z440,Z440⟩,⟨(R u65 Z1689 65),(R Z6996 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2771 u125 125),Z4208⟩,⟨⟨Z657,(R Z5549 u124 124),Z657,Z657⟩,⟨Z1874,(R Z7754 u28 28),Z1874,Z1874⟩,(R (R u62 Z3194 62) u64 64),Z4532⟩,⟨⟨(R Z964 u84 84),(R Z5730 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 Z2112 121),Z3527,(R Z5010 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5052 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1092,(R Z5768 u112 112),Z1092,Z1092⟩,Z2189,Z3620⟩,⟨⟨(R u7 Z317 7),(R (R Z5148 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,Z6759,Z1384,Z1384⟩,Z2596,(R Z3947 u112 112)⟩,⟨⟨(R Z515 u12 12),(R (R Z5295 u112 112) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1746,Z7298,Z1746,Z1746⟩,(R u127 Z2869 127),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5614 u96 96) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1948,Z3351,Z4634⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5088 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z5819 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2316,Z3713⟩,⟨⟨Z334,(R (R (R Z5172 u20 20) u84 84) u112 112),Z334,Z334⟩,⟨(R (R Z1496 u94 94) u125 125),Z6836,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2661 u116 116),(R Z4110 u120 120)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5451 u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1767,(R Z7448 u28 28),Z1767,Z1767⟩,(R u121 Z2957 121),(R Z4438 u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5653,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u71 Z2007 71),Z3390,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5107 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1177,(R Z5854 u120 120),Z1177,Z1177⟩,(R u62 Z2362 62),Z3780⟩,⟨⟨(R u71 Z370 71),Z5212,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u127 Z1595 127),Z6920,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2726,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z635,Z5495,Z635,Z635⟩,⟨(R u52 Z1824 52),(R Z7692 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u127 (R u121 Z3057 121) 127),Z4482⟩,⟨⟨(R u90 Z907 90),(R Z5700 u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,Z2069,Z3452,(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z5125 u20 20) u84 84) u96 96) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6714,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R (R Z2480 u44 44) u64 64),Z3861⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5255 u120 120),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u65 Z1698 65),(R Z7072 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2781 62),(R Z4226 u112 112)⟩,⟨⟨Z664,(R (R Z5569 u112 112) u120 120),Z664,Z664⟩,⟨Z1899,Z7798,Z1899,Z1899⟩,(R u128 (R u127 Z3245 127) 128),Z4558⟩,⟨⟨Z1032,Z5738,Z1032,Z1032⟩,(R u121 Z2121 121),Z3534,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5030,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,(R Z5744 u120 120),Z1053,Z1053⟩,Z2131,Z3589⟩,⟨⟨Z269,(R (R Z5133 u20 20) u84 84),Z269,Z269⟩,⟨(R u121 Z1280 121),Z6732,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2538 121),Z3868⟩,⟨⟨Z473,(R Z5265 u120 120),Z473,Z473⟩,⟨Z1706,(R Z7178 u28 28),Z1706,Z1706⟩,(R u62 Z2790 62),(R Z4244 u120 120)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5582 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1908,(R u127 Z3257 127),Z4570⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5061 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R Z5777 u124 124),Z1103,Z1103⟩,(R u108 Z2219 108),Z3661⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z6786,Z1392,Z1392⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4068⟩,⟨⟨(R u76 Z529 76),(R Z5301 u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1754,Z7364,Z1754,Z1754⟩,(R u57 Z2935 57),Z4386⟩,⟨⟨(R u71 Z748 71),(R (R Z5629 u96 96) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1971 u110 110) u118 118),Z3359,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5093 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5825 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2339,Z3737⟩,⟨⟨(R u7 Z339 7),(R (R Z5178 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1510 62),Z6851,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u52 Z2667 52),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5473,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1791,Z7547,Z1791,Z1791⟩,(R u62 (R u57 Z2966 57) 62),(R Z4452 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5665 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2024,Z3422,(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5113 u20 20) u84 84) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1203 u20 20),(R Z5863 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2401,Z3823⟩,⟨⟨(R u65 Z422 65),Z5223,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6937,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2744,(R (R (R Z4178 u20 20) u84 84) u120 120)⟩,⟨⟨Z649,(R (R Z5506 u120 120) u124 124),Z649,Z649⟩,⟨(R u52 Z1837 52),(R Z7733 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u62 (R u57 Z3129 57) 62),Z4500⟩,⟨⟨Z928,(R Z5710 u112 112),Z928,Z928⟩,(R (R Z2082 u112 112) u120 120),Z3501,Z4998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5037 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1067,(R (R Z5750 u120 120) u124 124),Z1067,Z1067⟩,(R Z2159 u44 44),Z3596⟩,⟨⟨Z293,(R (R Z5138 u20 20) u84 84),Z293,Z293⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6742,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u121 Z2547 121),Z3876⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5275 u124 124),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1723,Z7227,Z1723,Z1723⟩,(R Z2849 u63 63),Z4328⟩,⟨⟨(R u7 Z710 7),(R (R Z5596 u96 96) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1920,Z3321,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5065 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),(R Z5794 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u108 Z2270 108),Z3675⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5163 u20 20) u84 84) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1461,(R Z6808 u28 28),Z1461,Z1461⟩,(R u52 Z2623 52),Z4084⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5307 u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1758,Z7427,Z1758,Z1758⟩,(R u57 Z2940 57),(R Z4412 u120 120)⟩,⟨⟨Z768,(R Z5638 u96 96),Z768,Z768⟩,(R (R Z1976 u110 110) u118 118),Z3376,(R (R Z4666 u112 112) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R Z5097 u20 20) u84 84),Z87,Z87⟩,⟨(R u71 Z1165 71),(R (R Z5835 u120 120) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2346 u110 110) u125 125),Z3758⟩,⟨⟨(R u7 Z343 7),(R (R Z5183 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,Z6864,Z1553,Z1553⟩,(R u52 Z2672 52),(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨Z620,Z5477,Z620,Z620⟩,⟨Z1805,(R Z7633 u28 28),Z1805,Z1805⟩,(R u57 Z3021 57),(R (R Z4460 u96 96) u120 120)⟩,⟨⟨(R u65 Z853 65),(R (R Z5690 u112 112) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2041,Z3428,(R (R (R Z4918 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6003,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2438,Z3833⟩,⟨⟨(R u65 Z430 65),(R Z5235 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6976,Z1659,Z1659⟩,(R (R Z2767 u118 118) u125 125),Z4196⟩,⟨⟨Z653,(R (R Z5518 u96 96) u120 120),Z653,Z653⟩,⟨(R u108 Z1859 108),(R Z7743 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u62 Z3182 62),Z4518⟩,⟨⟨(R Z940 u20 20),(R Z5725 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2095 57),Z3519,(R Z5005 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5044 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1075,Z5764,Z1075,Z1075⟩,Z2171,Z3616⟩,⟨⟨Z298,(R (R Z5144 u20 20) u84 84),Z298,Z298⟩,⟨Z1355,(R Z6754 u28 28),Z1355,Z1355⟩,Z2560,Z3881⟩,⟨⟨(R u90 Z486 90),Z5288,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1741,(R Z7252 u28 28),Z1741,Z1741⟩,(R u127 Z2865 127),Z4340⟩,⟨⟨(R u7 Z722 7),(R Z5608 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1924,Z3335,(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5069 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5809 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R u108 Z2289 108) u112 112) u124 124),Z3708⟩,⟨⟨(R u71 Z331 71),(R (R Z5168 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1487,Z6824,Z1487,Z1487⟩,Z2656,Z4098⟩,⟨⟨(R u76 Z580 76),(R Z5433 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1762,Z7443,Z1762,Z1762⟩,(R u57 Z2948 57),(R Z4430 u96 96)⟩,⟨⟨(R Z780 u12 12),(R (R Z5647 u96 96) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1993 7),Z3385,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5847 u112 112) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2356 62),Z3763⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5188 u20 20) u84 84) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1559,Z6875,Z1559,Z1559⟩,(R u52 Z2680 52),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z629,Z5484,Z629,Z629⟩,⟨Z1818,(R Z7647 u28 28),Z1818,Z1818⟩,(R u57 Z3034 57),Z4474⟩,⟨⟨(R u90 Z895 90),(R Z5695 u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2048,Z3445,(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z6539 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2463,Z3858⟩,⟨⟨Z458,(R (R Z5245 u96 96) u124 124),Z458,Z458⟩,⟨(R u65 Z1692 65),Z7017,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2774 62),Z4214⟩,⟨⟨Z658,(R Z5557 u124 124),Z658,Z658⟩,⟨Z1879,(R Z7760 u28 28),Z1879,Z1879⟩,(R u128 (R u127 Z3242 127) 128),Z4540⟩,⟨⟨(R Z966 u84 84),(R Z5732 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2115 121),Z3528,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5054 u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z5769 u112 112),Z1098,Z1098⟩,Z2204,Z3642⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,Z6772,Z1388,Z1388⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z3963 u120 120)⟩,⟨⟨(R u76 Z520 76),(R (R Z5296 u112 112) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1749,Z7300,Z1749,Z1749⟩,(R u52 Z2884 52),(R Z4364 u124 124)⟩,⟨⟨(R u71 Z739 71),(R (R Z5615 u96 96) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1950,Z3352,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z5820 u112 112) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2318,Z3716⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6840 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2662 u116 116),(R Z4112 u120 120)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5461 u120 120),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1770,Z7454,Z1770,Z1770⟩,(R u121 Z2961 121),(R Z4440 u96 96)⟩,⟨⟨(R u1 Z814 1),Z5655,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2016 71),Z3412,(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5855 u124 124),Z1182,Z1182⟩,(R u62 Z2364 62),Z3782⟩,⟨⟨(R u1 Z389 1),Z5214,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1598 127),(R Z6922 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2735,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z637,(R Z5496 u120 120),Z637,Z637⟩,⟨(R u52 Z1828 52),Z7698,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z3058 121),Z4484⟩,⟨⟨(R u90 Z908 90),(R Z5702 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,(R (R Z2077 u112 112) u120 120),Z3454,(R Z4976 u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5127 u20 20) u84 84),Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6718,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2507,Z3862⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5256 u124 124),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u65 Z1700 65),Z7073,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2783 62),Z4236⟩,⟨⟨Z675,(R (R Z5570 u112 112) u124 124),Z675,Z675⟩,Z1900,(R u128 (R u127 Z3246 127) 128),Z4560⟩,⟨⟨Z1044,Z5739,Z1044,Z1044⟩,(R u121 Z2123 121),Z3545,(R Z5018 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5033 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1054,(R Z5745 u124 124),Z1054,Z1054⟩,Z2136,Z3591⟩,⟨⟨Z288,(R (R Z5134 u20 20) u84 84),Z288,Z288⟩,⟨(R u90 Z1316 90),Z6735,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨(R u90 Z476 90),(R Z5266 u124 124),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1712,Z7191,Z1712,Z1712⟩,(R u62 Z2792 62),(R Z4246 u124 124)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5584 u120 120) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1911,(R u127 (R Z3263 u125 125) 127),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5062 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R Z5783 u120 120),Z1105,Z1105⟩,(R u108 Z2222 108),Z3663⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5155 u20 20) u84 84) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,Z6788,Z1393,Z1393⟩,Z2613,(R Z4072 u96 96)⟩,⟨⟨Z545,Z5303,Z545,Z545⟩,⟨Z1755,Z7378,Z1755,Z1755⟩,(R u57 Z2936 57),(R Z4396 u112 112)⟩,⟨⟨(R u71 Z749 71),(R (R Z5630 u96 96) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1972 u110 110),Z3372,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5094 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z5830 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2342 u110 110) u125 125),Z3738⟩,⟨⟨(R u7 Z340 7),(R (R Z5179 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1515 62),Z6856,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u52 Z2668 52),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u76 Z593 76),(R Z5474 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1794,(R Z7589 u28 28),Z1794,Z1794⟩,(R u62 (R u57 Z2970 57) 62),(R Z4454 u96 96)⟩,⟨⟨(R u65 Z847 65),Z5676,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2030,Z3424,(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1205 u20 20),(R (R Z5866 u120 120) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2402,Z3825⟩,⟨⟨(R u65 Z424 65),Z5229,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1630 u64 64),Z6939,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2758,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩,⟨⟨Z650,(R Z5509 u96 96),Z650,Z650⟩,⟨Z1845,(R Z7734 u28 28),Z1845,Z1845⟩,(R u62 (R u57 Z3130 57) 62),(R Z4502 u120 120)⟩,⟨⟨Z932,(R Z5714 u120 120),Z932,Z932⟩,Z2083,Z3503,Z5002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5039 u112 112) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,(R Z5758 u120 120),Z1070,Z1070⟩,(R Z2160 u44 44),Z3613⟩,⟨⟨Z294,(R (R (R Z5141 u20 20) u84 84) u112 112),Z294,Z294⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6743,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u121 Z2548 121),Z3877⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5277,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1729,Z7243,Z1729,Z1729⟩,(R Z2850 u63 63),Z4330⟩,⟨⟨(R u7 Z713 7),(R Z5598 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1921,Z3323,Z4598⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5802,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u108 (R u76 Z2272 76) 108),Z3677⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1469,Z6811,Z1469,Z1469⟩,Z2632,Z4086⟩,⟨⟨(R u76 Z577 76),(R Z5308 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1759,Z7437,Z1759,Z1759⟩,(R u57 Z2942 57),(R Z4414 u124 124)⟩,⟨⟨Z774,(R Z5639 u96 96),Z774,Z774⟩,(R u7 Z1986 7),Z3378,Z4680⟩⟩,⟨⟨⟨Z88,(R (R Z5098 u20 20) u84 84),Z88,Z88⟩,⟨(R u71 Z1167 71),(R (R Z5840 u112 112) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2347 u125 125),Z3759⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1554,Z6866,Z1554,Z1554⟩,(R u52 Z2674 52),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨Z621,(R Z5478 u120 120),Z621,Z621⟩,⟨Z1813,Z7634,Z1813,Z1813⟩,(R u57 Z3022 57),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z5691 u112 112) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2042,Z3430,(R (R (R Z4919 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6305,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u127 Z2439 127),Z3835⟩,⟨⟨(R u65 Z431 65),(R Z5237 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z6986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2769 u118 118) u125 125),(R Z4204 u96 96)⟩,⟨⟨Z654,(R (R Z5519 u96 96) u124 124),Z654,Z654⟩,⟨(R Z1867 u116 116),(R Z7745 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u62 Z3191 62),Z4524⟩,⟨⟨Z958,Z5728,Z958,Z958⟩,(R u57 Z2097 57),Z3521,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5045 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R Z5765 u120 120),Z1076,Z1076⟩,(R u108 Z2177 108),Z3618⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1358,Z6756,Z1358,Z1358⟩,(R u52 Z2576 52),Z3927⟩,⟨⟨Z493,(R Z5289 u120 120),Z493,Z493⟩,⟨Z1743,Z7273,Z1743,Z1743⟩,(R u127 Z2866 127),Z4354⟩,⟨⟨(R u7 Z723 7),(R Z5609 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1937,Z3337,(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5812 u124 124),Z1129,Z1129⟩,Z2295,Z3710⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1490,Z6832,Z1490,Z1490⟩,Z2659,Z4102⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5440 u96 96) u120 120),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1763,(R Z7444 u28 28),Z1763,Z1763⟩,(R u121 Z2955 121),(R Z4432 u96 96)⟩,⟨⟨(R u76 Z785 76),(R (R Z5648 u96 96) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u7 Z1995 7),Z3386,Z4696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5103 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5848 u112 112) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2358 62),Z3775⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u127 Z1592 127),Z6892,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u52 Z2683 52),(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z631,(R Z5485 u120 120),Z631,Z631⟩,⟨(R u52 Z1821 52),Z7654,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u127 (R u121 Z3055 121) 127),Z4476⟩,⟨⟨Z897,(R Z5696 u124 124),Z897,Z897⟩,Z2053,Z3446,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5123 u20 20) u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6549 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R (R Z2475 u44 44) u64 64),Z3859⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5251 u112 112),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u65 Z1694 65),(R Z7058 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2777 62),Z4218⟩,⟨⟨Z659,Z5562,Z659,Z659⟩,⟨Z1893,(R Z7762 u28 28),Z1893,Z1893⟩,(R u128 (R u127 Z3243 127) 128),(R Z4544 u120 120)⟩,⟨⟨(R Z967 u84 84),(R (R Z5735 u112 112) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2117 121),Z3530,(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5058 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R (R Z5771 u112 112) u120 120),Z1100,Z1100⟩,Z2207,Z3644⟩,⟨⟨(R u71 Z319 71),(R (R Z5151 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1389,Z6774,Z1389,Z1389⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u76 Z522 76),Z5298,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1750,Z7332,Z1750,Z1750⟩,(R u52 Z2885 52),(R Z4372 u96 96)⟩,⟨⟨(R u71 Z742 71),(R Z5617 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1951,Z3353,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5090 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z5821 u112 112) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2320,Z3722⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6841 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2663 u116 116),(R Z4114 u124 124)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5465,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1773,Z7461,Z1773,Z1773⟩,(R u121 Z2962 121),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5656 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u71 Z2018 71),Z3413,(R (R Z4722 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5109 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1184,(R Z5857 u120 120),Z1184,Z1184⟩,(R u62 Z2365 62),Z3801⟩,⟨⟨(R u1 Z392 1),(R Z5219 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1600 u96 96),Z6923,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2740,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z644,Z5499,Z644,Z644⟩,⟨(R u52 Z1830 52),Z7713,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z3059 121),Z4490⟩,⟨⟨Z909,(R Z5703 u124 124),Z909,Z909⟩,(R Z2078 u112 112),Z3470,(R Z4977 u124 124)⟩⟩,⟨⟨⟨Z263,(R (R Z5128 u20 20) u84 84),Z263,Z263⟩,⟨(R u121 Z1274 121),Z6724,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u57 Z2512 57),Z3863⟩,⟨⟨(R u76 Z467 76),Z5259,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u65 Z1701 65),(R Z7132 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2786 62),Z4238⟩,⟨⟨Z676,Z5572,Z676,Z676⟩,Z1902,(R u128 (R u127 Z3247 127) 128),(R Z4562 u112 112)⟩,⟨⟨Z1046,(R Z5740 u120 120),Z1046,Z1046⟩,(R u121 Z2125 121),Z3550,(R Z5019 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5034 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1058,(R Z5747 u120 120),Z1058,Z1058⟩,Z2145,Z3594⟩,⟨⟨Z290,(R (R (R Z5135 u20 20) u84 84) u120 120),Z290,Z290⟩,⟨(R u90 Z1328 90),Z6740,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5273,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1713,(R Z7192 u28 28),Z1713,Z1713⟩,Z2825,Z4316⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5591 u96 96) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1914,Z3317,(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5063 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5784 u124 124),Z1108,Z1108⟩,(R u108 Z2224 108),Z3666⟩,⟨⟨(R u71 Z325 71),(R (R Z5159 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6792,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u52 Z2619 52),Z4074⟩,⟨⟨(R u76 Z574 76),(R Z5304 u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1756,(R Z7413 u28 28),Z1756,Z1756⟩,(R u57 Z2938 57),Z4400⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5635 u96 96) u112 112) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1974 u110 110) u118 118),Z3373,(R (R Z4662 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z5832 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2344 u110 110) u125 125),Z3739⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1516 62),Z6858,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u52 Z2669 52),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨Z599,Z5475,Z599,Z599⟩,⟨Z1797,(R Z7592 u28 28),Z1797,Z1797⟩,(R u62 (R u57 Z2971 57) 62),(R Z4456 u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5680 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2035,Z3425,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5116 u20 20) u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5869 u120 120) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2403,Z3829⟩,⟨⟨(R u65 Z427 65),(R Z5232 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6971,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2761,(R (R (R Z4182 u20 20) u84 84) u124 124)⟩,⟨⟨Z651,(R Z5511 u96 96),Z651,Z651⟩,⟨(R u108 Z1849 108),(R Z7736 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4506 u124 124)⟩,⟨⟨Z935,(R Z5715 u124 124),Z935,Z935⟩,(R u57 Z2086 57),Z3505,Z5003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5040 u112 112) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,(R Z5759 u124 124),Z1072,Z1072⟩,(R Z2162 u44 44),Z3614⟩,⟨⟨Z295,(R (R Z5142 u20 20) u84 84),Z295,Z295⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6749,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u121 Z2550 121),Z3878⟩,⟨⟨(R u90 Z483 90),(R Z5282 u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1732,(R Z7248 u28 28),Z1732,Z1732⟩,(R u127 Z2862 127),Z4334⟩,⟨⟨(R u7 Z716 7),(R (R Z5605 u96 96) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1922,Z3325,Z4602⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5067 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5803,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u108 (R u76 Z2277 76) 108),Z3689⟩,⟨⟨(R u71 Z329 71),(R (R Z5166 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1470,Z6813,Z1470,Z1470⟩,Z2651,Z4092⟩,⟨⟨(R u76 Z578 76),(R (R Z5310 u120 120) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1760,Z7439,Z1760,Z1760⟩,(R u57 Z2943 57),(R Z4424 u96 96)⟩,⟨⟨Z778,(R (R Z5640 u96 96) u120 120),Z778,Z778⟩,(R u7 Z1990 7),Z3382,(R Z4681 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5841 u112 112) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2351 62),Z3760⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5185 u20 20) u84 84) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1555,Z6868,Z1555,Z1555⟩,(R u52 Z2677 52),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z625,(R Z5479 u124 124),Z625,Z625⟩,⟨Z1814,Z7636,Z1814,Z1814⟩,(R u57 Z3032 57),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R u65 Z856 65),Z5693,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2044,Z3441,Z4923⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5120 u20 20) u84 84) u96 96) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6345,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R u127 Z2444 127),Z3840⟩,⟨⟨Z436,(R Z5241 u96 96),Z436,Z436⟩,⟨(R u1 Z1672 1),(R Z6992 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2770 u118 118) u125 125),Z4206⟩,⟨⟨Z655,(R Z5525 u112 112),Z655,Z655⟩,⟨Z1871,(R Z7749 u28 28),Z1871,Z1871⟩,(R u62 Z3193 62),(R Z4526 u112 112)⟩,⟨⟨Z961,(R Z5729 u120 120),Z961,Z961⟩,(R u57 Z2099 57),Z3524,(R Z5009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5051 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5766 u124 124),Z1079,Z1079⟩,(R (R Z2187 u110 110) u122 122),Z3619⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5146 u20 20) u84 84) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1364 u28 28),Z6757,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2585,Z3939⟩,⟨⟨(R Z514 u12 12),(R Z5290 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1744,(R Z7297 u28 28),Z1744,Z1744⟩,(R u127 Z2868 127),(R Z4360 u120 120)⟩,⟨⟨(R u7 Z725 7),(R Z5613 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1945,Z3341,Z4628⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R (R Z5814 u120 120) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2310,Z3712⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5170 u20 20) u84 84) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6834,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2660 u116 116),Z4108⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5447 u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1764,(R Z7446 u28 28),Z1764,Z1764⟩,(R u121 Z2956 121),(R Z4434 u96 96)⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,(R u7 Z1996 7),Z3388,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5105 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2360 62),Z3776⟩,⟨⟨(R u71 Z368 71),Z5210,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u127 Z1594 127),(R Z6907 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2719,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨Z632,(R (R Z5491 u112 112) u120 120),Z632,Z632⟩,⟨Z1822,Z7668,Z1822,Z1822⟩,(R u127 (R u121 Z3056 121) 127),Z4478⟩,⟨⟨(R u90 Z899 90),(R Z5699 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2057,Z3447,(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6551 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R (R Z2477 u44 44) u64 64),Z3860⟩,⟨⟨(R Z462 u12 12),Z5254,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1695 65),Z7059,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2780 62),Z4222⟩,⟨⟨Z663,(R Z5564 u124 124),Z663,Z663⟩,⟨Z1894,Z7777,Z1894,Z1894⟩,(R u128 (R u127 Z3244 127) 128),Z4554⟩,⟨⟨Z1023,(R (R Z5736 u112 112) u124 124),Z1023,Z1023⟩,(R u121 Z2119 121),Z3531,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5059 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R (R Z5772 u112 112) u124 124),Z1101,Z1101⟩,(R Z2210 u44 44),Z3645⟩,⟨⟨(R u71 Z320 71),(R (R Z5152 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,Z6780,Z1390,Z1390⟩,(R (R Z2610 u116 116) u122 122),Z4056⟩,⟨⟨(R u76 Z523 76),Z5299,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1751,(R Z7353 u28 28),Z1751,Z1751⟩,(R u52 Z2897 52),Z4374⟩,⟨⟨(R u71 Z745 71),(R (R Z5622 u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1957,Z3355,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5091 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),Z5823,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2334,Z3733⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5175 u20 20) u84 84) u112 112) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1504 62),(R Z6843 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2664 u116 116),(R Z4116 u124 124)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5466 u112 112),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1787,Z7469,Z1787,Z1787⟩,(R u121 Z2963 121),(R Z4448 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5659,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2022 71),Z3415,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5111 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1196,(R Z5858 u124 124),Z1196,Z1196⟩,(R u62 Z2367 62),Z3805⟩,⟨⟨(R u1 Z398 1),(R Z5220 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z6925,Z1614,Z1614⟩,Z2741,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z646,(R Z5501 u124 124),Z646,Z646⟩,⟨Z1831,Z7718,Z1831,Z1831⟩,(R u121 Z3060 121),Z4494⟩,⟨⟨(R u90 Z910 90),(R (R Z5705 u120 120) u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,(R (R Z2080 u112 112) u120 120),Z3471,(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5130 u20 20) u84 84),Z267,Z267⟩,⟨(R u121 Z1277 121),Z6726,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2518 57),Z3864⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5260,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z1703 65),Z7145,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2787 62),Z4240⟩,⟨⟨Z680,(R Z5574 u120 120),Z680,Z680⟩,Z1903,(R u127 Z3255 127),(R Z4564 u112 112)⟩,⟨⟨Z1047,(R Z5741 u124 124),Z1047,Z1047⟩,(R u121 Z2126 121),Z3572,(R Z5027 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18152 ok18152)
