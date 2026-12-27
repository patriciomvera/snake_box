import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s24286 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918826688061177896) (lf 90117) (lf 90117)) (node (lf 10994736873683535806474) (lf 8855473095452583051340) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12544182333624451366932) (lf 7453340374375221149722) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211543)) (node (node (lf 112160656171140) (lf 12080283700) (lf 112160656171140) (lf 112160656171140)) (node (lf 12148170901) (lf 6493929528659879837704) (lf 12148170901) (lf 12148170901)) (node (lf 69825364451415) (lf 8781505954281794551846) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 118757323341960) (lf 117660227125306) (lf 118757323341960) (lf 118757323341960)) (node (lf 5570617411) (lf 6272559594774731063308) (lf 5570617411) (lf 5570617411)) (node (lf 16712081637) (lf 1071961172301561918) (lf 16712081637) (lf 16712081637)) (lf 3506559)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 7453223277486374420500) (lf 129206375243971) (lf 129206375243971)) (lf 8523817079) (lf 1116978477548503068))) (node (node (node (lf 1597603) (lf 9371909852132142661672) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1117015860944044116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270019068054) (lf 7453340377673756033056) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227941)) (node (node (lf 5436088337) (lf 8486421107193269551156) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 7305649318299359805448) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709555343520) (lf 7010555475006696325162) (lf 123709555343520) (lf 123709555343520)) (lf 3162463)) (node (node (lf 119859250954395) (lf 15301640264) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042021443) (lf 6125012663782550487052) (lf 55531042021443) (lf 55531042021443)) (lf 131407411962059) (lf 756690504942682140)) (node (node (lf 125906229469349) (lf 1117004865827602504) (lf 125906229469349) (lf 125906229469349)) (node (lf 114362968260804) (lf 909808494898135060) (lf 114362968260804) (lf 114362968260804)) (lf 17114783927) (lf 1144000075715477532))) (node (node (node (lf 13221568645) (lf 119858310889516) (lf 13221568645) (lf 13221568645)) (node (lf 1958079) (lf 9150621006130030886998) (lf 1958079) (lf 1958079)) (node (lf 12691900407449987498056) (lf 7453250307880231714852) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3178801)) (node (node (lf 46732801187861) (lf 8855473082258443518004) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 7231916385199915925512) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 8781505959779352690736) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 720662262378037388) (lf 15033172052) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630151028807) (lf 7453250294686092181516) (lf 56630151028807) (lf 56630151028807)) (lf 13503584176538450182222) (lf 8633886960198017777692)) (node (node (lf 10847144912192639614982) (lf 1144037459110920264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843434573) (lf 7969741119849947774998) (lf 62127843434573) (lf 62127843434573)) (lf 140204243271870) (lf 9371981903129110954012))) (node (node (node (lf 9740205152082650513412) (lf 963864884029325356) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3959857203) (lf 9150666047623862812768) (lf 3959857203) (lf 3959857203)) (node (lf 745557) (lf 7969885242734605287460) (lf 745557) (lf 745557)) (lf 3522875)) (node (node (lf 12282159251) (lf 128655075131446) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 7969876220142187741192) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 7969876249829001691198) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473779)) (node (node (lf 1297089471455658000) (lf 125358956118106) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 40136939708425) (lf 909804096851623948) (lf 40136939708425) (lf 40136939708425)) (lf 16175194321) (lf 112160655638556)) (node (node (lf 2751782921) (lf 1117004865827668044) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 7969903249436533407766) (lf 5839167571) (lf 5839167571)) (lf 3293449) (lf 102265856147496)))) (node (node (node (node (lf 155659) (lf 918826688598081576) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 981902372551442516) (lf 129204227498147) (lf 129204227498147)) (node (lf 48934106488855) (lf 7453376403172240179226) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 139275) (lf 125356405981236) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 8781325793804024987656) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 7969876236634862157862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624713411) (lf 7305577262904345001996) (lf 13624713411) (lf 13624713411)) (node (lf 136355549855972) (lf 7969930296323065118788) (lf 136355549855972) (lf 136355549855972)) (lf 1144006672784883723)) (node (node (lf 55528894341157) (lf 139653412798566) (lf 55528894341157) (lf 55528894341157)) (node (lf 128656552321218) (lf 7010555462912068419604) (lf 128656552321218) (lf 128656552321218)) (lf 8523800679) (lf 8486421093999130017820))) (node (node (node (lf 1409359877) (lf 8855446054063609479208) (lf 1409359877) (lf 1409359877)) (node (lf 11879686285) (lf 1053968763756265556) (lf 11879686285) (lf 11879686285)) (node (lf 1777753) (lf 7453376406470775062560) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 1812111379) (lf 1035926877187506228) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 738665111987978248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778806339) (lf 7453340383171314171946) (lf 6778806339) (lf 6778806339)) (lf 3342687)) (node (node (lf 18143888236557) (lf 17046683720) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 7969687071156861091852) (lf 55531042086981) (lf 55531042086981)) (lf 129207784521898) (lf 7527046286976412385308)) (node (node (lf 125906229436549) (lf 126450682986568) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 7969687076654419230742) (lf 5436465227) (lf 5436465227)) (lf 9372063017957162926262) (lf 8265123215508996046876))) (node (node (node (lf 11074183301) (lf 128654404042796) (lf 11074183301) (lf 11074183301)) (node (lf 62125695672337) (lf 9371954915616207143002) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711885015) (lf 7453277329477995986980) (lf 16711885015) (lf 16711885015)) (lf 3309873)) (node (node (lf 10182981059645083369476) (lf 9372062981116543303732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1414162721943142426) (lf 7969786148149640167432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848542244) (lf 7969876242132420296752) (lf 195719848542244) (lf 195719848542244)) (lf 3260783)) (node (node (lf 6375612447) (lf 16107044948) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 7969786150348663422988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203907735783) (lf 819740899725983772)) (node (node (lf 15503532199) (lf 1144040757645852744) (lf 15503532199) (lf 15503532199)) (node (lf 62128917192781) (lf 7453250300183650320406) (lf 62128917192781) (lf 62128917192781)) (lf 3162371) (lf 94569274638376))) (node (node (node (lf 106507) (lf 9150566939844758159404) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 9372063008604333998182) (lf 12148170915) (lf 12148170915)) (node (lf 794701) (lf 909817290991157284) (lf 794701) (lf 794701)) (lf 3277119)) (node (node (lf 10805764245) (lf 100061195862070) (lf 10805764245) (lf 10805764245)) (node (lf 1432179320012849182) (lf 7969885227341442498568) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 16577847527) (lf 7969885257028256448574) (lf 16577847527) (lf 16577847527)) (lf 3408249)) (node (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 7453160227091591118868) (lf 48933703852101) (lf 48933703852101)) (lf 974947) (lf 123155772080156)) (node (node (lf 3288670217) (lf 8265123241897275113548) (lf 3288670217) (lf 3288670217)) (node (lf 14698602707) (lf 6125039693076896153626) (lf 14698602707) (lf 14698602707)) (lf 3244301) (lf 11274879016)))) (node (node (node (node (lf 548883) (lf 1008898681950863400) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1008926169741606996) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215052822) (lf 972862188216320026) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277083)) (node (node (lf 9961593097067841011718) (lf 136351522422836) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 4228309015) (lf 7231844327605877866504) (lf 4228309015) (lf 4228309015)) (node (lf 53332690018385) (lf 7674737338654227218470) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 85232590831888008332066826) (lf 1008908577555513402) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 666609716973174796) (lf 14161600707) (lf 14161600707)) (node (lf 136355549855912) (lf 7969930297422576746566) (lf 136355549855912) (lf 136355549855912)) (lf 14362001415)) (node (node (lf 95119098552483) (lf 136355548954736) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388921925) (lf 7969849205141493235732) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 963856087936303132))) (node (node (node (lf 2483134469) (lf 8264952087519248678956) (lf 2483134469) (lf 2483134469)) (node (lf 1450151) (lf 1080992560946430036) (lf 1450151) (lf 1450151)) (node (lf 53332287348809) (lf 8781559994178788212768) (lf 53332287348809) (lf 53332287348809)) (lf 3162411)) (node (node (lf 12013707411) (lf 9371909858729212428340) (lf 12013707411) (lf 12013707411)) (node (lf 3691421737) (lf 7305658325498614562824) (lf 3691421737) (lf 3691421737)) (node (lf 15504023779) (lf 7674755355251759988778) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 18143888187405) (lf 123158993305676) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358017388738) (lf 7305631306099873546252) (lf 125358017388738) (lf 125358017388738)) (lf 69826572574827) (lf 98966515908636)) (node (node (lf 8412526037914533249156) (lf 139646433132616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302214727) (lf 6125057705276382412822) (lf 5302214727) (lf 5302214727)) (lf 16712122584) (lf 9371927859933582409756))) (node (node (node (lf 73735) (lf 94563637723180) (lf 73735) (lf 73735)) (node (lf 1369155862660448272) (lf 9150666044325327929434) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 6376087627) (lf 7453340379872779288612) (lf 6376087627) (lf 6376087627)) (lf 3178809)) (node (node (lf 12147925125) (lf 12214403126) (lf 12147925125) (lf 12147925125)) (node (lf 855786745484361882) (lf 7453340364479616499720) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369543845) (lf 7674755358550294872112) (lf 15369543845) (lf 15369543845)) (lf 3375473)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 8781505939988143390732) (lf 127008023044291) (lf 127008023044291)) (lf 17114718443) (lf 8486322014807327686684)) (node (node (lf 15503646887) (lf 1144046255204073544) (lf 15503646887) (lf 15503646887)) (node (lf 101553901350691461298454544) (lf 7969786155846221561878) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3252619) (lf 8633850937998068514856))) (node (node (node (lf 1155085) (lf 9150620983040286703660) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 5460866824533992112136) (lf 12282388627) (lf 12282388627)) (node (lf 630813) (lf 7305703377987562766374) (lf 630813) (lf 630813)) (lf 3457347)) (node (node (lf 14563942551) (lf 1053942375477051446) (lf 14563942551) (lf 14563942551)) (node (lf 140200551866551) (lf 7969930263337716285448) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 7969903271426765963326) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 11476967587) (lf 128657893703776) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039095364) (lf 7305604288900155785236) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2023651) (lf 131951865233436)) (node (node (lf 97318121808009) (lf 8486511192379956658252) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698569875) (lf 7969714100451206758426) (lf 14698569875) (lf 14698569875)) (lf 3244303) (lf 119858042454056)))) (node (node (node (node (lf 1335429) (lf 1144006672785244200) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 1026943867054456916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 118211661586583) (lf 7969741125347505913888) (lf 118211661586583) (lf 118211661586583)) (lf 3244321)) (node (node (lf 2214731785) (lf 1008905279020531764) (lf 2214731785) (lf 2214731785)) (node (lf 30239992635415) (lf 7969714090555602108424) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622460577) (lf 909818390502785062) (lf 123709622460577) (lf 123709622460577)) (lf 3359063)) (node (node (lf 120409073885339) (lf 688200) (lf 120409073885339) (lf 120409073885339)) (node (lf 8338874188302428700867) (lf 6493929530858903093260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 8781623067663315697738) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 16643981323)) (node (node (lf 125906229436579) (lf 981896874993221704) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724082885) (lf 7453376399873705295892) (lf 114912724082885) (lf 114912724082885)) (lf 16712130775) (lf 1035913683047972892))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 1144050653250650196) (lf 1564843) (lf 1564843)) (node (lf 66526963769429) (lf 7969741127546529169444) (lf 66526963769429) (lf 66526963769429)) (lf 3309867)) (node (node (lf 14161207443) (lf 8486511179185817124916) (lf 14161207443) (lf 14161207443)) (node (lf 171527438237736) (lf 747672311242735624) (lf 171527438237736) (lf 171527438237736)) (node (lf 15772475619) (lf 972870984309342250) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 10537361549) (lf 136353133035596) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878448541828) (lf 7010510422517748121612) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438324327) (lf 8043591149838238384156)) (node (node (lf 56628540153895) (lf 1035951066443415624) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 7453223278585886048278) (lf 7449731143) (lf 7449731143)) (lf 1720444884563640414) (lf 9150611967044938924060))) (node (node (node (lf 1122313) (lf 918828887621337132) (lf 1122313) (lf 1122313)) (node (lf 132503030833321) (lf 8855473106447699329120) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698561690) (lf 7453367401470543560740) (lf 14698561690) (lf 14698561690)) (lf 3309881)) (node (node (lf 10256777031044682629126) (lf 119858981978166) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482925) (lf 8781505937789120135176) (lf 1482925) (lf 1482925)) (node (lf 13208400242012121219142) (lf 972874282844225584) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3482023)) (node (node (lf 1297054836638056464) (lf 131955757547606) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15436792007) (lf 8781532961585907662860) (lf 15436792007) (lf 15436792007)) (lf 62129856716849) (lf 837755298235498524)) (node (node (lf 2751782949) (lf 1008918473160163404) (lf 2751782949) (lf 2751782949)) (node (lf 16107839692) (lf 8781505945485701529622) (lf 16107839692) (lf 16107839692)) (lf 3178761) (lf 6863008542915004121128))) (node (node (node (lf 81000834017446539126980612) (lf 102266661453876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 5682263782215928414216) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701911) (lf 7231979452087373643814) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 14563844233) (lf 9371999931821271629878) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 5682263784414951669772) (lf 1597507) (lf 1597507)) (node (lf 15504023721) (lf 936853182406590526) (lf 15504023721) (lf 15504023721)) (lf 3383707)) (node (node (lf 15235080355) (lf 126459138850916) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 6125039689778361270292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859763) (lf 85767544700956)) (node (node (lf 792726454291169416) (lf 9371954907919625748556) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5973385285) (lf 7969741122048971030554) (lf 5973385285) (lf 5973385285)) (lf 3178773) (lf 128654135607336))))) (node (node (node (node (node (lf 155653) (lf 92364614467624) (lf 155653) (lf 155653)) (node (lf 10994736881380184383498) (lf 8855491109851092566092) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1761367) (lf 7969849208440028119066) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 112161729912964) (lf 117659824472116) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 7305586267904576503816) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451407) (lf 7305793449980110340134) (lf 69825364451407) (lf 69825364451407)) (lf 3424585)) (node (node (lf 118757994446984) (lf 119859250413626) (lf 118757994446984) (lf 118757994446984)) (node (lf 6644359235) (lf 6493920523659648335884) (lf 6644359235) (lf 6644359235)) (node (lf 16175112361) (lf 7674737355146901635140) (lf 16175112361) (lf 16175112361)) (lf 3539327)) (node (node (lf 29140078370853) (lf 128658296356966) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 7010510426915794632724) (lf 129207314784459) (lf 129207314784459)) (lf 8121147495) (lf 918820091528314908))) (node (node (node (lf 106663500726404) (lf 9371927866530652176424) (lf 106663500726404) (lf 106663500726404)) (node (lf 11611234445) (lf 1144037459110920276) (lf 11611234445) (lf 11611234445)) (node (lf 9076770979996205891734) (lf 8781505950983259668512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309861)) (node (node (lf 5436219409) (lf 963869282075836468) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 7453223270889304653832) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709555343520) (lf 7453277332776530870314) (lf 123709555343520) (lf 123709555343520)) (lf 3244383)) (node (node (lf 119859250946194) (lf 15435874376) (lf 119859250946194) (lf 119859250946194)) (node (lf 46734412161093) (lf 7231817308207136849932) (lf 46734412161093) (lf 46734412161093)) (lf 130857656139978) (lf 8043537106642709839900)) (node (node (lf 125905424130181) (lf 117653516222536) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362968260748) (lf 972858889681436692) (lf 114362968260748) (lf 114362968260748)) (lf 16577781975) (lf 8043744272225569259548))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176731369638) (lf 9371981935014948159574) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12691900407449987481672) (lf 7969759141945038684196) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3211569)) (node (node (lf 46732801122309) (lf 9371981916323250487348) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 7305703361494888349704) (lf 32439015923739) (lf 32439015923739)) (node (lf 8634112179769926238370) (lf 7305793455477668479024) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 2214846491) (lf 15301640276) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 7969759128750899150860) (lf 56630687899719) (lf 56630687899719)) (lf 132507192090855) (lf 9371756723147742019612)) (node (node (lf 100616656707747) (lf 1117018059967332424) (lf 100616656707747) (lf 100616656707747)) (node (lf 62128917192783) (lf 747680007824130070) (lf 62128917192783) (lf 62128917192783)) (lf 17114775742) (lf 8855491083462813499420))) (node (node (node (lf 9740205152083120300038) (lf 1008900880974118956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 9372026976508780085344) (lf 3959873587) (lf 3959873587)) (node (lf 745549) (lf 8781541981979301953572) (lf 745549) (lf 745549)) (lf 3162431)) (node (node (lf 14429642899) (lf 131953610063926) (lf 14429642899) (lf 14429642899)) (node (lf 34638576148511) (lf 8781532959386884407304) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911075) (lf 8781532989073698357310) (lf 16040911075) (lf 16040911075)) (lf 3539315)) (node (node (lf 15100813469) (lf 126458467762266) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 8781559983183671934988) (lf 48933703852103) (lf 48933703852103)) (lf 16175194289) (lf 10469670940)) (node (node (lf 3288670245) (lf 1144026463994544204) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 8781559988681230073878) (lf 6107603027) (lf 6107603027)) (lf 3326217) (lf 8264979106917989695528)))) (node (node (node (node (lf 286731) (lf 8412634124301227360296) (lf 286731) (lf 286731)) (node (lf 15771984035) (lf 1035945568885194836) (lf 15771984035) (lf 15771984035)) (node (lf 52232641372183) (lf 7969903251635556663322) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 253969) (lf 126455917625396) (lf 253969) (lf 253969)) (node (lf 4228309043) (lf 5903651732698609958920) (lf 4228309043) (lf 4228309043)) (node (lf 105785658228184424395685918) (lf 882796792738512934) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244363)) (node (node (lf 32437673615379) (lf 131953878499386) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161584323) (lf 7453151215494289850380) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664420122792) (lf 8781587035567761784900) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 12080021515)) (node (node (lf 88253503491431971867082756) (lf 131957099724906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128657491853515) (lf 7453277320681902964756) (lf 128657491853515) (lf 128657491853515)) (lf 8523800663) (lf 8633995046589074866204))) (node (node (node (lf 2483101701) (lf 9150593959243499175976) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 1080990361923141716) (lf 11611185293) (lf 11611185293)) (node (lf 53332287348821) (lf 7674737335355692335136) (lf 53332287348821) (lf 53332287348821)) (lf 3260711)) (node (node (lf 1812127763) (lf 1116991671688134708) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 6494001586253917896712) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778806307) (lf 7969849217236121141290) (lf 6778806307) (lf 6778806307)) (lf 3514795)) (node (node (lf 2214830107) (lf 13690896460) (lf 2214830107) (lf 2214830107)) (node (lf 97926681079912863791333380) (lf 6051252709085342334988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071985919098699946) (lf 8043555121041219354652)) (node (node (lf 6641602578041397330052) (lf 128649974677576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465223) (lf 693636812295585814) (lf 5436465223) (lf 5436465223)) (lf 2039929) (lf 8412697168098940895260))) (node (node (node (lf 13221666949) (lf 131952938975276) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227708629008) (lf 9150612001129799385178) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16711950553) (lf 7969786163542802956324) (lf 16711950553) (lf 16711950553)) (lf 3391797)) (node (node (lf 12147925139) (lf 102266795671606) (lf 12147925139) (lf 12147925139)) (node (lf 12819325083) (lf 792708307516522504) (lf 12819325083) (lf 12819325083)) (node (lf 1603336999258325028) (lf 7453376415266868084784) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 2080595991) (lf 16643981396) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 7231979437793722482700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114734831) (lf 7896026204447548293148)) (node (node (lf 127005875314855) (lf 1080992560946430024) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192777) (lf 7969759134248457289750) (lf 62128917192777) (lf 62128917192777)) (lf 3187075) (lf 774711499716657192))) (node (node (node (lf 221195) (lf 8412724198492798189612) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 9150666053121420951658) (lf 12148170899) (lf 12148170899)) (node (lf 794653) (lf 972867685774458916) (lf 794653) (lf 794653)) (lf 3309887)) (node (node (lf 10134659209) (lf 963870381587464246) (lf 10134659209) (lf 10134659209)) (node (lf 1432213954964701214) (lf 7969903241739952013320) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 16040911047) (lf 891817186132803646) (lf 16040911047) (lf 16040911047)) (lf 3424633)) (node (node (lf 2885984291) (lf 139652607492186) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 6051225691885624573972) (lf 44535120437257) (lf 44535120437257)) (lf 811091) (lf 125354795368476)) (node (node (lf 92919941079177) (lf 8486484170782192386124) (lf 92919941079177) (lf 92919941079177)) (node (lf 14430134467) (lf 7231844337501482516506) (lf 14430134467) (lf 14430134467)) (lf 3293453) (lf 112161460944936)))) (node (node (node (node (lf 548899) (lf 1026913080728780840) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 1026940568519524436) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 7453223284083444187168) (lf 119311441748167) (lf 119311441748167)) (lf 3293467)) (node (node (lf 1140957193) (lf 139650057355316) (lf 1140957193) (lf 1140957193)) (node (lf 7986470967) (lf 7305631303900850290696) (lf 7986470967) (lf 7986470967)) (node (lf 53332690018337) (lf 7969885243834116915238) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 85232590957989897477251082) (lf 1026922976333430842) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (node (lf 136355549839528) (lf 972886377472131142) (lf 136355549839528) (lf 136355549839528)) (lf 15033171975)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921869) (lf 8781505944386189901844) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575) (lf 981870486714220572))) (node (node (node (lf 4630618117) (lf 9150395803058917769260) (lf 4630618117) (lf 4630618117)) (node (lf 1564849) (lf 1144042956669141076) (lf 1564849) (lf 1564849)) (node (lf 66526963769431) (lf 6494001601647080685604) (lf 66526963769431) (lf 66526963769431)) (lf 3195179)) (node (node (lf 14161191059) (lf 8265123228703135580212) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 7453232278088559411208) (lf 8120623157) (lf 8120623157)) (node (lf 15772459235) (lf 7969903260431649685546) (lf 15772459235) (lf 15772459235)) (lf 3457381)) (node (node (lf 88521223397525) (lf 125358016593996) (lf 88521223397525) (lf 88521223397525)) (node (lf 112163408068740) (lf 7453205258689818394636) (lf 112163408068740) (lf 112163408068740)) (lf 69826572574823) (lf 810733699665920028)) (node (node (lf 8412526040113556504708) (lf 981902372551442504) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989323) (lf 6272631657866327261206) (lf 6375989323) (lf 6375989323)) (lf 2089087) (lf 8412724189696705167388))) (node (node (node (lf 188423) (lf 963864884029227052) (lf 188423) (lf 188423)) (node (lf 11879686313) (lf 9372063002007264231514) (lf 11879686313) (lf 11879686313)) (node (lf 6376087579) (lf 7969849213937586257956) (lf 6376087579) (lf 6376087579)) (lf 3211577)) (node (node (lf 810733704834072708) (lf 112162400469046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1532085) (lf 7674701293364533772296) (lf 1532085) (lf 1532085)) (node (lf 125909249589412) (lf 7969903263730184568880) (lf 125909249589412) (lf 125909249589412)) (lf 3408241)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (node (lf 14362927298) (lf 7305793435686459179020) (lf 14362927298) (lf 14362927298)) (lf 17114718439) (lf 8633895967397272535068)) (node (node (lf 1035927981128999074) (lf 1144050653250650184) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 132506252353741) (lf 7453340372176197894166) (lf 132506252353741) (lf 132506252353741)) (lf 3293443) (lf 98967321215016))) (node (node (node (lf 42334217805837) (lf 9150638997438796218412) (lf 42334217805837) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 5682227753418909384712) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332690034775) (lf 7453277330577507614758) (lf 53332690034775) (lf 53332690034775)) (lf 3227973)) (node (node (lf 14563860617) (lf 8486466144289054965814) (lf 14563860617) (lf 14563860617)) (node (lf 17114325179) (lf 972852292611670024) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 909831584642318398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 12013838499) (lf 131956428636256) (lf 12013838499) (lf 12013838499)) (node (lf 12101460469257547055112) (lf 7453178241490100633620) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2023635) (lf 136349911810076)) (node (node (lf 11879653541) (lf 8634085144969901506636) (lf 11879653541) (lf 11879653541)) (node (lf 981902380672499858) (lf 7453223280784909303834) (lf 981902380672499858) (lf 981902380672499858)) (lf 3260687) (lf 123156577386536)))) (node (node (node (node (lf 1597573) (lf 8265105207707556298792) (lf 1597573) (lf 1597573)) (node (lf 1351104630041640972) (lf 1035951066443415636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804116066455) (lf 7453250305681208459296) (lf 135804116066455) (lf 135804116066455)) (lf 3277089)) (node (node (lf 3288473609) (lf 1144013269854912564) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 6125057697579801018376) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101264080) (lf 8781559997477323096102) (lf 15101264080) (lf 15101264080)) (lf 3424599)) (node (node (lf 120409073868947) (lf 14362001480) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 7453160222693544607756) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 972891875030270032) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1117010363385823243)) (node (node (lf 95119098552453) (lf 1008918473160097864) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082829) (lf 7969885233938512265236) (lf 114912724082829) (lf 114912724082829)) (lf 16712130743) (lf 1053928081825890332))) (node (node (node (lf 9463472261) (lf 11543314476) (lf 9463472261) (lf 9463472261)) (node (lf 1958059) (lf 8486484176279750525014) (lf 1958059) (lf 1958059)) (node (lf 66526426865737) (lf 747687704405524516) (lf 66526426865737) (lf 66526426865737)) (lf 3391789)) (node (node (lf 12013756563) (lf 9371954894725486215220) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058061565992) (lf 7453250292487068925960) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15504007363) (lf 7231979457584931782704) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 88521223348365) (lf 139651667968076) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358017388676) (lf 7231871351402665394188) (lf 125358017388676) (lf 125358017388676)) (lf 69826438291535) (lf 8264952078723155656732)) (node (node (lf 10846928731713944436742) (lf 1053965465221333064) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449862223) (lf 7969732112650693017622) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640382) (lf 9371972895929856196636))) (node (node (node (lf 9740061023700435124228) (lf 8043699245025388494892) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131953275011240) (lf 9371981940512506298464) (lf 131953275011240) (lf 131953275011240)) (node (lf 14698496154) (lf 7674728330355460833316) (lf 14698496154) (lf 14698496154)) (lf 3359035)) (node (node (lf 10256777044238822162438) (lf 123157516910646) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1482909) (lf 7305793433487435923464) (lf 1482909) (lf 1482909)) (node (lf 13208400242012121219110) (lf 7305793463174249873470) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359091)) (node (node (lf 10625756950164884652048) (lf 136353804124246) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126458200121538) (lf 7453376395475658784780) (lf 126458200121538) (lf 126458200121538)) (lf 202317723713616) (lf 8264979100320919928860)) (node (node (lf 22542605918217) (lf 1035940071327039564) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430988) (lf 7969876227838769135638) (lf 131956429430988) (lf 131956429430988)) (lf 3211529) (lf 100066832859176))) (node (node (node (lf 112710479093893) (lf 9150422829054728552500) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 5903624711100845686792) (lf 3557072917) (lf 3557072917)) (node (lf 53332690001951) (lf 7453340380972290916390) (lf 53332690001951) (lf 53332690001951)) (lf 3260743)) (node (node (lf 14563942537) (lf 12482838586) (lf 14563942537) (lf 14563942537)) (node (lf 4765294659) (lf 5903624713299868942348) (lf 4765294659) (lf 4765294659)) (node (lf 16712081639) (lf 8781587032269226901566) (lf 16712081639) (lf 16712081639)) (lf 3408255)) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 7231844334202947633172) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1728691) (lf 963856087936204828)) (node (node (lf 1400875) (lf 8486529206778466173004) (lf 1400875) (lf 1400875)) (node (lf 5973385237) (lf 7453250302382673575962) (lf 5973385237) (lf 5973385237)) (lf 3195157) (lf 131952670539816))))) (node (node (node (node (node (lf 286725) (lf 1026913080728682536) (lf 286725) (lf 286725)) (node (lf 10994736881380117200906) (lf 9150666036628746534988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 52232775721031) (lf 855768597904474138) (lf 52232775721031) (lf 52232775721031)) (lf 3277079)) (node (node (lf 112161730035853) (lf 119858847760436) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148056213) (lf 7453160220494521352200) (lf 12148056213) (lf 12148056213)) (node (lf 69825364418639) (lf 7453367402570055188518) (lf 69825364418639) (lf 69825364418639)) (lf 3490121)) (node (node (lf 118757994430600) (lf 123157785346106) (lf 118757994430600) (lf 118757994430600)) (node (lf 97322144410151951708749891) (lf 7010429357724455305228) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16711983273) (lf 7969885260326791331908) (lf 16711983273) (lf 16711983273)) (lf 10469212171)) (node (node (lf 55528357437477) (lf 131956831289446) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768067) (lf 7453232284685629177876) (lf 129207314768067) (lf 129207314768067)) (lf 8121147479) (lf 7896125283639350624284))) (node (node (node (lf 1089541) (lf 8412724196293774934056) (lf 1089541) (lf 1089541)) (node (lf 11879686309) (lf 1117018059967332436) (lf 11879686309) (lf 11879686309)) (node (lf 1108004270018969750) (lf 7305793446681575456800) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3162407)) (node (node (lf 1204243) (lf 981883680853753908) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 7674584199774221926408) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913040483) (lf 7969786166841337839658) (lf 6913040483) (lf 6913040483)) (lf 3277151)) (node (node (lf 1286173) (lf 16107044936) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 7305604284502109274124) (lf 55530505183301) (lf 55530505183301)) (lf 130857656139946) (lf 8264898035527627112476)) (node (node (lf 125906229502117) (lf 119852807913544) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713499443340) (lf 7010456384819777716246) (lf 112713499443340) (lf 112713499443340)) (lf 16577781943) (lf 8265105201110486532124))) (node (node (node (lf 11074117765) (lf 125355869110316) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 9150666042126304673878) (lf 1450033) (lf 1450033)) (node (lf 136904298930391) (lf 7010555471708161441828) (lf 136904298930391) (lf 136904298930391)) (lf 3244337)) (node (node (lf 10182836931262867980292) (lf 9150666023434607001652) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814629418) (lf 7453277314084833198088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 7453367408067613327408) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 2214846487) (lf 15435874388) (lf 2214846487) (lf 2214846487)) (node (lf 56630151012419) (lf 7010555458514021908492) (lf 56630151012419) (lf 56630151012419)) (lf 140203907735787) (lf 100066027552796)) (node (node (lf 127004935774371) (lf 1053968763756265544) (lf 127004935774371) (lf 127004935774371)) (node (lf 53331750395977) (lf 8781397859094644441110) (lf 53331750395977) (lf 53331750395977)) (lf 17114710206) (lf 9150638988642703196188))) (node (node (node (lf 11342520453) (lf 1035922479140995116) (lf 11342520453) (lf 11342520453)) (node (lf 12282405043) (lf 9150639029324633423974) (lf 12282405043) (lf 12282405043)) (node (lf 745501) (lf 7674755351953225105444) (lf 745501) (lf 745501)) (lf 3211583)) (node (node (lf 14429905047) (lf 136351656640566) (lf 14429905047) (lf 14429905047)) (node (lf 69823216705591) (lf 7453376393276635529224) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007367) (lf 7453376422963449479230) (lf 15504007367) (lf 15504007367)) (lf 3252619)) (node (node (lf 15033704604) (lf 128657491050586) (lf 15033704604) (lf 15033704604)) (node (lf 44535120453641) (lf 972854491634925580) (lf 44535120453641) (lf 44535120453641)) (lf 16174948529) (lf 117658213859356)) (node (node (lf 26940786647049) (lf 8043744298613848326220) (lf 26940786647049) (lf 26940786647049)) (node (lf 5704933443) (lf 972859989193064470) (lf 5704933443) (lf 5704933443)) (lf 3178765) (lf 8633913988392851816488)))) (node (node (node (node (lf 548875) (lf 963862685006069800) (lf 548875) (lf 548875)) (node (lf 1053944578930204834) (lf 1117010363385823316) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 103367511432038939215151126) (lf 909811793433018394) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163)) (node (node (lf 647185) (lf 128654940913716) (lf 647185) (lf 647185)) (node (lf 3691405351) (lf 7453178234893030866952) (lf 3691405351) (lf 3691405351)) (node (lf 105785658223678075989245982) (lf 8781532975879558823974) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3178833)) (node (node (lf 50031738740763) (lf 136351925076026) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 7674512144379207122956) (lf 15235326147) (lf 15235326147)) (node (lf 131956832239784) (lf 972885277960503364) (lf 131956832239784) (lf 131956832239784)) (lf 12214255627)) (node (node (lf 88255274378863047984037892) (lf 136355146301546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128657491845314) (lf 7231979442191768993812) (lf 128657491845314) (lf 128657491845314)) (lf 8523800631) (lf 9150503880653881835548))) (node (node (node (lf 4630585349) (lf 98967589650476) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 1117019159478976596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603593) (lf 8781541979780278698016) (lf 48934106603593) (lf 48934106603593)) (lf 3309863)) (node (node (lf 10134659219) (lf 8043744285419708792884) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 7010510420318724866056) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7181492323) (lf 8781505956480817807402) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 15944730714125) (lf 117661435084876) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 6125039685380314759180) (lf 125907840311491) (lf 125907840311491)) (lf 1957999) (lf 9150359765465805717532)) (node (node (lf 8412526040113757855906) (lf 131948912214088) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6376005711) (lf 7010483406417541988374) (lf 6376005711) (lf 6376005711)) (lf 206716307161176) (lf 8486484144393913319452))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660481064) (lf 9371981937213971415130) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 136354476007638) (lf 792723700679311396) (lf 136354476007638) (lf 136354476007638)) (lf 3473717)) (node (node (lf 10537312389) (lf 9150422830154240180278) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 7231979435594699227144) (lf 105015911276699) (lf 105015911276699)) (node (lf 195719848296484) (lf 7674737344151785357360) (lf 195719848296484) (lf 195719848296484)) (lf 3309935)) (node (node (lf 4228112411) (lf 17046683732) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768226848774) (lf 7453340366678639755276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 140203773485287) (lf 8264961085922410414108)) (node (node (lf 15503515811) (lf 1144042956669141064) (lf 15503515811) (lf 15503515811)) (node (lf 101553310987325458780586000) (lf 7010555464011580047382) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195139) (lf 774711500521963560))) (node (node (node (lf 352267) (lf 8486511174787770613804) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 9372063010803357253738) (lf 12550856883) (lf 12550856883)) (node (lf 696397) (lf 7453250308979743342630) (lf 696397) (lf 696397)) (lf 3350935)) (node (node (lf 14563860629) (lf 1008906378532257846) (lf 14563860629) (lf 14563860629)) (node (lf 1432213954964668446) (lf 909801897828368392) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 16040911015) (lf 8781541996272953114686) (lf 16040911015) (lf 16040911015)) (lf 3449251)) (node (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 6125012668180596998164) (lf 48933166948361) (lf 48933166948361)) (lf 811059) (lf 126454307012636)) (node (node (lf 11342766245) (lf 9150566957436944203852) (lf 11342766245) (lf 11342766245)) (node (lf 14430134419) (lf 7305631313796454940698) (lf 14430134419) (lf 14430134419)) (lf 3162383) (lf 11274977320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080956277062533160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 1035947767908483156) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 7010510433512864399392) (lf 135804250415303) (lf 135804250415303)) (lf 3178785)) (node (node (lf 2214731789) (lf 98961684234292) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 7453205256490795139080) (lf 3691307031) (lf 3691307031)) (node (lf 53332689952801) (lf 7674755353052736733222) (lf 53332689952801) (lf 53332689952801)) (lf 3391829)) (node (node (lf 85232590957989897410068490) (lf 1053944574500307002) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 6051207673089068548108) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 8781623065464292442182) (lf 1925227) (lf 1925227)) (lf 15033171979)) (node (node (lf 125905424130211) (lf 139654620758136) (lf 125905424130211) (lf 125905424130211)) (node (lf 42336231399437) (lf 7453367392674450538516) (lf 42336231399437) (lf 42336231399437)) (lf 17114800375) (lf 1008892084881096732))) (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (node (lf 1958065) (lf 1117024657037197396) (lf 1958065) (lf 1958065)) (node (lf 66526426882121) (lf 7010510435711887654948) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 10403111059) (lf 9371927873127721943092) (lf 10403111059) (lf 10403111059)) (node (lf 8120623145) (lf 7674593206973476683784) (lf 8120623145) (lf 8120623145)) (node (lf 15369789635) (lf 909820589526040618) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 10805813403) (lf 126457528238156) (lf 10805813403) (lf 10805813403)) (node (lf 1026932878448541828) (lf 7010501415318493364236) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129856897103) (lf 810733700471226396)) (node (node (lf 8412526040113757855876) (lf 1008923970718318664) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731147) (lf 6493992586751244533782) (lf 7449731147) (lf 7449731147)) (lf 69826975227999) (lf 8634085118581622439964))) (node (node (node (lf 319495) (lf 1008900880974020652) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 9150612004428334268512) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 8781505953182282924068) (lf 52232909840411) (lf 52232909840411)) (lf 3227961)) (node (node (lf 1237015) (lf 12214501430) (lf 1237015) (lf 1237015)) (node (lf 1532077) (lf 7969849198544423469064) (lf 1532077) (lf 1532077)) (node (lf 1892455) (lf 909823888060923952) (lf 1892455) (lf 1892455)) (lf 3441009)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (node (lf 15436669122) (lf 7453367388276404027404) (lf 15436669122) (lf 15436669122)) (lf 1144046262788374758) (lf 8855256896282189807644)) (node (node (lf 1384489) (lf 963882476215369804) (lf 1384489) (lf 1384489)) (node (lf 131956429430988) (lf 7969849206241004863510) (lf 131956429430988) (lf 131956429430988)) (lf 3318163) (lf 810740297540993064))) (node (node (node (lf 80999653353768227677749252) (lf 100067638165556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 5903588682303826657288) (lf 1482805) (lf 1482805)) (node (lf 53332690034767) (lf 7969786164642314584102) (lf 53332690034767) (lf 53332690034767)) (lf 3162439)) (node (node (lf 10805747849) (lf 9371909859828724056118) (lf 10805747849) (lf 10805747849)) (node (lf 17114325175) (lf 8781623031379431981064) (lf 17114325175) (lf 17114325175)) (node (lf 16175128805) (lf 8781560010671462629438) (lf 16175128805) (lf 16175128805)) (lf 3416479)) (node (node (lf 15235063971) (lf 136354475212896) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039078920) (lf 7969687075554907602964) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 2023603) (lf 139648446742556)) (node (node (lf 11342749833) (lf 8855446073854818779212) (lf 11342749833) (lf 11342749833)) (node (lf 5704933445) (lf 7969732114849716273178) (lf 5704933445) (lf 5704933445)) (lf 3293455) (lf 125355600674856)))) (node (node (node (node (lf 1335443) (lf 8486466136592473571368) (lf 1335443) (lf 1335443)) (node (lf 11879686315) (lf 1053965465221333076) (lf 11879686315) (lf 11879686315)) (node (lf 1108004270019068102) (lf 7231916398394055458848) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3293473)) (node (node (lf 5435957257) (lf 918833285667848244) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730988573316399126) (lf 6493992579054663139336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101264032) (lf 7969930279830390702118) (lf 15101264032) (lf 15101264032)) (lf 3490135)) (node (node (lf 102265051635858) (lf 14630469704) (lf 102265051635858) (lf 102265051635858)) (node (lf 55530236715075) (lf 7969669056758351577100) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545428901930) (lf 8781623070961850581072) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 6715371533333206204444)) (node (node (lf 125905692598437) (lf 1035940071326974024) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713566560397) (lf 7674755343157132083220) (lf 112713566560397) (lf 112713566560397)) (lf 17114783975) (lf 1080949679992766492))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 1564839) (lf 9371927891819419615318) (lf 1564839) (lf 1564839)) (node (lf 66526963769417) (lf 7010528450110397169700) (lf 66526963769417) (lf 66526963769417)) (lf 3457325)) (node (node (lf 14161240211) (lf 9150611980239078457396) (lf 14161240211) (lf 14161240211)) (node (lf 171531867439144) (lf 7969759126551875895304) (lf 171531867439144) (lf 171531867439144)) (node (lf 15504007331) (lf 7453340386469849055280) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 10805813389) (lf 14362001492) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 7453232280287582666764) (lf 1630279) (lf 1630279)) (lf 13503521126143666995278) (lf 8412526031313100505116)) (node (node (lf 10847144904496058220550) (lf 1080987063388209224) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 6494001593950499291158) (lf 1712209) (lf 1712209)) (lf 1720444884563509310) (lf 8634112140179386712092))) (node (node (node (lf 9740205138888510980100) (lf 8265060173910305767468) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 8855491120846208843872) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 8781532974780047196196) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 10256777044239291965446) (lf 125356540198966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1417373) (lf 7453367386077380771848) (lf 1417373) (lf 1417373)) (node (lf 13208400238163494748198) (lf 7453367415764194721854) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391859)) (node (node (lf 1297089471455674396) (lf 139652339056726) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 44535120453701) (lf 7969885229540465754124) (lf 44535120453701) (lf 44535120453701)) (lf 202317723713584) (lf 8633913981795782049820)) (node (node (lf 3288670247) (lf 1053954470104957004) (lf 3288670247) (lf 3288670247)) (node (lf 16107962577) (lf 7453376400973216923670) (lf 16107962577) (lf 16107962577)) (lf 3227913) (lf 7896026211044618059816))) (node (node (node (lf 112711552966797) (lf 12080185396) (lf 112711552966797) (lf 112711552966797)) (node (lf 1387137825643986964) (lf 7453151213295266594824) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701903) (lf 7969849215037097885734) (lf 69825498701903) (lf 69825498701903)) (lf 3293511)) (node (node (lf 87970997764232) (lf 112162668904506) (lf 87970997764232) (lf 87970997764232)) (node (lf 5033730115) (lf 6051198665889813790732) (lf 5033730115) (lf 5033730115)) (node (lf 16175128745) (lf 972881979425620030) (lf 16175128745) (lf 16175128745)) (lf 3441023)) (node (node (lf 15235113123) (lf 131956697071716) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 7305631310497920057364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 135255098540210) (lf 981870486714122268)) (node (node (lf 58827831877675) (lf 9150611993433217990732) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 7453277323980437848090) (lf 48933972254741) (lf 48933972254741)) (lf 3227925) (lf 136350717116456))))) (node (node (node (node (node (lf 548869) (lf 1053934678895558696) (lf 548869) (lf 548869)) (node (lf 15772000427) (lf 9372026965513663807564) (lf 15772000427) (lf 15772000427)) (node (lf 52232775720983) (lf 7453367395972985421850) (lf 52232775720983) (lf 52232775720983)) (lf 3293463)) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517749035156) (lf 7969669054559328321544) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825364418591) (lf 7674728331454972461094) (lf 69825364418591) (lf 69825364418591)) (lf 3162443)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7231790286609372577804) (lf 13356277955) (lf 13356277955)) (node (lf 16712081577) (lf 891820484667686980) (lf 16712081577) (lf 16712081577)) (lf 11274616843)) (node (node (lf 55528894308389) (lf 136354877866086) (lf 55528894308389) (lf 55528894308389)) (node (lf 119860459299010) (lf 7453250299084138692628) (lf 119860459299010) (lf 119860459299010)) (lf 8121147447) (lf 8265060165114212745244))) (node (node (node (lf 872488965) (lf 8486511172588747358248) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 1144039658134208596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108003719927611542) (lf 7674728328156437577760) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211559)) (node (node (lf 1543675923) (lf 1008905279020630068) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 7969732104954111623176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7181475939) (lf 7231979454286396899370) (lf 7181475939) (lf 7181475939)) (lf 3318163)) (node (node (lf 18143888236565) (lf 16643981384) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 7453178237092054122508) (lf 55531042054213) (lf 55531042054213)) (lf 130857655943338) (lf 94568469331996)) (node (node (lf 125905692565637) (lf 123151745450056) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362968211596) (lf 7453178242589612261398) (lf 114362968211596) (lf 114362968211596)) (lf 16577650871) (lf 9150548916650155622428))) (node (node (node (lf 13221601413) (lf 126455380754476) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 9372062999808240975958) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 7305703376888051138596) (lf 15101272279) (lf 15101272279)) (lf 3260721)) (node (node (lf 10182981046450943836164) (lf 9372026952319524274228) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414164371814629402) (lf 7674638242969750470664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848542276) (lf 7674728336952530599984) (lf 195719848542276) (lf 195719848542276)) (lf 3457387)) (node (node (lf 4228128799) (lf 15704342612) (lf 4228128799) (lf 4228128799)) (node (lf 56630687948871) (lf 7453277316283856453644) (lf 56630687948871) (lf 56630687948871)) (lf 16175194347) (lf 819740898920677404)) (node (node (lf 12282306727) (lf 1080990361923141704) (lf 12282306727) (lf 12282306727)) (node (lf 62127843418185) (lf 6494019608349008805910) (lf 62127843418185) (lf 62127843418185)) (lf 140204243271870) (lf 9371999917527620468764))) (node (node (node (lf 11275411588) (lf 1116987273641623596) (lf 11275411588) (lf 11275411588)) (node (lf 12550840499) (lf 9150666050922397696102) (lf 12550840499) (lf 12550840499)) (node (lf 794709) (lf 7969903257133114802212) (lf 794709) (lf 794709)) (lf 3244351)) (node (node (lf 117659959222418) (lf 139650191573046) (lf 117659959222418) (lf 117659959222418)) (node (lf 69823216672799) (lf 7674737322161552801800) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007335) (lf 7674737351848366751806) (lf 15504007335) (lf 15504007335)) (lf 3375481)) (node (node (lf 1335331) (lf 131956025983066) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8781623033578455236620) (lf 48933166964745) (lf 48933166964745)) (lf 132507124760752) (lf 119857237147676)) (node (node (lf 2751766537) (lf 8855401037858544992332) (lf 2751766537) (lf 2751766537)) (node (lf 6107586627) (lf 6051252716781923729434) (lf 6107586627) (lf 6107586627)) (lf 3195149) (lf 9150422822457658785832)))) (node (node (node (node (lf 286739) (lf 981877083783987240) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1144031961552699476) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 8781559990880253329434) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244315)) (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (node (lf 4228309031) (lf 7969687068957837836296) (lf 4228309031) (lf 4228309031)) (node (lf 1843297) (lf 7453376409769309945894) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 85231410240267290920763402) (lf 102260219117626) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 7969660049559096819724) (lf 13624729795) (lf 13624729795)) (node (lf 136354878750888) (lf 1071964470836445252) (lf 136354878750888) (lf 136354878750888)) (lf 688139)) (node (node (lf 88255274414891845003001860) (lf 139653681234026) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 7453340371076686266388) (lf 1679437) (lf 1679437)) (lf 7986798679) (lf 9371864809538799108124))) (node (node (node (lf 1409392645) (lf 810742496564248620) (lf 1409392645) (lf 1409392645)) (node (lf 1450155) (lf 1144040757645852756) (lf 1450155) (lf 1450155)) (node (lf 66526426882133) (lf 909815091967901728) (lf 66526426882133) (lf 66526426882133)) (lf 3326247)) (node (node (lf 10403094675) (lf 8265105214304626065460) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 7231871349203642138632) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6913024067) (lf 7453367404769078444074) (lf 6913024067) (lf 6913024067)) (lf 3391845)) (node (node (lf 1946378253) (lf 119860458373196) (lf 1946378253) (lf 1946378253)) (node (lf 125907840311429) (lf 7231844329804901122060) (lf 125907840311429) (lf 125907840311429)) (lf 62129856929895) (lf 6715425576528734748700)) (node (node (lf 8412490009117514285188) (lf 136347495596104) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449747535) (lf 7453205264187376533526) (lf 7449747535) (lf 7449747535)) (lf 16712130777) (lf 9150566931048665137180))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11216124826914660876304) (lf 9150639022727563657306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 7231979450987862016036) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 12147990677) (lf 9371783759039157452854) (lf 12147990677) (lf 12147990677)) (node (lf 105015911211163) (lf 7305766411889671651336) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789605) (lf 7969885249331675054128) (lf 15369789605) (lf 15369789605)) (lf 3342703)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 7969849200743446724620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040943847) (lf 8412535038512355262492)) (node (node (lf 127005875298467) (lf 1117024657037197384) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553901283135817486237712) (lf 7453277321781414592534) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227907) (lf 8264916056523206393896))) (node (node (node (lf 614411) (lf 9150593961442522431532) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 9372063014101892137072) (lf 12282388643) (lf 12282388643)) (node (lf 696349) (lf 7010555472807673069606) (lf 696349) (lf 696349)) (lf 3547567)) (node (node (lf 10805764233) (lf 1035927976699134006) (lf 10805764233) (lf 10805764233)) (node (lf 11732696719070832541726) (lf 8781559980984648679432) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 16577781927) (lf 7674755366246876266558) (lf 16577781927) (lf 16577781927)) (lf 3473785)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 7231817312605183361044) (lf 48933703852041) (lf 48933703852041)) (lf 1666396739890462770) (lf 128653330300956)) (node (node (lf 11342766217) (lf 9371927886321861476428) (lf 11342766217) (lf 11342766217)) (node (lf 14698569923) (lf 7453205266386399789082) (lf 14698569923) (lf 14698569923)) (lf 3211535) (lf 117659019165736)))) (node (node (node (node (lf 1204357) (lf 1116985074618368040) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1117012562409111636) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 7453232291282698944544) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 3288473613) (lf 963869282075738164) (lf 3288473613) (lf 3288473613)) (node (lf 7986405415) (lf 7674566185375712411656) (lf 7986405415) (lf 7986405415)) (node (lf 53332287299617) (lf 7969903258232626429990) (lf 53332287299617) (lf 53332287299617)) (lf 3490133)) (node (node (lf 120407060603027) (lf 13690830920) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 6272568601973985820684) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 972888576495386698) (lf 61030076604459) (lf 61030076604459)) (lf 16643981319)) (node (node (lf 125905692565667) (lf 112155823800392) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 7969876226739257507860) (lf 44535388872717) (lf 44535388872717)) (lf 16712130791) (lf 1026906483659014172))) (node (node (node (lf 4630683653) (lf 9371765739143089799212) (lf 4630683653) (lf 4630683653)) (node (lf 1400999) (lf 1144046255204073556) (lf 1400999) (lf 1400999)) (node (lf 53332287332425) (lf 7453232293481722200100) (lf 53332287332425) (lf 53332287332425)) (lf 3260715)) (node (node (lf 12013723795) (lf 8412724202890844700724) (lf 12013723795) (lf 12013723795)) (node (lf 8120606761) (lf 7969741112153366380552) (lf 8120606761) (lf 8120606761)) (node (lf 15369789603) (lf 8781559999676346351658) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 10537361557) (lf 128656551526476) (lf 10537361557) (lf 10537361557)) (node (lf 125357547602052) (lf 7969732107153134878732) (lf 125357547602052) (lf 125357547602052)) (lf 69826572574799) (lf 7896017197248293535772)) (node (node (lf 1368103) (lf 1008926169741606984) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 7010501420816051503126) (lf 6375989319) (lf 6375989319)) (lf 69826438225983) (lf 8855446047466539712540))) (node (node (node (lf 581639) (lf 1116987273641525292) (lf 581639) (lf 581639)) (node (lf 16174686377) (lf 8634112177562782056544) (lf 16174686377) (lf 16174686377)) (node (lf 14698561738) (lf 7305793448880598712356) (lf 14698561738) (lf 14698561738)) (lf 3277113)) (node (node (lf 10256632915856606773254) (lf 117659958689846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1532061) (lf 855758702299824136) (lf 1532061) (lf 1532061)) (node (lf 61029808136231) (lf 8781560002974881234992) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 1318945) (lf 128657222615126) (lf 1318945) (lf 1318945)) (node (lf 126458200121538) (lf 7969876222341210996748) (lf 126458200121538) (lf 126458200121538)) (lf 1974385) (lf 102265050841116)) (node (node (lf 26940786663461) (lf 981896874993287244) (lf 26940786663461) (lf 26940786663461)) (node (lf 15034097868) (lf 855766398881218582) (lf 15034097868) (lf 15034097868)) (lf 3482023) (lf 8264952085320225423400))) (node (node (node (lf 81000833945388945089052676) (lf 9150404814656219037748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187621) (lf 7453115184498247565320) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701915) (lf 8781442903887011250214) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 14563942549) (lf 9371927874227233570870) (lf 14563942549) (lf 14563942549)) (node (lf 139650796044470) (lf 5534689831825006821388) (lf 139650796044470) (lf 139650796044470)) (node (lf 16711999717) (lf 7969930293024530235454) (lf 16711999717) (lf 16711999717)) (lf 3359103)) (node (node (lf 12013854883) (lf 139653010145376) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 6051252713483388846100) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 918820090991411228)) (node (node (lf 11879653513) (lf 9150593979034708475980) (lf 11879653513) (lf 11879653513)) (node (lf 5704933397) (lf 7453232287984164061210) (lf 5704933397) (lf 5704933397)) (lf 3326223) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 8855401018067335692328) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 1080987063388209236) (lf 11611234469) (lf 11611234469)) (node (lf 972895731106496662) (lf 7453277327278972731424) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195173)) (node (node (lf 3288604689) (lf 8265060178308352278580) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 7231862342004387381256) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101198496) (lf 972868785286086694) (lf 15101198496) (lf 15101198496)) (lf 3277145)) (node (node (lf 119857237680274) (lf 15033172040) (lf 119857237680274) (lf 119857237680274)) (node (lf 46734412128323) (lf 6051225687487578062860) (lf 46734412128323) (lf 46734412128323)) (node (lf 1630361895557480490) (lf 1071975465952723032) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 92369446043676)) (node (node (lf 99517145063557) (lf 1080976068271767624) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 7969903248337021779988) (lf 114912724033677) (lf 114912724033677)) (lf 17114783959) (lf 1116978477548601372))) (node (node (node (lf 11074084997) (lf 11543412780) (lf 11074084997) (lf 11074084997)) (node (lf 1958055) (lf 8486511197877514797142) (lf 1958055) (lf 1958055)) (node (lf 12691900403601495457864) (lf 7231889378995314442276) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3522861)) (node (node (lf 46732801122323) (lf 9371972909123995729972) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 7010555456314998652936) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 7969849220534656024624) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 10537312397) (lf 14630469716) (lf 10537312397) (lf 10537312397)) (node (lf 56629748359235) (lf 7969741114352389636108) (lf 56629748359235) (lf 56629748359235)) (lf 13503584177088541540430) (lf 8486313007608072929308)) (node (node (lf 10847144912192706764806) (lf 1117015860944044104) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412365) (lf 7453232285785140805654) (lf 53331750412365) (lf 53331750412365)) (lf 17114775790) (lf 9150620974244193681436))) (node (node (node (lf 79791760605864921497911300) (lf 9150503889449974857772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 9371999954911015813216) (lf 3691421747) (lf 3691421747)) (node (lf 794715) (lf 7453376408669798318116) (lf 794715) (lf 794715)) (lf 3473723)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102266662387868) (lf 7674728314962298044424) (lf 102266662387868) (lf 102266662387868)) (node (lf 13208400242012120989734) (lf 7674728344649111994430) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424627)) (node (node (lf 1297089471455674384) (lf 123159932829786) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 48933166964805) (lf 7969903243938975268876) (lf 48933166964805) (lf 48933166964805)) (lf 202317723467824) (lf 10469572636)) (node (node (lf 26940786663433) (lf 1080976068271833164) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 7969885235038023893014) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 8633895973994342301736))) (node (node (node (lf 94568470126724) (lf 112162266251316) (lf 94568470126724) (lf 94568470126724)) (node (lf 12148170917) (lf 6124994647185017716744) (lf 12148170917) (lf 12148170917)) (node (lf 52232909938767) (lf 855775194974240806) (lf 52232909938767) (lf 52232909938767)) (lf 3342663)) (node (node (lf 118757994446996) (lf 12482936890) (lf 118757994446996) (lf 118757994446996)) (node (lf 5033746499) (lf 6124985642184786214924) (lf 5033746499) (lf 5033746499)) (node (lf 16711999657) (lf 8781623061066245931070) (lf 16711999657) (lf 16711999657)) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 7453205263087864905748) (lf 120410282221763) (lf 120410282221763)) (lf 2023543) (lf 1008892084880998428)) (node (node (lf 10994520700901422022666) (lf 8634112166567665778764) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5704818709) (lf 7969786158045244817434) (lf 5704818709) (lf 5704818709)) (lf 3162391) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p24286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0472882049cbb2c9c10982011ca3394431a4e5b98da2fdc5df8b3d00da053416080ab0426080c31c86a70c26043c094812d182e396607a8b849c8f38dc723860597f62f2414d8ded0c0a1b2c315805503ba06ec72bc1691cab369c6204e4b8496083c0fa81aa9c8f391c5d381510536392c72a809f17dd395614d815102da01547258bef1ca7393c728c6e50c52390a727c06d0c3218d40ac82011c9b049410785d49c9705b4036805503ba35ac31686290d4e1b94303863501ae0804053820f1c9336545b94e4782da01b4722c2c1040a18d4372862900aa38ac721c1dd1ad537b60a68055053637b271bcbf7177e014c0a68c6d0582390c0928e3b1c6e18d2721cbbf0156014c0a682c100da043c3078e378dca180c7158dec9c5338a471b8c009b03026c02d802d19ba083c041839f19de36046794e41803e034a70fc05b005a380466e4d819c3e12546c04e3f8c2a057a71ec01f06a938a67148c6d15662fdc5df8e2b1bf938ee0368205040605ac1078db9186d37f60a680511bda180c37286671c0911fe240847f1bfa0bba714ce2b1c762a345fe8ba70136077c7144e3b80d6053471d82c102da081431986f30cca381271dcca3029a2f2455d8d7d83be35f271cc611040937962a285c48c233794308466b8d4e19aa6bec09b1af938c602a814d1c0a38c46b54e2f83ba38ba71bcc7b197a2b445e9809b03be38d60a58e33852a35f2718c6290dca199a717c1e1158938b6715845b11b138ae1478291177d38a60a88d7c9c4f1bc43054e25814e035a711c01f0671388600f8017066d364e0538d929a7300fc69c4d879b0e081270fc0a3075a02422f9c5f3012137ee02a8dfa9c3b07540334e1b83ee019a70cc559079d385e33a85d89b37366c04846898de61a22246c5b7091936760488d9d01b137260318dc902bd384e0a6806b1c2538561478d6a9c2702ac14d8dc49c230814007810e9c1f14bc4e64e0d891e122a705c05106ca0d2a2f8c5f101211a3634683ce8be317c46e3805e9bb30144015816b1bb208122fbc5f701210df628b837c9c1317b404841b5836a06f26fecdfd01211b7637a86dd0add381e02881db0056016a702c2c105d1380e6e386449c030c1c1a94dff8132077c6bec0511b521a9c31681bb001e00146be4da980a217843038da89b37366c0df4dfd8be619a636586689b0336040af4dfb8156052c03682c10536043c6f68d9f0c1d37e635386389bef05340358df68ce71b94339467f8cda19fa6fbc2e9021e19ac35386129beb05c40d54df38bde02426f8cdc902b137be6e385e89bdb02ac06b41ff858207fa6f5c06d03fd37a637d865d8dea19726f3cd9f0c31379636586369bc708046f0c0751bbf18e435385ea9bbb13c41ac4ddb844e36e26ecc639002a1a9c2e947019b3e18d2375c6ed0dd517d62fa80908d3b1a7435587008d2b1bd434a4d478c62351c1254dd7838e0aa26eac1cb0551374e1e985668b7b162c23c85bc9ab7098c17282c68def1be437b8d5a9ba301542f9862b012214ec0e04d878122361c3194dcf8de218c26e6c16d09ae07026e5c6e50c51372630c8dc78dca17726e0c05503be37026e2c0530122367406f465b8df2196a6e1c6331b46093a6e0c02900b536fe37985e69b7b34a43564dbb899235d62b78d750d5936e6022807e9b5b01b402a816d1b5a08043138db78de618ca6cdcd9b0c5136d602a8dac9b2f025c10b824e8bab00ec03f45cb8c4a18b42e585d50bb219f46cb4db38be202426cbcd9700bd19e637286789b6318b4353867c9b5f19241274dad82da06f26d5c0270126359a2e8c053013607a404885ed0be2172c2e885d90c0636a602d800301ad369e01f8d369b4b01d412585e71b471bcc3214da19b3a02426cfc6e50c0536763018d9b8dca17c26ccc17501ad19262ea86489b2f001c1a54d9582761b5a6c9c05304f60ae406b86510bff1bc42ff4d6780b602446b385d89b231b2c3084d7b9af618926c7c14b01ad363637886249b171bcc30646758de219d26c4c0910c1a361e37985ee9b0701b404f8d829b0b01540ee81bb02b2189437886149b0705640488d819ace18526bfc6050d9618aa6bec0d700b617fc6bdc6f10bb135e60ac80c50c2e35de37985fa9aeb1be436d4d7382d635c613d8035031535be2ea862c9adb1bec361c6f50d8506d631680910baa17d20d6c1ad003206d26b5c16d037535a612580910c82359e37885ec8daf010c03f45d78bae1b5a695c5810b7634ac2d64d65803600840d54d638082019a6b0c17702f215f26afc0e5055935762c185ac9ab716042de464b8dea192a6acc59b0b61355e02281ae8dbf1b7c2b74d558b2a170234cc6f90d31354e00e801f098535461c183a09a9f16e42ad86f70df21b426a6c017003e0cca6a5c30f071935263128d478de219026a2c6f10cc5350e1aa85a306a505d6365860482e705cc0ba857c883f168c1aa841e87e702cc1f94d418ae215dc21046a18de21a8269fc5950b6134f6289850d1a77165c2d84d3983e2019a69bc1f500cd10962128573083d34ce1848d329a6b0c1c1aa4d3387320e1a698c1a90332008a697c6e90d5f1bd43574d2d8af615cc0e582ac9a571b9c694c6f90ded349e22585b08867349c2198435123d349e48d843d12a134964ad89750862249a691c3c7079627da690c34306e1) (q (ReplayFast.packedGroup 6 0x14402f405b80a2016a030c05100c10176028805c80c70144031410f80d6043a0ddc055037501e60348078840301b4100411180d6044208ac06b02290d2e02b834a80eb01a403a437980de0de21a4c05706910d3e02b834e869b015c1a6411380d6044a0e0c055038106f602a81bc837f01540df40df80a6037a06cc05301b1036e02980da81bb014c06e40d780a6035a1bdc06f06f501de0348076840b01b4102420380da080a35ec6ed0dbd1ac637686bc8d371bb434d46838dda1a0a327c6ed0c9d1aae37686b08c771bd431d45cf8dca173a32ac6e50ca9188637286208bfb1b942fe46878de238222e4c6f10b9119be37886868cc319bc330463f8cde18fa34bc6ab0d2d1a163558684860b1b6418246c78db21b1a35fc6d90d7d1ace36c86b28ba71be42e946c18df21b0235cc6f90d7119b633686ce8d5319b435446938cda1a4a353c6a70d99196635386588c471a9c31146a58d961a9234fc6cb0d3d195e36586568c371b2c30d45cd8de6173230fc6f30c3d15be371856e8ce31b842b745d38db615ba182c671060900562e980148b9f173c00a45cd8b9a00522e4c5c90029179e04c80510bcd34de160814d05d118e602a8d6a8c6702ac0298d8e8c4b050c3124631809a34da316c30f06a51776107813d0ba90f0669b8c368123180c0488c7b197a3004654806b02da0f04610809f0bba2d3410985ed83ba18122eeccbd0782308404f8c01028632a40b6806b00aa17b456881df0bf62e3c0218605041e360403f85dd024a1b9430c81588c0b351c10045fb813e050c31645ed997a0f04610809f1802050c654816d00d600ec0758b8f03ba049c0ac861b0d9618dc100820f0422175462883fb85b607d40d681ab0ff212dc29443c1995205b4600806b197a03a45c783c1169a025c109802f025a378a1e0cc0101d22e3c0548ca902da01ac65e80ef15a2026c01480f11b8233c42ec85db0de21bcc31885fb0402083c1088c51008a0bae03f812505270fec06340918c063844149863301220bac5fb8a8d164e2fec5f781df00d2084c0b682011b3238e2175c14d05d601541e08abb1682306c04d81df004e04a42f3cdf100b50f0603582c102da08141e081df1c890f0654a863914ed0bae0358c6d1566305c59e82c1013604a401382130c0902461758bfb168203a45c3812d18da2aec0ef809b00aa053403580291b8217642ed85dd0de21bcc37285ed0bce1914048807704a20e3c2ab83c107b232c2175c0e900da0bac5b98bf7151a2c9c0b682130402397e31a86e50bba3972175c06d01d2053416082eb1cbd399653e812d14ed397e0368b3d170a084c054812d0406184408742939c220a4c319cbfd18e611f623e8ca285d705b4175462580d602a4093810e85273844301829317f631b455d814d0136077c3128c1b0c662e1c02180ad051e1f6c47081f91cbe39926e4c49706de3722732c07f024a361429481670cc5397e0c88e518a52198e25f80228c7b0e7c1ec4633813618b60938df11b81189663681df013601540748b87051e37042ec85dd0de21b9431286450376092c0b4820f18820114314c13d00fd182e36c863c852738443018e510526015423e8a8d17de026c0ef81471cc62dcc0768c0b051e397c31686250d4e1bc42f0861d0ca2018c0af85ef887a0af223ec16d00da0b04175c2050c6a1b94314429395662fdc60b809b029a0b047308b8501da325c0f4809b029a0b04028806d05260814007800500b6176437885ed0c16198c048811505d6120c64c429383d2026c028806d0c6a18cc37286f30bba17bc321866508fa018c048825105d20bac1b782930a6e353a731c147013605b40368dc10bb2177437886e50c6218641008159041e08440928db917e511f602885ef0c2e199404882eb08fa057a730c1271bc139460368e110c0639440b680e90c521b9431a820505822a345b98e5d1af6397a314c6291cbf01541478e2f1ad5397604d8dc09ca301b4708860315662fdc028809b029a0b040748b8503d200a4054805b0bb21bc43058631021e049471d4e43845601fa708ce1117fa31cc6518e0580d605b416082050c661bcc332814d051e3812708c6031c22390c0778e509cb703ac0a04e519836027c5fd814d051e07743ed80eb170e049c6c2816903ea3102721c06d02da03bc7288e43164e2fbc10982010c661bcc32181dd1c7118e604b8213025218e2729ce530252049c5854e53966604b45bf463980da0b0410286390d4e17ac714800300e939460b680551c862fbc0a3809f051e394a723c6290dca393a721c16d00da015416082050c6a1b94314828f1c85391631a86e50c52385602a8e149c73027c1254e31851e38c2714c06d029a0b0471c810e9c2331b45fb806d029a0b040778c17013e368c59e82130252080c31c86a70bd6184c72e4da3813e0b040a68da3041e17540928de182b21836036861b0c2e1b2c37986370c1a38426d1c2c1013e053403682030c661bcc30b80eb02b2049c5c24d999b4618ca302cde10405180e714860318f632f46548bd3180202ac0a58055052a07746b58d990c55180e3028bfd18e6328c5e7806b058205b410286350dca180c6f646059c8e396c72286049bcf05346f68de702b13916036816d1ca239145d34e5d80ea000c0874e5182da01b402a829b1cba0a6c0b6806d00aa) (ReplayFast.packedGroup 6 0x83c0548e5d005217642ed85df1b1a35dc34f81bb05120bac00b804701ce316420183fd06da0324159843e9bc7026c72e805b005a2e52632c09b02da36941008e5f170109e65ce8c65015209e26cdc53b0c692b9617b8add8b3e0fee12085be806704bc019809707f62ccc53b85eb81de37fa1fdc12f07f62a542f58da7182517ae6ef82e9175e03ac5bf43fb825e0fec36685eb1b3629f22f5c2e915450fee07a812f0d9a03bc1a3cddf17720ba45b44033825e05b41fd803316662a5410982011bf217ac6f18b331ca637c45bf403382da01540368dfd14ee084c6d6820109aa18d46fc8d9f0bd638240748a85029602ac06c85f508060d1c572835b05f20c1c00a803315b9382653b8e651be229f26fec0f51bf90ae63158657057137f60778dff042637f26ffcddf163537f60b682011bf217ac6ef8b69163600bc09680749be300bc03a43fb825e0fec6f88a951bc703ac6f14df181ea366e0748ddf15090fee6cd83fb1529370e6e1820087f700ec5bf82e9182637c41fd85d49be32dfc174822b182530c629a82411861378e6ef8bae84f305b41088dad04f208026cdcd9b14fa0ba43668aa284f305b431a8dcb0376164431085fd1bf2015403682789b3717746cd4ddf852a370631c8d7f0c65366e09786e382da18f6036860488fb03bc5b44279806a00540c5818d018e12bc13c8321098e0f946ba412f825e11f46cd43c1807e019a097c12f182e027c1e08ab30dc6027c0a185ef186e01146e0820f1b9a00b46428dc9013e056430c861d0c9209442ab863d1bb3371c031463d808a323c31e4dcd8bce3726092807e9b8301b412586050c8a00146a34db18286049c01485e6991f0d9464784d1060e0cda31ec63d192936960b5802b1ad50f060978c17013e0f04371cb3d0252084c03686e3000a18126d1c03102d601d46ef82008783305c04f803b078217be036821102d61812097c5ef167a084c04b812f1b3603d45c2812d015200bc03a85e90bfa367c0778bbf0c660ac4062412f967a025c109812f170a04b401786e2825f2cf404b821301ea2acc013805b0bb636fc0974d9b83d22aca6c7c30d061615f26c2cc9b077632622f7c5ef156607a42f78ab31b021b3461b4d81813600ac108816b1ad7080431a8d479b8e016a65ec59f0b7d17be2f7847d83c611f22f7c0f5170a0ba423ecda7186d0ba61088035055f05ac13d82010316188431a409181220ba4157847d197a2ff46518b47058205340b682050c6e37e46c885eb1a8e307c0948095022638a400185ee9a8f32f40b68d2517160b0414482050c6a372c0dd80f51c5d349609686f488fb0abc17480911a4a11f45fd8ca91682306c0a68129054e07746a38abb004e179a6a3c1dd1682306c5fd81291a8e3104075814103ea1c7a6a3c1d7012e00c410b86e29a4b0ba40ee809105d211f45fd82af16820a9c04b80ef1576009c6928d459ade178402d4d2599522d041538abb051206ec0078d25025a03a45c3412f825e01d2692c027012e053402d85d90bb6389c6df86f9822217be231807688fb0ba41578091051205b423e8b27042617bc100447d82da11f42f7c6351b9607740dd453b9b9618e223ec20504020b041098b4c855f0ba4157853b197a11f45fe453b855e0ba404882890bde2fec6548abb029a077c04d853b183617ec5c380430df200142f3805b024a1784692807e8df306ec3788d8d024a190437c807e9a4b192437cc20f1c7114ee04d81df19520534035805505120a9c07080e9170e39742ec85e11b1a35143438649037606fc176825102ce05a426a85b30a76155c6208cb7008a39442aa46f398821b36022813d1c85199610781aa8bdf0ba4157805501220a2437985ef15a2300461081df01361b342fd863917a62e3c6b785e101ca03b40318e1f19e20d9c67245ef82da0a242f781df151a0b0469b82051b6e19922f7c16d051218e4313862b1ade36dc30d86570bc208141608a8d17de026c73186cd028e2dcc5d380ed00c6057c2f78c0a8de705b414486f315a2077c31c86271ade36dc2f08201041e365472e8b8e8de70a24717816d0c72189c6b78db70bc2081410082c1041e2a346ca8e5d16e50abe174809105120abc65e8bfd19460b040a6816d0c071be410242af855e0ba404882890c061bcc60d81dd013e2fec0a1803b01d62e1c09380a90de205640b3800502d2186430e8c410bfa192406282751c951bce0b686f318022fbc0a3809f03ba391c31c46f383ba1bca37ac0a91c511bce0b686390c4e36dc10282010582083c61085d50286049437842af812203bc153c2a70aea0aba333cdb106950ba6048828917ee31ec6368c7305820ba459e8213040618dc3348d3685d32fdc63d814d18da0b04639809105121bd4559809b1bfa2efc6928c1705d21bcc3338665170a19546db8043015a08140b3800f004637dc09286e504ea07a415c4d2597ee37f45df809b029a0b040748b8503d200a4174805b1b8e199a37cc6370cd20ba237acbf718f631b46398e371b4603bc60b46f38286398223fc15508fd1bc604f8d848ddb01446e446e580363902371c0691b4906d602a81b48dc301546cd46df80da37622e5c0570b95107e20f842083ff01b40ff437d80de0df2246c3bb09191b6e02b8dcc8db310cc69246cf828a3892366c1451bfd1b2e1d58e0a80bf))) (q (ReplayFast.packedGroup 6 0x1ac02a854119a22e84120805b19ae176419086868a8302640a1806b00aa2e7c3468b8b0bea1a1c0568d6f0bb218e4031828906de039c20b8cd2860302b407342939946377c5e7816d00d60154149808d013a024c5a3824119ae17fc66584d71b5a36d410786270c5e36546db866d1716081429e8541015200a416185cd06060c0466a855f0b6a175c33845ff8482335c651816d00d601542ff84d51b5a36d410786270c5e36546db866d171608142a080a900520afc2d985cd05f20d4c07282f68bff34d41aa8359198a0c4c20b852b19a60db40748b8b0bf70ff44d5429382da01ac02a8293168e009c02d85d90bb6373c6df8d77040208540748c49171602a409685c9018e01dc17c838f063e33141f2c04d06650a4e0b6805519aa01ac0a78293077618c2149cdf30d0e36dc2ec820100b6083c0148d95171509e60198c73052600cc13c8c1f18e6328c0b68bfd00d601540488ddf179e0f9404a80a1168e334401d80eb171602a409385fb199617fc01a82af0436083c2fc80830b920e7c17d8cc48bf72ff460f8b8b024e02a4651806b0bf617fe6d38c488bf705b402a8035043617e46c685c91b6a0be42f6c4d506a90f966398bfd1bbe2f3c60f814300d603ac0798b8b19a6049c02a83e50d0e18540ad849319a90f961208cd706430eec66a42e9877218c213cc03318e609e4149c1d503b20f0462442798066328c6398bfd1bbe03bc5e7421b806a09ec062412f9b1e0cda019c12f006607745fd809104f2306c0a1821b15760a4c5a080270252179a149c1dd013e050c71a8bc90bf62e1c1748cb10c0a0a4a174c6ed01da32ca149c09f05d204940ac85e70c3a00b43248caf04960e7c14942e980fe0204107839f049632bc322802d1a8d086e60d8bfb04362fec60d809f03ba0ba43198bc9028604a40ac86190bfa185c6df812901d62e1c054802f051b01dc23680c68437077417486331792050c10d80eb170e049c72b86f08437077417486331792050c04f806b05c20a340758b870152049c0ac86190c2e18746e58d8b0c92189412582c50cbe09043058cb7043600d419042e98286027c30385ff0c9218541258159041e049409485d5168109e6097803303ba2fec174809b04f22aea174c033025e2fec1748abb012217b40a78cb486430a3414b861f1aee01540b4827b031e06f42e680c9094a0c8426b83e5060b0c143384be3896614a2302c06b00aa00940218045008e016c5c38c41195e176c054816904f635dc30f85cd01920c840c745ed83ba38d45e4806b00aa03a45c38e5d0bb21a1c1208cb70a6b0eec65a443f9afe06fa174c12f006607745fd827984f20ba40a5812a85d303d45c380a905d2395c0dd42e98c5605d406b812a84f30a54095c0ef179100ce097816d0066084c04b806d0bd900ce0978033164e024409582790292303213cc09f03ba17bc5f9804502da01b4302820f04f22a341748b9516e50ba60148dcc84f307740b6809f00da181410780550baa393c0928dcb1b0605646da861d0c92094429a8241181d04ae0198b2717de04bc0ee8279151a3604095427981ea2dcc0ee82e902571b345f94033825e02440198279028604ac0ee809f00aa360c0ac86190c3a372c3248db504a214d41208b6284f300cc097809104f22f8c0ef809f02da01b421f8605041e2e560218c30887f077c6c08143013e05b403680550bf618145c0820f008a01fc04181251b06179c21f802d073e2e525f1c09f03ba17bc551804502da01b4302820f028637245f142b9857218e25f1c1dd013e01546c181590c3218746e586491b6a094429a824115dd1b8e68c83bb1a2d09e6019812f01221b8c13c8d6b03ba050c04f816d00aa03ac6c18e4f02b2372c30e8db50c92094429a824117c535ae09781dd1bbe04ba371c033025e04942ea820f03ba1b8a319c2950c6509e609781dd04f131a610a8da298cb133c2be4c2f8aae1432097cbf7025e31b25d0c16d00aa00940168cc5073e020c10782011b5a18d46db84d51b8e37cc69a80630682332a5cfc029028601ac04e805500b61764346868696bf0dbc031468d875a335231ec40b01bd18c61208cd68adf1a1c34643478cc215ba13cc033025e09e437182110076083c03f812501060e7c6d3809f028605b45c08c59068e02a401b8e4f01e617f463383fd018d09e60b6803b0286015431e820f00fe020c09283a11b0618c40b6863d042209e41d68c688dc7027c371463d813e18f221fcb9d075a2e82019c12f03ba00ca175c30706b50a4e1078082806704bc0b6803301360bac149843f16650a4e1758033013604bc0b6829301d237fc21fc213004e35aa149c2eb0066026c097816d00aa01b46ef843f04262c2c6ff80a90052397407885d90bb6371c5af8d8d1b9e17246bb8db5040a0a4c26a82f9068a0d545ad42939b660424149443f82da36b410084d50c6a371c21f42eb85d600cc0978091185e36046098045173e083c618c13f00fd2e7e04d816d00aa01b46d682011b8637e46188b9f0be918460878611040930be1758033013604bc02a806d01222dfc72e85d90bc2371c6c686491b6a09446188db3173f053c61742eb80660bac0974b999b8e017a175c6cd05d510fe72e843f01e22da221fc09b1cba018c6f18b9f06ce34d45cc42eb9b0205b46ef8bb901e203a46338c651702) (q (ReplayFast.packedGroup 6 0xf5c0b6806d00aa0ba41a2820505820b0c5a6802700b617642ed85df1b1a1a1c6df8d770c3618e46da8591060a2e3c0748c21025201dc0ad838f091e0efc677856507b50c167138304868b01b402a86351b6e371c6e58df300b6018c6da802d004e0d0426a8b551a6a2d6a174c03300ba000c1748279068a30846d88b95171d0d1603680551b2a2e3c014805b0bb21a1c11a8cf5077633ca174c16d00da015416082e9040a049431a8db71bb6371c6e58df31c0e016c0318db5005a0d0426a8c591a6a317a182c0a9025a17240888077018e12bc1a283e7063e0c121ebc16d1c6a2f4c16082e9040a049431a8dc71c0e016c5dc80271bb62c6a13cc20f044e36946284003806608cc001418f9bbe2ee2089c5450a4d043e0ec8c12812307645dc400380ba05b4036803300063004546810f17de051c0898b2701222e9c0c7828f02b2187430d866b05da374411a8c0e831f04c40758b728123044c593810f17de015414d818f16e600bc09886cf014e0244300418f807a386a089c10f17de051c0b68e4f1b9609e414783d6821f043c089818f051e04ec5b9812502a2029c06b86011aee086c13ccda717e5043e0878113964e044c0c7c0ef174d044e14d8151022603d45b9411382da01b402a802f014e035c300860702ea17346b785f305f207041a284d506aa3022087c16d1bb617545f9820f03b23914100400380ba05b4019811304f20c742a085fd15a22a541608e29021e183400185e5031d17f663485fd1a7231422fec16d1a4a37ec305454180e205b40948e53152a308416082050c6a367c6f680eb175d09e60b6847f04f22b446928dfb0bf909e6634827918a200fc077860284f305b46928dfb04f111fe038816d025a11d45688e650582081431a8d9f1bda03a4542447588ea03d45c7447582da0b0410286351b3e37b413cc0ef01ea2da2089c05d02da01b402a827908fe0c742a08ad1152a0b04306820502b618dc6db8d911be6044c23a8aec8a83183c5a685411665183e019803b1c35180e3018bd28c17182c075854116fd182e2a08bae88ff09e402e816d08fe2b447148dfb015217f654280e914f911fe13c805d08fe2d346fd85fc88ff04f423f46039c3a377a2ffcd9f01de0a3223ec16d1c5237ec054847c88ff01740b6803308fe2d3416082050c6a367c6f685fd81de2c6a23fc16d1bb6175410782010c6a367c6e580ef051a37b47158bb907af076431c428d8c662f4a13cc12500ba00cc146827914ee08a4177427982da09e45a68e530582081431a8d9f1bda03ac58d4279824a09e218ec14d02863082177c1250baa01fc54a8043024e29f2146c033046a05b40368055051a2b445778aed058205341dd8d86851b00cc11a806d00aa03bc1538279169a2d8c5b08b1b058238ac71683bb08fe384a13cc5d50076094c033420385820534147860280bb00cc119805c831f01dc234815a812336fc6bb828c80bb0244559818f167a024c0138c6d17ee31ec160814d04f231a408782e90c1a30dc2f285d903aa01d403b805d041e0e3c1778b85063a32541018c1702b6123c1eb431d80920dac6478c84840700cc5fb8c6d031e2cf40488ab3004e31ec13c809318d230dc17481d5021e179403b85d900ba01d4107820305df043c2fc80a91a4a0314063816704ea0c8c0d5804d190909e65fb8c6d01222acc0c78b3d012600cc094812d182e080e5c28c7b029a0b0402882351936080c0748e2b05de16dc64c420398f6053403586690be608d46c2418f806608cc5fb8c6d0406305c63d818f01222acc04c8540840704f413c418f831e00cc0488ab3024a080a13cc0911566063c01982039bb6079c61b418f806602445598bf718da063c60b8099040609e4174c10f0bb2016c00180051c51043e1608e271b9e043c0078204840704940938b85008608a403f418f806602446368bf7040609e4559818f02762e1405480291c52043c0b3816b0c1e30dc2fe8045044e031413a81f30355043e160814d021d080e019809118da2fdc0928279031f2acc6ed8c3700560b0471d86351b8e01841748e3b0c6a1884015816b015209ec15786df031e083c18e807f008e3212048c03318da02442ff8b3d17ee080c60b8129012a09e42a0c2c10a81080e59e81d518da03d45c28279025a00bc05482c1029a3494087816702d6183c3098c370bfa37e401f80c5040609d433245ff81220754190c03b00cd02460198bf718da0c8460b809104f308cc63d413f827e1752048c2c101222cf409480950a81024616085ff01222e140758bbf1c5602ac6fb409180760b04054862504f238a43078c3702ce00142fe81f1012117fe1608125024e38ec5c285b58c6e03ac3348e2b1a6d15060a18de0864300cc1198c6d17ee00cc63d82c106422cf42a08c3703e203d40778b85054e38ac09687d905ae1c722a0c16b1a4a3962190cbf718f6053463682c1006603bc07a8bbf1c562e1405580d704f2180461b8d8b1bb6049408742e9970a0a4e1148d9484f305ac05480351c5239341574091818a089c13a81aa806700cc5fe806b194631cc02a809104f22b147178ddf179e0a4c60f814301320ba45a380270252016c2ec85db0bbe1a1c6df861b00ee056c1c7848f077e0f5c66842e98132050c03580550642332c17486870bb2016c0318ba106ca3342190c0990286) (ReplayFast.packedGroup 6 0x80e253851e83e3015433e86791ade36cc00581bc831f005c0d5418b89b6059e35f8670827f011c040413d87160e34099c309074d04ae095810b8296042a095c12b174a054c602412b82a205340aa8baa8217053c0a68bd681930d2c70b805e818f12e429140c5818a333c1b68cc2818b0d841b38cc8817b02d408e40918082386a044c3e908ad01de05781330239017608e8121017a115a01ac4c10cc500ce2d085be80530c4c188857c800700cc02e8003012200d455d80990126306c5a0829317f61bcc11981db02d22e1c01480a9195201dc5e4827b051e06ec313862b1ade35dc32b85e101920aec030843b01e232ca03bc29b1bda35fc0dd40358122000c044808b00ba00cc0628c1b006a02540638b40806b306c5fd8055170e34e40548127188205a401a80770bf2389c6c685c90c4a04441f381d902d206ec0de84af04c60a3c14b83470589031607a805d0122042c01982330189042e0ec8e54818b02445fd810b16822e1c096802f00ba00cc0958ca901520a6c6f686010c0e35dc6b780c5037609d40b38169188207c401f82250355042e07a803300ba02440858bfb046604f2085c1d90216310209ecca9051e2e1c09e8125027e31040b48077037636342fc413f846a09e209ec0ef1bb617545e48c41041e37b40b4803504f6062c3118606821704f46ed40918006022c02e803301220264049810b17de2c9c09f829316e504fe0f08233180200a40b6813f174e0a3c31c86271ade36dc2f0820100c2083c09e807f01e2011c605836d180d04fe14d80a70c7235fc06b410b80060244049805d0066042c09f415b8d4a122a0acc1e10c7104fe09f8233169904fe0f0815a8217024402e803303c208cc08580030122026402e816d027e063c610413f82da365410782010c6a367c6e5863901d238ac146410b806608cc085410f9b1e0cca085c0030122026402e816d0112022c02a8033021630845bf82c1015200a410286110c6a04946e38dcb0b9e376c17c8c1303b601846da833f09aa0d54614410b812201740f080030122022402e80330216043c014815b02b2011c09f4159827a376c03f82c318a104fe66e80f1046a33c4293836d0bf5043e0b6818f171d042e08580a90052043c6ef8bd2821f05b402a82c1040a18d46e38d9f1b96173c0308ded1b6a0be419f84d506aa2f72085cb8f02b22da2048c00300ba00cc0488a8d021608cc600410b8216043c593809501ea2fba087c0c702172dcc69c8bf3051e09ec0ec82b8812300cc1198090818f08a409f40918006017404880c7021e0ba40858a77012a2a52087c09100ba05b4087820315a1043e021810b1c3a377c0758bd2821705b416085b50409031e048805d01ea03a4113409180ba05b400180890066024408580c7021e38145c78c21015202846778d3918a2076401d816d00aa00d4157821b041e17e40418d8d0b920e7c6da82f919ba13541aa82fb19c9043e08780a91c520ba65a680951841043e5bf80951615031e02e816d00660244085810f01de031a0adc16d031d031e0638bd31bbe07646d38c50821f05b423e85ff0c6a1774100410b95a21bd453e40c782da37ec0634091824a042c0488e531bb6056c093810e82b707645c040918216049423f809102b603bc53b415b9bb603bc0ec8aa2812305b4113815b02da376c2ea820f040218d46cf828d1bda02420adcb4d02b62c6a113c16d15a22a140adc2c11bda1c04102410b824a0ba40ad847f0216376c2f5415b82da063c113410b85d2049423f810b01de056a174c16d15a2063e160828f1b3608120adc18f02b637fc01a85d50587083c1574227971e049c610415b95a22a140acc29b1b81042e23a8a7c800700cc119810b00062fec02e8033195205340f0828f1c6a04ec5e48c4103e605640f0828f027631040a680a90052016c2ec85db1c4e36346df81bb02ce056c5a0812d0df1056e0f0802900b6176c6bb80a90c0a089c6ed81ab024a09d40624159970e05645a0802700b617642ed8e271b1a36fc0dd800f0df204a40748c1a82b30784147813b1882089c6ed8d95024a306c2f38159000a18646e581ba827705a47038d7b0375042e01982330066000c55d805d0216076409d410b800600cc55d805d0216000c5a08ca900ba00cc1478bfb046a32dc0ad8c4103e209e460d81291bce1c7c72d8bc884f307c407782a70a4e1f7a0adc14d00d601540b481bb1ade14d42fa410b99522fec55d810b027734e4620410b957600ec14781690376189c3158d7702ea37b45e4806701de03ac1298b8705de01de054821a800700cc119800300ee00cc02e810b18020784593802700b617646c68e148217300408581e1028e2fbc0ad85d91c0e016c5f980291bb604ec5b9415b82da36346e7863905c60812085cc0102162fbc0f0816d051e18e4313862b1ade36dc30d85e10402056402d820f024a009403f410b980205b40f0828f0c72189c6b78db70bc2080402d820f00523922084c59f0b8501de001805d03c201da063cb1b1a4a2da203bc00300ba05b4036805500660f5c0ad814d063a09e45a6802700b617642ed8dcf1b7e35dc10282010212042c10a80e900ee17246288b8f071e0be4063831f07ca337213cc14d063a05b413c8d95171e02a4014805b0bb2176c6e78d77040a042410d86cd18a1056e019805d0006)))) (q (q (ReplayFast.packedGroup 6 0x14e44e546b38e7a321416a876907a6126c22583d3093610a44a68881107e250c0c489470cae1acc37782c312951da639e846b12811cf6642873d05ae11bc1bb876907a6126c2148bcf0ede1dd43b984f505861db4654c6e90d8631fa3a1c46f0e851d062d282ac8e7b11bc16a873d05ae1d04398872703121dbc1bb86570d5a1b043b9877509f631fc3b6473d88de1cf416b876e8e7b1cf42378c8505aa1da41e9849b05ae10a43b587270312195c35986ef05861dd23b4c46f05ae1d0e23387688e830b5c3b5473d88de1d042378c850e7a32a41e9849b08521d0c40182d70e651d0e35986ef05ae0b0c3a14ca985ae1cee233873a8e7b0b5c39e4ca38b4e03942104c9b87a6127a64cc3d3093532562ca85be991f141c3f64c85990a0b5c6364c8585ae31ea043c045010d2a3618a8a8c98ff12b429c851898f711bc23687608e830b5c3a047878666134a3c1c78718f61e0c234879498f711ac23889d88f0f11b4233846f0f0d31ce3cf847113c131b649584710ec531a64a58c2198422202380c4a70e0224625eecbdd0e61317e15b87f2898716144ae4317862e130a62cc2b50fa5314615b87ea82370fc408d845885e30bc42d085c298930c3c1c44c4599ee33a41ae8ce098830c9c3af4c378482159a61ac5610b7d30c615380f303f130a62b382590a1d309e5df897e8fe30adc3f84c25856e1ffa610c2b311a9307e15988d898370fac0114c1783b2136a609c4470839303e2998d2a952b2a541c64c0d88520c7a605c6c318131b4c2ad45b98b1214cc2dc4c07946214cc51449c78a6214e44e34a598a6214e452c4a2b8a6214e45154c0587da15f219dc4a70676200a600c04d066d2ff61e9813c820b0414081433b8676147a5fdc52f145d2fde10e856693970d0c26c49c5938a272a5f9c35309e52fbe21485b097db14c46954bdd85661d125ecc8e113191b1e36386ff0b75069e19781a709a52f5e35e86c497a714cc3054bcf8896126a5e4c32f074d16d602985b49783086c6ae47f9856e1fe25dfc2b311b9225e21b842b112d2ee62ca85c2975f37a42dd48e1856623825a3c589168d198e0f08e328cbf198c32f45cf8146173a306c3ad0c192e2e2c28b8a80f300c403c45cd80aa1732559c14f15652eae0b1845c86fb0ed41be448d82aa12325d3c4fd06a92e9626b85ca844f01ac0368226974306142574b9f82de074a5ccc29517292bb66a281be860315ec1564105860204122e5caed0b952e560b481d903752e460b681c0971f01240694b8b885e0f8420746258c4a300a5c3c58f0b0a162c53449c9938a383c4e449c58a6614c44e2480186520c9c4004075804e01d25c2c4cd0dda15725c0c08f037635fc06e4b7f82d206ea5b9c4bd00452da6275835496c70a3c3704075812601d402d4b618132016a5adc4bf0702148a152c2a5053e35842be8317004511fe25284af0a6611fa5aac04700fd2cf60f18d710c86092a310c4d7037917a62f4862103192a5e0b48b3c9527189c0de45cd80da05b42e64a9195222a5c1ae8a9280f3085c03c4b4d89121aa43044b478a6613625a2c2d7023d076e0b681b48277076c09d46438c3e190a5a0c011069d2cf60eb81b4966b05140af4b33984a0d946134b318cf619e40ba8db300120362593c5770ae2108a592c5130a2212c42694b1b894a131a545ca8b17da04b45984a8b8262049c5924a7b8b0216e253cc3830a4529d603e83a68c27052c3094a7394e629ec538812914f129ce5398a75025a2a2a539c131024e29ca577c18909992bb600980050191037e0e08d7f01bd2b760f08ac28b97172c0de4ad185f60d7c1a44ac597321a42339c6730d152aee2d085c09567115408a4aa380a6054c2fa4a9587d62a3618b857c950b054406f4a7d95ba042253bc10706ee116a2a4c549102716742df48098b4e15f2401c3270fb3129c263471d81ca169c1f4845707ae109a380c325098d1be62598be30def08ec29146f587060e921dfc531094e0efc28c46f38a5e12b428c46f1802e388a376c6ab0da91bae1488c348dbf2f641478bc48d9f0614266468d878e156a32ccbd7052a31fa00ac65900291116222831e8ce30b942a0464d8d661932332cb7702522bf2331c21504222d1232fcb350426311232bc4a7099118de013805a89c7138c2be46338d8e197a318c447093918965c8812d169d188e2cc84490b6105f64098809064a200a0bdc17b02fa15f230bc06d0be9184e05585f88c230f9c1c6460f80de0ecc343460d8922122a305c5890b7518162b283d88c071bdc37344cb894e132a1c9c39307222c1a2ffc55d0bfb175c37740759bde01d22fdc5251a9517e60298d9c8bd7013401145e7897617962d2857c8bbb092c6cc8dea8bb705ac10882008b9f156412845c9816a039a2dac1451b4203722a0c1fd0a6232b229ac3d9093d13061488bc0895f1294264447f89b611f635c86ac88eb12946dd445d889612721f3c3e908b10f96057811c87b714c42dd43d7861e0d521dfc4c706771aac36243318662006c19d4347808e0e741848332868b15e4269433f864e131a18fc5990b610c761c18088860b16ac28442ef83420a1a174c5a705550b0e2c085ac8577099414342b987061172157c3d309450a5e259852285270e0c22b428d896e12d4011427980de01b428e422784c20b2210dc6eb0d89) (q (ReplayFast.packedGroup 6 0x13c469a4143852a0562088c0a90286044231ec1530c7902061cd808100360e1a724c4b30a49391e2a285249c8b026c02f4bc385220a3c5e14e438af215c415645d384c2174a720c47d09b911fe2c4847e9afb0a546be479380fa0e92359c6b30f2501e604b80789c77166c6934b3180a62cc25bfc28f16fd199e26b86670c4138de31585df00b600140de461380d6184a2cac5950b7e09045dc4e358b3a154c2e04e3380960cca717c5951a4d180e30182c29c5b149411b84f29bdb21bc6f64e2b81c20ab2174c0e5194615ec1744dfd8a0637f266ece2b12952d265a4892f08da24fa5eccbd9110d29062bc85710555269e2c08a409337269c233846d133509b61368d80970f169c66e4a43970e290a6fec2db1bf938ae493842d12b5389e43e82b70fd137f66fe8e2707a638a60b1849e9c4f388c712c94b08da24e2711c8ad08da3146628887e9c3f06ac0b78d808fe31fc44424e179bee317a6e8c2650bcd32962a38e130acd310e2a38524843307f410c4c0587ce04d424e4a09941210bc21d891a96931184231892a948f0d0c5234a238a861492510c5a3180927de4fb8a2108d227824fbc46708da27da4fccdd1144611b44fc4b37966e32945a4821518952cde59b8211042e2d0a59bcb370426310a6d6c83f08ce210a08bc1171b59384e11782350a4938460b8820c831f00740c74e0f8612008a100c517040133ce18a8386901320246f68cf294832e1c5204e0b81ca360411e82e8901309944044ccd86fe0e82663c385052d2b1e5638cc706c23332704c5a510de15f2702cde90af937fe6ff894a9bc7011c6f14de19bc21f6a6ffc46712e937f662f8df71bf7119c4a54df788ce22b26f9c883056e1fba456c8ad110137c665f8c53042232aa6f7c2ad017215f26f6c5a7180910e621c88509bd704e422c4de984d209ac0114de38c52127a437c26f1bc5215e42b886f086e219a6f3c0e301f9378e13880229bc30b943f04ddf921a0b944724dd584720aa209dc09d0275317e62f88869ba3119c23489e2984b224c61289949a4b169c1f682710af9225e44b8d251145373e0728ca3084a0fac1aa4dcd81ca0a9a6e4c57b0551335666a843b0872247a6e1c1630941370647f82e511a9193e32786fc9b7f02c4059857c9b7702d41534db1856e1fea62fcc5f12e936b61f884589487160c5214ccb90ea0b9443c4cc99792332c4484bc999922f22504c919086a24f24d9ca09087610bc4d94a09941210d44d24da5927e10ec48e4da38586130c2d6451f83f6147a520c5891481147e1bb851e91c323844464d9d87c60f844a745ff8a6217fc1614c09865236724e5c52f139527b63578c088e7f27b4230873e93db285c23689ec9b4335d42574d9d864e26826abc1711aad2efe5df888896e7168c2be84bb89762dca6cdc8ef00451a7601081ae881b1a742064d99830a34ba6c8c0d5054d361e0518d689b0b064c0cf80229b07224c15988e69b03169c6af4c1f983e2212697c5ad1a5e195a101c3770405298e1948327133d296e2f986a50911296652c8a5b14c535de34286b48d8f1b1c6b6c4a70a3535ae376855e9a8b12b42c8852f0372136a69bc189095d3496218889499e70fac6984cef848e1fb2672c2470ab933761f5857c99af11e42dc4c598d721b424fac46d13e9296e2978a5a9423091c3f949d788d2119c44e45fd97fa17f46ae47378e6e275a4ecc01900420cca4ebc9d908d2117c4eb49d993b2118c50845e5896217924d3c99708d2269a5e4cc5910e910766a5841c80f701ec5e44cd5928210f448c4cd19992332e47282b10ff9332615b82b30fb522b615b87ec88ef12b4297851a88e711dc45a8473116111de23c84771159331625b817e996f0e341d24cb586120e2253dc53114f532c62d28dd49953120453d4bfd8a66156a5ecc9750566236a5e7c343168d2f0612b81f893d306240c387ce8adb15b413e48ef8b4a12f42be47338aee15cc39948eb9a5e16b2399c1cf09e50a664ba846b0ee501ce49d8073109d04f616a813d05320b5c3998792914b119445247a9942a118c4ed460b8a7231fc6b6860a8f2b09b42cd857c8f271e4c22f84650f291e4e508846b0f251cfe23189e087172f0463f413d85321cfc1c582d5027a127a3b4c46112d11d360c481870f911ace237846108ce1ea209ec38d0d6604f239fc2990e7b1184233895e8e6f1184236846713d11cce399838b87a60e2a399c38b093e0e343598bfc8d8b16642be46b3803618a22a4c40b16210a66359873d0a5a0a645e7894705e215241bb8733128a246449e84ad0b221b12399c37711de23ac47484ad0b1e1b161a185190d8a1ac426c44cb8ae6170a14cc6b309960a6444682f10a022f6214ccbcf0e7a14b416b82f10a920ddc14c846f0eca1db43a283e10b2612b43b4469b88ce1d32270c6b90dcd0a665e7873d0a5a0b5c178854906ee11bc39f872f0e661cdc256859107c20d0c21685190d8a1a6c35886bd081e0a642704bd78dde1afc26c4bcf8b3e0f9c16585c289971acc16b82d508de1dbc39e852d05ae0bc41bb87310a921dac25385190d8a1aac393876d0e8a06242c8825f09960fd435e476984be2f5c28c473d8b8a16fc2b982cb08b11ace39e86b305ae1d8a359c73d190a0ddc359876907a6126c2148bcf129625344a384f5058632a44a24caf895a) (ReplayFast.packedGroup 6 0x2c0a0c6c18d15fe07bc751801b00cd06366d38afd060607540c68b0516fe18ac0ba81f716060a3c0778af7049a2c3c582815101ba101c5884303831a2c1403380ef00362bdc0a88b9906a5023673d8aff011a10245c08d7c85db10fc06e424d82a203ec538809b0cc607a457f8da90cd619241768251046e2c0403685d10a6e3862046cda715fa07545bf8dcb0c8a18bc33f862b0d4a19a43138db703ee2c0c1478b4116260234051c23b160102365a08b131b4e2bf410885db049a092c28a85570116023405182ed08122c342d983dd0aaa156c2478b1109aa1b4c244834f0d8611441818518831b063458481c196820904589418d84722c046d38afd031a07dc581816903aa06dc0e081bb0c4e36dc2ed851504822c4c28b8b0b0c5a352c1f4830f01de03ec20f418d84722c046d38afd02d2358c03380ef160e009457b8233052a0764581822d0376084431387cb0c3e063419387cc83832bfc14a8d7c81bf2c4c2ac83af01461354201835115ee014c0a8800f15fe08dc58086170d4e14fc2db8b10801f0544029829b01be36cc6e28dcb001e070206fc0090016037a009c01315fd0d461a8860c976b01b40b68a97176a06d274cc40308163a625ccc4031d4e369c5cc8afc9d4f18ac0ba829501b91b260ea83c10d913a9601f86c89d4713c41aa4e9f80da36ca576cea114e202340728e9f051238041ac8353160e13542d28029005a0a7c57f81e115d93a860798ea09af706ec6bd80629d4303945878cdd1d3f3a5c5844cdd86a60d6400d8067141213fc66e45eb9b1e17aa74ecb110816101457b8e9b81e62c3a1a6c34d07a13a660738af69d2f0edc5884e9595a23a4e58381ef1ac52e0673d8aff01f6358c5878b0703ba2e04748cda715f92e0614a8169172a2e04317867f15a139ee5a08e19847e2c4a5a0c40901de2bdc73d8b0316822bfc0f7840901de2bdc73d8b0316822bfc07d8b0f0772358c5838ad10cf605d470c8291047a2c125a0c3b903ae135c14a81bf0c5618bc0ba867f1682036a73dc4090772024458380fb161e2b4433d867d02ea35bc1188aff09ae0a540e0800f01b5386606e8b1982a62c4223dcaff163239ea204cd7d081211ea2b7c09d00bd11ee07d8b0e869b0d941dc86cb069a15bc23d8b1083b701b40ed4e0d82922c426a4c06d04722c02000c1bf0dc23634000839e83af075c5dac1df15fa369c538401383ba156405183b91a922ed426b83b90cf2372c1a580130c4135265bc8a7109ae0d8c58780f315ee0a542e78d49037d2de605181df06ca2de265ac399196935f60778af6973b055458845f79afa2bda2b7c00d0ab2028c1d580570bee15bc3498b9c976b1a445da4ddf9606028c0ea836516f22bfc2ac83ab03da2bf4015805f0bc61a4c5dace19173b11a41e84b199a721b260ec8afc8c1b0ebc1a983550806105c26a8b11161e16dc0aa853f0c1a1a943644af189ae0bec1dc834e89d3100c5d38b1107ba0eec2db81551c19138e27484e295c32bc457083651a112bc61ae836115e1105646e82e5120d104e20a84130af920e641a883905ca213a58acddf13292b1646d82e512090e5e1cb821504222c621cbcb1504262ed21cac41b0af90e461c88b9d072a2c321c8c39707222c2a1d4c09d158a0ea25f3c01b06a92f0e3008db703fd1a3e1c883a90a2e1a3c344837896ef012c06943a987220ea25b8c309066d00462fc8b3100220d2232ccbc30cb12dae233846b0e4102ee05d811c965b1f4c3a687f4965711bc23889da8ccb19945b54a8b96562f9c0968b76922304b4596475b95162dc23acc9110eb6119c3ac491188d611bc4884e8f87de115a746c7710eea2f4c3b64e8b928211ac3b148eb91d61f62744c46b08ce1e5a1dfc3a707460c6c1bb83be93d313cc3168522916f029c06d486b8fae22dc0c28830904b27a4435818310493a1e1cd83d89aeb35d4263439f8bb2016a09fc39f027d3a1613081fd059139be25c85249bdb37b40114d6b9ad61332339c847130607f448445f380a2026c2f945bd9cde0794738440d87c2162c2de847908561032195c2fd06f219cc19540838076020a741c803087623aa740c2e504c60b1273fc0e50201288e25c8a22815f02bc05984589cfb14cc2c48d4e9b930f4c1d04b218262049c5904beb8ae637225d2c98912120b9446f4b7987722e92591cb23025a049c5974b23964604c45f54b7196e22c225b6cb6d15fd2dc65be812916e117a61dc85e896db2db40948b789cf72c1c57f8b09077205a42f4c2fb06be199a03cc01f01cd00c601882170bd201e2737c02b1cdd39e630d86469cef077c71b434180ae0d0434340ab8156036273ac54f04161492167c2cf00b939ce324824a9ce3380c1254e6f83ca016a736c0b901cd39ae1bb84568bbb05ac10885dc9cd32c0c57e85ef16012ec61478bb09ccf0ac44434e65861e0d6a549c00d002606d22e6c5cd152521fe46982b310fd0f3e072810287530ea41e74e0b84ca382a731c57b0aea1082730c53113da195a1e3c3c7064a1bb62ad86ed098d397e23f828f1ca5059e0b384d89cbb15ec22c4e5b87ba0e9a6c3c3ad02aa361a72cc2e1036e0aa272bc6bf0dfd39561c284569ca72f4c6de84ae9ca3028c1d68d689817302c28c4e4f809a383a726c7ff11260ac44734e19814638622f8c0510be1392e6b081d282b3))) (q (q (ReplayFast.packedGroup 6 0x187430a86490d0e173c03681dd160208dc57f400d811a2bec0488b0d013a015c57b814500a608d458983af1a72019c57e801b01fe00345848ea3038100360488b0d00ae2bdc19e801301ba0032048c057011a03fc02b8af71622024458184051612102c0fb806302b615942888c951626369c57e844901ba208440e8533103d02460318b1300ae2bdc0468afb16220eec6d38afd028a014c2da8091053607bc0e0caff052a2e540e08dcb160a35246d9429b80ae019c00d83531d460a6a048c5b500c62c4c02b8af7011a2bec58883bb028a2c241cf840b003201045988b0715e20bec57f834f03de135428c828903a5015e74d8091161a018c589805716220eec1a88da715fa100c0468afb09260f442028b0303c60eb430e86150c921a8429b848b160216dc11c8b04880b056c5f38e1a87a3023457d805701222c34588849300c62c4c1dd835108062c241cf8041160e2b441af867b0c361a7c1d68441160616ac0fb815b0aca14421d6c5b502bd0e7e0318b131b4e2bf403381d503de00321a8c08d1c1a2bea048c08d15f638341a84057811a03cc587839f01222c24586805706c62c442508405136902461cf8b09014a039c75080f3161e023457d8da700c62bf45898b110292124c2028091160616d40f1815f001a186433c8e948123018c5898da715fa0244118847a873f03cc66e8b0e86a3015c046809d077a03cc58884a1075a023457d815f0c2a1c54389868680af023457d84971d35004e19e8231160619a45848013011a2bec1d58057013a07bc2e7864901e62bdc0a287070be90c0e0ef85b51bb10bb618385b507a2156429f429b86062bfa126c4b309a5018e11a8b03049a2c3c2da8241047608fc5828b0115fe0a3c0ee86391b96363432285d90496084457e8da714e2018c1b68367160e2c241838b68849b15841ee8b030b6a12645888afb0c1a052411f8aff00aa0774120823b160a2c04147853b1d3d06362fb8a70822b08bc58040db82462be2052c0db16123a5c588824d15fe08f41268aff05da2c1406d8b09014a045457b818d0c7a367c1268aff02a6014c74f843e849b0e7c58180db1612093458984d701b62c2408a8af7014a08bc1198b01160a0a6c1a8863c849b09341cfc11515ee054c06d8b09081602942da839f162617e403680a2873f16d408a8af702a6036c584840b03af135c0eb81f183e22a4c1a74395846a2c4a176c5b504622c0a06dc0db022a2bdc17684f11c790bb614a8afe81b7045457b801f002e0d4c1aa840309aa036c538808d15f6019c0a281d503920bb457f40db872a2c0c2da801f06aa13541a980db02ea39dc33140db822a2bdc052840301b50e5608a8af7014a007c1188233045e2bfc5828b0106a60d5420184d5150a0d466bf8b90831b063408ac0a5003e02d405b80b915f201ac3998351162608d4120823b047e2c0c5828b0115fe16d416080550bda04545848b11072a2c2c55983b31b1104561a88b13046a2c0c11f8aff03ba0904582823b160238541a88b13047e2bfc02a80b515f20904582823b16020b040b68235160616d4399806b014a007c3138dcb1b6e362c6d98205022a0ec428a839e8bdb0d4458980b9016e138a1a8c351160608cc1178231160a2c0457f85ed0c4e188426a828f172118862f6862706a22c0c1188aff04662c141178b011c7a2c2414786da8bdb02d457c8351160608cc582822f16020b041188aff02da1ccc052801f1b6e362c10281150a2a145c1cfc44f071a2c2a1a8c35115fe0e7c53881e9016a2be411e8b05046e2c0416085ed0b6a17743e545ed816a2be41a88aff047a2c1411b8b0105820e7c53880b703d20b443f0439f816a2be41a88aff047a2c1411b8b01058202dc16880171c3a16d42ee8afd03d61f821a8c017073e07540ef8350873f16d439980b515f201ac00f8b1107760e7c5388621161217b42da81db160208e45b18b048c4316d426b8a971d210e7e3998055016a2be403585f51ade2904584839f0c41290600f80e306a51cce05a873315f123be0f08a708d9311641c6439586b61b241ca47cb83da2bf2399c14f16211b2629086108d4f09bc39988ee8cff015404e81e1051e18e46e58e9f028e054457d8af701e219ae5af8b0e8bd3077c722400d95fe05a458486210c5e372c33f8e9d0772135c02a8af1069e2c1c00680411622023457d81491b66027c03381f71605056e0468afb03ee2c440a4823516260eec033801b01222c1c6d38afd0aca13541188aff02d217a458483dd06a63a94119848f080606f4582862b0b6e056a2f4cb110d9217a43108b0f0c5e03cc33f8af708162bc2334cda703c62bf2331c4f115fd14fe5b48b128607023457d8af7028a2e62050c3031621027604e80a10a7d185e0f085ca8c1b0edc58483bb07662c4c585830f16d116d604f809b0a7f2bec0468a708a6f084471c45198b6a01b421fc237160110267008b06836b06d41cfc687000a0e7a1a8c06714e10c0e24a815e81bb037458281d9047a2bfa0e0c29102d207640dd862b1b9605d46d9800901ad0376148808d15f605140e08aff02d207640dd862b02ea152406e41c19d260a44170818101aa0c6c0e082bb148207bc11884d31606078c0c08b2d046e08b20e0c2311606078c0f787da831b0a4457b408d831a2c245a081c116262c14046824d846a) (ReplayFast.packedGroup 6 0x29c4009800715fe077c2da806f09aa34d4583802d001e351c345400f80022c2403784d506aa0be40078b0b1626017c0128239160202941be844f162205240a78afb15f204d408f406f801e2c2c589805f004a08e45808517000e2bfc0b6800d0026002453881df014a36d4313862f1b6e1a2433682050a7a0afc2ab83d9071e0dec227810d01b5017e0078b0b00de017c009800715fe16d40078b0b00de00245388051001a000458481df09aa34d4583802d1acd017e0068013000e2bfc0048a7103be16d402881b4804b2e74582400f80022c241eb84d5000e00045848013048a2c4c02f8243160a0c3c0068aff0b6a02943168d430806003c57b841902f6171c011802500be2c140008b090c5a003400985b5000e2bfc58885b702aa0c3c0048a7103be01446b38e370e121a94274405f80022c24187800d001229c4009800715fe077c2da823916020d4c1eb84d5014236d45da8b071b1a00b42ec85e906da2c3c20b8098801b18345884001814a0004047805f0122100c57680e68003001c57f800d161a02340048a710026077c00085b50b960d9c5878e0d15f603c404ccb1915ed00060038aff001a2c340468013001229c40ef85b5014a017c048840301ce0a24000408d89ae0232048ce97001a2c34009800715fe16d40eb808d80c62c4a02fc013000e2bfc004818c801b004c0038aff001229c45bc8b130146001c57f800914e2004c5bc8b13001a0904582400d800e2bfc0b6800914e20d94009800715fe077c2da8d7b000e0a3c57f400780260024538823f16260264586800d1612017c26a81e9000d017e0048a71002616d411f8b13046e2c0404c8b0d001a2c241b2805f15fa09146ef80a501ba2c1c01681e900120234538400d81322c3411b8b01047e2c4c00985b5001229c40ac84f1160e0f5c016836b1616035c006408d811a178432485ce800f09140048a711bbe1564048800680bf00ac0f282111ce2017a04cc237160201b411e8b05047e2c4c009800914e2026458484f11bba0d541eb831316160ed428b809d03da2e7c1448b87053e2bdc0a885d0813b2c042da800914e22bf40f285ee813308dc580806d047a2c1411f8b13002616d40048a7100a20ee40648099161632d418483990a2a392419a8b9d009a17d457e8df90bb5026611b8b01047e2c4c00985b5048a145c04c81d503da39a204cc237160208fc58985170192027400985b5048a029404c8e6901bb05bc02684d1173e008c28781b1061a0c2c2cd82650af9032611b8b01002600245388b07005a0d8406480d78b6a002453881d503da017c57e85e1042239ca064c00914e22c1c1b0801303d21fa204ec23f16260ee411b823d160a004c2da800914e2135427784e7039207440e6809d16160284583802d05f60d8404c80c8814303645118cb4813b2c4c1dc8b0100da09140048a7106ee145c29580990fbe201c1b08b07013a2bf411682110fa102762da800914e20144052804d09a217ac0d881af04ce083c3f282e31ad1026600481e914e1001e2da800914e202340128007005a00ac3658b0715fa19f4268816f0c9206bc107824e812315641d5800914e20d942da85d90bc619d4349834c80272c0c06b800914e207840488b0d1606004c0048a7101322c046da8d8d0bb208d41198b13160a0ebc33f4099845e2c0a048cb030122004c0048a710aca181411783dd1602123c1188aff02da02640ea81f3037a2bf43158d8d00561a942ec8b6115f612645888b0f0c1a0184703836d01162c1c700839908062c2c2288488813302441188aff045e2c040b6856500c62c4c009825b0466083c58280990c4e18ac6db86a504022c2c316840307ae2c4c27285fb089e1234588409980120284538409181ae02742b28b09001229c404c8b0b01b22c1c1b08b09013a159404c8b0b01b22c1c17d80631626024408a40d987320f6204ccb09013a018c58983b90aca004c0048a7105fe036404c8afb01ba0d2c33b81151b6e075412d822f041e2c040b68200822b0ee4333816d022903760048a7106ce0f7424c8b0e81b301bc04e806316262c241dc85650026002453880a50122172c1b383dd161e12645888afb02921b840f882891d31035e1188afe814307846da409d96122c341d5800914e20d9404e80130462185c57f4091801223ba046c3650add004e1188aff00262c2426b8394802713540098b0d0c0a34d41eb83a480af0ef41b5839107520bf42b7852f0bb219bc1bc4013801229c400981f315fa00ac1188aff03aa135469a8b0706d615bc2ec8d8d16fe08cc582401384622bfc26a82351626135c58483d700262c343028d350749004e117809d046a2c4c1188aff09ae2c2426a83d7161600245388b01001a004669a8b06801b145c1de83b5005a0dac1c882fd06561a3c2628c2e8013023457d805715ee014c0a28091161a027400681d503ee07bc0fa8b0315fe2bf414a8b950c56372c6b781750c36191406b83ad04a200241e185f4801b0244586809d011a2bec02b8af7028a014c0068b1300222c2427583d716162c4430784951c7d004602b8af70a92023457d805715ee0244586809d07560514009801106ba358c583401380ae2bdc0488b0d011a2bec0a2809d001203646cf8619014100360488b0d075e0034581809d011a2bec02b8af7028a014c5888495075a)) (q (ReplayFast.packedGroup 6 0x5d430f86a902aa04b4309839d012e2bcc5b280f50076019c1158ba303aa35cc139412d876a090468f408199722f2c03ac14f040d01ae223849d091e105c20182dd05b2083c03a8081044608ac096814d00d60564139819b1972081c5e5427398d62eec103c45507662d34055419b880605ac0ff86351b3e02ac5f28455063e0ba41c841599966319c5f0816b178602aa035c40301ca03a4077831f00d62bac6598c6703d2026c0ac406b829a066c028809b00d62e8c65c8c6b02d62cf2035c06b08aa0ecc52d412d99fa33c4655814f08aa0ecc24486a30d4a367c1ce80ab15aa03bc5ea4075888e1274083848f082e100c107812d19fa053c03a8bd5084a3504055830f0c1233c4354815588aa0ecc2444075969e03a4077862515aa07a403a412d8212111c24e841708060b641078451012e0c7c1748155040e064407480ef03360e440f4845500ea04b45d142078156181c3248cc903aa092a0c8c19117c9066e579819188aa0e420aac447063e025c0a68245093a01ac083841708060b6416a820f091a038c077827302aa066c2d1819105f233241768391174a075412586450c8219e46e3863715e62ba4241834106910646223831f05b20644308419b888e0c7c20b82d9182615ec1f58a950323081c1168cc902e706440cd802282ab111c24e80ef01c60c7c083841b083205cc2bc831302a909ce68b8aeb05da0e440f48483053d05ce16c82d50afa09cc6648d6102e607e2246c447063e105c20182d9084a35041878be105da0e4430984831a2d0c3e1878d4b040e14942a7835488f701ac22a83b314b6184c0288a8688a32d9418f82e919920bb40ea85b716ce08ec11f8b431c622cfa0afc09f049639e40af443988721dd2220c2d9087f31a4230839088730b943a2441f812618da20bc415088e0b5416e83e7017a02241f48421084a168c1eb441585ba1012204c46f0e7510163a18e8a87f7251429c894687a321fc49c43cd87d20f9c05e841e878708dc11f8e48877704741f343af882a26021d6c54519790eae2c3858111e90ea66bb83708537162414d439f86fe3a3a1cec06d0be502462478090844308846ab439b897a39d2088c12702210e5e2d989a6872716ac1c9439584e237ba1c9c58114850e4660f89688157052c0554047808e0c241ce8334860315cc180401380262b841b3836306be2b7a009c01307220db41b48ae68723340c1b78ada8027004c682437d8ae215e4089437b81c203f21bcc593068612940dc84dc86a3073c0bf434f82c6112c251434d877a39f21a5c3d30a9617141198566867f011c314433d894a0cfa009c0131a210cae1ec849a861b0cc4185c337008e0e8a181c4c90c9a081217fc98d0ff2223217ec88f11c60acc4c842fb85f6299c29c8a6a85f714c42998a6485db360c4ca42e394d229bc2978a6c85730dfc19683a4853f01a40288daa853712b429c84da84fb1534063424f8a6227b43ec42118dee14a2008c533002101c60388397162d0816130827c83e30aac11e82ac82db05b42e641db84ca20220ebc1d703e2076c2158c0d10a507c60eb843903e102760728d65013a21bc70f420184c61b720f8c48f10ad076e42881d7886e123c21e88570862303443041cd83121abc325856d099107060058577057106d653189ad064a277a0bec1b502fa202a038c071072e2ecc10b8bc6837f00a41a9417d82fa06d41918804837b012c09741bb842e084c61f41b5900205f20c6c3fb0b85056e172892882b30b042ee415587ae10642be84b90d9105460fe8476816702cc60d4143886a0d0c5eb8d5c823f146c31982c4822b09946e88d9a822700a41ab410d87e20fbc69840df8b4603760e58d5f01ca15ec21040db8042083411d8b5a81af0e0c08940c9803a005c0d740a58a8a1702051c265014303441434091814202442c28cbd129d02862c285830b0e16045248a3d11ee293405088b501ca111c15b88231a5a328a050c5810b0629342c388f70b0a28f40e88098813b012401f8100813309946c04091812216044b540918aa616142c18a3b04820422047c44709350236237877c80df11b44f54063831211fa02fc5730af60aaa02bc34309bd00965798af50b6e2b52009cae106d62ba2008c4a50dd9003e297855a801b07f4740400b870614a2004c07f0749001e2bc8571055100161cd808480030024538800715fe002c0008af702a22c1411c8b01004a17646c68142800300440078b0d001a00045848013000e2bfc0048a7103be02940738289004a17646c68639037606fc580800509aa39941758b0b160e08ec02b8b12804b00440078b0d00022c240048a710026001c57f81df004a1022008c00f161a0004584800914e2004c0038aff03be16d40088b0504722c0402f84d51b6a36342ec8063082e19aa031c0990015017e0058099001e2c3400680011612001c57f80130b6a00245388417161e2c441b7849107ae0c0c5858691079a0bb41c94011973a002e0078b0d001a004c0038aff001229c40ef85b500222c0402f8b07005a0dac01285f10bb2002c6c681bb04720a3c582405f80022c2418380111602003c58680011612004c1aa823906a62c1411d80de8023003c586800d00022c24009800715fe002453881df0b6a014403681db1b6613546e38011004b00b41b5856e801f018c0008b090012) (ReplayFast.packedGroup 6 0xb6c202463f8c7e24f231ac6350fb223ac356865b0c0a10bc31fc46f0ec918f63ae846f122918de3a9846f11e118d63b7846f128d18be2f489428a730ebc29c462b9172119c4544627914211b44544625803e0e22302c6051299185e3a4842f0e95153630b8b2b0a991886310879b08da1e2a310c46f08e2277230fc61f0f3a11ac50f461f88ce11bc3db461d96da2c844888be88c3725b423389428bf3160c2fc461796561e6230ac8df0566222a1f4c3e907ce115c05e8c490849184e4eb88a708da227a308c97708ce25322f7c5ef18d1183e30787a108da1e3a307c46f08e2278a306cc7b18d918263a2860788de23522f6c5ed11da11ac3a44605907e23fc00689468c0311c439845fb926611c43b545f58bea2dac40845f98b0a161c47940bb8176170a2fbc5810b7517d623784670e4917ce237829c8be30acc39845ef88ce2f622f6c46f0d3517a6237876a8bc7250c21d89208bb70acc44445d988de1d3a2e8c2d305ed07c62bc81f08b9f0bd42a58aba8a3b07f47428a770a3917365f584568b970b4422b45498a9227c42368a1a8b8f171c50f846913bd171e23389f48b7b0c1c1a345b58346065401145a39cd631fa2cfc0f70935167616d807e8b2720a423388148adf119423889ea8adb08dc11f85248ac736fc08045598eda11ac4b74553878204022a6c46d0f111526233846913b514fe6a98d24835f008400d81ae8a7b0b64064453b88de11843d5427184e238aa08ac2d1022914e64bd83db130114de07080228a57067c051451591a20ad43f444bd87d62dca220c4410a2a1df20c8c4bd0322265a228c4510a431d7c23789188a370ddc044451983fa1b1a228c2db09c90236046845088b7116c3bc415b91a2056c47d417b82f6083228bc6ad0d8235b228ac4630eed13a63af846b123d1396272892689cf0bd471a44e591a20acc43e44dd90de0ab222dc781085e1dea0cdc6c30d75035e48c819b05ae116a052c54501ae29e42b88239014912f6237846d0eed125e20d847b88f6379224ac46f08ce1dfa249c4a50b1e368222dc46f0ebd066e2ca819a839b0ffc0e6405d80ba116a0cdc19b124d124623389be891b119c4de447788ee246213ec38304f9066e48c819b031a167c504419b91f624840cd857f0319066e24588d1033608a4491448b8b4206321efc3df08ad1226236891688a311444d244838aea15e4052847b8472391a23bc467123d11ce16e875e88ab12e4716408d88c202321d0c3a10cad1146232877887430e8435b42298b3a08a4409444188e211944cc42cf8706002c167845a887326bc60489c288470b4472a8022883715dc2b884570a4216fa20cc32912310c2e1858d50882f0d846434403895a272a0cdc4a51aba1ba4357820107ea2c6a0b0c19b17622eda0aec1e703c230ea045c161011605721f8c36118550fbe0ee8a9c87db0a4436f43b594f215dc14943b39d12286423787b28757209443541278cca2a2c0988127163d081e239820711650e8631f8218873b119c22f8a1483d700fc0f58066869321f43f482b7124d0d1e2d38423164e15ec18743418b0a0eaa195c2e512150c3e5c38dec85d3235c4ad82b50fdd0b8e2be82d187e20fbc01142cd91ba25fc15a87f4853b1c7c3a282b50ee509ce18a8dd08497193c14e42298482170a112cb8f16ee134a111cb4505a1087652c8a5c81770b3405d421b933a276c19389fa840f22ec24088ae83ff357410d847683370a54375419188e211b43bc417587d210820b5cc7308de11b43c6415f897e0e14295415985f60b8a0aac3a316aa0e820a7c5631c91053623087ae818f0e0c063414b85ba1dca0a3c5450b7d04b615888d48257088c11584d3068e14a2090c4610ecd000e16e8003082e1aca084c233186d02ae2328744813f239c15a87fe812f153c06340038006188c20b80971b4a25a204bc2dd08ca11843b140818ee601d6237894a80bf017c11e830080d310e43ab4003888e126c20b844705b2000c18f843f088e08cc174400380060b5420b82dd0242111c2478bff00d203945d4828908060b7416c820f00ea2a3c05580810116025c04f8b2917e208ac07a8bf51b262dd2040c081049502ae0f18da717e9020632286471b3e186c45b8b3516ea03d45f8407581ca016404d85bd02022fd45c7806b87da328a034c44705aa000c2478ae502120b5420b82dd02422ffc16c831f00d633241c882ed03aa300c107807517e203bc07a8c1102562ea45ba848300d20a445948d9304562fd2034c069012e092c3248aa280eb051c0af406b863e0b6416a841705ba048466481d517fe083c547809b00d608ac5948e710c6d01ae5ff8a8f013616f45fa4003888e000c072831f082e1102001c0750006111c24784170806083c2128d41061e01ac10e8229044a094c12a80ab0102358c1d2832a815705646784081820e04ac040827302d604b40558be5163a2a1c049847a825b18043048db70d5207fc0aa8cfc80eb000c223848f082e100c16a814b084a3504187823300d73364669807517a1000e223849d020e123c20b840305aa01ac0a584251a8204b41878d1717c208e40a780ab1966181c3048d6f0d522b94144823d0482325c00186e31a322e4429c848a82970394572412d882e0b64731812d063e064411e8d80825b100c11c8081041e052c05586010c12))))) (q (q (q (ReplayFast.packedGroup 6 0x1ade2a385228d532b541b08ce88d4b1494351c23703f11a862bc85291bd11a761cf80228d3714cc52b4529870214a2349c3b31a5e0d02338c8e90c8e26ac338890e8d230c9419388588d1f1ee42328a4a8d1713c40fc467f8d1619fc1b0836b19cd1a2e66f8acd06ca336a343c4b9097900063ad8a7306c22c8c000868702522dba25eca21097a008a344c36b06ca330a343cb7b06c22df21e4c9cf13420f244df467f959e0d7456946318f8a11945274607882e07743188ac3158e0d7456044418c0e110233ccab106be2aba33bc24d1c1e2f8a062c1d91571016e01a8524805b012c19b4027818a016c013802c8ccf134433b46338c662ad41b18ab08c670d9c1b78c90898313040ee81e11591130655b81e918e909463338ab683bf077c14a828f17a9077e2608c7c80b7026c0ef82511c06016a20bc4170c6519de34e83368ccf32241b08c928cc7365459b464983d2079c0f08c328c6f2a84552835d153d18ce55a8aaf06ba2ac2318c1e1082f105c1b583651905105e20b8c908c2f2b041ae8ac28c0f2724303402d805a2d5a30aca4514a212045374607938e27420a6c46f02990f161e28a048c0b28a47298a328adf0c9c1f08d74888327144e641758b4e111c07281748123110404886070ade18543028caf08ca1e3a30ac9e508ca1e12303c46308e21ec43d18caf0f5915be2b787888c0b27bc4cc8caf13d517e62fc847108c61caa2fcc72908ca216a048c5850122119423187848be7192449784650ec117be2f7873908c21cd22f7c46f114917b639184610e41179e3b18465127d178e3ba846f129914ee29d8a1308ca1e5a2c1c39f10dd07fe2f384bb1c1107962c1858512a901460f28050811307fc044863709cb022416d88e0811307fc30485ed0c6207fc2d584e5011217bc2f985f908de185c14e87470b5a092437786bf0bc517e60ff88d48113139404481ff0b56140c16d8607053917be16d84e5811207fc2d58cc911ae31a42c2842f09ca16b437785030d7e0bf420184f90c2902260ff860905b62efc2f681ff0b56129c2f7844718d211b4230846f10fe307c3a280891932370c1bb82fd14fa0ef41768531181517be0ff85ab11ae161433b45c1847e17022f6c5ef03fe0b6c2f6434583420d1417745f38b0a16ac17482490bf10d061a0846708de1ed2100c66308da119c4f941ff83fe251c100846f0edd12261728bd284030b6c47081ff840216ac33c86670cfe1a1c24482b50c0a17cc10086790cce19fc3438489056a1814124846f0ee21c9c3ab876d0ebe07f421d81fe891319fc10084890cea1012302c7ed14fa092430286330c991a1e16986788cff0b6c33c412188de048233cc679056619f6398846f110119e610086310bdd19de6348e8309c919d62238c988bdf16ac2f745e9888e17a2244c4890c7b0b6c3064489891218f431882008cdb0ad43f5463182c618c21f4c2d307d1106619284188ccf000c100464988e2118c3b3425584aa159a31ec63d0f0518d631a892b08d2250231ec2db184218d6233846d1261180611c85c488b716ac3c8843508b517a60b182ae8bb711b442e45878f221e641a18778840720bc2338830840316ac33b82b50402199c14e42018b0e19dc100863505a6282412485ad0dde0b6435f863f0cea11bc101875e89130acc300887e84071dc4201876c840308042818677056a19a2100c201128619dc2f442018bb619dc2c382030402129c15a8587127a25243f68249128a14bc0a189188407176c33b85870406080624484a7040218fa101c587091219e42ed82d9040512263748a090b59080e25386af0d86131c18d82d3091219241018dc88403161c1f0820108de18f2244c6af091219b22edc5870b560acc2ed8c691d0621f233dc4a71ae919e6202867785b618d233ac649129207fc4a246358566161c2d58cc9110621f421a86750bb6140c2d686ef0d7e13e431a46758b563a0c63444898cde200c244466d8cda250a337c94308da24ca336c701125519ae1968ccc8cd31c7c333c46f0fd919963a68b2d030a20b22ffc5310bfe2fb453d8d870ab5198e4ee84691439193e1e5885c8c9b20fc4a4894502a223fa007c3cb001d192647f81fd107d191e06b89b08c7b0b6c16987568c6b220c4458403111d178e3aa874b08061d4205dc575017517761e983a680a301446b345398c2a261a201c58f0805092616c8248817715ec05d8458849313e4124451b9b1e38ca124c4fd0492252423782db0ee113ce4b9833b88ce2522124c24904ca16940e582a9055a0cec15d8233075f03ac0fc433b8a5616940e5827104ca0aa425d80299b0a00a412084f2849308a42d58451067609221a0ca1d08d61e6a124c2d30a3607545048249075e0d0429c8947064e0b6c31a451b85a6146c4c0864711cd146e21a843b141d146652f846714650cee2d584510452075416985190676146c12483af85b618da124c2c30dd21b0c2c08bed0a6217fc1d788391ada092469781fd0bb9146e16186e90a7219244a3846112ca0b6c1f381070c790cee1698981129a191c19d88f88a330b4c21d894d128e160429885e311fe20fc6e085188677233c41b846103fa23dc28d833a8a730b0c3738d290b0214e2323c5870b5a1ba4324898e8c7b19746ad86470c7a192632e86af10061812323c5e91225191617a82a88c83) (q (ReplayFast.packedGroup 6 0xe403c85070bce11440308331010a025c199867f093215842b28093050a03f405e8e6d08b20482049c1f9046e14942938579097e05e4143838701960344211408585b60b4c17b82d9007201e433a85070bce018422380850baa0cc422881f503ee024c04483e90d822d2c6278cbb042e1cb423288688127025c04982870af615d46094093888e03ac212408588a2155c0ea8331010a0ccc04b8089174e1b040108b4b159a083412b841f0126329c65d85e1042636ba03cc0790a0e00e203cc2db0e2a0b4c16d82d9007201e428185e708a21bb417b84fd012e036c0c9819f04fe04fc03f83a50702008c0fa8333089a05946f340db850e15e4134826b0a52008c032825703f208dc62140798072140c16d871505a601e416c82db0baa034414086ed027e1c8203cc0390a06018416982db05b200e414285e701a2032c14082f708a21c5404b813f066601e4226409787ae1adc1aa4079806a104c33f85610aca1a92030c4fd0071011e1e98dc907ae19fa01cc2d305ee1904023809702b600e40bd8505088a018406d844b0b6215d4143819f03ea040403c833681b70b6416d82d3050a012c198802d00fe036c10a40618a0a0b6416981c9089616c42ba8287033e04fa01cc2d3012e056c023864105ee0b6416d817b0a0a00e4142819f089601842aa8e11088219c46718b9307fa33fa030c07f077e0e9c0c84039812e0b640bd85ab05a6056c0238641091e0bdc16d81d5076215542208c5519c600e42258cff1076018456c85d503ee2d4410b8cc080c301842ef869f07f2110a1d8c17b0c820ec42d88575050e0eec07a849c877f0f6437a808c877716c42b8871e87631904225817b88a2025e02382d305b20b6c04b81810342067c1d8817b06620cdc1cf86050a7505ee16982db008e025c0d086410a1211142f382f702f607d41ac83328763025c13f819f0342011c16982f705b20b6c362813f0bce05ec0fa83338776182c354417b812e011c0d086410896142209fc12f0e460cc204bc641012e05ec04b813f0a0a0b6c198802d073e04820e4c50505b20b4c0e48330827f190404b817b0c821a2c16982db008e025c2828641088a179c09f82f70e260d64199849900ee16c42b9845907760ec429d43bb99b62b341b38ce08763155430583270d9233fa199c641093a19042258096827f190404b813f02f70a1c2ba8d26827f190404b868b0a321a8c2b88d26812f011c32082d305ee0b6416d8097066602242aa8159162a142409f82870af615d4134826b02f632b41d885d5008207dc6f48e0f0cbe0cb422b85f8876315540ac83bb0e5504fe16d81d50d1604fa0a4c0f5196a115209fc55502b22b641dd8cf5077e04fc69a8b5119da0ec41b38cff093234046118149053d0efe69a84c887770f5c65a84c886670eec2598333050e09a4135870086670eec259821100960eec320830906660e641df80f508a90efe25983c30ded0eee023850883931b840164097808e0b4c17b8097011215540ac8b1519c614242698579096a0a1c0e4835519d907261b0835f15b203e467f4097808e1b8c284404789fe1144023819305a60b6427f8097033e0b6c0e282d105ee384413f81c903e6138c12141c581120532023c64109fe0b4c04b8089162a0bdc16d84f9038a011c399833105b600b41cf814c808f0cc465a8309008e00b419b8287002e01042bd8575023a0eec31686c708b21854318868f077e13621ddc447077610720e2c4ff012e022416d81c50d0e1cce143857b0e57115c0a64687838a025c04484ff05b20b6c068807f074a05aa0e2c4ff012e022416c82db038a175439582870e660f6403286871bd11cce04483a702d51cae0e286410d1703d407c849c88ab03e425141c589fe0b4c04b8089162a0bdc16d81c5050e09ac22a8e87009e37a41cd868786fe053222ac67f1a960eec31641c589fe025c04482db0502032c06884bb073605341cf8023038a05fc11781f8873702240b5409785a613fc27c839b04fe064c0cf8687012e0b6c22a809707060482305c36d06be2b3a22ac4510bce18b417b833107b2182a1cdc4b905b20e6c14385750c7a099c032854f0d1611521cdc2d309720b6431e8529019603441cd80228e530c94193892a8e4b0b6c14c4723866e15c429447218dea1aca38fc5190d47149470986a28d17384c345471581120a62389c3590cfd0da6622836919be0d8c66d436986be0da4673470981ce03f2380c24d07861a8635080410def384c0fc46ed85b61e0a362c3d706aa0c4c108469b975a0a5460a4519846a08fc0fc44d994a6118451c43eb87d61b12264cced19f60d9456c447d894a136423e84c8843b1b24233821d14b21a6c28c46718ce226b2364c6c91456301a338c67110a11bae72b8bd28dc7068412646e1897e14a606d85288d6f12fc35b460b83ea19fa100c9f90a92182c10046df92ba235c17289008d9328dc5fd8a3286330e1418c46c795ae33ac1b28cf88d831b1c3648a248c0b179c302846f0d82195c3568d291d191b063e387c31ca61ef2302c6050cae1ab4360864c8c0b181451845e780d211bc365414d829a285c232879e824304842f346db962a10ec365cdc1129908562aa844110763154656821516a11b26191832713f91b1e192832713c10f2669183c88d430934707821084cf099c6f480db0d41) (ReplayFast.packedGroup 6 0xa140464099800e166c15d81ed04e23612043cac70d12185a042c2d90072043c042828104fe099c0328098810b00e40038e2f0a0e14140878085033e0282042c13f00fe396a003c2d305b60214003802502fe0a6416c810f01a2021a0bfc503000d02160878007010a00e416c80250576140c0cf8087053103de52389d2800f03dc1428509010a00e407b8265021e0a8c1cf80cb01a2008c0e184b7000e05fc0fc8239041503de042803905760684284408585b20212048c12f0122008c004ca8d001102460108090810b0214132836a810b0a8408780f707a6140c12480bb093e0ebc143819f0d9a0212124c24904d637242ee838d003601fa135c50307a609ac1848de3074509ae1c6830c81ef14240878025034209ac151829900ef032c068807701ee0a3424f84d307320172135c10f05de0d14134c26904d60cb41978022854700940a642a1804a0a62087c2db021d095e1c48456842b0d0c23e420b81d60a9a0c8c9a108e21e020a4c2850761043e0878039029238ec3c14149804a05aa0a3c6c10871044e2b9857109a6115c4ec8e0e804f009c011410f821e1e0a04cc2870aea15e404c86f6821f0094717816a8167217c2368866813308f42e0406f8c4a0472012c2d9004900d601180b3015a1082012c025034201bc01a84d30ae202360e383b0806b00940d0808d006a01bc13282db0576032c196804b051a04840258405013215cc19b40998096115c01181490386001c0fc40918dae32da046c02500de068415d808d004a068403782bb04ca0b6c065804b021e27642b98e0f08ae17ca046c4d30a56032c1464035804a068403782bb04ca0b4c37184b300960234065820b006902360d082bb0dc6012c06589d9072a19da037c2db011201bc01c817b024101be044802503421b8c014c9d90786353425986a0804b00a427e82d3060a0264014806f060a16ac01284290db20abc0b1852b010d0096014806f060a0b6c2958025010f01fc0424025860a0b6c295806f004a09940148087072616b434986e906821acc1d981810d86129c15d80cb0d3a070c1d885730ae2115c28f817e810f16ac226852b05b609942d082cf010e1ba435783410d660ecc32b839f0302008c15d81c304ae0852043c5ad1aba161451f8467141501be182814705b6044c01280871c22067c0c98305005207b40f981f5050a1e0c048833104ca172c1bb831718920b8c0468429020201bc1518242828f099404381ed1b01044e2458304810f0c1415d8025010e169c29f83b10386169c132852b01ca0c3c05980230626109a043c025010e0b6c3c18113012302444d981910876119422d40918726188404884e10b59044e16d8113032210ec21a879108e22752089c3050a56021c13282db004a02341bb84570ae615dc19b408d8c4215341c5860e810f0c1416d80870f06111c6e7408780520c1413282bb05b616ac2d0811301ae0cc404382ad042a03b407585650025021e2d0811301ae0cc40f780870b4230d41d74087889a004c2b0816515760a84081406f8ac20ed2012c025060a0e1401482d3033e064c0f6803501c209c415385710472310a012c30501320092013c2d1063100960a3830505b60e140cf819300520094013806f012e07d429685610b5606440098429089a183c69582e1093e03c4153406f8de20ce472786b6804f07b41c24025860a0e140cf81ed004a016c292857104e100960148305070a067c04b81ed05b6051c04381810aae08bc11c82a703ea03841b4806f14120cc43078025011a009c128406f8852183c16186e90d5e14ec257806e876b004c0c84385860a0aec13282db05a600a429580cb070a0ed41dd83d30d650eee36b813f074d00d601a852900450ed6014830505760b6c29580cb072a016c2b08783075f167c24f4395846e08e411783af054d0e1601a83370ae6115c1c280230417070c105817e828f00a418285a1028d0c160148089049300e40e0c545028e15c43008e468053070418282490396169425c839504ca0aa401483b184ca0aa415d823304290e067298e5908fd001e1178233000e05fa167c26501960b3c143436b8b420bd46eb436983260b4472a8d84866f0b8c0e18dd502fd0b3e070827103d6040210ac3af055901be3d4846100dd083625284da83f712e44f441f78c9a251a04cc1c701310726168829283830b6c0908039011205ec3064077817612740c682870ae601dc22c417b88360a4c16784ca82ab241423388fe81b72b144bb409383f6041c0e0407995222ccc1b583f080c314b41da404799760ff45c440398072140c01c807905b60b6402385d500ca0184042c3d3074e2dc40aa4061808e07dc0f781f505b20b6c2ea82d3007201e428385e708a2155c17b81d50662018404486c10d162d2c6278c7919762e340b482171ae2190c6cb40618662011c0fa806505b600e403c850700c20b4c2f38451012e02142b0868b050e15e4134826b0a46008c1c28120810b0bdc1b480fb093d011e01c80790a0e018416982db05b2179c22882f701260f4c02380850ace05541848337047e067c5e04085807201e42838061010a16a416982f708a20b6c2f38093008e05ec1e980db011207cc143857b04d6047422c814c81b70b6416980970cfe05ec06d819f04fe04fa0bdc2810379024e16d80390a0e0e6c16d82d305ee))) (q (ReplayFast.packedGroup 6 0x22b423087f08493041c135422184ce1f22083c1c70442041c0ba81208443071c11084c50b56041c0bdc0dd0bd21422083c1c719aa041c167861082e71cf40bd410782e636b407282c30dd21b9c357865d0d2a34a418481cb1b9a09b46c08e4305c208e40aa825d0c0617dc16382c50a5a041c22981fd07ce14944b24221838e18d40ba8b48839b09bc18741c7838e07341c282db1412001c33485ad0dd21abc0b98121044211bc3938c410d9d08862d686e90d5e001c0b984c5107e2e846cc86cf128a251c18d84b90dea088436b82ba84431bd4110800a83ff07fc25d81c0839b07346f9824902e622b42c285ad0dd21abc18984cd064e389a0e6c173141207340f285ad0dd21abc34a830986120da419e888a86d30e8c193838a839b071c27381cb06d2073443e88811d0611844468885075f12e40cf41cd82e628246d186e90d2a1abc1c583af064e073441d43af86d228246d186e71a5216940b9894d107e24f40c48d2f128e07ec2968ca90bee24fc17083830b990e2e1c584cc867b0cf444043a3928a34dc41f439f927a119c4a84395928e119c4b84393910e119c440438b8716131a1c6c3dd1aa10c4e2628664838f18f40b9838d038e28240f285ad0dd21abc34a83131636131c313838b8ad60e2a1c6c4e7038e282471181731b461ba43578695099a1f64263856b071622340e585a50a9e07ea1c5c18904f6100441f43858b5605241b442ab8b4a21bc15482ab039e14da1a8c1b71b210ce66b18100862f08ac1d34313895e24d4236894482e7000c16c835102e616ac6f98585115a0ce41898e271d060bfc18b836b88da08221a8c2d906a10da62c084c286a305cc1354339898a16ac0b9850e862705cc2d582af898a144a12cc2e117d505ce001817281bb169c22380dc82e70b740b941c78e52106448b4173838e1834090839f04a6072c2d2827102e607e403284bb0b06066c65841c78b561314284860d080a071c099c3d304b2042415380e1026607e407980ef055d04ce0b9822b02660e8a0cdc24117e505ee49f845f128102ae08b8422807316ac0cd809f02920c4c05582b3011205ec60f8465007102ae2d5819b013e0524189808902f602aa04fc5ab013e001c176419b83360482055c0ab183d02362f782b70119066e0cd833905a62f2219cc0070b5631a4044819b06260c7418282d5085e0b0c374846f0be20ce441a434583ba11fa0cdc5ab033602242d983130b5631a418e8305085e179c19b43398d5e11bc39781cd15dd0cde0308d2a86470f4c614431787a6150c5fb8a2286170e0c1854313862e0c4c00383198cda234a18bc5ab0626001c238829c862721fc2388bdc861f070c6c0430d85ea071c55d823503f10c26491887d1a6e20ea01cc73100721dd2182c8830566235a151c4a50d561ac460b84ae85030c944d44211894a2f3a0a1c533028502662528098841738bc0a4412b896604aa104cc511271050e2c28142808314cc34640298052044c27c8e2280530824020802914120a0466a42098c1a0b7431a820b008200a4140848b0082093464281e50b5a1bbc35f86e90d860c240f282a30421010630682dd04121834014820b0c6a0c14504816300810c1624582d702c601040f28163008216b437785d70d7e1ba43618e29077a0c14184c46d03ed0c16108893b17fa156c29889fe85df383c2e5404193b2111c07283cf01fe01042de8e328417082c30642098b5600a43068dfd09660822167c2f5038e3732151c93711fa20f40a889348423279c5038a03133e32bc50042098a2227646a681c71c26082410842a18fee0adc445428d9b62223a140c16909a509ae2d58e1684d30394223810084cf0adc4164249915a10bc6f9416981ca111c6a0402982d213940898bc900520932104c2091c1d082e2d58dfc841301040fc41c9801608240e441c581ce04020b4c0890966044c0b4860d033f0e0c10841698b5610fa018c1690061056e36d815a82270b6c0cf82650226169425882bb09a617946c7812f0383073c1a8823917d5044e0cf81c109a60aec06580a3022616ac0038511080a0f4c1d74113833e099428d81130be5070625b84b5025e0aea0d0c5611a660a5a0cfc5ab0335053e117814e8337001c14e846f03271fb415a88d482ff1f3c23387cc812302443fe41498072173c0a48039001213b40194149807209942d08644827f0a34171403985a600e2048c091132104be06580d10045043e28b865681770c8c1a18b52814311a4233885880730b6c01c40998b2206e47208ba08123091c4264039845200e2042c0070a2501de379819b1a8900e601c80bb038a00e403b80070906142a03bc03900ee09fc2bc826909a501de01c80bb0be500e62028039010a02441428077024102461cd84b308f60022046c5ed08ca11bc4074085810a00240e08714810b00e41438009011a0f4c042408d8be6043424b845900de115a042c49f0d9a13441d34039800e143a012c3830df100262888007800e13fc003800904ca16940e580250a5609c41d8819305a207fa012c02505b60532004c007045200e2003c2d305b6021404680090196001c2cd852b05b20994282810f0122001c2cd81488013001c046859b04ca0b64282810f0576067c0978009013102460e1869d01210236003859500710216087808505b21b84003859b0132) (q (ReplayFast.packedGroup 6 0x57406240638f76018c45f40a3865a0cbc43740638182289a00ac3b30023035c16c814100c6035c00a8011020e061405141ed8b4a066a0c2c2af098a0b6c0b5811587a606bc60083a7008a042415540a3802a035c16d81070282099415d80a3019607fc08a814c8283005400884c50a1d04e64868219131904463b4894a81af041c008801512960dac031811102c6326c06b4111820e00540404063802a018a06bc015098a004428940c79056119c40b40159c76105400a40a181ae24a202ec5890a660a8c36a855d03c60d12027c0a1128900563208011098a050402784fb0c46005406b80c700ba221c4b78941080a36b44a884a517420b5c1f0858f02221ab202ec5f50fae204440d882705ae0172063c467128a24f42c78185042900562cd85b1085200440638139110e25bc4a084051b5a18444a884a5174216241f080150d5904e623384690b3605cc6d68611123224ac4a2893d02be2e841a18479042a1ab429683fb0d3229e420880d503e1031e2fa82d702721f5c408881b104e017602e87e2809f004426280c701ae05fc02789411b5a25cc1938247170a06162968c94809f00440bf846708d2131406b8173080a36b4495894905ae091c1e588ff1ad60e8418d804e82ff1fcc09cc4670fd9031e008862302721fcc0c2891f128205cc6d6861112e60c9c2368247170a24c42968531018e25c209cc17f08ce11a40b98dad0c2225244958919048e099c1e5894702720e320bfc25b098a06b40bf84670b2620644068cef08f231320c3c7ed064e1fa20c2c4c50a19050600884c50756119c0c381850281061e0bf81870405071e2338918836b0b841a8405d84c201720afc5890b16282a0a0c1890fa904e618d8d6a82471164359410f989a07a455440df82ba2aa206ec0dd0c920fbc54d40dd83c607640f38aaa81871bac14d40bf8a5e043a041c58305c5005616b81108023041c0088e3b002a252c23782d70ee5010616e816a802b041c00880150082004471d810700fb11bc0a540158916005202ec3e10925010671d894a802b004471d8007020e224408380111c7613140ea82890082252c00a81751c761cfc0bd814c802b26544868397124e256c1f08261064e10b46ba84a90956129400a88708083041c0088e3b01ba256c08380111c76252c4868107002238ec4938261020e004471d83e1132a162c0ea8289064e10b433d8d7508da118425484ab002a210443983af10bd00561f08aef0d5a1ad432d8697044e100406180bf057a1c5c00a40118022141c03140118106188c09c801106360104262814101be017419380d708ce26e44e084a50a66118424a89b700fa1e4c53a86f506ee0ef460589ba80bb250418d84c5024601744d1864709d211e41a68a7480bb048c235805d05ba1e4202ec00f05ba0b541a086b30706017206fc0df0283004409c80830282166c00384c502be0c9c06b8467137226d444c885513820f842c781890702097423a415f8082004409c894102820c6c4a2893d02e62464007804f871a251a007c04f001d05064a48327091904ee16e87be827313fc041c011020e252c19384908023018c3118063002213fc041800708ce048c252846f05ba0b5420487590f4a09841f0858f1ae9048e16e85588107188c003846701061ab44b784a5080a221c4a882d707c2163c088c5d312090286233896e81072c6c266862b031221b2008c0630082028404180df1282020c262846b002234fc06b842908920f2c16e85590b0e0ea458d4011800613140088647134626a466b8dbd163500461e581110022093c505839d1452162c23c80611a9d04461e58a2f141e2c6c2188d771a41037e16e861e8107001c4a489410c46020c44b88a91146225458d834307960ea2041c4c501061ad434280df1a7e035c21483cb128a348449e40df923218440e3894481072c6c04140a189fe018e0838dfe809f3164201404180820b743c14041820e0104262804f00c501e61e584791cf9018e2628d590a11013e1ea833101be13fc0a386d904923422020c107009e04e4262804101ae072c1ac81ef03da1ca426280d707aa0cc400380790c26062405085db10c501060838139039606dc0038041036a086c4cd8691064e0c944f18063113901e662b8c5b06ca18da020c99b00f20102041caef10c901e64fc85c70c2615242998011031212941e3864e809f041c09c804f010601e43c1408381e6020a03cc44d09fe131406b830d0e52131406b833107aa0d640c082d7099a1ab432d8181082e001c08381d505121cdc3098549089e129403c80f101070bd4153407980f20af40aa86530ca209841818d8b1b1a044431c82c8809f1e0c083804f00ca03e404180fb01e6048c09cc44913ed048e15382e10282390c180844d0b5e13fc3ca8271055a048c137845708460ddc100404f820e013c0fc818113ee112427f813b0083133435786d30d5a1ae44cd89f90b8e152410880411259013e0f9826d089a16bc27f804f04662faa027c7370512116411982a7055203b4117804f10de04e409dc729133504e61ea84c5066208d40af821d0275013e26283310272013a10dc4c504360ca4140413b98ba342c571813b191909b61198dcc84d703d41ec84a284cf0f2c7304249879229841e289ce81ef03dc53441c787960042083c1c71c16041c12481c702ea) (ReplayFast.packedGroup 6 0x2c03d8e3b001e13e40ce804100fa2834237808a80fb122c71d807d14d2163c51c81590aaa232407b8a6d09b20f842568125011a059a03ece3b0b660bec2aa8e3b00fa0274516846f027502761a1809d0156134a04ec39706fa0272055c39705d602aa03ec07d135d02ae1a1809d98c622444c6894b04ee12b41f08166811b09dc631404180f638ec005800f008212cc16e819f0299022e16e87a680f71054005406b9232100c4a340578966069c0e4400f80ca0b74005c0110016003c2d58057088e039403d8185013a05a401481ef00d614442698dfd03b101ee02b800b02ea003c2d5801100f6022c6fe8181021d022e33a860c80f7002c02b80e5088e01ec0c1860d00f7002c02b8175088e003c2d5801100d601ec0bd853a80f705a40e3405780f6003c711805700160f4c0458c9a80af003c03d8e23001e01ec046848b1be622b41f0828d0b0a16ac1a484350b5a1bbc2eb86e90d8619741108011030a309408882a108c21fc402b82ff0a6233943e9851d05ae1f82046c07b0016023427381f0811b003c03d828d1be616142d58349086a16b41108011030a3094456808d039612c4055852d0a6229e417f40ab8dde175c672866880af0a4c02b833709da096203dc07b0a060044337807b00160f4c714806480f7122c09c800f00f600a40ca81a302be28246d186e90d862d2416884f9028602ac23689351276168c49b40ab832a068c055407b8916003c09c815f1412368c37786bf09f2050c0e6802500f622340a88989118e22c4201889a82a31bbc35f86e90d86079416b815112b2249465788c082a321e44458151105901ee09c84f9001e050c50481cd004a368c37786bf00f626244c9895d1252100c4c7407b801e04e427c815f0016050c50481cd004a368c37785d70d7e079403d8959124a2614657898a80f7058c0ae8c0f0a6617f4170855d077a045c250824500f619ac01185b5038630c20aec8471306057416b8908839b11844b589671b3a258c4a781111239057e3068139001e13e40af8143039728246d186ef0d7e11bc09080250ee21d7c0dac76d0c7e100c3b74143929225344a28919127a050c2b58110827300444be80650cde003c2458138830311844b041398022254c4a183e112422604230811112f216940e582d712c2254c2c28921086a16b437785d7108a04e4444890702ba25ea09cc1fb0dc214b42ad83bd06162582088c585086a16b437386990dde1afc1a18c0f0a66103c0da84de80cb0044317400f8016003c22281750221003e0058e3b1c4a01940058e3b001e07346fe8511039e02444c8884d12960ef4230896903e6157c369863b05ae045c0fb8b25030204e20fbc32f014613440ff82ee83e712c40cf41cf801638ec032800f039a252c6fe85110962169403d846112d219ac43782e30337073c0cd82a883e338ec28841ef89ea0394592832f014636040e784f1068d07665bb8338839b002c71d8080811707341198231011507362b38241047e022e15380f10935019600785030016003c04581cd088e03940b4806b038e01940c1c163079e09ac07f406581ca111c112826900ca008c1a383070305071e0e68447038e39fc1e781630449071e0328023065a060e0fa84d28117003c281800f09f2122c045415f85e20b7a045c00b001e14144c88505130e14144ad850501163892092ce6506ae0c4422b408b891e1414040816306b204940ea8289124e252c15e899506861954299861908c2022c4b48c2d004a1552093c46f0ee5003e0af8e3b0017003c005891e801f071c005c00f024e317c093800b002225b42818972824f049c6fb8182830b1fd415b8888824f06142818126830b002c19d41838306003c0058a6118be003c008850314a9060e007800b08ce28d400781831bfa0a620c1c00f02bf00444bf40c786b2344a005c00f0016075462f800b018e07546fb40c7801607540078c5f001e37ea005c00f018e002c62f415d85861ba4361865d02bd002e0638011001625b427c871d02e5002e0ae80c7002225b40b984f90c6a25bc21981e50b5a1b9c34c86ef0d7e00444b6895112820d0c2018b8b12e20354259800b052608dc180415f8a6214720aec0c7001e25d20a0c31b1a41041e724888c818f003c0838467115a031a083c3cb08ce041c21e8141021e0b3c4a685fd09f225120a0c635024e041c27c8405087a119c1e5855703ca16b437486ef0d86175c2ad852d02e60b5c02b81f6824f119c087c0111285041e6ff800f88ee0044007815d001e004423389490a02250a02bc4b314f1003e0a080570c4634fc007801112da13dc1ac87f30aae096c2cd888712de210c4a883431422060c6238d65020e08f411f8d54820f31c40838adc801f049c27b846708d205cc4a2893d001e251c012892a80af015c48f81c700af004402b810f02bb25b42808972821f015c09385010675015e0a08011021e25dc4b684f7128205fc443896f1b5a10140b981830b1214cc67286d30daa192c34186b105ae1c744828951040a0d0c216805707fe07841b9410f8b362fbc093814108ce155c12d817f1b5a184444082470306043c224809d1895043e27b815f021e25120a0c505024f004430d410f879614cc6a784791279041e01f80f309b9021e04381e303d218da06fc12703b2187206bc10f03ce078c56540c581be)))) (q (q (ReplayFast.packedGroup 6 0xb542d8831f0b2e08fc0e98cff003a0084073835b19d20b741dc8321023a2b54601802b0136042c028407f81260104007807f0139029659b87c880ff01841188093046e0b5c16a87c9003201fc59b409d808a34ec0e9406180c2011666482d90082024c11b8cc90ba20b4c007809d046232fc65587c904262d3c022859c813b33240208093046e1744169800f046237c416c87c8812708c4020809319921744169809d173e04340f381e3017d027602080931992174416980a5017e078c04e810d99920104629810d162a044c166409d846e01040498cc90ba20b4c0f5823f013a2b52086c2db18a600e458a40bf808233242e882d3159232fc0f58b1505b6044c01c82cc814b08dc02080931992174416981e9197e08fc04ecb151cde0222049c231012607a40f380611895024e0498d3b03a6006403340939592078c55380619a762e7a020cd3f0081015e1418b8e809f101416d804f00c2024c1448089072637fc158850702fd013e320840500ae018416b8093051202240aa84f307260e546ff82b103fa05fc28284ff0c36013c0c480be80c3101403082db01260e4c15982b11bfe14140bf40618c6a01840b980a509e6101431a806100ae05cc16b80a505b60c7413e85b301260554027861b04c61644252839303120c0c15984af08ea0fdc6ff86b5128224f469f8685013a10a41c683cb0281018620282d702e6024c31a81550c2200c603080308127000404940f783fa14c4162811f0cc215a438183da81cb000463480070325024e46a846711b5015e20282dd1b5900c62c682e50b761bec32e8e810126356a001c003025600d42828007029600042378c68800713e40ce8253045a000416a85050a06001c0ea838f098a000c0188057087d00c611b82390112170c2aa8b1502b231546608b5100623202001c4f9033a094c1168001000614142d4823904761712070c5011bf900362c6800c81b7000416640a187320cc2005c0a1001502ee00085148157000463440a980022efa051c001060a256a050c36f06ce339a04ec4670c8d022e492808310fa022c00088d10566249a045c87d0002234412f82b10fd2141427f89210142248c252809d011a1ab40458b1a811b14cc2c68d290d7202345e9409d8a66163435e818b0dfa0a3c5e9408d851e0832045c3f51231021663781e1157d020e16d852080fb165c286400d801a0b945d7407b85ba096a039c001199101ae0868e0480cb2ba42038a8280bf10ac06d4055800201060a48cc8806f00042d4403580020222014c0010a710056275835880232524123883e801f37843ff400b959e0d8c5694009830e1fd2000c0011c16002a000c009000213d400740018012002c2d282650002034406584bb037a0044010819a8023002c004800f05b6005409782731b921832000c00f0012002c008800705b6169413282d3050e0b6406481af00521d0415480bd02120d4c2b08da703da1a9c25d85eb008a00040b281150bf500a60e88008801f00240058265001e179401484b104ca06640e04029801600242d2800f0052099427b812f1b1e0a140038b24805300242d2800f0016099414384b10afa043416d8120801f003c042800a801f002c71d801105b60eca004c00b05b60024005828500160194089800f0101008e4a6898912ba1dd44948073017624ea004c00b00ca008c004860d04ca0a1c0d482d909a201fc2ee40098016003c00440238046002c0328265050e0b4c0038553017a00a42b981228053002c1328287000e154c07081a9033204fc3594023889a003e71d840480031dac00089208017002c16e800f00f6008c00580111c7602740548035041201ec71d800f02ea00a201ac0e5088e12c42d28e3b034e07bc0cb85530dca00d2011c01100f638ec007809d015213d4011402988c601f2011c0a909ce002c16a800f00f638ec054808b08da082401b8011013a12c400581a70046004403d8e3b001e027405484b10016022c2368209034e16940148461010601f2011c4b109a20cb40518e0903820b441f9806706f6008a01bc00f00f6004471d809d015212c400581a700ce30941a4808d011610b42d284d500be0154112811d020201ac0148b25004608ac020821f05f20ae418a807d054a120401b406b8962169426880a303fe01aa02fce3b01e2126402f85e501460c5c59240a9815201ec71d800f011602ac64d836a815701ec71d800f06d601ec64c807b00160f4c08480f1054e08fc12a40a9801e07c403d409d830a25fa046cdf312b5022e456894a80fb1fc44b4406b865a008c0708dbf067101560708562808308ac1d24037974630445798d0d1972327c01b80a903c205b2014c4b7032e134a007c00b0006003c28180110cde00a4008800f0a0e254c0058041124210d42c284fd064625e4296854b0686260416186ef0d7e137c0db81328083003c281800b002225b423582dd0ed500a60078503001e002c283801105ba1ee42378a24801f0754005820f001e13e402081e5141200a42d686e90dde1b9c36186bf0bae34a4245807d011601ac4ab89550a5e0a6c13c80550bfd022e005894908de0b743b8407d80160b742f1406b8016003c27c804103ca28242d686ef0d7e00a40358945124611bc16e81b480d701ac1f0846f022211ca014c00b001e0674020802909660b740cf81208083) (q (ReplayFast.packedGroup 6 0x13ec06082d905a60a1422e82f71b2a002c11b823f03a608c429280211ba60cd412b80750132008a04fc09f051e0cca081c0bb0b5e038400081d501ae15d42cc80f101a20b6c70e81650209002e06e8565001618ca078c287078203c2041c08301c103c600082870a7a0712070c0c100fe035c15a8889112221f427d86231116220c1bc86bb0d5e0cf206bc0c1056a01fc06b85011121035e0608501056a005439240c18002013c24780d701c2030443a40e181ae03660ea807281af0b6c00086088133026424080d681a7159412d40bf9a4e15d422e83c101ea0a1a03fc0bf0182119c03f40c184ea075400d845d02c600041588608817f075402540998002236415882b512d2221404d896b05a6240c04c8967018213dc4b184890a661bfc2eb8ce5017d030604c82b512d2075403e895f08ce24fa04cc91d0562221415a896909f603044b185990a02253c16c89610686026442040c1856a02ec4b440bf85b2210205ec44b009d02ee693804e8167026c2ca8072816316ac05540af815e0004058870d0e160ad40038706816302bc00082b30e1902be057870508de1c3a057c7191756013a02ac0a900aa22f2005c28f00150296148829519d208f4649409f84a219e41b68367190502763e080c1145d01ae003806a8137082c0274097812e07740f08a80812f29fc0f48bbc81272f140f08a8880fb01f4693408f80662f4a03fc001025901d636f8333123501be000831880db00040c9406b80020ba2034c00105d9015e0008e4c80ab000461340538162015a026c001013d012e0008cd08087010c462404980020e42022c04d0ccd0106283808a8067129429986fb0dfa1bfc35786b10bae2c6c5a3835d0ab5009e17280f680371fcc0008e6711b5000e1148003008a1172001c0030a96011424f8a7d0092006c0c685730b42115c22c85c90a1203f46d380d909a5006e2b8818c800716fc2b984570ae23254022849f0006045c00d80150a6a03641bf80550b6a134a00dc5c50b7e15cc22c8045000608f40198233047232f42e484571cca15c464a8149093e123c227806905ba1494044898700d632d41c481470036009c059807100da010402980950376012c661406d983a06ec59740698b7e15cc6f54003808a17142df857308b208e422b8571192a01a408e801f000614941c4806b99361422001c069008a32540a480150a6a0b7c001851080d30bcc2e24049809206342b9845900d2171416583e480d301142ca8149093a012407c80af046a08fc5c781f900e501260c68573026e1162022c0010b2a01140348241009101a60a484970b7e15cc22b8459027a0d2c0b1806e809301142a585c4808b01140248bb90a11012e0a983b708161c6c52d40498482011464a8508808b011422b8573031901160228c950b7e17142b98459047239240b1814905e6047400f838900960b7a022c595031a15440a4857308b2011416e82d5023a007c0258388808b06342b984590b2a154404485710aea08fc11d80450712007c024811902d501260b1811c808b052400a837f026a0b7c08d8049008a32d426985b50a2101266dc833f09a501160a483a7065e0bbc662819500e501065a98b5909ae2cea013cc8b1a1e135c6834015804e1404070801502d500d616d8072804f009c01a40159936012426880150d9a177200ac503009213d42808027002a12642b28561000233240208b9f034a0b4c70882f704850056281850100aa140c28080730a0201a4022856705a604242818049047e0f0426880150cfe181c000800e808b37f40224015811e0052034c501004e08c4119849b1bfa03c4153839a809314040248007022600040b180750539012e0018072806f00041e84027804e12cc1e98ca4804f009c01b8501034606a40394037829e01a425984d30342009c02585010a0600dc00b8dfd00da047472e806a80db0b4c039406b850e0b7a022c5030176064201bc5010a060b6403940278a8e140c280814f09ea01142598e49052e159c11c8de5004e06841c38cf309a6087c6b2827f006e15f2013c4b31c9208e46f284f50a0608dc280804506b2331c03684d102e2087c6fa802705a201ac22c8dbb0b5101b62598cc70f0d01a62a38566808b011428080498a0601ca022c045000e0f041d6800705a613d402284b303b6025c17b84d1088e012400783330fd101261d68501000e0b4c02284b303b613d42b6809709a2053c22382f70982056c19980bb124d011622384b309a60b4c16d849b0ac2068466383cc808716ac01fc00105f9006e010801b036500ee0678669007600ac024803f008603a4022405185b2096a01fc02b0076012401f82d30082033c0ab84c100d2014455b81e71872376c0818b3f017a04a45fc4051851e0784465822f157a0b0454780bd0205012601d802b01d601160ef82db0c11010e60c81e1153100fe63e81e115a900ee02082f705a6010c11c823300ce00ec01f822d166e1f2441682b11069010e039804105ee00ac11c82330982014402280430092005c030c31f0389012602082f705aa08e4119802b0982014402281ab0f9218a459b404380860b540d586630f910116022807280870124021822d0149014600e8019008201cc18f81c501a60b5c17b4045863e0412015c23d00c201141188093046e01fc6558cbf18a637c403687c9045a) (ReplayFast.packedGroup 6 0x37840038ccb15de0b7441c40538b5600dc003806e80a300d42308018809316ac054800701b5011e005800e806b00d409080471756257a023c467003100ce01985b8808314c4446403582420b6c024402386ce0042010c36d0021007e1938010803b1b9401640118022002c02087e88033000400587ed000e02ac48c80190a0a250a00cc00b0fda001c055801909fe251200cc019129200744a6800b0fda001c44088d51cbe023c0c486cb05aa20fa00ec00b0fda001c2ca80aa803300644a5800b191d0066058800700d9005e0578e5080230004228400b83aa00040088237002e00842e882d30016030415a82d9003215ec2ba8e4b047e39bc05d801e8033005c16c801d03aa0044000801903a6030415a800b046e00842e882d3047e39bc00f84f7019207ac14282db0c4601f40b28708803f26444ca8b15121a21342a0898c803b00440ea8001003208fc0e9801705b208dc01085d105a6030415a828701a2032c01a84bb097a016c00e8b15121a21344c681fd0045007600b8287003e002c0ea84f70b2e022c03e83dd037e06f40434019802e0b640ea8001002208dc01082d3003e030415a816f050e00641488b150d9620e431186df003a01c407680e90056117402f401d802e0b6416d86d6803300440b7801705b20b6c01080010ba2007c01180190dae197a00cc0170042000400885d102de008c16c801d00320b6c11b82d3036e002c06082b5109a213c425872708d6210c693823f09de016c33980c3109100d600b82d905b60084000801103aa174400f823701820ad407a80f90baa03ac015803500e20a4432f8022806b213422e80948047007c00882371942078c61e401f802e002c0ea8050802f030403f82b51122005c00f807f0016030444780211126163400881b71116017444483c3111a351406184ad00ee1aec145837707be1b7200bc021018201fc449800b111e07540008011046e06dc00b823d047e074c445801d02ee05e42928223111a21e417280c280430754059401180220004010807f01820ad444880bd018201fc00b888b0372002c44782b5112200441708d3f112608e4120805d0186041c444401780fe030415a801f1121004606082b500fe004444880171116007e2cb8d2700e5005e01181d5008e00d407a801f046a02cc060807f0022224c005888f002e014a023c07f0022030415a8891089601ca01ac1d50166030403f80111126002c44782b51122005c0808035046a34ec03c888a806b030415a807f0022224469d81d51ac602cc060807f0022224c005888f002e222c0dc805d0a6622241e08161049a078c2aa8c7680230b6402381d5006a005c03a81011ac60b4c06081df0016096c04a80610022077414a8bcc8023075412d8c6f170631e41fe801080c3005c0ea80b300160304147829100c2091c5de4047806a005c03a8101008e075405f40358046075400580f5006901d60ea800b004603ec01a404781820ad40ea80b30016252c0118017000201d40ef807b01ea358c16982d9162a096c048804680f7002c0ea803480eb008c07d82d305b201d201ac051003d008e01a80c1056a008c0404079837214cc1f68c808047002c0ea802300fa013a039c07f0725008e01a807f0cfa002c045801703aa02cc0608051003e02fc01189731326252421b81df0892256423c86588047075405984f705b203040118989037201ca011c1d5001613dc028801f0046034470e4023806a005c0ea80fd01fe0c8405f84490ab20b4c060858d0016022c00b807f037201e417280830d362e0c0118b3880f3241403c890080e7005c0ea80b30016030412d884f048e2ef41488c6e806b002c0ea803500f6007a01ac1d5002e00d403f807301fe112c16d839280e70334033403583aa00d2029c1b90a66024c1488c80803f005c0608097052a0a440294017803e0b6400b40618656264a029caad03d231ba00bc01700a603b400581d51a79005e039801700020214030844901cd01860008060812b075c421408583aa007c039800b04b6369c04a405383aa002c12d8073003e014c04a84cf0109025614380dd0aea03cc2d84085803e01cc00b8d3104fe00041f580e680a7002c039808b09ee007c06080eb01da033c06e805309a2133c04f835507d60d62039c01f01820ad416d8080803f007c00b800101b21664073402f99ee0a3c64e401f83aa01fc0398392802f03540ea80b301820ad403f80b7015a007c14380e3002e0254448889310f2220c69382e5005e221a00bc017015a02dc00f8287016a002c03f81d505ae096c39880dd01de175406f4017818201fc05680b7003e0a1c06a81d50166002c16a8085016a02dc03f80ad003e0a1c07180b9002e0754059807308b2081c03380c480e7349c039401f817202dc00b801d01aa075400f82d505b206c46328095818201fc0ea80b300160216039857f0b2e223c445889310f206e4041c48904c60b94125401f83aa02e405b801f001603040c780c905a6133c268857d1b4e01d427b85af0b320d5c04f808a80eb0754005825b0166030415a8001162a0244042402f881a2202011c145014e0254098802f1af1002e06082b5001603844a580c1056a0b6c093402181361742005c0bb0b3213ec1ac81d501c2026c08180bf017616bc00080d70aea1664078803b01a2020c16d85710ae6))) (q (q (ReplayFast.packedGroup 5 0x446f8017006e33dc11e8c9d052a103401340378b6e346a004c003001200cc69f89890a0a260400a801700ee34441758d09003e0062004c003006634fc004800b0002001c3fb87db00ae1fec0158533193a3474147824119ed00ce0018623004a005a013c49b12dd0026001800b0a0213ec00a80170046141c004802580a20062004c0170fee01dc68882eb00123422011c0bd000500860038056802b188c0014007809e00540018001004a111404d844b1a4e165c169802705ee001c2688359004600cc567802119d100ce03c807b15a9008e6708acd0046336a003c003088a009c69385970896000404d82d305ee002c012800700fa00dc16c83d3008a00ca01bc33102fa3384566802306b2336a018c00b00ca2a0c55882950fb900960018001088a0094225803b000e002c00b80510fd900960128002804f000c00383c100ce00f4012c2870aea02ea00ac2d30002026c0038046801b000c27d831f06b1000e021800105ae003413a80ab002a0034036800305ba009c037827500d60154026805301ee00c402d4003801a09d40558003009d003600682d700820182006c2db057e005402e805f08c2013c01c8071009200fc018800c802b00dc034804f002a0092020c007008100960128042806f0b6c021400d806e0032008c371002101fe1ba801080f70d84008407986be004203bc343002101d62188010806b116401a4073870600d201dc007007500ae000802a80e30b74021404b87960042006c05b00c20124006800100bd010e00c846f008501060058040804f098412f804a804b0094013406f804a2c52036c025121901ae012899080d300944484061804a21ea02fc02510ed017601288aa80b700944c64055804a2392029c025109901360128994809700944664049804a2322021c0250ee5010601287e6807f00944194037804a23240208042804b0004012402988ae00d2013c2dd04ea000402682d7009602ac0248069109a062448688e504c216340138011006e13f401440378156129423a856f07c6028c01a84471809009e13a8069000223944868261109a00fc013898d006311b401b8461006200d2024c2750156000e001804880a310b4008404d81b6001c02a401380260042019c01106b2004a00bc711009a000400588d70fde001c441805112b20e7c717850512ba004427f895312aa023472f8533011e00cc368818905ce156c00b855c80a3013400585070fdd013603580a28073000c01a4025811216ac012805308da0392012c039004a0142024c461006900e6024804f00a2000c00880390112006421d83270016013423682c30dd21abc02982d7066e) (ReplayFast.packedGroup 4 0xbc00e803f002e002c00980430ff600f4299835900ee34541208ce905aa003a00ec00b0fed005600587f48027004402180208023013c24e80150066000401b80390076010c00383590092004400983dd02c601142b98017003201dc00e85d9003e34140508461005100760528bde802700440038043007600e401b8001006601241ac802717be02940038043007600e401b80010022009c019804906b2013c0b18013003203d40fa801c804f01dc00b401d9736318413d80268023013c01c8955000e010c01d8037000200cc02480110935004e0038101003a004a008c0450ae6058c003803b007200dc00c8979003e00cc1de83d900961a0403f805902021b940168bdb1a1a102c008404b8d5e1f6423784610f7a01cc014404986b203bc0748e6d0b92039c710801307ba058c01a8049172e005c6828d0d00ee120404e88c28093005c00c801f009201dc4bc4049818e2e6c2408062808f002c023403d8032014401f8016805f00f401740478ff6012c00d40038a02000a022cd270005010e69f800280832eac001403f863e000a01ec597000500ee2838002807313fc00140378a0a000a017c5b10005009e001804f08de0d3c3974009800602f40018d3b0006006418f80090066000400b83591a2201dc46f80271a3a090411f802e804f)) (q (ReplayFast.packedGroup 2 0x12142408487005200d400285c916ba0a7c10b80311b4e3182004c017003a01dc00d807508f2031a001c02f0012003401f8011000e002c00b87c9003a01dc24d80470036000c03a81ad002a0d6463081890fa50036000803f0022010c017800b002e007400f800d00ee006402882d505ee003c674401f8022) (ReplayFast.packedGroup 1 0x23000600bc01f8359000200340098011000e005c00e8077001201142b980d30082002c3e48017004a002c0158ccf1a26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24286 : (runProg 6 (evenMask 217) (s24286,get4 s24286 0) p24286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h87 h94 h96 h100 h106 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s24286 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5127 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u23 23),Z5744,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2160 u58 58),Z7364,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3424⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5342 u32 32) u96 96) u106 106),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u94 Z1320 94),Z6753,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2413,Z7604,Z2413,Z2413⟩,Z3653⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5512 u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u1 Z1674 1),Z6889,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2703 116),(R Z7795 u111 111),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3885⟩,⟨⟨Z864,(R (R Z5642 u32 32) u96 96),Z864,Z864⟩,⟨Z1903,Z7089,Z1903,Z1903⟩,(R u57 Z3019 57),(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5164,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5772 u106 106),Z1108,Z1108⟩,⟨(R Z2238 u111 111),Z7455,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3491⟩,⟨⟨(R u7 Z343 7),Z5368,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z6799,Z1384,Z1384⟩,⟨(R (R Z2505 u111 111) u128 128),Z7634,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3750⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1720,Z6919,Z1720,Z1720⟩,Z2757,(R Z4911 u106 106)⟩,⟨⟨Z905,(R Z5661 u100 100),Z905,Z905⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7160 u111 111),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z3057 121),(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5239 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5809,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2267 u12 12),Z7506,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3545⟩,⟨⟨Z459,Z5409,Z459,Z459⟩,⟨Z1461,Z6831,Z1461,Z1461⟩,⟨(R u121 Z2551 121),Z7704,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1771,Z6976,Z1771,Z1771⟩,(R Z2851 u23 23),Z4948⟩,⟨⟨(R Z943 u23 23),(R Z5692 u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2033,Z7223,Z2033,Z2033⟩,(R (R Z3259 u125 125) u128 128),Z5050⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5268 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u57 Z1242 57),Z5850,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7548,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3596⟩,⟨⟨(R u76 Z522 76),(R (R Z5439 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,Z6859,Z1553,Z1553⟩,⟨Z2639,Z7772,Z2639,Z2639⟩,Z3839⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R (R Z5626 u32 32) u96 96),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1822,(R Z7024 u111 111),Z1822,Z1822⟩,(R u116 Z2910 116),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u28 Z978 28),(R Z5715 u106 106),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2086 57),Z7279,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357,(R (R Z5102 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5138 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,(R Z5753 u106 106),Z1056,Z1056⟩,⟨Z2198,Z7377,Z2198,Z2198⟩,Z3430⟩,⟨⟨(R u7 Z302 7),(R (R Z5346 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z6763,Z1341,Z1341⟩,⟨Z2423,Z7608,Z2423,Z2423⟩,Z3663⟩,⟨⟨Z602,(R (R Z5516 u32 32) u96 96),Z602,Z602⟩,⟨(R u65 Z1692 65),Z6894,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7808,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4187⟩,⟨⟨Z882,(R (R Z5646 u32 32) u96 96),Z882,Z882⟩,⟨(R (R Z1920 u69 69) u103 103),Z7119,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u57 Z3029 57),Z5007⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5175,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 Z1116 94),(R Z5779 u106 106),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2242,Z7468,Z2242,Z2242⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R Z5377 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),(R Z6803 u111 111),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2515 57),Z7654,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3757⟩,⟨⟨Z654,(R (R (R Z5597 u32 32) u96 96) u100 100),Z654,Z654⟩,⟨Z1729,Z6928,Z1729,Z1729⟩,(R (R Z2770 u118 118) u125 125),Z4926⟩,⟨⟨Z910,(R (R Z5667 u100 100) u106 106),Z910,Z910⟩,⟨(R u7 Z1981 7),Z7184,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3069,Z5029⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5243 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1198,Z5822,Z1198,Z1198⟩,⟨(R u76 Z2278 76),Z7516,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3550⟩,⟨⟨(R Z464 u12 12),Z5417,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6835,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7708,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3822⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,Z6988,Z1787,Z1787⟩,Z2856,(R Z4956 u106 106)⟩,⟨⟨(R u87 Z950 87),(R Z5701 u100 100),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2044,Z7232,Z2044,Z2044⟩,Z3317,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5290,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),Z5868,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7554 u111 111),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3610⟩,⟨⟨(R u76 Z573 76),(R (R Z5444 u100 100) u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1574 u23 23) u32 32),Z6865,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R u116 Z2644 116),Z7778,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3859⟩,⟨⟨(R u1 Z814 1),(R (R Z5630 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z7047,Z1829,Z1829⟩,(R u57 Z2939 57),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R u28 Z987 28),Z5725,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2121 121),Z7294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375,(R (R (R Z5115 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5150 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5761 u106 106),Z1077,Z1077⟩,⟨Z2214,(R Z7392 u111 111),Z2214,Z2214⟩,Z3446⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5350 u32 32) u96 96),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1347 28),Z6785,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2459,Z7613,Z2459,Z2459⟩,Z3691⟩,⟨⟨Z621,(R Z5544 u106 106),Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z6898 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7823,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z891,(R (R Z5650 u32 32) u96 96),Z891,Z891⟩,⟨Z1925,Z7141,Z1925,Z1925⟩,(R u57 Z3033 57),(R Z5012 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5201,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5783 u106 106),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2247,Z7478,Z2247,Z2247⟩,Z3517⟩,⟨⟨(R u65 Z421 65),Z5389,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1396 28),Z6811,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u121 Z2535 121),Z7673,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨Z663,(R (R Z5601 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1759 u100 100) u106 106),Z6939,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z2827,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z914,(R (R Z5671 u100 100) u106 106),Z914,Z914⟩,⟨(R u7 Z1990 7),Z7202,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z5035⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5248 u100 100) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5835,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u46 Z2297 46),Z7533,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3581⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1499 u125 125),Z6850,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u116 Z2602 116),Z7718,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3826⟩,⟨⟨(R u7 Z722 7),(R (R Z5618 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,Z7008,Z1805,Z1805⟩,(R u87 Z2866 87),Z4961⟩,⟨⟨(R u87 Z961 87),(R Z5706 u100 100),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2055,Z7244,Z2055,Z2055⟩,Z3322,Z5069⟩⟩,⟨⟨⟨Z247,Z5305,Z247,Z247⟩,⟨(R u121 Z1277 121),Z6713,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7581,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3627⟩,⟨⟨(R u76 Z579 76),(R Z5469 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1592,Z6874,Z1592,Z1592⟩,⟨(R u116 Z2649 116),Z7783,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3866⟩,⟨⟨(R u65 Z843 65),(R (R Z5634 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u52 52),Z7061,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2955 121),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨Z1008,Z5733,Z1008,Z1008⟩,⟨(R u121 Z2128 121),Z7303,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385,(R (R Z5119 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5156 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5768 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2230,Z7419,Z2230,Z2230⟩,Z3471⟩,⟨⟨(R u7 Z339 7),(R Z5356 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1355,Z6789,Z1355,Z1355⟩,⟨Z2498,(R Z7620 u111 111),Z2498,Z2498⟩,Z3716⟩,⟨⟨Z635,(R (R (R (R Z5588 u32 32) u96 96) u100 100) u106 106),Z635,Z635⟩,⟨Z1706,Z6906,Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),Z7839,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z899,(R Z5655 u100 100),Z899,Z899⟩,⟨Z1951,Z7152,Z1951,Z1951⟩,(R u121 Z3047 121),(R Z5016 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5222 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5788 u106 106),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2254,Z7497,Z2254,Z2254⟩,Z3524⟩,⟨⟨(R u65 Z428 65),Z5398,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),(R Z6815 u111 111),(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R u121 Z2544 121),(R Z7682 u111 111),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨(R u94 Z686 94),(R (R Z5606 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1763 u106 106),Z6962,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2836,Z4944⟩,⟨⟨Z926,(R Z5688 u100 100),Z926,Z926⟩,⟨(R u7 Z1996 7),Z7209,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3232 u61 61) u64 64),Z5045⟩⟩,⟨⟨⟨Z141,(R Z5258 u106 106),Z141,Z141⟩,⟨Z1221,Z5844,Z1221,Z1221⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7540,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3586⟩,⟨⟨(R Z515 u12 12),(R (R Z5435 u32 32) u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6855,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2634 u52 52),(R Z7727 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3830⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5622 u32 32) u96 96),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7015,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2888,(R Z4969 u106 106)⟩,⟨⟨(R u28 Z972 28),(R Z5710 u106 106),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7264,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3351,Z5088⟩⟩,⟨⟨⟨Z270,(R (R Z5327 u32 32) u96 96),Z270,Z270⟩,⟨Z1296,Z6732,Z1296,Z1296⟩,⟨Z2407,Z7597,Z2407,Z2407⟩,Z3645⟩,⟨⟨(R u76 Z587 76),Z5505,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,Z6885,Z1659,Z1659⟩,⟨(R u116 Z2696 116),(R Z7788 u111 111),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R (R Z5638 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z7069,Z1894,Z1894⟩,(R u121 Z2962 121),(R (R Z4992 u100 100) u106 106)⟩,⟨⟨(R Z1017 u92 92),Z5737,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u46 Z2147 46),Z7328,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3412,(R (R Z5123 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5128 u100 100) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1047 u23 23),Z5747,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2189,Z7366,Z2189,Z2189⟩,Z3425⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5343 u32 32) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1322,Z6757,Z1322,Z1322⟩,⟨Z2415,Z7605,Z2415,Z2415⟩,Z3654⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5513 u32 32) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u1 Z1675 1),Z6890,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2705 116),Z7798,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3886⟩,⟨⟨Z875,(R (R Z5643 u32 32) u96 96),Z875,Z875⟩,⟨Z1905,Z7098,Z1905,Z1905⟩,(R u57 Z3020 57),(R Z5002 u106 106)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5171,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u94 Z1110 94),(R Z5773 u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2239,Z7460,Z2239,Z2239⟩,Z3495⟩,⟨⟨(R u7 Z344 7),(R Z5373 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z6800,Z1386,Z1386⟩,⟨(R (R Z2506 u110 110) u128 128),Z7637,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3753⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1723,Z6924,Z1723,Z1723⟩,(R (R Z2766 u118 118) u125 125),Z4913⟩,⟨⟨Z906,(R (R Z5663 u100 100) u106 106),Z906,Z906⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7167 u111 111),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3058 121),Z5021⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5240 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1177 87),Z5810,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2268 u12 12),Z7508,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3546⟩,⟨⟨Z460,Z5411,Z460,Z460⟩,⟨Z1464,Z6832,Z1464,Z1464⟩,⟨Z2556,Z7705,Z2556,Z2556⟩,Z3803⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z6978,Z1773,Z1773⟩,Z2852,Z4951⟩,⟨⟨Z945,(R Z5696 u100 100),Z945,Z945⟩,⟨Z2038,(R Z7224 u111 111),Z2038,Z2038⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),Z5051⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5270 u106 106),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),Z5851,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7551,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3606⟩,⟨⟨(R u76 Z523 76),(R (R Z5440 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1565,Z6862,Z1565,Z1565⟩,⟨(R u116 Z2640 116),Z7775,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3841⟩,⟨⟨(R u76 Z797 76),(R (R Z5627 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1823,Z7026,Z1823,Z1823⟩,(R u116 Z2911 116),(R (R (R Z4981 u32 32) u96 96) u106 106)⟩,⟨⟨(R u28 Z981 28),(R Z5716 u106 106),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2089 57),Z7282,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3359,Z5108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5142,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1062 87),(R Z5756 u106 106),(R u87 Z1062 87),(R u87 Z1062 87)⟩,⟨Z2207,Z7384,Z2207,Z2207⟩,Z3441⟩,⟨⟨(R u7 Z304 7),(R (R Z5347 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1342 28),Z6764,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2426,(R Z7609 u111 111),Z2426,Z2426⟩,Z3665⟩,⟨⟨Z611,(R (R Z5518 u32 32) u96 96),Z611,Z611⟩,⟨(R u65 Z1694 65),Z6895,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2714 116),Z7811,(R u116 Z2714 116),(R u116 Z2714 116)⟩,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z885,(R (R Z5647 u32 32) u96 96),Z885,Z885⟩,⟨(R (R Z1921 u69 69) u103 103),Z7122,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u57 Z3030 57),Z5008⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5176,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1119 94),(R Z5780 u106 106),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2243,Z7469,Z2243,Z2243⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z5380 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),Z6807,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2516 57),Z7656,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3763⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1735,Z6932,Z1735,Z1735⟩,(R Z2771 u125 125),Z4929⟩,⟨⟨Z911,(R (R Z5668 u100 100) u106 106),Z911,Z911⟩,⟨(R u7 Z1984 7),(R Z7185 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071,Z5030⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5244 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5826,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u76 Z2287 76),Z7518,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3564⟩,⟨⟨(R u76 Z469 76),(R (R Z5418 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u94 Z1476 94),(R Z6836 u111 111),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7712,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z7001,Z1788,Z1788⟩,(R u87 Z2860 87),Z4957⟩,⟨⟨Z952,(R Z5702 u100 100),Z952,Z952⟩,⟨Z2047,Z7234,Z2047,Z2047⟩,Z3318,(R Z5061 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5292,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),Z5869,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7561 u111 111),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3611⟩,⟨⟨(R u76 Z574 76),(R Z5464 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1577 u23 23) u32 32),Z6870,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R u116 Z2645 116),(R Z7779 u111 111),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3860⟩,⟨⟨(R u1 Z817 1),(R (R Z5631 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z7054,Z1831,Z1831⟩,(R u57 Z2945 57),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨Z999,Z5727,Z999,Z999⟩,⟨(R u121 Z2123 121),Z7299,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378,(R (R Z5116 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5151 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5762 u106 106),Z1079,Z1079⟩,⟨Z2217,Z7405,Z2217,Z2217⟩,Z3447⟩,⟨⟨(R u7 Z335 7),(R (R Z5351 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1348 28),Z6786,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2461,Z7614,Z2461,Z2461⟩,Z3696⟩,⟨⟨Z623,(R Z5545 u106 106),Z623,Z623⟩,⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R Z2718 u100 100) 116),(R Z7827 u111 111),(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z892,(R (R Z5651 u32 32) u96 96),Z892,Z892⟩,⟨Z1928,Z7144,Z1928,Z1928⟩,(R u57 Z3034 57),(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5206,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5785 u106 106),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2248,Z7490,Z2248,Z2248⟩,Z3519⟩,⟨⟨(R u65 Z422 65),Z5390,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),Z6812,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u121 Z2538 121),Z7674,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩,⟨⟨Z679,(R (R Z5602 u32 32) u96 96),Z679,Z679⟩,⟨(R (R Z1760 u100 100) u106 106),Z6940,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z2830,(R Z4940 u100 100)⟩,⟨⟨Z915,(R Z5672 u100 100),Z915,Z915⟩,⟨(R u7 Z1992 7),Z7203,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3211,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5249 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1209 87),Z5837,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u46 Z2299 46),Z7535,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3582⟩,⟨⟨(R Z491 u106 106),(R (R Z5432 u32 32) u96 96),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6851,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7719,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3827⟩,⟨⟨(R u7 Z723 7),(R (R Z5619 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z7009,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u87 Z2869 87),Z4962⟩,⟨⟨(R Z967 u67 67),(R Z5707 u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z2070,Z7259,Z2070,Z2070⟩,Z3325,(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,Z5308,Z267,Z267⟩,⟨Z1282,Z6715,Z1282,Z1282⟩,⟨Z2402,Z7582,Z2402,Z2402⟩,Z3635⟩,⟨⟨(R u76 Z581 76),Z5476,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u87 Z1594 87),(R Z6878 u111 111),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2665,(R Z7784 u111 111),Z2665,Z2665⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R (R Z5635 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u52 52),Z7062,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u121 Z2956 121),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u116 Z1009 116),Z5734,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z2131 u106 106),Z7314,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3386,(R (R Z5120 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5769 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2235,Z7428,Z2235,Z2235⟩,Z3472⟩,⟨⟨(R u7 Z340 7),(R Z5362 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6793,Z1358,Z1358⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7622,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3719⟩,⟨⟨Z644,(R (R (R Z5589 u32 32) u96 96) u100 100),Z644,Z644⟩,⟨Z1712,Z6911,Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7843 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4615⟩,⟨⟨Z902,(R Z5656 u100 100),Z902,Z902⟩,⟨Z1954,Z7154,Z1954,Z1954⟩,(R u121 Z3048 121),(R Z5017 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5791,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2256,(R Z7498 u111 111),Z2256,Z2256⟩,Z3528⟩,⟨⟨(R u65 Z430 65),Z5402,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6823,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u121 Z2547 121),Z7697,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨Z689,(R (R Z5607 u32 32) u96 96),Z689,Z689⟩,⟨(R (R Z1764 u100 100) u106 106),Z6963,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z2842,Z4945⟩,⟨⟨(R Z938 u23 23),(R Z5689 u100 100),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1997 7),Z7211,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3233 u61 61) u64 64),Z5046⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5260,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5846,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7541,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3589⟩,⟨⟨(R Z517 u12 12),(R (R Z5436 u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6856,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2635 u52 52),Z7769,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3833⟩,⟨⟨(R Z780 u12 12),(R (R Z5623 u32 32) u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1817 u67 67) u103 103),Z7016,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4972⟩,⟨⟨Z973,(R Z5712 u106 106),Z973,Z973⟩,⟨(R (R Z2080 u72 72) u103 103),Z7268,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3352,(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,Z5338,Z291,Z291⟩,⟨(R u28 Z1302 28),Z6733,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2408,Z7599,Z2408,Z2408⟩,Z3647⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1663 1),Z6886,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2697 116),Z7790,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R Z5639 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z7074,Z1895,Z1895⟩,(R u121 Z2963 121),(R Z4993 u100 100)⟩,⟨⟨Z1023,Z5738,Z1023,Z1023⟩,⟨(R u46 Z2149 46),Z7337,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3413,(R (R Z5124 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5132 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1049 u23 23),Z5750,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2194,(R Z7367 u111 111),Z2194,Z2194⟩,Z3427⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5344 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u94 Z1331 94),Z6758,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2418,Z7606,Z2418,Z2418⟩,Z3658⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5514 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1680,Z6892,Z1680,Z1680⟩,⟨(R u116 Z2707 116),Z7799,(R u116 Z2707 116),(R u116 Z2707 116)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z877,(R (R Z5644 u32 32) u96 96),Z877,Z877⟩,⟨Z1914,Z7101,Z1914,Z1914⟩,(R u57 Z3021 57),Z5003⟩⟩,⟨⟨⟨Z35,Z5172,Z35,Z35⟩,⟨(R u94 Z1113 94),(R Z5777 u106 106),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2240 u111 111),Z7461,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3498⟩,⟨⟨Z387,(R Z5374 u106 106),Z387,Z387⟩,⟨Z1387,Z6801,Z1387,Z1387⟩,⟨(R u57 Z2509 57),Z7639,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3754⟩,⟨⟨Z652,(R (R (R Z5595 u32 32) u96 96) u100 100),Z652,Z652⟩,⟨Z1724,Z6925,Z1724,Z1724⟩,(R (R Z2767 u118 118) u125 125),Z4914⟩,⟨⟨Z908,(R (R Z5664 u100 100) u106 106),Z908,Z908⟩,⟨(R (R Z1975 u110 110) u118 118),Z7179,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3059 121),Z5022⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5241 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z5814,Z1182,Z1182⟩,⟨Z2274,Z7513,Z2274,Z2274⟩,Z3547⟩,⟨⟨(R Z461 u12 12),Z5415,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6833,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z7706,Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1777,Z6983,Z1777,Z1777⟩,Z2853,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z947,(R Z5698 u100 100),Z947,Z947⟩,⟨Z2041,Z7226,Z2041,Z2041⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),Z5052⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5272 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u121 Z1265 121),Z5864,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7552,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3608⟩,⟨⟨(R u76 Z529 76),(R (R Z5441 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1566,Z6863,Z1566,Z1566⟩,⟨(R u116 Z2642 116),Z7776,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3854⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5628 u32 32) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1825,(R Z7031 u111 111),Z1825,Z1825⟩,(R u116 Z2923 116),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z982,Z5717,Z982,Z982⟩,⟨(R u57 Z2091 57),(R Z7287 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3372,Z5111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5148 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1074 u69 69),(R Z5759 u106 106),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2212,(R Z7385 u111 111),Z2212,Z2212⟩,Z3443⟩,⟨⟨(R u7 Z306 7),(R (R Z5348 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1343 28),Z6773,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2427,Z7611,Z2427,Z2427⟩,Z3689⟩,⟨⟨Z615,(R (R Z5519 u32 32) u96 96),Z615,Z615⟩,⟨(R u65 Z1695 65),Z6896,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2715 u100 100) 116),(R Z7812 u111 111),(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z887,(R (R Z5648 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1923 u69 69) u103 103),Z7137,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u57 Z3031 57),Z5010⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5195 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u118 118),(R Z5781 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2244,Z7473,Z2244,Z2244⟩,Z3505⟩,⟨⟨(R u65 Z415 65),Z5382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1391 u92 92),Z6809,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2518 57),Z7659,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨Z657,(R (R Z5599 u32 32) u96 96),Z657,Z657⟩,⟨Z1744,Z6933,Z1744,Z1744⟩,Z2825,Z4935⟩,⟨⟨Z912,(R (R Z5669 u100 100) u106 106),Z912,Z912⟩,⟨(R u7 Z1986 7),Z7193,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5031⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5245 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1204 u23 23) u32 32),Z5831,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7519 u111 111),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3568⟩,⟨⟨(R u76 Z477 76),Z5429,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1485,Z6848,Z1485,Z1485⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7713,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1790,Z7003,Z1790,Z1790⟩,Z2862,Z4959⟩,⟨⟨(R u87 Z956 87),(R Z5704 u100 100),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2052,Z7239,Z2052,Z2052⟩,Z3319,(R Z5063 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5293,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z5871,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7572,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3613⟩,⟨⟨(R u76 Z576 76),(R Z5466 u106 106),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1578 u23 23) u32 32),(R Z6871 u111 111),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨(R u116 Z2646 116),Z7781,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3861⟩,⟨⟨(R u1 Z823 1),(R (R Z5632 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,Z7055,Z1833,Z1833⟩,(R u57 Z2946 57),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u116 Z1000 116),Z5730,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u121 Z2125 121),Z7300,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382,(R (R (R Z5117 u32 32) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5154 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5763 u106 106),Z1082,Z1082⟩,⟨Z2223,Z7414,Z2223,Z2223⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R (R Z5353 u100 100) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1349 28),Z6787,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2463,Z7618,Z2463,Z2463⟩,Z3708⟩,⟨⟨Z625,(R Z5547 u106 106),Z625,Z625⟩,⟨(R u65 Z1703 65),Z6903,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z7829,Z2719,Z2719⟩,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z894,(R (R Z5652 u32 32) u96 96),Z894,Z894⟩,⟨Z1931,Z7146,Z1931,Z1931⟩,(R u121 Z3045 121),(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5209 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5786 u106 106),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2250,Z7492,Z2250,Z2250⟩,Z3521⟩,⟨⟨(R u65 Z424 65),Z5396,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1403 28),Z6813,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2541 121),(R Z7675 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R u94 Z681 94),(R (R Z5603 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1761 u100 100),Z6950,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2831,(R Z4942 u106 106)⟩,⟨⟨Z916,(R Z5673 u100 100),Z916,Z916⟩,⟨(R u7 Z1993 7),Z7204,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3228,Z5038⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5251 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 Z1212 87),Z5841,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2310,Z7538,Z2310,Z2310⟩,Z3583⟩,⟨⟨Z493,(R (R (R Z5433 u32 32) u96 96) u106 106),Z493,Z493⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6852,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2613,(R Z7720 u111 111),Z2613,Z2613⟩,Z3828⟩,⟨⟨(R u7 Z725 7),(R (R Z5620 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7010,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R Z2872 u103 103),Z4963⟩,⟨⟨Z970,(R Z5708 u106 106),Z970,Z970⟩,⟨(R (R Z2077 u100 100) u103 103),Z7261,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3326,(R Z5078 u106 106)⟩⟩,⟨⟨⟨Z268,(R (R Z5314 u32 32) u96 96),Z268,Z268⟩,⟨Z1288,Z6716,Z1288,Z1288⟩,⟨Z2403,Z7584,Z2403,Z2403⟩,Z3642⟩,⟨⟨(R u76 Z583 76),Z5480,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u87 Z1597 87),Z6880,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u116 Z2693 116),Z7786,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R (R Z5636 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1844 u52 52),Z7064,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2957 121),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u116 Z1012 116),Z5735,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u46 Z2141 46),Z7316,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3388,(R (R Z5121 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5160,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 Z1104 94),(R Z5770 u106 106),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2236 u111 111),Z7436,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3473⟩,⟨⟨(R u7 Z341 7),(R Z5363 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1367,Z6795,Z1367,Z1367⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7623,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3722⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1715,Z6913,Z1715,Z1715⟩,⟨(R (R Z2743 u54 54) u61 61),Z7845,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4906⟩,⟨⟨Z903,(R Z5658 u100 100),Z903,Z903⟩,⟨Z1957,Z7158,Z1957,Z1957⟩,(R u121 Z3055 121),(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5236 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5795,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2259,Z7503,Z2259,Z2259⟩,Z3531⟩,⟨⟨(R u65 Z431 65),Z5406,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),Z6825,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R u121 Z2548 121),Z7699,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨(R u94 Z692 94),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1765,Z6965,Z1765,Z1765⟩,(R Z2848 u23 23),Z4946⟩,⟨⟨(R Z940 u23 23),(R Z5690 u100 100),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2030,Z7216,Z2030,Z2030⟩,(R (R Z3234 u61 61) u64 64),Z5047⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5261,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,Z5847,Z1235,Z1235⟩,⟨(R (R Z2346 u110 110) u125 125),Z7545,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R Z518 u12 12),(R (R Z5437 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6857,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2637 u52 52),Z7770,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3835⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R (R Z5624 u32 32) u96 96),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1819,Z7018,Z1819,Z1819⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4975⟩,⟨⟨(R u28 Z975 28),(R Z5713 u106 106),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7272,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3353,Z5093⟩⟩,⟨⟨⟨Z293,(R (R (R Z5340 u32 32) u96 96) u100 100),Z293,Z293⟩,⟨(R (R Z1313 u30 30) u58 58),Z6742,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2409,Z7601,Z2409,Z2409⟩,Z3649⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5510 u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u1 Z1666 1),Z6887,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2699 116),(R Z7791 u111 111),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5640 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z7075,Z1897,Z1897⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4994 u100 100)⟩,⟨⟨Z1032,Z5741,Z1032,Z1032⟩,⟨Z2151,Z7347,Z2151,Z2151⟩,Z3415,(R (R Z5125 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5134 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 Z1053 87),Z5751,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2196,Z7371,Z2196,Z2196⟩,Z3428⟩,⟨⟨(R Z298 u69 69),(R (R Z5345 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6760,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2420,Z7607,Z2420,Z2420⟩,Z3661⟩,⟨⟨Z599,(R (R Z5515 u32 32) u96 96),Z599,Z599⟩,⟨(R u65 Z1689 65),Z6893,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2710 116),(R Z7800 u111 111),(R u116 Z2710 116),(R u116 Z2710 116)⟩,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z879,(R (R Z5645 u32 32) u96 96),Z879,Z879⟩,⟨(R (R Z1919 u69 69) u103 103),Z7112,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z3022 57),Z5005⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5173,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z5778 u106 106),Z1114,Z1114⟩,⟨(R Z2241 u111 111),Z7463,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3500⟩,⟨⟨(R u1 Z389 1),(R Z5375 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),Z6802,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2512 57),Z7652,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3756⟩,⟨⟨Z653,(R (R (R Z5596 u32 32) u96 96) u100 100),Z653,Z653⟩,⟨Z1726,Z6926,Z1726,Z1726⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z909,(R (R Z5665 u100 100) u106 106),Z909,Z909⟩,⟨(R (R Z1976 u110 110) u118 118),Z7182,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u121 Z3060 121),Z5027⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5242 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z5816,Z1195,Z1195⟩,⟨(R u76 Z2275 76),Z7515,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3548⟩,⟨⟨(R Z462 u12 12),Z5416,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6834,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7707,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1782,Z6986,Z1782,Z1782⟩,(R u87 Z2855 87),(R Z4954 u100 100)⟩,⟨⟨(R u87 Z948 87),(R Z5699 u100 100),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2042,Z7227,Z2042,Z2042⟩,(R (R Z3263 u111 111) u125 125),Z5053⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5275 u106 106),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1268 121),Z5866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7553,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3609⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5442 u32 32) u96 96),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1572,Z6864,Z1572,Z1572⟩,⟨(R u116 Z2643 116),Z7777,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3858⟩,⟨⟨Z811,(R (R Z5629 u32 32) u96 96),Z811,Z811⟩,⟨Z1827,Z7033,Z1827,Z1827⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u28 Z984 28),Z5722,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u57 Z2100 57),Z7293,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3373,Z5113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5149 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5760 u106 106),Z1076,Z1076⟩,⟨Z2213,Z7387,Z2213,Z2213⟩,Z3445⟩,⟨⟨(R u7 Z315 7),(R (R Z5349 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1346 28),Z6775,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2454,Z7612,Z2454,Z2454⟩,Z3690⟩,⟨⟨Z620,(R (R Z5522 u100 100) u106 106),Z620,Z620⟩,⟨(R u65 Z1698 65),Z6897,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2716 u100 100) 116),(R Z7816 u111 111),(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,(R (R (R Z4431 u32 32) u96 96) u106 106)⟩,⟨⟨Z888,(R (R Z5649 u32 32) u96 96),Z888,Z888⟩,⟨Z1924,Z7139,Z1924,Z1924⟩,(R u57 Z3032 57),Z5011⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5198 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5782 u106 106),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2245,(R Z7476 u111 111),Z2245,Z2245⟩,Z3506⟩,⟨⟨(R u65 Z418 65),Z5383,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u92 92),Z6810,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2521 57),Z7661,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3776⟩,⟨⟨(R u46 Z661 46),(R (R Z5600 u32 32) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1757,Z6938,Z1757,Z1757⟩,Z2826,Z4937⟩,⟨⟨Z913,(R (R Z5670 u100 100) u106 106),Z913,Z913⟩,⟨(R u7 Z1987 7),Z7196,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z3105 116),Z5034⟩⟩,⟨⟨⟨Z87,(R (R Z5246 u32 32) u96 96),Z87,Z87⟩,⟨(R Z1205 u23 23),Z5833,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2295,Z7531,Z2295,Z2295⟩,Z3575⟩,⟨⟨(R u76 Z478 76),Z5430,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1487,Z6849,Z1487,Z1487⟩,⟨(R u116 Z2590 116),Z7714,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3825⟩,⟨⟨(R u7 Z720 7),(R (R Z5617 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,Z7005,Z1791,Z1791⟩,(R u87 Z2864 87),Z4960⟩,⟨⟨Z958,(R Z5705 u100 100),Z958,Z958⟩,⟨Z2053,Z7242,Z2053,Z2053⟩,Z3321,Z5066⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5296,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5872,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7579,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3620⟩,⟨⟨(R u76 Z577 76),(R Z5468 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1579 u23 23),Z6873,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u116 Z2648 116),Z7782,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3862⟩,⟨⟨(R u65 Z840 65),(R (R Z5633 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z7060,Z1836,Z1836⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u116 Z1006 116),Z5731,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u121 Z2126 121),Z7301,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384,(R (R Z5118 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5155 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5766 u106 106),Z1088,Z1088⟩,⟨Z2224,Z7417,Z2224,Z2224⟩,Z3470⟩,⟨⟨(R u7 Z337 7),(R Z5354 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1350 28),Z6788,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2472,Z7619,Z2472,Z2472⟩,Z3713⟩,⟨⟨Z632,(R (R (R Z5587 u32 32) u96 96) u100 100),Z632,Z632⟩,⟨(R u65 Z1704 65),Z6905,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z7837 u111 111),Z2735,Z2735⟩,(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z897,(R (R Z5653 u100 100) u106 106),Z897,Z897⟩,⟨Z1937,Z7148,Z1937,Z1937⟩,(R u121 Z3046 121),(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5221,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5787 u106 106),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2253,Z7495,Z2253,Z2253⟩,Z3522⟩,⟨⟨(R u65 Z427 65),Z5397,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1409 28),Z6814,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2542 121),Z7677,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨(R u94 Z684 94),(R (R Z5604 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6955,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2833,Z4943⟩,⟨⟨Z917,(R Z5680 u100 100),Z917,Z917⟩,⟨(R u7 Z1995 7),Z7206,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3231,Z5039⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5256 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 Z1215 87),Z5843,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7539,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3585⟩,⟨⟨(R Z514 u12 12),(R (R Z5434 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z6853 u111 111),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2632,Z7722,Z2632,Z2632⟩,Z3829⟩,⟨⟨Z758,(R (R Z5621 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1815 u67 67) u100 100),Z7012,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2878,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z971,(R Z5709 u106 106),Z971,Z971⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z7262 u111 111),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3335,Z5081⟩⟩,⟨⟨⟨Z269,Z5325,Z269,Z269⟩,⟨(R u28 Z1290 28),Z6725,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2404,Z7587,Z2404,Z2404⟩,Z3644⟩,⟨⟨(R u76 Z585 76),Z5487,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6884,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u116 Z2694 116),Z7787,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3880⟩,⟨⟨(R u65 Z851 65),(R (R Z5637 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z7068,Z1871,Z1871⟩,(R u121 Z2961 121),(R Z4991 u100 100)⟩,⟨⟨(R u116 Z1015 116),Z5736,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u46 Z2143 46),Z7326,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3390,(R (R Z5122 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5162,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 Z1107 94),(R Z5771 u106 106),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2237 u111 111),Z7438,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3489⟩,⟨⟨(R u7 Z342 7),Z5366,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,Z6798,Z1381,Z1381⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z7627 u111 111),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3729⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1717,Z6918,Z1717,Z1717⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7850 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z904,(R Z5660 u100 100),Z904,Z904⟩,⟨Z1963,Z7159,Z1963,Z1963⟩,(R u121 Z3056 121),(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5797,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2266 u12 12),Z7504,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3534⟩,⟨⟨Z450,Z5407,Z450,Z450⟩,⟨Z1447,Z6830,Z1447,Z1447⟩,⟨(R u121 Z2550 121),Z7701,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨(R u94 Z695 94),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1768,Z6967,Z1768,Z1768⟩,(R Z2850 u23 23),Z4947⟩,⟨⟨(R Z942 u23 23),(R Z5691 u100 100),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2032,Z7221,Z2032,Z2032⟩,(R (R (R Z3258 u111 111) u125 125) u128 128),Z5049⟩⟩,⟨⟨⟨Z164,Z5266,Z164,Z164⟩,⟨(R u57 Z1239 57),Z5849,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7546,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3594⟩,⟨⟨Z519,(R (R Z5438 u32 32) u96 96),Z519,Z519⟩,⟨(R (R u94 Z1547 94) u96 96),Z6858,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2638 u52 52),Z7771,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3837⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5625 u32 32) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1820,Z7023,Z1820,Z1820⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z4979 u32 32) u96 96) u100 100)⟩,⟨⟨Z976,(R Z5714 u106 106),Z976,Z976⟩,⟨Z2083,Z7274,Z2083,Z2083⟩,Z3355,Z5098⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5341 u32 32) u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u94 Z1319 94),Z6751,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2412,(R Z7602 u111 111),Z2412,Z2412⟩,Z3651⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u1 Z1672 1),Z6888,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2701 116),Z7793,(R u116 Z2701 116),(R u116 Z2701 116)⟩,Z3884⟩,⟨⟨Z859,(R (R Z5641 u32 32) u96 96),Z859,Z859⟩,⟨Z1902,Z7076,Z1902,Z1902⟩,Z3018,(R Z4995 u100 100)⟩,⟨⟨(R Z1044 u23 23),Z5743,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u46 Z2154 46),Z7349,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3422,(R (R Z5126 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24286 ok24286)
