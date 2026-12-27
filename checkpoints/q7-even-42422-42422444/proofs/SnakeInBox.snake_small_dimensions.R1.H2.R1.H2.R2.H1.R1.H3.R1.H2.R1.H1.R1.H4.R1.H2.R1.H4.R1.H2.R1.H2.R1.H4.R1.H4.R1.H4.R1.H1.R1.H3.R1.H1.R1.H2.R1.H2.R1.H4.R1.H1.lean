import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s33177 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3457325) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8855256896282189807644) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1026937269984690260) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 8781388846397831544844) (lf 14832853205) (lf 14832853205))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234467) (lf 112156629106728) (lf 11611234467) (lf 11611234467)) (node (lf 110514274869385) (lf 134700107366420) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720846502) (lf 8781388851895389683734) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14161191059) (lf 131948911853575) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 9150666019036560490540) (lf 3959857203) (lf 3959857203)) (node (lf 6375989323) (lf 828744803935518742) (lf 6375989323) (lf 6375989323)) (node (lf 16175194319) (lf 882795693897973796) (lf 16175194319) (lf 16175194319))) (node (node (lf 8043618172539944263818) (lf 1026932871938015243) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524279119913) (lf 1080963974583681078) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510599237781) (lf 999900281473581112) (lf 121510599237781) (lf 121510599237781)) (lf 2007229))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 8412670146501176623132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289283) (lf 1035947767908532314) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 891789699013197836) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046286980775231620) (lf 3342697) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 126450683084840) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175202411205714526218) (lf 134701315325990) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454227529) (lf 999881587628425238) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516339626117) (lf 900818890580885556) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 9150485879449511854132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1712209) (lf 84671522996250) (lf 1712209) (lf 1712209)) (node (lf 132507124990128) (lf 8191183122324250886182) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 103914386186389) (lf 1080983764853276683) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844155546) (lf 1116994970223116346) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577667223) (lf 972886380290703430) (lf 16577667223) (lf 16577667223)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 1026915279751708712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 131949851967584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 6125039689778361270292) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 810742497369554988) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 675616919046504460) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906463915) (lf 738678306798600224) (lf 15906463915) (lf 15906463915))) (node (node (lf 12282224791) (lf 954863185621057590) (lf 12282224791) (lf 12282224791)) (node (lf 31339772698647) (lf 1035926877187604532) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595529) (lf 855774098281185316) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023635) (lf 8191210153817619808312) (lf 2023635) (lf 2023635))) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 11732696719070832541742) (lf 981894678385999944) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 6510288981) (lf 6051198665889813790732) (lf 6510288981) (lf 6510288981)) (lf 3277079))) (node (node (node (lf 110510650499205) (lf 3293521) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128487) (lf 100062001020968) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 134700912934944) (lf 15503843527) (lf 15503843527)) (node (lf 9003074083391570215076) (lf 7010510426915794632724) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456909) (lf 1080949679992307723) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 918828890439909420) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 747678911131074580) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 8781397866791225835556) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738724379) (lf 954873081225707592) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 900819989488533558) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 91268592762918) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 972888577166475338) (lf 2040055) (lf 2040055))) (node (node (lf 12819095703) (lf 85770363011100) (lf 12819095703) (lf 12819095703)) (node (lf 12685090977) (lf 954875277631717452) (lf 12685090977) (lf 12685090977)) (node (lf 1558297154224209946) (lf 7010438364923710062604) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 837755299040804892) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 116556689047636) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 747674510937079820) (lf 14832803997) (lf 14832803997))) (node (node (lf 95117487743109) (lf 3375461) (lf 95117487743109) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 112158642372648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013061) (lf 1103472079396962336) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870067985174806694) (lf 7010528442413815775254) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 9329164328) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 819754094670823476) (lf 12148170915) (lf 12148170915)) (node (lf 7449862223) (lf 909809597228335126) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 936838889426518052) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236565) (lf 981901273039798283) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 918836585008037946) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002018649834406036) (lf 936853185225162814) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134156258083004))) (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 981870487116922908) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 1026940570264436826) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 936825695286984716) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 385055) (lf 3309935) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1035953265466703912) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410416455883) (lf 1103500668310323256) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731139051561) (lf 7969714100451206758426) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 810733704834072708) (lf 954862082686615563) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 8412634130898297126964) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 828750301493657632) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 8191210143922015158310) (lf 974947) (lf 974947))) (node (node (lf 121506840682645) (lf 131950455947360) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107381) (lf 918844281589432392) (lf 12685107381) (lf 12685107381)) (node (lf 14966907031) (lf 936859782294929482) (lf 14966907031) (lf 14966907031)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 94566456066088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027628456416746422278) (lf 1035953267077333092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139018789) (lf 720657311219318804) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695903) (lf 810733704162213916) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8412535047308448284716) (lf 7449468967) (lf 7449468967)) (node (lf 1495237412451287052) (lf 747674513084563468) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15235375275) (lf 747685506053357600) (lf 15235375275) (lf 15235375275))) (node (node (lf 5972877333) (lf 100064618610742) (lf 5972877333) (lf 5972877333)) (node (lf 101717107957927) (lf 8855464075059188760628) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 972867688593031204) (lf 132505178546321) (lf 132505178546321)) (node (lf 1728691) (lf 891813888269008952) (lf 1728691) (lf 1728691))) (node (node (lf 4228112411) (lf 136348502573176) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 1117002666804510792) (lf 12819325103) (lf 12819325103)) (node (lf 66526963769417) (lf 6789068428839538032652) (lf 66526963769417) (lf 66526963769417)) (lf 3490073))) (node (node (node (lf 109960357789828) (lf 3424597) (lf 109960357789828) (lf 109960357789828)) (node (lf 57728185999397) (lf 102261024309288) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964805) (lf 134702523547704) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 7231889370199221420052) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940553) (lf 98965375057960) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126800) (lf 8855392013067104190508) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8707854109071898132676) (lf 855765302188163092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8191120070829955956772) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897410068490) (lf 109957605818375) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925142) (lf 918834387998048310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569923) (lf 972870987127914538) (lf 14698569923) (lf 14698569923)) (lf 2023607)) (node (node (lf 1318945) (lf 8855211860285916020764) (lf 1318945) (lf 1318945)) (node (lf 104466222612640) (lf 981896875395989580) (lf 104466222612640) (lf 104466222612640)) (node (lf 122610379350171) (lf 6272586616372495335436) (lf 122610379350171) (lf 122610379350171)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 837755301054070812) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1026937271729553492) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825498701915) (lf 8191120057635816423436) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112711552868493) (lf 3506533) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1080980466318344232) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 1103486373316771876) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 57731273498665) (lf 7305766419586253045782) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3557007381) (lf 981879286095626284) (lf 3557007381) (lf 3557007381)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 16040730831) (lf 82472499740694) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 7674638259462424887334) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10477894764999764770828) (lf 1026937272333533268) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1531963) (lf 918836587021303866) (lf 1531963) (lf 1531963)) (node (lf 14967054547) (lf 891820487486259268) (lf 14967054547) (lf 14967054547)) (lf 1040505))) (node (node (node (lf 1409392645) (lf 3309887) (lf 1409392645) (lf 1409392645)) (node (lf 810742502000967812) (lf 8855473069064303984668) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 1035953265466703968) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 675621314945531924) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187979) (lf 3252619) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 1080990361923141672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 134703328591940) (lf 14698520779) (lf 14698520779)) (node (lf 66527500509225) (lf 7453223280784909303834) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957683957892) (lf 98962489376779) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 8043735278220454035508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298487368) (lf 909815094786474016) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 811059) (lf 972868785957175334) (lf 811059) (lf 811059))) (node (node (lf 121506572181645) (lf 136347495694347) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548461) (lf 9150503904843137646664) (lf 1548461) (lf 1548461)) (node (lf 999917878626533526) (lf 114358336946256) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211535))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 98962489376808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736546106338197510) (lf 9150666050922397696102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 7010501419716539875348) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 130306155323595) (lf 909804099670196236) (lf 130306155323595) (lf 130306155323595)) (node (lf 129757540335786) (lf 936836690403262496) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3825475605) (lf 100064014286859) (lf 3825475605) (lf 3825475605)) (node (lf 135802505339063) (lf 9150620987438333214772) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080978823360118928) (lf 792724803009511462) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007253) (lf 7969876249829001691198) (lf 2007253) (lf 2007253))) (node (node (lf 6375858207) (lf 810733698323644444) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 9150611991234194735176) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14564368585) (lf 7453151215494289850380) (lf 14564368585) (lf 14564368585)) (lf 3244315))) (node (node (node (lf 221195) (lf 3359067) (lf 221195) (lf 221195)) (node (lf 10920940896786848227364) (lf 954873077803057192) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 57730333745223) (lf 134704671031384) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 7969822183543728963604) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7674638256168252833928) (lf 116557561364520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 1026915279752134700) (lf 16174686383) (lf 16174686383)) (node (lf 8707854107422429315212) (lf 936830095480979476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 7969786163542802956324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102814874558611) (lf 1026930675263766600) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 954863185017077814) (lf 1515577) (lf 1515577)) (node (lf 1531272257522516036) (lf 936845488643768368) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 13872496543862660726840)) (node (node (lf 6509830161) (lf 8043591149838238384156) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 112158642536524) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 7969687071156861091852) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 900805695837372444) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904068) (lf 9150666041026793046100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12913288357382577569822) (lf 7453313345080875483148) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 1035947767908483112) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 972891882211819656) (lf 1103503965503078436) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500755017) (lf 882787997316579350) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801187861) (lf 94567329153068) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 837768495193604148) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 792718205939744794) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 7305739406784581795878) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1279039888305586188) (lf 1117009265149542484) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276715) (lf 981886981804605498) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577716441) (lf 107761267179588) (lf 16577716441) (lf 16577716441)) (lf 991329))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 819749693805658152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1080990361923141728) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 7674539170375017906196) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 131949851967528) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 134704670769240) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 6125057710773940551712) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10256632915856606773254) (lf 1080962874132037643) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 9150539922645040398388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461298454544) (lf 87970057879584) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007267) (lf 972870984980430890) (lf 2007267) (lf 2007267))) (node (node (lf 8117414155484147122316) (lf 9329164384) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 9150539933640156676168) (lf 12684992669) (lf 12684992669)) (node (lf 1108007568218308758) (lf 130851011412072) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326223))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 1116991671687872552) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486189767) (lf 134699570757644) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 8191093040436098662420) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 981870486713761803) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 9150485875051465343020) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 675621317093015572) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 6494001601647080685604) (lf 1941709) (lf 1941709))) (node (node (lf 1261038684136980500) (lf 981886979388424203) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 105015642841239) (lf 837769592691966006) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 891803994811842598) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 972885278631592004) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 85768349745180) (lf 14966595743) (lf 14966595743)) (node (lf 12819308721) (lf 1035937873914544200) (lf 12819308721) (lf 12819308721)) (node (lf 136354006204616) (lf 666609717644263436) (lf 136354006204616) (lf 136354006204616)) (lf 3440925))) (node (node (node (lf 1269899) (lf 3162463) (lf 1269899) (lf 1269899)) (node (lf 10994520702000933650442) (lf 1080973869248479272) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333810761) (lf 1103472078054785036) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941351) (lf 720658410730946582) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1812127763) (lf 6442778635) (lf 1812127763) (lf 1812127763)) (node (lf 16174686353) (lf 8855464070661142249516) (lf 16174686353) (lf 16174686353)) (node (lf 5436465223) (lf 720658412878430230) (lf 5436465223) (lf 5436465223)) (node (lf 13503584177088541343790) (lf 828752498369429540) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 120409073901723) (lf 109960223506504) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655849) (lf 100064014630966) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 882806691161735224) (lf 119311307530437) (lf 119311307530437)) (lf 1121531563521802424)) (node (node (lf 88521290514576) (lf 9150395794262824747036) (lf 88521290514576) (lf 88521290514576)) (node (lf 13356277955) (lf 1035940072937799756) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867162) (lf 7969714092754625363980) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244331))))) (node (node (node (node (node (lf 155659) (lf 3506477) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1035944469373648980) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 6272640659568023879692) (lf 14832853197) (lf 14832853197))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 1026932871938015272) (lf 12550774955) (lf 12550774955)) (node (lf 119311039013063) (lf 1103472078725873686) (lf 119311039013063) (lf 119311039013063)) (node (lf 1071983720075411622) (lf 6789149499130388987926) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 131948911853579) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 1080958477025542188) (lf 3959873587) (lf 3959873587)) (node (lf 7449731147) (lf 855766401699790870) (lf 7449731147) (lf 7449731147)) (node (lf 16175194287) (lf 8191246171619522560036) (lf 16175194287) (lf 16175194287))) (node (node (lf 8043618171440365453450) (lf 1035940073541779532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 1116992771602710582) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 101164197412920) (lf 119311307415701) (lf 119311307415701)) (lf 1941725))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 8855392004271011168284) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 1080983764853325914) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 8781541968785162420236) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 253969) (lf 3162479) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 131948912312360) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175256455500821782538) (lf 1103483075587145776) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129454227497) (lf 6125039693076896153626) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 117108525670533) (lf 900818886352863243) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112755220) (lf 900818889976905780) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53331750412361) (lf 738678308946083872) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919390896) (lf 828753597881057318) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121506572230805) (lf 125351037239307) (lf 121506572230805) (lf 121506572230805)) (node (lf 846779546229620890) (lf 102263037886522) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967005383) (lf 999907978054975558) (lf 14967005383) (lf 14967005383)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1035922479140667432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167501956) (lf 136347898544224) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859779) (lf 7305631310497920057364) (lf 1859779) (lf 1859779))) (node (node (lf 1433735) (lf 126452897726475) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 9150395803058917769260) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920104516) (lf 693631317556019212) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040878283) (lf 8781388857392947822624) (lf 16040878283) (lf 16040878283))) (node (node (lf 819742003734659206) (lf 954863182198259723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 1080962874132398132) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579145) (lf 882795696045457444) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 7453367412465659838520) (lf 2023603) (lf 2023603))) (node (node (lf 4228128799) (lf 126452293746699) (lf 4228128799) (lf 4228128799)) (node (lf 11732696719070564040734) (lf 1026930672914923592) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 66526426865737) (lf 6124985642184786214924) (lf 66526426865737) (lf 66526426865737)) (lf 3293463))) (node (node (node (lf 79174032212100) (lf 3342673) (lf 79174032212100) (lf 79174032212100)) (node (lf 57728185999399) (lf 1026920777309929512) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 134701181370404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820014244) (lf 7674593213570546450452) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14026940557) (lf 1080949681804935196) (lf 14026940557) (lf 14026940557)) (node (lf 62125695672361) (lf 954857685445673004) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510062301325) (lf 765693309640589332) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 7010528450110397169700) (lf 15906676941) (lf 15906676941))) (node (node (lf 85231410240267290920763402) (lf 954873077803057163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 918834385984782390) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794259) (lf 1071947979906990118) (lf 1794259) (lf 1794259)) (node (lf 16712130743) (lf 972891875701358672) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579351) (lf 6641602571436743295004) (lf 14966579351) (lf 14966579351)) (node (lf 12685025441) (lf 8855392030659290234956) (lf 12685025441) (lf 12685025441)) (node (lf 1558295504352788506) (lf 675616916899020812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326241)))) (node (node (node (node (lf 548899) (lf 3244337) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8412553052910864777244) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8486529211176512684116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 7305676342096147333132) (lf 14832738461) (lf 14832738461))) (node (node (lf 112709673787525) (lf 3391845) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 116554675683368) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1103483074513403936) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243941) (lf 7674674279463350894614) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161240211) (lf 810742500255236140) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 8412535051706494795828) (lf 12148170899) (lf 12148170899)) (node (lf 14027448523) (lf 936831194992607254) (lf 14027448523) (lf 14027448523)) (node (lf 16040911023) (lf 972867686445547556) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236557) (lf 981901276328181844) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 8412634134196832010298) (lf 16711622839) (lf 16711622839)) (node (lf 9002984002601856041108) (lf 972881982244192318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523735103))) (node (node (node (lf 1597603) (lf 3162431) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 1116978477548699676) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 1035947769519194202) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510223393) (lf 972854492306014220) (lf 6510223393) (lf 6510223393))) (node (node (lf 647199) (lf 3342703) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 1080989262411497512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 1103503966845255736) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 720660609754202138) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 954848892909928580) (lf 954862086377865268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447589) (lf 8486421107193269551156) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 855771899257929760) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 7969876236634862157862) (lf 974931) (lf 974931))) (node (node (lf 103914654638221) (lf 131948912312331) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685107373) (lf 8412634141893413404744) (lf 12685107373) (lf 12685107373)) (node (lf 16577716375) (lf 972888579313958986) (lf 16577716375) (lf 16577716375)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 819754091852234792) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 9150666049822886068324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339076) (lf 8781370836397368541204) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1695919) (lf 819740903148535836) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8855256905078282829868) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920055308) (lf 792710509358350348) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857723248842) (lf 792721502327144480) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3825475607) (lf 100062001020939) (lf 3825475607) (lf 3825475607)) (node (lf 101717107957911) (lf 9150611980239078457396) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080978823360118984) (lf 999889286357303332) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1108019663920054450) (lf 7674755362948341383224) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375596059) (lf 136347898544139) (lf 6375596059) (lf 6375596059)) (node (lf 12819325087) (lf 109959619280968) (lf 12819325087) (lf 12819325087)) (node (lf 6510288969) (lf 7010429357724455305228) (lf 6510288969) (lf 6510288969)) (lf 3522841))) (node (node (node (lf 109960827576454) (lf 3473749) (lf 109960827576454) (lf 109960827576454)) (node (lf 57728186064937) (lf 1116994970222805032) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 134702926200894) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 6789194534027151147028) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879587985) (lf 100059182333963) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 9150539918246993887276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8117504253868195217548) (lf 882786899952435220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574823) (lf 6789194542823244169252) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 87421711769747) (lf 109960223260744) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076626847213796245654) (lf 954863183003811894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 828759097586679856) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 2214830097) (lf 774704906270769180) (lf 2214830097) (lf 2214830097)) (node (lf 104466222547104) (lf 1035940071327137868) (lf 104466222547104) (lf 104466222547104)) (node (lf 121510733439179) (lf 7305604284502109274124) (lf 121510733439179) (lf 121510733439179)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8043681221830785957916) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 8855473099850629562452) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756454942) (lf 765688909446594572) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 95118293049477) (lf 3539301) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 1117009263874179112) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 1103489671851704356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 7674701301061115166742) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5704491029) (lf 94564442800139) (lf 5704491029) (lf 5704491029)) (node (lf 12550824099) (lf 7822257255745224917044) (lf 12550824099) (lf 12550824099)) (node (lf 13893198023) (lf 720660611901685786) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 792724800862027814) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279039888305635348) (lf 1026937272601968724) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 954865382027067450) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564352199) (lf 909834885995774020) (lf 14564352199) (lf 14564352199)) (lf 1040497))) (node (node (node (lf 2483134469) (lf 3326271) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049378) (lf 9150666010240467468316) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 1080989262411497568) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778806307) (lf 6125012668180596998164) (lf 6778806307) (lf 6778806307))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1117019159478976552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 134703462809670) (lf 14698537163) (lf 14698537163)) (node (lf 108807456308923179341512744) (lf 6789149501329412243482) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 954862087519248516) (lf 98965375418420) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759956) (lf 954862083492184116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553310987325458780586000) (lf 936836692550746144) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 999890383721447462) (lf 679987) (lf 679987))) (node (node (lf 6936696433977169445004) (lf 136348770959456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548445) (lf 954873078608461896) (lf 1548445) (lf 1548445)) (node (lf 1108007568621060246) (lf 999917873659625560) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3244303))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 1026919677798285352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512067) (lf 1080990362862747750) (lf 13490512067) (lf 13490512067)) (node (lf 1603338648727093284) (lf 7231862348601457147924) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 837764097147093036) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 936825697434468364) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857051963562) (lf 972865487422292000) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5972959253) (lf 100064887291958) (lf 5972959253) (lf 5972959253)) (node (lf 101717107859607) (lf 9150666023434607001652) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080978823360086160) (lf 828753600028540966) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007221) (lf 972881980096708670) (lf 2007221) (lf 2007221))) (node (node (lf 10805829787) (lf 837755296490520604) (lf 10805829787) (lf 10805829787)) (node (lf 12819341497) (lf 1026930674659786824) (lf 12819341497) (lf 12819341497)) (node (lf 16711885013) (lf 7674512144379207122956) (lf 16711885013) (lf 16711885013)) (lf 3277083))) (node (node (node (lf 352267) (lf 3440987) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 109957605818408) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 134705073684574) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 7674755343157132083220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 119856096297000) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1116987273641721900) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 972858892500008980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291535) (lf 792723701350400036) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 120409073885339) (lf 1035937874518523976) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813353) (lf 981884780768084022) (lf 31339772813353) (lf 31339772813353)) (node (lf 1531272257522515988) (lf 972874285662797872) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 136905775325369)) (node (node (lf 10625756950164884652048) (lf 810733701276532764) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 8855464088253328293964) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 6125039685380314759180) (lf 122610245001371) (lf 122610245001371)) (lf 3408169)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 8855355975473992138780) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342723) (lf 1080980467258097748) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967070927) (lf 7674674273965792755724) (lf 14967070927) (lf 14967070927))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1117012562409111592) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211803272) (lf 134701181108260) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500754985) (lf 909809595080851478) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371454885892) (lf 819754097288069172) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387139475112869924) (lf 7527172400960118521908) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714439) (lf 891797397742075930) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 7453313359374526644262) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521223397525) (lf 116556688949259) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 1026922976333529146) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967054487) (lf 1071964472581406788) (lf 14967054487) (lf 14967054487)) (lf 925793))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049348) (lf 918828887084204072) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7822338331541218279556) (lf 1117019159478976608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 7969687075554907602964) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302667) (lf 3187075) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 136347898544168) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 134705073422430) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960227) (lf 6493992592248802672672) (lf 16040960227) (lf 16040960227))) (node (node (lf 100615985488019) (lf 98964502642699) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 954862085505450036) (lf 1499191) (lf 1499191)) (node (lf 101553901350691461164236816) (lf 747687707224096804) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007251) (lf 828759095439196208) (lf 2007251) (lf 2007251))) (node (node (lf 8117414157133615890572) (lf 1035953267681312868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564735) (lf 954873080621727816) (lf 1564735) (lf 1564735)) (node (lf 1777753) (lf 5534689831825006821388) (lf 1777753) (lf 1777753)) (lf 3178773))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 98964502642728) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503794375) (lf 134700107628564) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260036) (lf 738671709728833556) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5436219409) (lf 85770967449628) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 900814491930394668) (lf 12819226791) (lf 12819226791)) (node (lf 121509793849485) (lf 693635715602530324) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941677) (lf 6789149506826970382372) (lf 1941677) (lf 1941677))) (node (node (lf 1261056277933637652) (lf 102263910301754) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 100617327796375) (lf 8855274924974350483510) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 936839991085629478) (lf 1745107) (lf 1745107)) (node (lf 8523800679) (lf 972886378143219782) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579287) (lf 1026906483658653724) (lf 10671579287) (lf 10671579287)) (node (lf 12819308705) (lf 9150666034429723279432) (lf 12819308705) (lf 12819308705)) (node (lf 1794139) (lf 8781316788803793485836) (lf 1794139) (lf 1794139)) (lf 3490077))) (node (node (node (lf 1400971) (lf 3244383) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 1117002666804314152) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532535098593321028) (lf 134699570495500) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 131407143297191) (lf 6272631657866327261206) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 9328918568) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328720) (lf 9150611975841031946284) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376005711) (lf 738672811387944982) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 7453340379872779288612) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073868947) (lf 109960491941960) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 8855464076158700388406) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330785941) (lf 891813890416492600) (lf 121510330785941) (lf 121510330785941)) (lf 136905573990584)) (node (node (lf 1335331) (lf 810733703289798684) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9150666036628746534988) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253801626) (lf 720652913172807692) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260715))))) (node (node (node (node (node (lf 286731) (lf 3522861) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 819740902544556060) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1080980466318442580) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 6789149493632830849036) (lf 14832853149) (lf 14832853149))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 1080976068271767592) (lf 12550791339) (lf 12550791339)) (node (lf 114912455614601) (lf 134700241584150) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108012517094375590) (lf 7010510428015306260502) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 12013723795) (lf 136348502523944) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1116987274044571692) (lf 12282405043) (lf 12282405043)) (node (lf 6375989319) (lf 882787999464062998) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 8781559996377811468324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8043618172539877081226) (lf 1080976068271767563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 900822186498523194) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 1071957875511640120) (lf 121510330671253) (lf 121510330671253)) (lf 1941693))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 9150539909450900865052) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 1117012562409160794) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338129) (lf 909804097522712588) (lf 6510338129) (lf 6510338129))) (node (node (lf 647185) (lf 3260783) (lf 647185) (lf 647185)) (node (lf 130304007577765) (lf 136347495694376) (lf 130304007577765) (lf 130304007577765)) (node (lf 12175256455500754599946) (lf 1103489673193881656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738633) (lf 7305631313796454940698) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136348821) (lf 918833285130780683) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 7822338320538517733428) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434569) (lf 747685508200841248) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124760752) (lf 8781478932684030279718) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 121506572230797) (lf 126452897726560) (lf 121506572230797) (lf 121506572230797)) (node (lf 855786745484361882) (lf 8855464078357723643962) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14161600663) (lf 108860778807366) (lf 14161600663) (lf 14161600663)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1080958476085461032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 8855473108646722584676) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 7674566191972782178324) (lf 1859747) (lf 1859747))) (node (node (lf 1695879) (lf 810733703893778460) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 810742499382820908) (lf 7449468971) (lf 7449468971)) (node (lf 12248998395249496195084) (lf 720652915320291340) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040878251) (lf 6494001599448057430048) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214780949) (lf 954863185889493046) (lf 2214780949) (lf 2214780949)) (node (lf 93696104730989123407855654) (lf 1116991671688233012) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 891802895300214820) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859795) (lf 7674728341350577111096) (lf 1859795) (lf 1859795))) (node (node (lf 6375612447) (lf 1117024658043895920) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 1035937872303882312) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 5973385289) (lf 6272559594774731063308) (lf 5973385289) (lf 5973385289)) (lf 3326231))) (node (node (node (lf 900799099506311300) (lf 3375445) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061861) (lf 1116992771199516712) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 134701584023594) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 747678908983590932) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 85770362912779) (lf 10805715081) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 8412670155297269645356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793800333) (lf 792714907404861460) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7453250307880231714852) (lf 15906676909) (lf 15906676909))) (node (node (lf 85232590831888008332066826) (lf 981894678989979720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7010591510958326464662) (lf 8855355989767643299894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 891806193835098154) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 999917871512141912) (lf 2023655) (lf 2023655))) (node (node (lf 14966841503) (lf 7822194192156302082076) (lf 14966841503) (lf 14966841503)) (node (lf 12416589985) (lf 9150539935839179931724) (lf 12416589985) (lf 12416589985)) (node (lf 122610379350227) (lf 6051225687487578062860) (lf 122610379350227) (lf 122610379350227)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 8855274910680699322396) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8855464092651374805076) (lf 1613893) (lf 1613893)) (node (lf 995415378645057692) (lf 7453250294686092181516) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 1026937269984591912) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 134700912672800) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755045) (lf 8191183113528157863958) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 8486322028001467220020) (lf 12550856883) (lf 12550856883)) (node (lf 14027448519) (lf 972859992011636758) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317645164718) (lf 6789167522324991524902) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 15944730714125) (lf 116554675683339) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 8486421110491804434490) (lf 16711622837) (lf 16711622837)) (node (lf 9003002017000365523092) (lf 999903580008464446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523604031))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 85770363469852) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1080983765792981082) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738332016672) (lf 1071933684510949388) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 1117018059967332392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410282221763) (lf 134702523285560) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642281) (lf 6272631660065350516762) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 954862087519248530) (lf 981883680853491723) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 103916265447573) (lf 9150503893848021368884) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 882793497022201888) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 8191246172719034187814) (lf 974899) (lf 974899))) (node (node (lf 121506840682637) (lf 131950724382816) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 8486421118188385828936) (lf 12685107357) (lf 12685107357)) (node (lf 16577519767) (lf 111059802062922) (lf 16577519767) (lf 16577519767)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 918833285130780712) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736542807803314182) (lf 1080989263351119972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1603338648727339044) (lf 6125057704176870785044) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7600842271574581133446) (lf 819740903416971292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082885) (lf 882782501905924108) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723248810) (lf 7674674284960909033504) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5972959255) (lf 100064887046198) (lf 5972959255) (lf 5972959255)) (node (lf 105015777091751) (lf 1026919679543509044) (lf 105015777091751) (lf 105015777091751)) (node (lf 941365585509941392) (lf 90169081135140) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040053) (lf 936849884542795832) (lf 2040053) (lf 2040053))) (node (node (lf 4228112407) (lf 136348771008632) (lf 4228112407) (lf 4228112407)) (node (lf 12819292335) (lf 8486529204579442917448) (lf 12819292335) (lf 12819292335)) (node (lf 8120967257) (lf 7231790286609372577804) (lf 8120967257) (lf 8120967257)) (lf 3162395))) (node (node (node (lf 109960827576452) (lf 3490133) (lf 109960827576452) (lf 109960827576452)) (node (lf 89464347826477860678582308) (lf 102263037575208) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 48933703852103) (lf 134703328854084) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 7231916391796985692180) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027071633) (lf 109960223064104) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 954857687458938924) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 891794099207192596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856897103) (lf 7010555471708161441828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 102815008792731) (lf 109957605818379) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 8855392018564662329398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 882802293115224112) (lf 1744981) (lf 1744981)) (lf 8121032761)) (node (node (lf 6509830173) (lf 6715425576528734748700) (lf 6509830173) (lf 6509830173)) (node (lf 104465954111648) (lf 1080976068271931468) (lf 104465954111648) (lf 104465954111648)) (node (lf 121510733373595) (lf 7453178237092054122508) (lf 121510733373595) (lf 121510733373595)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 900805693824106524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 7969786150348663422988) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 112710479093893) (lf 3359079) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 116556688949288) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 936859236700815496) (lf 1103496268921569316) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454243913) (lf 8191210135125922136086) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3556941829) (lf 94567328907308) (lf 3556941829) (lf 3556941829)) (node (lf 12550824083) (lf 837768493180338228) (lf 12550824083) (lf 12550824083)) (node (lf 14966972619) (lf 738675010411200538) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 7010591501604692099110) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279039888305635340) (lf 1035944471588290644) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629402) (lf 9150539925943575281722) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564352151) (lf 936856483760046148) (lf 14564352151) (lf 14564352151)) (lf 1040481))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284114751620) (lf 1080949680932519964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311429) (lf 1117018059967332448) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 6789095454835348815892) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 126452293746728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 134703731245130) (lf 14698504387) (lf 14698504387)) (node (lf 108807751456828358694338600) (lf 7453250302382673575962) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1237015) (lf 1026919680415924276) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 8412670159695316156468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901283135817486237712) (lf 972865489569775648) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1666396739890462770) (lf 8781650069469870669862) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8117414157133615939732) (lf 9060728928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685058221) (lf 8412670170690432434248) (lf 12685058221) (lf 12685058221)) (node (lf 1108004269683425430) (lf 118756383457368) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3260687))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 1035926877187244072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007083520195) (lf 1117019159881777254) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307497681061) (lf 7453223277486374420500) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5435957261) (lf 954848888546885643) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 7822320301741961707564) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 972854494453497868) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974509) (lf 1071944679627227168) (lf 1974509) (lf 1974509))) (node (node (lf 5973155861) (lf 954865381221548043) (lf 5973155861) (lf 5973155861)) (node (lf 135802102669479) (lf 1080962875072053300) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080978823225868432) (lf 855775197792813094) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523817079) (lf 7969930296323065118788) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829783) (lf 954848888546983964) (lf 10805829783) (lf 10805829783)) (node (lf 12819341489) (lf 8855473093253559795784) (lf 12819341489) (lf 12819341489)) (node (lf 16711885001) (lf 7969660049559096819724) (lf 16711885001) (lf 16711885001)) (lf 3293467))) (node (node (node (lf 614411) (lf 3473755) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 1026930672914726952) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 16442785896) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 972858890352525332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 6442778631) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 94566456492076) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 999880490264281108) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 7010591500505180471332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 102815008776339) (lf 1117002667811340360) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825655861) (lf 981884782781349942) (lf 3825655861) (lf 3825655861)) (node (lf 1531270608053633044) (lf 96766150901808) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905708437720)) (node (node (lf 10805829789) (lf 8412526031313100505116) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 7305631306099873546252) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 918820094346887196) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853827) (lf 1117009264277127252) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967070879) (lf 7453340366678639755276) (lf 14967070879) (lf 14967070879))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 119855223881768) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1103512761596231716) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 936831192845123606) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 99516339626131) (lf 819754097556504628) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387139475112869908) (lf 7822320306140008218676) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16040845519) (lf 936833394015862810) (lf 16040845519) (lf 16040845519)) (node (lf 132507057660081) (lf 7674674288259443916838) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521223397517) (lf 116557561708628) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221098) (lf 1035930175722487866) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16577667271) (lf 909835985507401798) (lf 16577667271) (lf 16577667271)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 126452293746784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 8781343814799604269076) (lf 1892579) (lf 1892579))) (node (node (lf 1433739) (lf 3219847) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 6715425585324827770924) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 134706147213416) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960171) (lf 7010501426313609642016) (lf 16040960171) (lf 16040960171))) (node (node (lf 10671546515) (lf 837769595577647158) (lf 10671546515) (lf 10671546515)) (node (lf 34638441930791) (lf 981883683269722164) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 792723703497883684) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007219) (lf 936845486496284720) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 1080989262411497483) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 981894676372734024) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287332425) (lf 5682263784414951669772) (lf 53332287332425) (lf 53332287332425)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 837769590141796392) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165251) (lf 134700241846294) (lf 13893165251) (lf 13893165251)) (node (lf 1099008066820260004) (lf 8781388850795878055956) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9731940489) (lf 85768349646859) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8412634126500250615852) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 720657313366802452) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177957) (lf 8191102056431446442020) (lf 16175177957) (lf 16175177957))) (node (node (lf 1261056277933719572) (lf 1080966172666970123) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 105015642742935) (lf 900819987475267638) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 972868788104658982) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 999907975907491910) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 1035913683047612444) (lf 12819095707) (lf 12819095707)) (node (lf 12819243169) (lf 1080973870188331080) (lf 12819243169) (lf 12819243169)) (node (lf 52232909840411) (lf 6124994649384040972300) (lf 52232909840411) (lf 52232909840411)) (lf 3522845))) (node (node (node (lf 1663115) (lf 3277151) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 109959619084328) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 1103472078591655956) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805189808295) (lf 7010501420816051503126) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 125353386082344) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1026915281496997932) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 747680010642702358) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 855774096133701668) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 6862900449933387776138) (lf 954875276826345483) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639543) (lf 1026920779055136822) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 936849886690279480) (lf 117112149942421) (lf 117112149942421)) (lf 2007277)) (node (node (lf 2617548835) (lf 7822239228152575868956) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1080976069211586636) (lf 14161584323) (lf 14161584323)) (node (lf 990912328639266970) (lf 7969732107153134878732) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375405))))) (node (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 7822257242551085383708) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1117009263874277460) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 7453232280287582666764) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1117004865827602472) (lf 12550758563) (lf 12550758563)) (node (lf 119310502125705) (lf 134700510019610) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 8191102048734865047574) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 8456044555) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 7822239241346715402292) (lf 12550840499) (lf 12550840499)) (node (lf 7449731143) (lf 891795198718820374) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 8191291207615796346916) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 1117004865827602443) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 9150485882748046737466) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 891817188951375934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1810621))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 954848891365916700) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 119855223930970) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 8781559983183671934988) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385035) (lf 3285391) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 8456503336) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813212455107) (lf 1103496270263746616) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738601) (lf 7674566195271317061658) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136283269) (lf 954862086109429812) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 918833286473154612) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 792721504474628128) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506990543024) (lf 7969849215037097885734) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 88521223348365) (lf 126450683084811) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548475) (lf 1116994970625966138) (lf 1548475) (lf 1548475)) (node (lf 16577716423) (lf 1071965572093034566) (lf 16577716423) (lf 16577716423)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1116987273641295912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 9150621013826612281444) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 810733698323546123) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 819749696624312364) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104460) (lf 738667313829806092) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040681643) (lf 6789149504627947126816) (lf 16040681643) (lf 16040681643))) (node (node (lf 3825393685) (lf 981884780365135883) (lf 3825393685) (lf 3825393685)) (node (lf 105015777091763) (lf 98964503003188) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579089) (lf 936838891574001700) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 882806689014251576) (lf 1859763) (lf 1859763))) (node (node (lf 2080595991) (lf 131949851967499) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 1080973869248675912) (lf 12819325111) (lf 12819325111)) (node (lf 8120901717) (lf 6493920523659648335884) (lf 8120901717) (lf 8120901717)) (lf 3408153))) (node (node (node (lf 900799099506311300) (lf 3391829) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128485) (lf 100064014286888) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453701) (lf 134701986676784) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 6789167512429386874900) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879456905) (lf 98965106622504) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 8486457131592242069548) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130305886822541) (lf 828743704423890964) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7969759141945038684196) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590957989897477251082) (lf 981894675969933323) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361651925158) (lf 9150503894947532996662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 936842190108885034) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 1071978764487688286) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140627843104918) (lf 8412490002516081475612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222612656) (lf 954875279644983372) (lf 104466222612656) (lf 104466222612656)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 9150422815860589019164) (lf 15235080355) (lf 15235080355)) (node (lf 46734412161093) (lf 9150611997831264501844) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7969759128750899150860) (lf 1826911) (lf 1826911))) (node (node (lf 112710479126669) (lf 3457381) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 1103483074781839396) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273498697) (lf 828744801788035094) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 954857688331354156) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 9150404814656219037748) (lf 12282388643) (lf 12282388643)) (node (lf 14966989007) (lf 999881589775908886) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 6789194543922755797030) (lf 1974385) (lf 1974385))) (node (node (lf 18143888187405) (lf 116557561462868) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858475188) (lf 9150503897146556252218) (lf 136351858475188) (lf 136351858475188)) (node (lf 9003002018649834291348) (lf 104462732296254) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69826438225983))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 8855464061865049227292) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 1117012562812010586) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 125352782102568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 134702925938750) (lf 13758980291) (lf 13758980291)) (node (lf 62129453998121) (lf 6493992588950267789338) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 954862087049461892) (lf 98965106982964) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 918833288486420532) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 891800696276959264) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 936839988938145830) (lf 811091) (lf 811091))) (node (node (lf 103914386137229) (lf 136348502524000) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548469) (lf 8855355999663247949896) (lf 1548469) (lf 1548469)) (node (lf 1108007568621060294) (lf 972891877848842320) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 954862082686615592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106405347334) (lf 1117018060370149476) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134550210374361710628) (lf 6789140490831622602772) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187857) (lf 900805692213133323) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 837764095133827116) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301387) (lf 891789701160681484) (lf 121510062301387) (lf 121510062301387)) (node (lf 130857723052202) (lf 891800694129475616) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5973155863) (lf 1035927978913873974) (lf 5973155863) (lf 5973155863)) (node (lf 105015777091735) (lf 8855473082258443518004) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855378520966094717072) (lf 765703205245239334) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007269) (lf 972878681561825336) (lf 2007269) (lf 2007269))) (node (node (lf 6375596055) (lf 774704900767809564) (lf 6375596055) (lf 6375596055)) (node (lf 12819292319) (lf 8855464086054305038408) (lf 12819292319) (lf 12819292319)) (node (lf 8120901705) (lf 7305577262904345001996) (lf 8120901705) (lf 8120901705)) (lf 3195163))) (node (node (node (lf 106507) (lf 3539285) (lf 106507) (lf 106507)) (node (lf 10920940896786378440740) (lf 918844280247222312) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 134703463071814) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 7674674278363839266836) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 116557292929064) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849709) (lf 981879285223211052) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 909808497716707348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856897071) (lf 7674638258362913259556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 120407194837147) (lf 109960491696200) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 891809492369981488) (lf 48933972254741) (lf 48933972254741)) (lf 66527500640313)) (node (node (lf 53328528777233) (lf 6862999529118679597084) (lf 53328528777233) (lf 53328528777233)) (node (lf 103366442483872) (lf 1117004865827766348) (lf 103366442483872) (lf 103366442483872)) (node (lf 122610245066955) (lf 7674539165976971395084) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 9150485866255372320796) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1035944470984310868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12913288357932668928030) (lf 7231952416195958210572) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 112711552966797) (lf 3408231) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 119853210615848) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972888033719779464) (lf 1103500666968145956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454243881) (lf 7969876227838769135638) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5704687637) (lf 1080958476085461003) (lf 5704687637) (lf 5704687637)) (node (lf 6863008549520194945170) (lf 9150422829054728552500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040714443) (lf 747682209665957914) (lf 16040714443) (lf 16040714443)) (node (lf 62129454063665) (lf 7231952430489609371686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279038238836817932) (lf 1117009264881107028) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414162721943142426) (lf 954865384040333370) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967054535) (lf 972885280779075652) (lf 14967054535) (lf 14967054535)) (lf 991345))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 1116978477951549468) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182341) (lf 125352782102624) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 7305604288900155785236) (lf 1876195) (lf 1876195))) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1117024657037197352) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 134704133898320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205487591464) (lf 972862188887408666) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3691241495) (lf 1035926879402246196) (lf 3691241495) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 8855392017465150701620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461298487312) (lf 999887087334047776) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023669) (lf 7969786166841337839658) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615939724) (lf 8456503307) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058205) (lf 8855392028460266979400) (lf 12685058205) (lf 12685058205)) (node (lf 1108007568620961942) (lf 122054918340702) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3293455))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 1080962874132037672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181639) (lf 1117024657439916144) (lf 13893181639) (lf 13893181639)) (node (lf 125909316706469) (lf 7674584206371291693076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 900814489917128748) (lf 12819226795) (lf 12819226795)) (node (lf 130305886871749) (lf 76974941601804) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941733) (lf 6272640672762163413028) (lf 1941733) (lf 1941733))) (node (node (lf 5973155873) (lf 954865384912748602) (lf 5973155873) (lf 5973155873)) (node (lf 105015642841255) (lf 1116991672091082804) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 882796795557085222) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 936856481612562500) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819112095) (lf 981870486713860124) (lf 12819112095) (lf 12819112095)) (node (lf 12819341473) (lf 9150620998433449492552) (lf 12819341473) (lf 12819341473)) (node (lf 136903762026697) (lf 8191020978444014092300) (lf 136903762026697) (lf 136903762026697)) (lf 3326235))) (node (node (node (lf 1155211) (lf 3539291) (lf 1155211) (lf 1155211)) (node (lf 10994466657705893576714) (lf 1035937872303685672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745221) (lf 1103463281961631756) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941383) (lf 693636812966674454) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 9060483112) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 8486529189186280128556) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465227) (lf 81372988112916) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 7231952429390097743908) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120407194820755) (lf 1117002668079775816) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 1116992771199860790) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531272257522401300) (lf 855785093397463096) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 136905708437688)) (node (node (lf 10805813393) (lf 8855247889082935050268) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 8855473095452583051340) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867210) (lf 7674566187574735667212) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195179)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8043735265026314502172) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1026940568519573594) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610177917086) (lf 7453376395475658784780) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 7527046286980976582794) (lf 3309929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 125351037239336) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 1103483074916057126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 972859989864153110) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136283283) (lf 837768496066019380) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363446580124630417428) (lf 900818887963639860) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8781650092566125297862) (lf 972862191034892314) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507124990160) (lf 7969822193439333613606) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 121506840682651) (lf 119853210615819) (lf 121506840682651) (lf 121506840682651)) (node (lf 855787295844221082) (lf 1080966172667281466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564253847) (lf 936857583271673926) (lf 14564253847) (lf 14564253847)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 56628540153895) (lf 94564442800168) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670170696942895236) (lf 1117024657037197408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 6051252713483388846100) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 3416479) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 7822230229749414133804) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 666609719791747084) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906660555) (lf 8191093047033168429088) (lf 15906660555) (lf 15906660555))) (node (node (lf 12282159251) (lf 900819990092513334) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930775) (lf 1026919677798645812) (lf 34638441930775) (lf 34638441930775)) (node (lf 132505178595533) (lf 828752500516913188) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 972874283515314224) (lf 2023651) (lf 2023651))) (node (node (lf 2214846491) (lf 1080990363466727526) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 9150566955237920948296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526963769429) (lf 5903624713299868942348) (lf 66526963769429) (lf 66526963769429)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 31339370061863) (lf 900819985864507432) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503777987) (lf 134700510281754) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 6789149498030877360148) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805715085) (lf 1035913685262712860) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8855355984270085161004) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 738671711876317204) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 747687705076613156) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269787) (lf 102263910547514) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 9150485880549023481910) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 999890385868931110) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 8781650087062056714310) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579355) (lf 1116978477548240924) (lf 14966579355) (lf 14966579355)) (node (lf 12685090993) (lf 1117002667207360584) (lf 12685090993) (lf 12685090993)) (node (lf 1558297154224275482) (lf 6789077436038792790028) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785))) (node (node (node (lf 1155085) (lf 3293535) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 954875276826345512) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125765) (lf 1103483073708097556) (lf 119310502125765) (lf 119310502125765)) (node (lf 1108016365720846534) (lf 8191093041535610290198) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12013707411) (lf 126452897726504) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1035922480751755308) (lf 3691421747) (lf 3691421747)) (node (lf 5302214727) (lf 792716006916489238) (lf 5302214727) (lf 5302214727)) (node (lf 16175194343) (lf 8781505953182282924068) (lf 16175194343) (lf 16175194343))) (node (node (lf 8043492070650799079562) (lf 981896874993221643) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639465) (lf 1035927978309894198) (lf 3825639465) (lf 3825639465)) (node (lf 121510599237829) (lf 972878683709308984) (lf 121510599237829) (lf 121510599237829)) (lf 2007261)) (node (node (lf 2885984291) (lf 819740900531290140) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 1117004866230616140) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 738667311682322444) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p33177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1747b542a7854e1e2286dc2df20c143660ea902d80b640b286bc07101ee06240b150d58c8600b2869c6d90f11434640b8801915a2002867c6d50e4d43361d882aca19708d4864c6e30f11424602d81d5028506ce1d981b2a01b17547d642e5857a035c172427980e607241c9827902c51f4e02d81d5201909e63e98278a04b187c3fdc5630bf91f4e3fd87d29063220441847eb858e01540e490910fd64092416c78707cd0f1616381c9072640941e287eb8fd622c44164853906a214a863c7a50f9b22ec3e650c580ba07541a98142a187075406650c1840608d285fc45b0b69412623790488fef1fdc13c47b580b200fc03340af8f6a02ba817c03b00b240ba85ec03f1f4142ee01f8fcea17303bc28680cca16f03bc85ac50f0199018e00e801500c541468288086a01b050c009900c80db010403650b380e640ea858cf8907d542be1fb84a4901b203405750ad85824092855c0ef214d42a6420884f917a213a853c07b059a0332852c2f70199428e07581f88c331e3c30c50a180ba0b3c066509f839201c407c909d868640ea84dc80b05d5426607087268f731ee405750978f1e0f1284ac5830bb1424e3138f92a097412c22747af8f5e02ba11dc23b0485275e2ee89d69f5f01247d7509187260efa847c4e10a9942363138538901b2034123508b8f1e0f0a417c8a7105d1f463df87d0907b22c441e5089846e421e10282b0a10b03ec8144849906a2122828d051015d420e02282a12103081411847b18f6202ba7c9c0af0a723e4c3d7507f85a61c7a81cc203207141f63c88c4ca0f71dac1c750178f322f2a45fc05d202d09d60398274904722fc41147fb914e1fea83cc34d07d541de02c803d201941a602c9068a0eb218c41a87aca0af01dc07082a320ad1e863d08862a0e70b3c1275071902e1fd645687f4a0df02d40609040a02f0b3c80b47b78f6e02ba433c8bf10cd41b6180831ca0d70c041ca506981ce4102833c301063541960ee83d0a0c70c0c1de8394a043037c81050618a22033282fc51d0c3d413e06e904ea053016c0f09028a0670cbc11847f7815e40cc3fb505d83ca187a82dc8b10fd540ee02980af207604e2410c8c11041416606483d0a0871fdc82182e68f4f22f43d348afa0460b9a39ac735115e222282bc0450131415645e87f6901b20343f5504780aa411a829c1bf031602bc04290518f5e22ec3d2504f80ee00ec04c504d807600f40dc504b90921e8605787a10f711ece3d980aea09302bc22587b3108722c442147ef8fde220442350478402090a822c3f708a1410e45e8808a08300f4031503f80fa40f628580cc8f7f22c43df503b8f7e203645887b28f3f1e7c406502180ee069c810503985b601741a6824ea06f229c3e9503585b60daa3e7c8bd0f9d20fe45d883ea06722f43d850318a2a187a428c7d3114e21420c0c079030140be06e8062a05b03ec0a147c18f82229c3f648af918222ba815c79f0fdd40a61a7814284771fbc057879f0f6d08ce11980150475409e2468068830b01e40c25025840209020c2c1030309408e057880711761eba810c0430131407e52387911491407605a901b816e0f4280cc05d05b6405e101824e80d30164034501580ba0b6c101825095b71e4456d5013802e404601582309f0701047c1500f960a1e4c580500d81ca018a805c079030940262da81e5200f146430f50058ea2109c30385869feb3fd441050038ea2174c3bc5001841a083c3a5408f8766182c04747758e9a175c3ba4fff82c2064a409c8bf10253ff63a9830506653fee3b1874d07161de27fccfb100593fde3a6855b0ba604942c4481d918220727fac8c110213fce2ac85729fe3180c3c44fef8a8e1c8a7f6c7d910d322d44344feb8f322bc23bbc74d0eed1f2607683ee8f471e8c3e44fe9809208d2432c86510e323044384fe78e9a1dd27f2c31d1fc71f6440ac8b510293f861f58fdf85f20bc4066408f83ee023c0db4f798e723de27eec3b30f113f6e16b82888aab181c371843109d1152e2a580b90aa93f663a7865b0f06161a7ebc013005210ea7eac207040a0e8a7e9c205053e0a227e8c5a90b4604327e7c05901ce018a7e6c78703f2075c1f34fcb865203fc0944f8f88023e3a7e4cfc91b5e11bc6d04fc99f7a36c42388d9e9f8f04a401382368fcf1f9c45d88069f8b0eac1d14fc3816a02e430f482b917620aa7e0c3b10f113efe05c80c903f13ef623c846d1b493eee02f876508c53ee64228fb7914e1f027dac3a9060e0cc27d9c0bf018a00b27d8c20704121d2a2d8c7650b62017c28984629f5f0cbc0944fad8ec21dd27d5c71f0e4e0b4c7d4c51d01993e9e39f87450b653e960728fa383aa07e27d0c0e51f3f0164031406581ca0164246806490f322ec43c4f9d81f604aa3bdc74d0ef53e6e28785529f33016407380669f2f14cc7cac83f1f2722ec42c4f9185a61c327c7c07d0a2612da2dbc5b70e8216c27c6c1d903f13e0603e83fb1f013e2e286805f08fa0fe42314f8983b23e1e287861e9f0b0164286848508c53e0e02c80e9091601927c0c4cd0a1612da7bfc5650ace1d2439d83311efb08bc113802c9ef71cec7bcc3b31eef182c3c44f7584160a227b9c8b3111722fc4454f71821605fa7b7c7450e821a1433f82dd049d3db62af856100593dae10582d504ad3da6294852d17dd) (ReplayFast.packedGroup 6 0x479e3b3874aa3cb0bcc1d886e701220ac28f1c5070cce112a8f0c0cb0172094400a80669387144c4e151df860a0edc19951dd87363f6a8edc0e10139476615682b1035a0a9a8ebc3c7061a0e7252bca5723ae29643518b4aa3af1ab434f8a5294af2d4c52b86a71691475616883d0a3a718c432651d1911619328e7c5630bf104ce07e817c825b04cc009812ca39b15742c351cb8daa1e224e1c40108c5269e4e18795134d472636e8726888718ec112865c887310e400b8442a38f038c04e51c587f610ea8e1c81b063547063a38660a37f18042ae8588a37b0c1c1d151bb90ce222c325872f0ae146e62ae858ca36f08ac19b51b5886216328d9c7690b7146c63b48368a35f10ac8d6c55b0b150ff63a2865d0cb601341fe843aa357156c2c451a9875e1e228d3c305066946961d78332a34710c433051a19fea41b28cfc2831f8920964348824a33b18dc365519b8c0612c42fb4fd988563f628ccc63b0059465e30885e0a32b01c403a91810ab221cc4348572a32718ec31c802ca32315742fb50a585de42928c7c3ab0f1146360928336a31704640cb518985ea0faa8c3c2830d99461631b865ca3070a0c1ce439786020e5a8c0c5590bc545fe16b839b20c945f602a8847108640ac3d98005048545ee03a85030f5d45e603b80df019945de0098230a2eb180c2fe5173808e026a8b8c32f009208da8b7c1d901da42d27dcc05311623ee409c516d8ea61d3c11b516b8c7a1b2a8b4c7b710620efa8b3c03b0135186e30d85630bed45960ed810302f9458e37384f0a2c31c4433386f6a2bf076c0a1515d84660edc8adc233046a0c24199515988f21dbc35b51098dae44228abc17d0302042c2fb5043851a07fc821515585f6032c2a75153891e01aa8a8c71b0aa5441e883870ca1ab191486a46778ce219dc3a5514f8f0a1c7a8a6c6090f11452e1a190dea293182c04e5147880a100c3a55145876e0cc23fbc07305860e4c3fb514389c606b404d5141855210ea1f1c3e30f1144fe2868462a27b04bc30481b6a277156c2c3513990020a5289bd05b048144d61828330a1a3434414a51338042050a898c05b03c20332897c3df0f1144b60f18142a2571b643685129a052449e0098f9ea24b18dc32d50c380b6430a38ec71d0f11448e065854ca2430e4c0e48162a23f0f2c066511d85a2079485b4fa983ca3ea288dc12b026603fc19851198e1a445e31e86d0a22b17442ad9004a22718a4299511187e61122887c7010199436e0f0805b21b54436154843ea217090c005844aa1db14748764fa985be3ea2884c6370da1441e31e8684a20b1b54368510389820212712c0e91f3d387e70f866b1c494406286854ca1ff038c0d884e3013543f61fc843aa1f700ac21e50f99f6208d2000c001089143de3a68788a1eb090c879c7f110921132878c027047143be3908552a1db0b7c38650eb87220f42874c6070f11439e0138230a1cb02d41e847f98a360fe4231436d86da1fe2871c71505d5438633590b987e6112a157c6db05590aae1578785055542be2a18726a0870ae48218276a13f2164299508d87f210f2829c6db056106ae0d583ff835a1e22154c3ff07fa1d2a153c2a9054d414618d8345103a2042822c03d1f3d09e60c68278a0830ecc0db503381da1532806c03f1f3d3f3607d8fae86db416c856427981ee09e21b2c3650e860db23f7c7ef08953f1e03790508477015411d480d80aa20327d6c0d120a516c62d885b284f30b0c13c43c580aa0f12460c4fb211922f615e82ea917701d485746198a12186245ac2c7213d22c62809044915b1d347d648ab8c123f32454c0491f8d229e02f90b891470124819416380e2058a120c0550481021e037808684ef01cc13b416580e205920b4c07102d1113602b844c8897015c225408380de020a250c0750941112602b844888a3015c228444f80ae113a0b3c07102cd091602a824484930154124424380aa090a123c055048d04e60298138893f01d424f44a380ea128a042c06f0109129603a84a491431d34806489d80b64102446c8b51119221e458889c8f5f22ec3d7484d9176228a41bc8bb109920a641b8828903720dc40d4805906e20123eec8370fb91f2e41b87ca90db221c4364857910e215a3edc8870fb52266456889890ab22b442a488f915a223a44ac8c1112920d641a88aa913f20d44504883906a220a431c83510c5220644088a890fb220444f483b914e21f23f0c8a70fc1003645e800c8fcb22f441d479d917a1f92006c79d0019437e1c981c905860efa856c0552159435e0df90d6a0e701748394ff78c123fda801c76120053f6e03d8fda9f9701247e54fd380f63f4a7cdc0ed1f3512de03e84b6814301dc050409d80ee027232ec74f0cb90cd63a98334866f1d4c19b424f80ba093a12bc05d04ad094e02e825284a30174128425580ba0952144c07b05113dd603d8f748b131d442c4446380be118a0a1c05b028501ae02c806a813701dc04d409980ee026204fc077013d196e3a7865a8cc71d3c331465f8e9e197a330c74f0cc1163e3a8858e8b171d442c545878ea2161a2c6c7510b19019e02c806686671d4c19943398ea60ce2198c75306611de63a687789ee301e47b8417f80f205fa0bec07902f9060e03c8182a1bb1d7c7f34fb58ea63ed27ccc03f1f31019602080649ed7)) (q (ReplayFast.packedGroup 6 0x35c479a80c3118a338e671929b253b339c0a58cd8a537016c02c81511ecf05146804ce380b6016467c8cdd028e34a2462c01b001e04ac1db812e818717546878d710ba63d9c02c88c519ee016c02c8cd900ba338406180c1003600741ef83b1074e0ecc1e98ce5051205f4674826119c6336c1a187ea918b0ebc1d988c4a52f09243e0813891bf24dc94988de9fe3342c0a28cf09ecf006c007832d025d35c606280c10c3e16643a687771ae20314059854d1b1a3fc26b8c38d1ae24a5a687c5d31a1d3d7e1968f5d876604a279ac0c101663cce1d981f89b1b031405985531a6f1b7c2a64d0f8ec21ddc3b0805f00b616e43a2805d0d0a363400d800f071a04bc02d80591a1e3cd469b4d8d9e66017c02c83db0716368c6db8d8d0cd6253a79ac14519e9363602d80591a1e0d0c6c64f3380ba01646af4f2d9eba3ccc79686671e693d767b38f5d0cd23d7a7b3c66b0cda3d9a94cc2591ae94a5e476805f00ba016400f800f1b3e36c46ad846b0cd636542e988ff250e10fa945c11719ed35c602f805d00b2003c00e928b046e08c49438d9f1b62356c335826112e635c435782f5137d4a5626e87889a7b098469e5293876e3dda693cd2504c2349a948c6050f114a3e91e906ca51b003c00e82f504614a2e02c928b1a8e017402c825d1ab54a2e02c8db0a513017402d830506d54a1e02f805d0f3b18d434242458bda12da110c1fd1082211c3ce902b10fa088412283770d694a167cf9283802a093a940c6c70d9219fa93fc2bb047549f63a287490429431e1d5839e81ef03540e5818d0bba440c86380f6a4f718140dd527987e611a4224527783fa496e1648242807700ec92d50278082409a93acfb308c549ce28d8462a4e318f433f44d989b249be1fd84b681ef03dc0c681648be317c4805526da002093a935c3ad1eed49a62ee8168a12f07441659096a4cf071c07c8138a4cb0f6c1f0839ca4c710243a5526181fe00541848128a4bf0b04124525d809610f422085830931496e06e8066a3af10dc0248660944303f48054927874e475a469c8d30222045c51048d393ea044c59a48c5924e231408b88d2924f044c0888926a4b30e9c3c452578ab649563b4874aa4a700f403452518e561cb4920524f83ae47b2926c21d063e205c40c888f10da19343978572a49706dc0da80430139492625884f0a48f18d432d51c58cba196c02691c4a4771da42d751d98616047c19b51c387721b9c04b82b0a267107c217802ca22f011c05050bf80fa01ec88b4f4186f63ca611f8f229dc7470c4494ed780ee01ec372822b05653abe1d783309cf723344d9815912b538be10d86529a8317543bd499d8ebe1dda4c7cf411d2a0d04794498b85f60fba4afc1f907d1256e3b0877692af1b743c449538c1613ba4a6c6d10da61b5438649458dfe1c8249ac64d1257223c40b491f876201dc03d82f5246d246617f81110639245617f831c92231d9485f490b8f3223ea484c3d107d505660ac89b3119b1e643c889b882b3273405e80b100fa004403d80230e9a0e347cf824f119a0ecc89e83e507b624ac0ac891f11d22424118890b1222086c8848934922301ec488490987ca0ecc03d894523b105661c683b3227a0f6c1f280b100223e7c3a6837102b218243c48909128a24543ca8918928b004401191330dca08da484c01100460a2c118894d0f2a257c484807b1289253603d895b11f6251610c89119d5e24441c98d4092233b8c73d83431dad243e351864c82b344f40f480770042004403d802300f204bc0dc87830c0a0ac4118815911e6262c4888117043238bc72683431ca1056617f815912ae490c4ad415985fe02c40088f9f121e20644a287a3131e045c0ac490fa0da0c6c08b88f10432243a4a2c945022e1e544ce4945816200447cf88190f46056249ec5c11fe524ae4a6879512a52336466891d8ba622b246bc07d00f2180491d48cd871a0dc44649249127a233448e894506020c7440c87a3248e2532464c8c90226044449548c99192045c46b5249804200441c68129017a008c12780b11f3e273405d8ce119b20d0c1e88ce882b30564674834319c1491e1b885c103da0572922c1ed19b9490e2ac85c1022e49062b9923f863a48f640d886ea27b01dc010801100f244f40d94eaf80ee01ec03c8de51d5a0a3c757523b8aba17f291cc32f071d44ce1d9807700f601e415582b307ca1e0c0db49cd817644ca4d9c9b30f2a273291bc6e1056148d610d91d2a467008c11a49ad8f321e5c4d651a98ea646a2918c431047148be2a984eea45b01f403c87fa9bdf063c0c48deea4571e1c1f74df9831a37e2914c2d504160942913c2cf24454896023809c94ff2a3453f841114e1084610882130e95488e1018250a44313fc1fb84512152129290fc0ef0aa1487628183f70cda114290dc66d089d486630191cea42f0d640a14e9383ae075474952158c42185a909c1dd073605f2908c0eb241f075c066520d8afe1762905c0eb241307640665207859a0bec902c6d50d95480e166829b2403081414451ff9aea09ac12f8d60a3fb1e443cb8c52a3f71e5c3c88bdca3f3114c01651f580b647d28fbc4bd097637328fac05f0b6d47ce07680df1ba547c625e8084a3df01240974163838e03e40b151ed80f60b5c06651eb8db21b328f4c04d005909d60ff829104e9) (ReplayFast.packedGroup 6 0x14400d800f07e611ac67b8d1119de073c69c8d6103e21c6c6ba92af057616043c4832d035e04a466b81a100de00d47d68d2083e3017c02e80590d06366c02882c90cda26944618451108607c43d952e58bb24b8e303855b0b194b863d08d7980be01646bc52db8f424b6a96fc05f00b24b766968d3308ce34ba96dc05f00b24aae7af92ab1b213d7e7af8d9908ce36c2955cd9f08ea36926bccd791af506be95581aea5b3017c02e87650d094b5e02d80591a0a4b562338d0a9ebf11bc7af52d380b2006c00787530ea204bc62d52d19a0a4b362358d10a58f3dec305858ca51716042ec50ef8eca16e2043c293010d33d636e924699df4b1c95447a1a5861e8402c8465003e003c21d8583018a02cc945854d19e122c61d783368f434b0c23290ef0f4223f467a84651161336e42784a09163016425c85052462030402e8051003633c4670854f09ba13342708cef07ee33dc33588b11082213c24f85db0bba336c966817f255206ea3d0ccf500b211bc67b45378f4214da67ac05f00b233b4961846519e94b3e02f805b0e8a1cfc2dc4cf58b0633d2966c0c10036402c1d6817ea59721bc40d8322a5931d243a185b8a58f030405981a903f14b1623884771b214b0e96188fca573017c02c92b8a587183c8fa52ab8036003c1da92aaa583080411d52bf843e4af619192bb9256194a823c2c1208d153e06280b309be4a8c2a752b99f9236d402f80591f9211b46d852b59b4a11a46cc4447857607f41498446835f02cc00781ae888f3f1c04384470f52416c12152b19a263682956c25924fd4aae1dc8128a463007c00787510e9e10fa877c583255e160c7ae4cd39b5212fc6694f5d803e003c21f86e3087533d600f800f19e935e66c1846b1af1344e6cb846b1b6933d621f843b0dc64aba47ec8fd018626bc4dac791136923f602c852f0186172c47e8cf119ea33cc23280c50166153425c80590bb2181c8da855b0b1a1334677805900ba338402f8ced19ee1a1c33589bb138123f62e580c30a5e23f402c805f18de11946cf8d8d1b4217644e2c5810036003c3c491a91eb923f62e588fc920b205c3fa826e91fb23f429789c5120923fe374805f00ba199c34189c10d6223fa4e2c465018601644e290950bb2160468992aa9ebf11ac6ca4d139b1a344a6cdcdb908d6366a689c7510036003c7af8788938b119406280b300b2006c007801d1b5e31c46a48db50a9a363419791ef08d604a43038d970f120ee4918490580b2360c23280591afe01746a980c3003e003c235866b1af2160c21f92a71a2523f623280c3018a02cc02e8059255a154c6c690ef0e3623f46b089c51ae923f610b846508e211ac95a825d2562241435288fd256f18d432e52b580ba01646ae90951aad43be23292ad1b1a0314059854d00be017402c868321de4ad46a98d83256319ac95852b588ca030c95a85d90ea2160489749bb8d321a944dd52b580b20f7c95a878918ea11c463852b58c0e4aba959c7450e7e16d2877c465255a363406280b321dd4a6694c8d60a563097447f52af8036003c097812b25271d4c94949c584b22712956c52f00b24ab42e58daea55b0164297846501864254955cd9508d636c24e4c79513914a562a68d8d1e6a4a52954cf350f114a861e987888d0f0fdc27f80c50182199430f85db25421142341c6870e7e1a0a752c607235537d60e08dba938b1e6448241af835e0262297c05f00b227142978d7a9bd737ac752818d1be937ae0c781891bd546d62ad860723694a9e3b292868c5712c4365452f80be271402c805d1ab2016c68385230a5e0304059862b1a5e07e41ed8d87039a0d0c16388b51a3606740cd8ccf19da01bc07a903aa54b1b9c04b84f2938b14b406189c508de11b423280c300b236d42ec80c300b211bc2368db508ce36642bf84652546343c84a8cf718ea1e2479a814519c54a8e00f800f0dbe1b7421e52a1a152127a94fc3f7093d344e3cc89c0998b330c66e8cbf0316336a661ccc3198a06346894cc3831e062466149c58f322712946c05f00b235ec2378d82a517017c02c8cf708de33b2687c05f00b60164688846f1a0d338e02f80591a7211bc69749838dba196a4a7c3b105ea0fba4a0c6032351246e676846719d523b602d805919c5030e45688e70baa030a473c76307161dda061c8ad0186016400d800f11da25cc4ad928d08de246c47385d3025e4a2c477491b80b64a3402c846f1a22119c6cc805d1ac21dcc00f800f003a246c9438237087e35342c1825919ee35d40a283e51a71246e02c928d08de01746b085210036003c687891b0a4e14b44a7823f0ba604bc9458940929f016c02c8d1100ba35844df894f13061b7c1a1872707b2363a946c77300be017402c800f003a35646d2929f0d5e1a7412e82611a8a35bc11b928d250e26fa94fc05900be006c00788e70ba604bc477811719d925ce1c6895a91db22b4476893e92e31b943c448ed80ba016400d800f0ec2174c3bb8961071a2484097811719c224844768059001e007411f8973250e25c411b821d19bd4a2608b85769ae31d8c1c49288926f1d846b8491b923608fc49b529b84b235ca771cee323a5030e3b080c28e6b0bfc10e863123a61d7439a4d7180be016c2ad85b49a1f252411f89a48187030c7f348c599f2053c69440c380b601642ea8d0f0ba6))) (q (q (ReplayFast.packedGroup 6 0x1bc03988e10142065402286271dd13d760b985fa93571e143c181730bf21d241d149a380e201cc1cb498d8a3a261e16c80cc930b26ac3ca89c693030e6c1f5496d92621e6c4864913843e0a5a486c8eb0f0601d403780730db61b5c48989a3043e0a5c3ff87fd100620544388857099210342088415131a25b42c3858d121a043c4d88383064525b603880750aae15742f1899e921f080c127490d934625b420a85d7131923ae36b88eb13021b7c4de879b134523ae47586d90daa2612475c8eb0db62432475c06f00e6087c14b87ff102a23ac39886310636269c3cb8371133a261a475c07300de087c14b87ff111a2054487864d0d161a7c4d389870ebe1ddc1b8831b05fe239c47549878db2261a486c6d9121924e61868366921f0874487493192621b543cd89389e6b17442c34ea987520e726fcc691246937c616782549b47009c00982369b370d241294d8d8406094a6bcc6370dae19726b7c30707520e7a226c3f3089935b6071809e85cb0a341724d318a3a4172696c20124bd34ae0248130934b26946fc8ea89a27055466c4a6f8d4229ba687c7670c6a19fa684cd090d261ab453b4d0994f61a5c5eb4cef9b623ef46da4ced9a723444671c14519ed33065378bd10d5a29d2537c6af0d562ab24e7c415082629ba2f8c10b0be1270606e9166937f081411a49bb8aba17e2099c1df02652656320802c893f0fd425d849e91db0f441d383a291bf00e423a8649082d236e28a85f30c3d232e36c8643095e1b2a3d0c7a11196278c10e89e69197086410d89f48f43273c4ed821f13a11a1e3b2867e8a9f080c12b452385060ab2273c2cf04a106be15e80db0e2e3e4a0d0c04701310316336925a816702cc0079149013101460d78051018a016c02c8d0d08e23442062c05b00b2014423280c518ba33e43d084e6818b07a42a78051035e06840878465018a02cc02d8059003e003c3438cc1031e232c2a692d71a1610ec291857f0375232e0d0805100b601643438cc1031e07a42a781af021e119446185231a16363446584dd25a1232e02c805b18ba1e22461c60b03751a1e02c805100b606bc273805900b6119446192d08a9f01440d7805b00b24b3479a805b00b201440d781a108ca03140598cf91a0a153c685854d118612e42668cc11a1200c427f83f70a4a1e9441b84a08a9f014468744e79a1e342a223c7510e9a1762060c6070b19014602888ed034206bc0a280c0826f1cec39b85b88183043c23280c5018202cc09b85d90ab61634304860703f2153496f413788ca031405980590e9a174c0618f5f0c1e14846c6854d259e4b6446f40f58ab215c2028c05108ca48c447688db035e068406280b300ba016409b84e7132a174c07a84471a4a34cc33589c1137610c42a644478afe1194918805d00b21e846ad866b13821aac4df92a3255103d623280f500b21994343854f088e34cc6d484ff07ee017402c8d5b07b611446c48845039a0d0c7db81388d0f11944ca857f24620304059805d00b2007c00d800f0f121a1c21e92870ece0f4c1f083b3074e3494695809b02fa0d0c66188ca8d0f119491889950afe1e242bc805f00b6016425c87650b723cd469984cd0d0e34c24cad231003e003c21f843b1eba4a9c46fc05d00b2139c46f866b1ab61e8469248df932a045c08988de89cf01646d887a11a7104de0a281a080a306840a2805080ff07f49564051835e11bc23288ed00a2338c91880c10166016400f800f03f23cd403f843b087a15fc3c486e5013a335a03fd23100b2182c3c484e719ad01460d788ed0342236c018807f19da15fc2329231003e003c00e8ce31e6a0f943c48cef087a12e437390cb01aa11bc02e805900a235846ba81371a9933be06a846f00ba016402886591ac236b46ba8d4d097a04da676c465088e23b403f857f246233ba223c01f001e135c36b843c826f07f415d8259010e111c3d48137226d01fe23292311eba007c03f8ced001e10ec26a8cefa552338a676c465003e003c21d8521018202cc676860b03f2338a676c01f001e10ec7ae84ee99d71bfc34149c58be605fa4d4c2310cc126960c781891be123b60d0814911d923fe3a2868491db01640d788ed1a2523f63a0874906dd23b60d78465034201640a28d352572016463888fc91b735e402c81a118d2043c476846511b623f606280b32529236e9468d7c91870314059908e8f43031406080b31b1a07e42a6860b255114be30184ee8a4714bc46d41af80b2017c02d8d07034235ec29181ae8a5f189c2974525831e1492006c07304020032292c0d10109148e02f805900b6341c07a8c6f08ca031405987a11e6a148c6cf854d1b1a3dda291c05900be016c68383db1b0e073402e8d5907ca35bc15d83430f42036c291903b116a01bc68d819d199d148e79a805900be31bc06280c109f6148c27b85251b4636744d4861f0bce472a3d0c0c1016607e2196c76906dd03de30491aa806f00dc07b41f18e8a16320d7c1451a5d068623280c50166017c02c88fd25861e8496d854d1b1a4b8496981a119da271495741a1a5a611946c680c50166154c2a6805d00b6016428281a119d6355c6828d9919de073c69681af1ada1c6c9578d9b0ba623fa0d7c66b04c20aec06b917d08a2001c005927e8343119428292d3018a02cc2a684b91b1a154c02e805b00b2) (ReplayFast.packedGroup 6 0x4936351924ca72b174c7f353938ba646aa9c8c38d0eed4e3e02490f0a60f4c1c56253898c164e229c6c76307121dda9c5c40d0ca14e2636f90f6a70f08fc797538581ca06ea9c1c23f0cdd151600a8027025d14f629e8544a3771a3c8e9484b8ba6437223dd1bb109611ea9c0c2a908794dfe20a80f52492194a9becc270f223092803c5b3200e16d29bdc40d1305490617f855924814de617f8117081e48fa9bbc043025d4dd617f837524854dce16e926ca6e3196c0268230a6df172c5dc536d819215329b4d36905294dae2b28f7ca6d309cc40153678aca114c20553658aca1d2a2efc8710bbd4d8e090822f066d4c5e17f8219262d1ad643e86b4a6c3080c342535f8c6a4d4a9aecc2526b71e449acc799184d4d5e08b893c9fc30eb47f0534d8eca4d329aac6350cbd4d4e22d8686a6a31b7495b534f8dba198a9a6c45b0d093f860b6819f1fc14d2e42a886aa6930054015843aa3cf1d3c31a91e6a68f2fc42078bcaa68b17042e28bc88b9330242e48bbaa6871734604522f80ee01f405880bf245d248602889209ecb3d8c76986271ec94d0699c839c96ff1d543ac875716fd4cfe16680e105f54cf61cf83a100f64ce299dc07900f60e8299cc313062a00b299bc07900ee06e299ac0cb01720bea4abc74f12ad4cce05d861ea66307dc1f552158dc64852997c74f0dc649aa0c9c1ed0325463e370918ea5cf087c9734c25984a1e54617532d8052005c094532b8ece19043a553298086038404c438186ee0e0453153278ea21b7c3039258a64b1d1c1ce4fe585fe04441ba8fe5032d4c8e3b2874aa64318042ae804d00921632204c6dd08114c7e1e5839ca63b0864546531b911e37e298cc6e10e3d4c5e1b9831aa62b2f7c3ca8bc89c973b5c7255313882a46ea988c08103314c3e08985729c1b039c706530d922a48f42bb523fa47e15da985c87d108d4c263cc8c36a1ff0dc487f886ea55b4ab44485307843a2922982c691260708fc76f51998cc6197421a919892c301444b0530185fe0c6a83fd07f0e4d4a9e77492a68f9721bc3e5815ca5ff1e645a352fd8a861c7a97dc5630b5d4be6374871ea5ef086454f52f58dd21c8a979c3710eed4bc602280a0a5df1dac77d52ed85fe0ddc18d5263880e498a975c3731ee94ba6582879515e54b9e10e8a3ea5c31d3492c44098056005c20452df8102132276bc7991dad44de1709136a5b72f9c3ca8be09dd31e6477452d990360c8296bcbef0f2a2ffa969c51701994b46627879518694b3e5a68795167d4b361d389a9861a0f1c1cf440988120fec4d452c3808a026a95cc8911126206c43683210e6615d2957c0e301354ab643685769df73bec954c7950f323072953ca370f2a28aa725cb570f2a2d1271ece3d1c96062c6ed51438a16450a952c21d23a54a8e2488041093146261d89188a52b1ac434c8aa89837306c3c987911831306e60d879718394a3694687930f2a3012946cc1b0f36302293fd27f251a1e4c3c88c3ea51b49fc6208797188549fe3ca879b0f32315a5aacb55168649a63c98b4696ab1e543cd8b54a4bf00a400b812ea4b7005c11b45458a8a033292bc565005949264368890a46b10241fd865aa463084c102865ca4371d1439f85aea42b10a4923521183b6040c0bf519d916646164098867063a1ccc2b9516781da154a8b0c63522bf1d7c33f5149805a0c547e4c5670e9533be7e48cee90cb15648c088650ae1450e28b87229feb0e5c7fa9066a26f14843915103809a13ca87fc81b1229438e21a90af845a1982847c1d3019941767a087930f2e2d5a7decba30f222e827dccc370f2630ca7d6c74d1f813e4e17982b49eeb4b2c2bb4f5d871e0fa27a0cb550f222d4a77dcc070f223022774c79114593b965a28ed78f222d1a75ac68b1dc51fde0e487f69d6303940354ead8d363d02754c0db21c5389e27d92149c3b073c7dc4e118a0e4582291c6db0a45021e0198086801b01540064e0d859e4a126f6c1cb24d137a630192489b371d4492b49c78a0e486a4dec0d5220526ae168921093431b7c85748c181b2230245ec0d7117925b627f88ba8c33074430c495d8c0a3d7249bc20d1b35127e27b849e91b7077c46d452580621492498c60b2549245e34591d2921b040c8af48eb8dba4612470c0df2285200e1838ea88ffb1b5c8ce45f183be17c23c5c5d3126d1b061da8ed68d7b010c87f45e185aa3dd20cac93100e201d4037807312da1b5436d86d7122e26f410f82970ffa20844d1895d0d8206547068ded0d7a0e6c713878b1c39065636086d512da1b5c4de893111d601bc03a80730db6245c10f82970ffa20844d1895d10e212e403888031d6a3b940ca80450c1e02842f081731341200e36086d512da1b5c4de893100de01d403986db122e087c14b87fd1042268c4ae80710d7a0a1c4708f051d620e6c77d878b8f16271a360c6d512da1b5c4de893111d601bc03a80730db6245c10f82971006215c26387fd10e201c436089ab1bd2243430785f30bc22682486c06f00e63844312890c93571b0436a896d0dae26f4498806f00ea01cc36d8917043e0a5c3fe882113462574438878500e2065430785e1134217cc7568fd511c3011411c419580ea01bc4758073122e0a5c4018857098e1ff441089a312ba1f6c43884b900e224340ca89ab134218942f0419580e2)) (q (ReplayFast.packedGroup 6 0x11843828686a8e31d043a1810ca8df18e4212865aa86f50dc3314cff828a33faa36c7470e7e0da2a35c6790e9551a62ac8574a8cf142c2a654658ece1a12a31c1d320155186025812ea8bf075c0d9545d805a05c499e54598aca102aa20d36d0c3d4d963b49364a83708bca0d4be18b9a2f827e4c04904613d9e6948f6719cd3cde212855f0b193bc637f86cc9dcf1d947e44e1580f201ec1d14e0f80fa51026fec1e5073d0a466fe8f371c2a0a447784dfd9bfa0a341498e0e9bfb37f41478ee6a8af4fec92a54538d621a6455a52558ac64952a23c2cd05a61b32a22c6370dba4adc37f943fa4061b32a19d1c50ff950a61668288a8070104034536d816a4db2808c6370cba510ca0149458dba25124dec04d202210ea4bac6dd0cb9003e1d986dd0e9e453400740b3806a26f2007c3b30dba1d3c3c488eb076602cc36e86050c16511c0fb81f5035242f42ec800f123e0bd4158943328b225d430f80cd00b6017ca149454a867032c16c943292eb0bd448f827d28b225d4066400f801e514a9dfd3bf168950d6a2a8d7ea6e31e44a1f53638e8e081c9b8400fa88e07dc30586dd286a0ecca2381a9033e515ca2d88eb1faa07d40fb860b0c0a08c431b93630022003ca22828528b20332a2dc3070665516636e870122861ff2a2bd2cd07b635bc1c754458dba0f741d08d6f2889515667981471a19511e30588eb07661b743a7944704560bd44a783eb0c6e0e3c1a8834707fa1d2aa23d44728a7182ca25d44b11d551463cc8385154d513e3ca8b77289b0de4552544b8dba18dc8e29424a89307748055177804e45daa23c8eb0766511c11582f5129e0fac1e3838ea88f4d1430288eb076602cc2ec9447045e01a4a2491090ffa1c04a25832f07d20fbc1e58d3105f247d4853544b860e0ecc0d9833302da05c41c381432879512631b860b0dba4712a23c6370c16181447586dd26c651168409443809a196aa20c3fb005950fe1c1838514b54ee61c293b8a87b50f46795431951608fc60154278df220d441953638c6e1b7436686d10e02102425b43ff85ea0ad2059c3b301661b743a7914c81674d8ca1383b30dba1d3ca1883ff045601141d986dd0e9e1e241d980770c1602cc04e80b7016a02e407093c507d60e1c1e85431a8621b74a1383b30c1606c419b87490e861d1c18583050cc21764023843b07f244b29b1d42707661b743a7830724b24e8c9b181b1034a0cdc1998d6f04560f648e38726a87b3434a1dc1451a6950e61c7894ea84f1d3c36e83b3229a1b74a1394310c164d3c0239437887618e432e53458b921e449a254278dba50c4302860b284e0234a1ac2f526dd50ce2a69318a84f011436e82310c76509aa18c3b312ad50be20384b6a84f420c02282310056509c368536b8e9e508c3a7940b26d5506e1db941aa85b0b6c128542b8a32118aa14c5bb0b6d509e04e80b9096d509631b86dd0ffa1b441029406a8470c1492a416f82de17e2a10c79514e5507e53d8a930b7a2a92a0dcf7d2802506aa0ec76727f61d2aa0dc11d066550665ec869b14f9505e1fc9400a82b1b74a0387fc9ad735ac69f5413843209b2a08c21920cd503e1b581070e9550362378d7a8b3316442cc8fb0a8171da47e454098cba1d1c19854078da21c0c1445405823a00b2a01c6370da2420432e540186120c2c01653fb861e4fea9ffc0c908c54fce2d085950e952b5656a93449ad74fcc6b553fd8a2215329fdc31100594fe6287854ca6df4dbc39353f785ba09429b7c54d0a221c82395cf391ea60e4c75b45718e5615c29a2d34526de301a9fad1d9066e0c2401653f384b2354a9f6c125067105ae0b581b297bf1da42b383110e9517265ef93ed0b914fc6698861f03c60cb24a9c09712a54fbe91d87690e920d9a5efcbdf183a16f462153ed8b8616fc5e5497592ea01443c88978a3ff47fc13582631aa14fae07f81010e954fa636d8788a50f4a1c6b553e79a1229e45ea869b17b54f9618082ff16b13dde1dc86db1eed1fde10087f6a65f2a9411f8c3aa50f09846a9401f8db64f9400f874f050618dc36d86d10d9a145c9f1932f0e8601f487191c3095e4e8c99c92871f214f963a7860524b1007e14186370db61b44366851700fa1d3c25b801f05060ee436d93e3223e0e840b680cd05da0ac40d28788a23f0f2488f532f80fa0ee47e2839d02da05cc1e480cd003e4cbc25b53e38772023417982b095ab171c2e78ad4a7c31d9434053dfa5760c6a9eec37d162144b62da912d0b5d4f6e0b985fca7b3087c10e8a46a7af1a94353869f14f125d60288974a7ab22cc3b853d38ece1a029e6c415279928f610e8a3ca7a32f7c3c98bdaa79f0e341f453cd88262ec29e4c41327914f2e20893c98d5238ba1c0c38106fa2c2a9e3c5b908b617629e2cfdf07dd4f0e22f867e915f1c5c45753c1871e0f9a9dfc37f15494ef63b2874b132b18fc4ca53bb8b8e3bea9dcc37d14c14ede3538aa6a76b10842c653b38ab646ac2c685d12763013421e93af805608d29c5c88d102a0c8c18d810f0e624e2c2c653ad8ba246aa9d5c6a714910a561708294a753116c24853a78dbe13ca83ad0750a654e9634686a715414e8e36f926aa74348f42ba45df8bbe2042983c21f260d4e7e20a8413175d4e7610f821b14a14e6e057883b0c254e6622d8682a72f0bfc1ba81170639) (q (ReplayFast.packedGroup 6 0x34c0ce908318be099463240d398ce0af43a9874f0ea21d3459c8c0f1526087463182330516061c3bf87810efa06e462c82b102be034c13980831fea1e943d5882b0f3e0f043c982e8976b42f464d49d9976a276260ad02f18c1302e1418926976b1d343a985c7022e044c4fc4b518e9a49fa270c4e122e52d2e5158119180d26463be871f20fe264439b873b1f56033428d85ae952303243be850f1f5529c63a687530b82045c5a24a258b9a300a4ecc74d0ea21d4c59c811114492666512811713f1264639b873b00b6017c2da48ef8b7623bc2e38990932f294408c89d8932326442dd88ef0e9a1d4c08b8a589327152439349918b7623bc3a7874d0ea6264c34886a70d52265c4cc8991022e295a4c8c7370e72116c33f873b0b5e14742da81e30efa1c1ca8d899093331d343a9811716a1265e3a68753022e2c824c9c5bb11de1d3c3a687531326045c5a549938b76171c477499180b6043c3bf87810ea21d4c0669337119123be3a787390e6e1d343a8877d0e7623bc4cb8993181e264434d86b10d5a302c5da95192a3a30324cbc7390e6e1d343a8877d0e761a4435386a90d4630544cb89991772547c60c48ef8e9e1ce439b874d0ea21df439d88ef151a23c4549869f0d4a1a345488a71151e547e22d951d8b6a19fc2d781e30a3a1c1c066951b8a921c9c0738498aa331d3c3a88bb508b6302a811c0db2045545e3b3836eaa2b16e42d985d124e5544e36d95118c7a1b32a87c283050e08d29c1c75d2705543632d865d064a0134113874b055215ac0165413a99637c43905071a0e2504aa85c75107724532a84d3eb005943ee00a90faaa0f0d5c127550580860282a81c3090661540607281f8a8eb51d40164f938a3a3e4a4aec4b112b937f60ef8dfca9ff158ca175299a53235329a0c62703e500760158023003a00541d69340a9fb1d443008788a9f71e0c3c382b0a38f01148e354f98096161a778c63d1de13cee37186629e6b18242c64f138ab63cd2775c6ff22d53b6603d82d92909391e0c781891bcd390e16d824e9c8316ec3b7877b150d0996139815f07260e845ca425f84ca390412f8f3b04b23c8a720ce4104ce09747874e419dd6098476d426584ca09ac13482631db1099612f825b04ca3c4a6b5d1ff1ad5097e7798edf04be3be2719ce331b9d2c2e5858dc29c77005c0334e379baa38ec0c58e469c67390c0c58e36961738cc0c58e408fdf37346e18dcf0a0e07f41f984690fdd1a4e3498b0a98a3063c0c68eaa9897080413c4b0b98962ab455b868b15652b265568a59043e291a554c21904362d2a349cc5129f22aac3498aa8957b2af4585821915912af610e821b157953e6346869f1561314634d86a70d5a3112625cc5118961a5c6234c518d221a8c62854f78d52312aa7ac3af065e0fba686cd0d029a052c6bf4d0d9a02055c68654f3a2ee04a2a78c25504a20d5480054efa7d604a2108c2110511455e0ee839b22ad53b628a926ea9d708447ed54e99a36347c2388d20a9cf004ca73439586060e5294ec1df02f905460a8929c99ff33fc6725023857e408c75454e7805210f2a72c02b00520c5c1544ddf828a052c6e44ddd9bba0cf46ef515381d2454a50cc03f046e08c4372865a9427286450a86111425538e0f18f86a9c3082c16a824ea9bf03ec8378142a9bb243ca6dc03f29b302dc7cf54d7807a04baa6acc31181616fc62354d3846643041828387075e0124199489f8cd249dc3f8889f0d6508863358221089553468be844b299f001c005823aa22711b488954998dae526237ec5090df9433637090cca99b12c48ba54cb85ba0952a64c1191229531e27b8534a98b0ea419b54c3822615daa60c63f08be1a128efc12523bd1f2e3e58576a97f145425b54bd8e921d0c2d954bb824a46fa575caeb0b822bcaa5cc5cd0b8e2b8aa5bc6d921ed512e32d9407099a512aa5ac63d0d0152ce8a187010d9552c63c38588a9570ebca5554af8ace16d2a56c3871ff952ae1c39134a953013470754a780b64cf4081802ca94b1b64935503d83a601e4076903ca947400412948df8976237a93cc50524f1528627c9278a16b03a402c81e52169527e03d82d50199527627f83f70891084e14482130d950f5e1eb8788a937073c09c54998c6e1b324ddc60113753ad610e8eb4a92f18f48c351f58e861d042fc8787073d3f761d6839e9d0f20c443f4d718c123f724e4c42b130526d619f833d1d0d26be3b0896b92d6272447b496b8f3223da497c1451a7123de49788f6929317548fa492f936a26bc4978051114225aa497c949136a26bc6b8892ea92b1b8417a8720a3070eac8c1492f86fe24ba4a4c3791291524e0f88660a923461c1419324a30f1b6c8c3548f8dba10ac923545b8cf64fda754c2bf1d513bc636a8ef0a7b718149ed50e38dce438a8d1c6e32345148e1d58522810f034c0434de98db237a2221c6e5088547361d4945aa19718048e644ed87c2432a110c269044113ae276878309d51fbe33687ef0189523617982ed0199522e0258fd70255194e4458652a9130ed43c45487809610eaa42c0ed20c1520e7ff8fe320d93fb62ac81130ae63fb47ff4f9385a6482a046c08d1f25520636685e10d1151fe03b807d09e151f603c807d0bf951ee09f85b528f350ac2d95477827e0daaa3ad3fb28150d461a8874aa8e7) (ReplayFast.packedGroup 6 0x18b444288130f2a299c4f08a952992296a4bdca61151629a45538997077a33a24b7c1ed0f2a27822ccc61f245a0332195c7611fce1ddc36a874d06560f7c39087030dfe1644a78432b81ea1d847f3877722a60f7c36a872101ea1d847f38777123a1d343fd832b0b320e9c1d882330c6e512a49bcce519ee098467045a7923a1b542d347fba5321fec69e45a78f0e169a3fdd29904ce09746a845e58daa511c381872081eb03d4456416791ce543c7ef40f58daa03d489281670e3e1bfc380872720fe25e43a687610ba616443bb87fb266634c490594f10bca2f145e188e723120e345ae8ad714e608cc9ce93048bcb1e542f247fb82ce1fec4b7879512f51fee30e86d50e4e1c7c38089791fbd03d636a871f0e0241fc39389790e9a361c07a81df0ba6033485280e111b6187c297876128fd169e8d483b3025903d64bc86d50e3e1c0483f87271b0e482c2dd85a70ba61d843bb86d50e3e34c420681670dfe1c9c3a685e50f2a2f145d98bbd23120e3489780f515ae4c3c8088a7310d64c6c5e145e597962eec5e088e7071a2d849ba8b228b4f1b5438f85a70ff505467b3815119ba051c67c45a79b0e1b5438f87010e4e25e43a6857f0c06179421c87610c3a35e431b87770e965434852936282cf1b543938d2f1a361b5438f86ff0b4e059c6ce81e51aca338c2378d890e4e41fc7ab8d2f03be34742e989371ab619ac163834324ce1f0c3e2902b109234b41248d6700161b1c22884ff1b51367636a871f0dfe169c0b38d6519c611bc3938f571a5e361c380907f12f21d342e980cd214a24dc0708d5b0cd61d843bb8d9d0c3e01342ed8d79244210e42588da89acb35942d381671ebe11bc6854f5f9a22359636a87270b4e059c2cd8f5699c725e436a871f0e4e169c0b38f571a5e361c6718d8f05f23ea2671c9790daa1c7c380907f0e4e169c0b38f571a5e361c9058d3919c6052c6c14ce38daa1c9c38f86ff0b4e059c7ab877312f21c0483f8d2f1b0e482c6d88d3901b213e43a68d651ac222d469081df0ba6033485280e11b3a012c6714d2f8b4e059c6978f5e9eaf33bc073806700823d5c238846b08de3d527abcfab1eae11a47b14fab88ce11b47ac45a78b2e169c7f3416782ce34bc6d24d9d9b3a35e431b8fab0b3208c27d5d50d20bd367621c843f07f614bc30f4d87802200945da85d3087d35963a689370af253c2697c6d5199e1c9a0b3c6d50e4e333c0b34d1b81ce01b2667c0e700d5059e4bc86d50e3e1c0483f87270032482c37f8cef1b3e34bc23a8d9102ce036430f8d3103c6077c2e98d871a0e346c49b80f91ab24cdc1a184f724ce36743de86c709b21f3c6b28ccf031644820b3c6d50e4e1c7c83f87010dfe367c4bc920b1a5e059c3a687fb0be6077c8528fab01c21d842e984ef28ff1ddc21c86372a1a40423fdc7fb09621b0c2e98851a38a10e20b3c0d90afe4c3c49b8d9d1ab213dc99b85db0c0a180c2f484391a3635e488481bf009a415c901843b199e0e441f8818b094a21440b353378c3e34c40f181df1b0e341c45a8d1aa61f13542f394ec926f489c6bc893704ae0054015843e926f1d343b1877704a224dc00a910c92f31d84061860f11ee017c02d877706e201444bc86110b72158c4b252fd8ab64c8a973c125076e182499b4e3780fa01ec88243a580fa01ec03c83a1074a1e1c3a485fc929b1b8c4a64e338ab24c3a4d2c235295523364d28e368033233400c494d8c0e10c4a3f48fb80f6548c3a38ef1129923ce0088023046d23a68de8e7a803300644d948c98dbe4bf200cd2e7004a008400880230032228493a4019804a4b9ca928019016201f4010801100f6008c03c88e7133a546403388ad06e20e340ac83a3267a164c2cb85d305fa0f6c1ec85ff025e44f471988c9046223a4478ccdf04ce3392474c8e911f623c492188f2aa4b116c9735523874e3852a90c7430e8e19fa265c081099548de03b807b246d54661d38e7aa23344643674e33a37a01dc008807b00460aaca8c82369b4f19ac6d34df3831a37ca6f5cdeb1c65546603b807b0dca0eac15855079b8219246e652e7aa0e4b9a69ecd3d1a754b9e97380bd017601ec03c894d0e8e23b4a87494d817e02f403e807b12994b9e05e80bb00f601e4a8c92e70e861d9c47652e7aa3202f405d807b00f24b9c3a388ed2a0f239c4d952e7aa3202f401186852a0e1a14a8c92e70eee26caa8fc583087d54763ba8440aa3354644d9504980ae0354824551b9086112a999c0bf26655466473950f9cf601ec03c92f7874e0e828dec07b00f20ea48de52e7817a02ec03d8079069a23b28ccc5630bfd42be3719198920b241418f4317805600a418b50838dc6196a632c3af23b107c6303843103e2468a62fc02d02f64cf24c0c3ab13020ac260ac63700520a0c18a918722123f1428b817b096d2ed603d807d221129c63728437215d276614183ab0a4623be15980e101351eae7da91cd0092543a3d2d0bb07dd0f0625586ca85d3146c861419d94a22cfc10d8ac082ab4b9c97b8af0822b1cc418d40d391de054c64688ef01a6171c2e68115176a1d3c3a8875318022a2c10e8b32822b23bc63a40d382a60554087874d0ea21d4c4ec8a7116720454069877f0f0230540dd40d38ea21d343a98b390e9e303c549821d0f022ed46348c63071e0f6c1f2833b18d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9046e390bb00d63e7c6e0846500820974a8382e9113e375438887ef067b12146e94241867a373c6ec871304c2039403590bd08ca12046e09507113d00e66e18dd901ca00e46e38261067a373c1208dc500d642f424084851b82541c1558dd3051a237c38b86630dba291219ecdd904c20ba46ea84451ba63e0c6e683f308e219ac15d90bd1b8207f487a42e99bb203948a9806b217a374c2438dc10d66373a01ccdd901ca0ba48a9806b1ba6121c01c8dce85d30b4c6e18dd90032039419e83e507ba0d9417486b8867b37546ec83e50ef60f746e48dcb067a098c3b78a648d7301647d080111f264fba06dc0db1f411ace35984452a551886389952681b7376416d8015049e0d746dd82510082373401f8dc10c42372406d950704d24d546e786b308d6374c53a848f029e3752310c2db069a4a0c7d040db80b203940eb801905b603342868dd30a36376c38885131ba214646eb84f507ba371c392826b01b618846ea8065090e373427591f708ea2eba310c76f08f2188429c885d110e1ae48ac86652446541c2408bc6a28f451c23142418a36039402c807b249e0b646e580cd21860b1c0e98dbb1b7a0d0c93387c3205600240fe824104ba3762004d0bd1b8100160e680530686000c3d9903b20b6002412440038006001494b504b8cca119422d8dcf00ae412aaa7c2b7059e0b446e18dcb04020d0caa6c2490f82499aaa5c1c1038636ec1ae8dcaaa933724aa3c3d91b95551616d8c77004e0424aa2874b28161d9412b5545804e0b6c3398250aa8716a46eb509389f6424aaa0cdd32a7f03a465f553d87b23722a9dc0e52a7336fc2439537829a3752a9ac6691bb154ce02c80e7019954c66ef8dbaaa5b01cc16187b2a1570aec1608dc7215637128f4c2a923d1478e22591e30cca19ac6ed8dc300c64fdaa94c0db08ce217469787171bb154562cd8dd4aa1b0d746e1530b88ce37340209514a34f19ac6ec4a4184063704106806291bf37146e08dc705560a34520420d98ee083c1068d350416085c07280e901ce371c15588de9483099c52048df841637141468dd51ba636fc3148dd904ce28fa43ec5052a1a375a35ac06304a11ace1f9952d09f2112432483f310821f9446f8dd1108e21f4a968cbf2a6200e428b8dc70e2e1acc3338ddb0cd6370c16e805d1086006427c805701b654a465f80e5019a06f40eb87b3057a372a110d30b089500e6a9884451baa01946e683f301ca54b427c90bb1b82541c01c83e51b9209a41108dc31c1a3e7c8d3801527ee19949aa844b14a6211c1c186b4aa6311146ea80651b9a0fcc6ed8ea90e22371c85d8dc12a4e09a41f28dc8888b039422285210b7654c4248806aaa6301047d0552f81b61c5c29c552d88da119c65f952b9baa01946e6552980ea37440398dc51d521b1c6ed55278cce3734a83846b23c64c2e98586b2aa330fdc1fa8dcf1b9a120403652c180e64b0284dc0e9213611943da509ba136035c85e8dbea137376438982c92a4a546484d552584c23762a8cc66d0a0e210c82d844b00160312a8ac46500d151fe06b81c528fd543e00c8dd8aa1b13fc27c8dd11ba601f485a54c78dbe1c82a5ad4b50a32079402c91ed01ca36fc0e0944aa8ff1c4c3348261057652e4002947f048552e615d80550f6e220437b54b59b8a411ca3fc7f1106a1bdaa25c5a91b7540e66ec8ea9857e036c27c805708de512c754826b04c2099c65f8dc91b86370485e90391b7e372c0e1947f23c6001c3dc88351c2151fe15f884711023842a25c2bf100e2134708539d8b3637542388dd8a66f0b7c4b753339bb24c6e12e90bb1b8114c616584fd0f1e074431086fb114a213441d88590c2a14c42ed84b9096e3622982c6fb1c4e20ec45252e980321c443898dd31b8e0b4445347d18cda0fcc283845082c7499c3e88162a533365c2338daea50f0cc47fe922d809204aa8ffc55b2a2941fe2e385cd18012e565ca85c117413f1677d8e6d9c9604649534e699ca639a41468e6c9a6b16742c9874a918b231469a4c93960a2bd42df8aec98f3325464984c118f13eae97487911ecf1e6457a4f5f802a02d47cf4ad787562b5a7abc4d5225d2baea5c8aea9ce716b43a54da9a7f646c26cec141157f1da42d949e5957e279408b89e2957f04440898abe82df18140b74d899b1239cc25f8dd29b13130425d8dd09b0f1d3c3a98203046d359e27c862908da14e26b2c01708c504c602181309a7b12ec6978cdb99b6216a69dc04b026134be25d94c69a4f01dc47982b29a3b07740864cff858a1be2671c75f19af1bfca5a4ccb9b06354c12e8d3e977b37c4a708ef0977734ec1348d60936b0dc44da898e95af3f140ee839c94e7335c66582611991265e8ff92871b0525ee0ef85e9030125e649b888519da33fc130814519f922166938d388c5b045c08989fa8bcf4d8c1194591a2a61fea195cd2302cf097469240f581ea1b543a6832b0ec23f9c3c485910eee143c4bc88e70bce1c84a4a80ef07b2059c17893f9099e1b2c36787471bfa084a2f3c6d50e9a1d843c4850f0e061c6c316861d0bd2180c81983eb07a225bc2f3888492df1d1c36288ec910b1d2c1cc86d08c5b3e2469883ea8b4f1d1c193832506120c2c205804f00590cae07a87611fce1ddc8a9832b0b4e0dc42dd891d0a42183c47383d3074e0e341d9897b12de) (ReplayFast.packedGroup 6 0x18a46ed8623089a373c1238dd300ca370c02a81bd0ef21f4c05787af1076216429984b91f1e176c30e86131bad1f4e0328dc305821b1c6e24779848e374c6e88d8907ea1dbe66d85328d7311346e780c9016a38ec231462380e601d43118dc4889b32fc22686b28a63119c888444d848e374c27c844d1b76076c6de8071037a01946e1805503aa36fc06c81e11b960b1c3d9884303c6375c06480c708ca424c387844f138e19943868dda835f06bc2988dda8d6b11942468dd921c23732226c2471ba600e46df80d909f201946e18055037a02d465f86b51b9607746de80710d7211343d98843089e1194035444d8d72091c6e980391b7e1ad46e581e51bae189c27c80d9197e11346ea80651b860b2416082bb1bb637146e3876f08ca12342278dcd1086217429986c71b111dbe6678cbe8d7301948d38dc28d6b091c6e980391b7e13e406c80651b860b1c8d380048073019401c444d80ca05346df8039807232fa123c0651b8632fc6ec82471b8e4c6c65f80091b7e1ad46ea844d029a36ea226c2471b8e32fc2268dd900ca370c05a81e12176372c6e08f9f058e07f400b86b904851ad61238dc7197e123c667444d8fe2212435a8dd9197e01946e18465090a122c6e78dcd0cd61132123cdd9197e00246df80651b8606f413082bb01ae1ad423284850916373c6e6866b07e6534487982468d7319943358f851b9d1ad665f86b3816a01aa123c0ad00ca370c3358505048e375c0f181e51b760d0c6e546238d8e37421e1c7830e4d0cd606b82219b7e07ae0048cbe80cb019465f814103d5019665f81eb066a376c03280b51bb20f0c6e786671ebe08821e1cdd903d600246df83351bb636ec0638a4104a200bc3b386751b8e1c4c6ef8ddb057e00246df833b00ca06f463b834d0692372c3a588bd100e20ac1e1878f0b46375a19ac065016a031c19a8251049e516c3328dcf197e08866ec8dbb00123e7c017806b1b7e00fc0208dc708ca05346e695071baa454c1f98dd30e2e13e41104335816a0cd20f5c0b5018e4a12032c1eb1b7602d40638cbf1f3e005401f824f1b820d4c0328dc883d7188c0f58cbe8c4702d4063824f066b005419a41eb83d602d412581351bb200bc6e38267201a37020f5c0b5018e1ad20d7cdd5016a031c65f80091b7e3e7c0a68157002a36ec6e481af1b860d4c12741af9baa32fc0048dbf029a36ec0ed8dbd00e206cc05a8f9f007e370402081bd058e07f46ec950704ba06bc11d81eb13b64d544ee41af997e02d46ea80091b7e05346dd81db1b7a0b1c6ec805500e201ac2328623037a0324332866b1b9e12146e980d9035e424c6e3870f1f2114c605a81e31bae07546df81e11b9637643c78509197e188c0de80c9018e01ac7cf8465002a005c0208dcd0d66373c2428dd30e2214c4332866904a2370a359d2790c2e20ec4224621800e37142288665245111c614d82fa888b0cec12743359f3e32fa031c20b29c2018c017c0e7059e09447cf87671b7600246df954b1bb200bc01f80412a0e0cd41a68dcb088a37346ec8dd308ea00246df80d900a6039c0358471090e373c27c83f323c6210442187e52a5a105c6e292811b1111c6a9b8dbe888b00246df91532a6d0cd66dd82698012377c6df40639f0603bc1678dd906b60d4c6e4806304a2111401f8dc12a0e0cd49aa826914a6239c1c18aac888b03bc7cf42e981ce0b3c35a424d81d6430a06dc7111bb101961348dd8801300240328dcf0072376400c805905d237542228dd31f0637341f980db217a3e8400a8013218a11c4126825127ee0b3c6ed86211b8d0936126916f0b6d11c67d080151bb201946e7800905d237542228dd31f0642f4a83803929c23834129935511bd036e6ec80651b9e00241748dd508e200e406d8dcb1b921dbc35987d31b760cfc52f8d4114c91ace6ec800905d237546e4876f00ca373c2228dd31f0600e485e9507029e36ec7d08363002a1de4556935527ee2acc3338dda801337643598dc904d20022359c6b91bb101966ec80650d661ae685e8dc104ce0f946e346b380ca1acc01c80db1bb2006407280591b9209a41358dc11b8e00fc91388bf0f6a19f41b4845527f51ace01c8dd90fa642f41a98dc104d23722032c0391bb2006407286b303aa01946e686b91b8e0b3c85082e9114e0f942898dd51b9213ac6c48e408d730b8435980390fa60d4c6e486b30072376407282e90fa63e840358dd506c60054242876f0ef2516c6e987251bb61c4455b46b39bb200e402c80e50d66375c0ec80190a32033416e8ddb2142371c389949f1b8a42f40358dc105561214146872514891ace6dd88870d72199401c80db1b96376c3c781cd01ca0ba46ea86b3113e21fc7138dd3175f121471d8f84913f00e49148dc5110e376c28480db1b961e3c6ec8881113e14346e9871119fd227e4408039110e376c28480db1b961e3c1658dd9003203948508dc70e261be2443c0391482516a35ccddb0a1200e406d8dcb0f1e0b2c6dd81cd1bb20ba46ea86b30d7214346e9871126091ae6284803901b6372c3c782cb1bb2006407280592142527c6e387130df6229441d8e271ba612147c191010f6a541c79d88de8d6700e407280c71482094422d806a84831fc4424844c80cb01946ea804101ca019c7c184811ba611146e740399b86376407280391bb6)) (q (ReplayFast.packedGroup 6 0x8821b0c0092a7109363e08d2c8477009c22241eba076072e19d8252820f1f54418914a814b32fc05280b7224d01fe19a866d00fe370481c909b1ba503161b080c4814b040c6de81eb1b9e02940e59542814b008400d8039094603340528dbf23e6041c6ed824d1b8e1c5427e80cf0fae370c0818dbd00e208eca5c40a583d6373c0838ddb014a1424aa1423b820e376c3eb95351b8502960818dbd037e1f5c6e181071bb654d43eb8dc300aa040c6de80710152008400d80390946033406787b7110207ac6e781071bb602946e586f725d237620f5c1071bb61fdc010801b0072128c06680cf0fae370c0818dbd00e202a4336850703d636fc0df917d04760d860058450820f00e40528dcb0206041c0828c7706c21d2c09f896e86c3128c280870d0e1e31dc01c8103020a041c0528dcb0dfa37443fb8021003603340678dbd015203cc1b083d107223f7c6e382eb10121f3c6f685ab1bad140663b80390206041408380a51b961bf46e886650cee14046e746fd8d861b1c37e874a8a031fdc010801b0072128c06680cf014a372c3eb8dc3020636f405480f309fe214c6eb8501273a5342429c05500e2072c40680af067640dc4ee47f78042128c3eb8dc30392376237ec36111d9128e25180b9014a372c3eb8dc30206041c3bc81ef1ba6143c28585ff0dfa36f43bc8dd30a1637442878dd70bba14346ed86831b861de46e9850d1b9e19b454c46fd997e44a46e482631bb1128e0818dbd094614060df8220894713d43eb8dc300aa040c6de807101521edc3dc888110a614046ed84a30a26142c6e78dd31c223762251c1031b7a01c405484f50fae370c02a87b910a614046e88ddb09ea01c405480550f72214c3d988430f6e22043fe84a30bba375c28c850f1b9e374c33683f70dee112c29484a0894713d40148013094a128c1fb83f50972373c6e6843d090232fa280c4f50a36147428b8dcf1bae37442ee88ba839300e413088871b8d029605281c903de040c6de87d71b860414083850100aa31dc2d5874b0d8a1fda0e4c0a503de040c6de8071015207243eb8dc300aa041408385010f72214c37e903701e631dc6eb8a451ba217746f683931b8a1b143a584a507ee16b46e74a459b7a015436387f78fee3712280cc77148a375c28285011b9e37443618e72948b31dc2d48dcf148a13fc6e84a458d8616ac3a546fd814a07bc0818dbd03921f5c6e1805500e202a400d8021007202bc27a80cd0dfa375c52284f90b52373a522c0a5020636f40e4807101521f5c6e1805503de02bc010801b007213d44e3d54101991bf627d954083df006c0108039019e1de406685111ba502960818dbd03921f5c6e180a901e6006c01080391bb6271c0678779019a374c286850f1b9e375c336878f014a229437e40a58ef2374c2878dd70a1637442ee80a5206e20ec0b28615030e07bc7df8dbe938f376c0818dbd03921f5c6e1805500e202a45228cdb015e1ecc41d884319fe373c3e889c71b9a1194a018cbe99ff040c6de81c90052006c01080390b52167c6eb8dd50f1e186471385db0bba374c6e8913f0a7a3e3a66dc105020614242838dd71fa2373a522c765020e041463b863d0e951f5e083810518ee1f5c1b1874b0c7a09a233ec7b71062437a1aec6750cfa1d2a134c02704a102a652282690152372a134c31118ee0b2c1618ddb1b8a1b14a0540a9948a02a41ae834d1b7609a465f4a4581520adc3ebc027049d0b269858cbe815b19cca3540a99b860b046e282c71b9633fc1cd80290042006c00993390592376c0138c770d8a02a46eb8567229216ac08640a99b860b046e282c91bb61b1c6e882c71b9633fc1cd8dbd07220aec6e3802119b6006c4d58dbf148a374c05680a901e6189c2ee8ded0fae220c3094cff9b860aec6e3803900420adc66d82c71b96006c06682c11b8a009c1798fda99b7370c1608dc50576371c1638dcb0592376c15b803918ee336c1e883dd062236fc1ec86c5281e0d84a984cdb8592376c28b8dd10a36373c1fb851d1bae0b046e282c71b9602b40798391073636f42ee8ded0fae214c2524a458592376c01c8511215527768758dec8d7313f42908dd11b121ae41fa8cda913f07148494887aa6632fa43fc34106865522415c05300aa54346dd40db9b9e036c3338dd881b7373c1f984f908ca112c421885d01b623023f2cdcd1b9e0fcc27c805700fa11943bc80390a2a1f946ed81eb1b7e20ac02c80e72a66428485382d11b8637146e5866d0386546ca96482b8a4212523f2c5150a4200e4169953309291f4ea978dd88d731de42908dd11b1213dc29946b38a3600e4169950f2a6511361699060848f0b1413b41af81d201aa053c039056e0afca998dc680cb40ac6964039997e00e423286b28073091c6e9803909f6375c2268dcf00ca165c6ea4065848e374c01c84fb1bae078c6dd81d9029a36fa01cc2471ba61de435c80391b7e32fc0d78dcb03c236ec05382471ba61de42268dcf00ca370c0de80b5029a375424387b5199e370403f8dc6835f091c6e987790d7211346e787d31b76167c6ea81e3035e375a3e9c0651b86091c6e98779058e0012053c2471ba61de40328dc300e2029c6de81db03ba36ec0028dca8ef3036411046b98cca11346e782471ba601946e18cbf001236fc35c8481090e37646e68dd50cd2) (q (ReplayFast.packedGroup 6 0xe4a3f8dc705a254ca005cdd90032029c0048dbf0072002c05581c31b964ba4a5a400b9bb20064053800b1b8e0cd4389810b027301546ec801900b2000c405880720b645ec12192771ba207ec6e08401007e00b2005cdd90032029c02c803901ce429ca998dc505a2411c6e587ed105e20ec09c8343001636ea09cd0470fda20bc3f4884f01ce000c01c87eb077e36f41c8900b0bb617cc6e885032a321292085c33505d5041e15d84f908de19aca97885d1086416c88540c58a2e0b4ca9940af801236fc31386292a2a375a054c03f00d1029627c84672171028e0048dbf09f214746eb930b0c4e1f4a032cdcf1b860aec3bc84f52072376c28e8dd7059201948d394d080cb0714110402f9b8e1c5c19a82510406082c6e08dc504ce410a005c0030072050c2d4833b1bae1e3c84b8619078a0e442ed800a80371b6c15a400ba01636f2002c0ef0899000e1b08dcf001636f4001850509fe375c46d8dd080070884002802f1bb6188c0018dd7015e006c6e183611b9e02946dd80530152004c0e087b3197e053442180c4805f004c0178dc71f9e32fa017c3611b9e006c6e1866d0006375c00280af014a36ec0549525094601fa002c01b1b860d846e780a51b7602a40178065020e376c33680051b960b4416b8dc71b8a549481c90471ba61fc4424921d0fa237447c08dcc80cb032c00d8dc30006375c1b08dcf014a36ec07980a30ef20cd46e98dc70a020b4c16681391bb637143e1866d00c9041e00d8dc3014a36ec05480f305be0b646e58dc5039a0d0c859402f8036370c0018dd7001636f40528dbb015203cc2f98dd100ea00bc0838ddb05be372c0e6909c820f002c6de80031bae17cc6e885db0036370c1b08dcf0cda4882017c0cb0006375c0528dbb01e6028c3bc83351ba6371c28081390f7a213c017401b8036041c16a8dc500e602a41678dc7066a02946dd82db1b9607340098cbf209601a2083c01b05aa371403980a9059e371c19a80a51b760b6c6e581cd01e6009c0f5402f801636f41b08dcf0bb617cc4b68dd08037000c6eb800b1b7a042c08480a51b7602a4079802718ee02bc00d8ddb015a188c12b833b20760734aa28dca8037006c65f83611b9e0294013824f1bb200bc7548dc68037000c6eb801b004200e46e9850f2a7e0332057c01b004200e40678779019a143c6e94003804e000c6e180af05b611140018dc3015e0b6c0528dbb039e0d846e7800b1b7a042c08480a901e6009c63b949b0f8a2124083903b00e601d40038dc51ba2114433282570d920d7c3a54107804e05a2057c0031b86009c0578107066a371c16781698396199412841079b96041c1b08dcf01e602946dd80af29361f1442487bf0006370c0e7800b1b7a042402980a9004e40eca9680071b8a114416a86652362095a083c3611b9e03cc0528dbb015e526c3e288490f7e000c6e181cf00a602a4083903b2a5a1882083c00b1b7a042c63b83351b8e0b3ca788665039502be0018dc3067602941b0860f001636f4085802721de094a001c0a51b76000c1a181ef1b95000e0578dc706c2373c0838ddb0cda05a40528dbb039e02a407981cb000640ea0f7c0af1b8e02946dd83412a7905a60528dbb01e60b341688dc51b960d0c126949a820f02bc6e380a51b76073c05480f305a607bc311903b020e0d0c6df83dd1b95041e0578dc705a607bc0528dbb039e02a4079903b0492377a057c0a51b76073c1b08dcf00a602a40098335197e00246df80af1bb6188c3dc814d109203166ea86b500d102be19a80a51b76073c1b08dcf015219b4a92807fa2fa533c228400b80fe002c6ed802100720b4c0f788870016376c0528dbb038e01c41b08dcf00a602a427a85170a221ee46e88dd310920fdc164844880ff02946dd8c770072057ca38800b1bb6371c03f80c5067602bc6e183431b96008400d80290026009c99b914907a103166e3807f06c2373c0628dcb020e21f465f41079b8e0cd40528dbb038e01c405480f32075031603f8335015e370c0528dbb116a0d846e7801b004200e411d407f866a002c6ed80af1b8602946dd81c706c2373c079803905be0b646e58dc506860e4c083867d02d214142ed905f1bad002e0578dc3014a36ec0e3807106c2373c283800b1b8e01fc65f400b80160d846e780af1b8619b40528dbb059a553c6e2400b86c2373c0578dc30cda02946dd800b066a072c43f8dc680170d846e78507015e370c33680a51b76071c038805301521edc3dc902b1092002c6e395250189002e0528dbb015e370c43f800a84930d0caa3400b86c2373c28380a51b76071c054807100a61ee442487b7205602bc6e1866d101a0924a92800b03fa371c2258dc108ca3e6465f41cb86c2373c0528dbb01e6006c0108039019e1de40668dd30a1e142c6eb8e1d1ba102be01380af03960cd42738dc68397057c05786fd004e09a416a82db1b8a372c0e5867c84d302bc13446fd86c2373c05280270a0e376c16e82570622159c086467d814a36ec03881c70152014c33e40af82be0d846e780a50036008401c86fd05ba02bc11dc4f509f2271a057c0a506c2057c37e82dd03de36ec0e3807100a602a40578fb70476499a37ed4712a4219fc3a2810c86c302946dd8013197e0d840344501814a36ec00d8021007244740778dcb21420d0c6e144a38382) (ReplayFast.packedGroup 6 0x3a46e980631b9e11bc27c8665000e36ec0578008800f37640738dc701d2374c0318dcf08de13e40338665000e0026053952e800f019c0058ddb020e370c33980e91ba6039c6e380cf0cca018c6e78dd9001236fc63b86271bae001c15c82bd1b8a372ca708d3106ae4952003c1c108de13e402b810b107e1ebc003844a82171c5c237889b0f321ada083c0631b9e37640748dd308de13e40738dc7019e02e405b80670cca00640048dbf03920aec09c810680cf018c6e78dd9003200246df80671b8619ac08580b70172033c07380e90392371c6e98107057613e42378139815e37d4a68410b80c6373c6ec80671b8619ac0058ddb003200246df80590072042c0328dc7000a0b4c0628dd3019a374427c846f0a3a0fdc6eb844b1f2a2302032cdc300c6002c6ed8dd90032016401c82610272033428880651ba504e66ec826100c6373c335800b1bb600246df82d905be37146e590470fce22f2085c0631b9e37640338dc30cd6002c6ed801900b200e406d8dc70e2e09846e985111f0603346e682d908d63714120904681b7018c6e7800b1bb6376400c80091b7e016401c800505a603146e980cd1ba21de427c846f0a3a0fdc6eb844b0c4e210c42e853323ee02ae0208f9e80cf002c6ed80091b7e0b74a65922927ee488caa58dc5002a37047cf807300c6373c02b8dd9019e039c0748dc71ba60ae4146826709f222ba031c00b1bb6019c05580db1b82018c6e1820d27ed018e6ec800b1bb61acc6e3806701d2374c38b806281b702ac6ec800b1bb61acc6e3806701d2374c38b80b72446370c031c2bb04c2018c430879f0215018e0558dd90016376c3598dc700ce03a46e98717066a146c0048dbf01b6118c232953b1182018a055cdd90016376c3598dc700ce03a46e98717066a006402c80030cca19ec6e182bb04c202ac405880f20b6218c12181fb03fa370401f802d01b70fe42008dcd1ba211d469740ab8016376c3598dc71bb219ec6e182610576019c0748dd30e2e042a033c00b1bb61acc6e3851b1bb200640048dbf00b200e406682b705ba0b6416f8dc31b8a372c130820100ce1994121905b10160b9445e8dc10e2e0cf43da4067801236fc0058ddb05be372c0e182d91b8a01cc3598dc71bb20b746e1826100aa0adc19a802f1ba61c5c45e880b100e416c3d790ad09f60d0c031d44b1bad002e6ec801900b2000c00586650cd2199c6e18dcf005e374c3bc84fd0e22019c6e0803f0406488c01680b707e20fe420080631b9a37442328d3c80cf376400586671b9e19a46e1866500ce02dc106825080cf376400586650cce373c0178dd30e2213f43bc86691b8648a46e282c5003200246df803900c6119424084871b9a375431485390d722184289879f2142371c133828d05cd018e03391e11ac900be0748bae80173764005802f1ba63e0c8a98dd500c6370c0558dc104ba1fba055c02f1ba6002c6e785071bb23e0c6e6846b07e6112c423902b0156018c6e180e900b200e484d8dc701b63714999904681b7429c166829b0a820bea031c063134e02ac0058dcf0a0e37640178dd31f06373423583f3089621240748057003200246df80392452371416281392a961ee419a8dc721420b3c913854104a2036c22182fa827348a46e28dd91be236346e382ab1b82099c1468a4280c7002c6ec86e900320164001868300c600fc101802d0c7e1a1a031c6e900161a0c0558dcf0a0e37640178dd31f06373423583f30896210c0748057001236fc02c80391b824d5406d806329c2527c6e38541066a1c4c13389032a960afc3d940db9bb200bc6e98f832a0e3704055800b1b9e141c6e6846b07e6112c420905501d2006401c8dc511be07fc85082cf0a820bec1458246815700bc0d78dd2805f002c6e78dd91d52371c66780ab1baa002c6e78dd91d52371c23787110ef200246df848d1b9a029406d88431bae21743f2802e8157002c6e78dd908de1c443bc8507001236fc6b380a790ba210c227402f9a5e3742005cdd9001602e428685131ba637440178dc7014e11647cc806d1b9a13ac8fb93552a0e11d45d540a7801637642868dd30e2200246df85191bae189c61c800b0a1a1b5497c402f8016144c6e88075001236fc28c8dd7038a14346e986271bb21c443bc84f501721ba417082bf0e4a00bc558890108b214dc03691f6805f0b842868dd30172032c6ec826104ce370c6e0802f08b21ed2005cdd9003201640018c770016029c6e3826104ce09ac6e18dc11b9200fc101802d07f2100c2028a19064a0d743a5876904a5029e0058dd9003200e407390a12666370a005cdd9003200e40058dc3014e371c07390a0814f002c6e18a41001236fc0538dd70156372c0e181691ba613f409c416981d2121403541399bb21c4c17086e91ba61c944818901204502ae6ec871305c21ba400c80091b7e0b6c85a824f1ba61c94aa5882b09fa04e2053cdd90e260b8400c80a70dd200246df8059007214240e280ab1b960b6c066824f01d220ac6e987250273240c81140ab8a121e3c45e86fb109a201a005cdd90032029c0048dbf0016375c0e280ab1b9605a46e383350e2604e445e41698016375c0558dcb0f1e00246df81c50a12376400c80a700b200e407390a71b8a411c96087f10ef220d46e986fb090a1c3c2a940ab8a12376400c80091b7e)))) (q (q (ReplayFast.packedGroup 6 0x3242a94dcd8ea243a26e5c3a70739344e6898fa69b93016401e95089b8f27c452d821b043a2b126e2c5630b65370e60e85c118850d469fd835084d30ebc1348ffd06660c2c6e0c1431b7b07840ea83e884d309a41d7833884d309a46de4dbf8c7a34d2134d0bd04d136f67378e8b028a3b326d4cda9036536ee0d981bb0c0a51226d4d27b0309368607785529b2701cc0378e0a9b1313fc854949c9a171b946858443226517c620a92ad06ad04ce2f8813312f616220d0c4ef034213a210ac2810c8a085267fcfe70b7633fc3bb4d67a47a3fca6b2c1ed0b823fb269ec429148534be9fd802d0c8a366a695c517096d33660a68cd89a17342c32d462d8c5a289c0888b3a9a4700840944d13a8564aca686d3eb12dd342e8c9822d0cc5340605e93fb1a012c6658c8a1102322e5a680c769206a36a2589c11102262c4a67fc37116734a3c7f949999332044c0888b3899cf1d1c1b44be18b8e2f8266dcc3f0b823062665c34b0b6932fe8a984f298ef0b1c1618f0c97772aec3ca8aa4901b15dc91e880c976f166c8b291ce8f3f1e7c2fe4baf8212060a5d5c79b17f52cde520927e913703b444d496d83a225b2598c75125f92c761d9933096371b54a59408d8766023227fc4ff253d21fe077887e8a6313e429841ff8dce07fa55fc29d267d0bae3b282ea82d30ed40b440c580fa031254cc60727692a0e17a90cc94ff1d94a604a458ba246ba1ffc6e107fd14e630091908a07069c281419b833614e2521c6d72249290636a8eea830b076c0c244e181c61382519c3ad28b9289636a9406943f14749f849f186324c1a4eec1492875273e3a9942287ff0ec41ff49c7861e4caa4c9c6a52529261e36586d10a36261a4b8c0df22e525be0248ff892db0b2c845446983ba47b21eac3d50f11090e121929908da11a46ca4243848636442398d9e92a70b6c12a49038dc2542a480c4dd225d237e17c88c58dba264a3f4c6e105ea1fa41ff48bd8c123c4a3cec75f22c21e7495b88bb85ba243a45ac45b0eca156c2d748af8c624e0a44dc51101b5221e3708fc09103157499090f8848f0ec4123487f8a22454243ec7650b69218631b800f10a710a44c1484d8da21b2c423c2d90e191de62c187789077012ca8f4831a2ee34aa415c6352645203e2da80fb22592036180832086d30da41b582db000d202e182936a90131b5c33148078fe609ba3fbc563233514d627c85348fe3087c08ac88b1026045432647ef835e1d14a6647ed881a3cd23f5cfdf015d1fa611982370dc2421a228d0d52209096e228825a8fcf4e7c5db841117c51f9620a87c48faf1e4455c47d58ed649fa3e9c7190f111f463a38311061e44cc4c147c586024f7a3e0c3af279d1efe3468ee28f6f2afc91d813f23f11ece02f94168f3f05f40c181df0bed1bf66ca84bd1b251ade35b86fd15051de6025925f087d1d5600a802702551c4e58d841516391bf653f86b7081e29d237dc121023a265235cc32f23dd1ade4e78a7e8d6b037c04f46b382323dd2343cf8f092619f628584b68c9f012402281b88c97040492b462b87621b84a7e4623a32608ac0fd462181fa05fa30bc043255d14e607e81d302fd140e06f809b8086026a280cfbf2065139e34d8aa689b31e645f844a584e6249c5d1420d8f061e1c10691c1066d128e3a994010e9511c636882b30a2e136222cc79317e1114666582631775096e6658bbb04b63532226c6d90c55112e015828905b2232a17dc21d05f60c8a224c645035d11160138013046910ce36d828307560aca172c79905ca1dc2202c6d511d601348924167880a059c6918d4b0c4e351a0b3c16704ba357c3138d5a880b36c469c86271b6d100e36a8eeb1de23e3c94043f18dfe525a1e2c6e105ea1c9a1b0c703221d0d7e8e887f286af105432540c18866030219ec6ff11910cd61d794ab009252b217dc92b0c9d0bae31f93c285cf19743c2913485cb1d5461342d588b61e72168c2d10226045c4fb42d19446044459b42cd859a287c0888b30859b044c08b89f080bb01f402e82dd25a50b262e38a24856f01f428a9208851b28cc0888b5284d71e141f342699a1633c40a38d7c84af074ca804107a86a041c680814919cd09363a0874906d109263a78970848f0bd41f34243a5323682120c05d00c508ee68688c4844304649478576841b109421b858527e9082e1da830b023a46da0ffc60303fb1d4ca4441fb8dca19820f7c3b7231907ae7c190bb0e4d072e9db8c3683931b6c14186d0835f12c489541698452049c19b4139875a1d448a6410b8dce254a083d455029e344a06dc2df241d02be1d983ea814f0774a2f40a3875e52b2033c70d0a2e1b42032c3072989018e10191e88073189c30b400b859a11c2004c05f019a00942314003800632fa003d00104a1000e03386650006001c06d8dc6800f000c033866500c6373c0058ddb1bb2006402c8039000e374c2888f83019a373416e82d908d60fcc6e18dc504c243cc82340078006019c33280631b9e002c6ed8dd90032016401c84f908de1c5c03282dd019a145c0518dd110ba0fdca8d400380ce19940318dcf0016376c6ec801900b2000c63b80b701ce03a46e38dd309f211bc0838dc30cf2001c133826b1b82372401f890f04060d2401680ad23d20fc42038dcd089637444219528800f019c6ec80e71b8e) (ReplayFast.packedGroup 6 0x34060288d00930f01444c3489b80a2226a234c05108d1114602884508fa301443e8462380a2188a15bc051056d192e028864a932b01444ca509d80a24ef237dc0510df51ede02887b6841b014410644a380a2128a3f5c0510fd50d860288360a07f014481f509b80a252a2002c0510009036e02880daa1270144a0e4c5f80a2317a847c0512325166602885988b4f01442d3508b80a24522548c05115213b660288ed8a10f0144a46506180a2521281ec05120793e4e0288f92946701445194e0f80a2383a82dc05128ad412e028941a90170144405504780a2447a821c051280140ee02893f4a07301449fd453d80a214f281bc051278940d60289338a047014499e4fe180a23f82802c051215d400602891329ffb01449274ff980a2429a7f6c05124153f7e02891ec935701444d54fdb80a242927ecc05122f13f46028916e9f5301447d44fc180a242da7dbc0511fbd3df60288f7c9eff01447bf40cd80a20332016c05100593db60288f6c9edf01447b74f5597b62ec45dc8f5517913e866b6809f01c21c8a7cac753076e472a7c2d31327a93d7e3738fac9eab14ac7aa4eeb87664e22771c92b1bf13b5617c87269c6718f4a4048258766182ca5b439582c238cc41283949da71a9c3468a7694eb1a6c53a439b80a253340bd919b09621b541cd84510d9e3ea42a3808b0a5d3b46141932503913b3e21b91d70b193aae0509117008a20225e8cbd1073653325e8c6d9096206bc367863d21d925768cd895d0e8a180c25881af22ae17ea5dccbb9279a2f42754ce9d0e953a8618a830702513a7602890d49d37180c8694e998daa1c8a0d3d4630375040628181a7025204b408090049d1f0e6c0c04e7980a20484a024e7780a21b6c6e9828303921b3c3a38ad70009333612593d28dfb1bf46664e31a47a25aa0a5c14b1a71360611586e5281134a611582b4935f1b7c6e6496b85fe0c7a4b2ce31066d258609281ef0e923cd24a4c12503de1d242c4493f9a5236043138d7c92431b6c36648f78dbe46a23c5c14518b517c62e381130be10a66095833680a301444b580c386e2256a02fc1a9129d016e040829880a325ac4ad878b071a0e2c028805f00b623dc06189af0c1e25242dc8961127e24842b1937512c91cd634887349ce7049479a4e498c0246e2195c32b1a713906442818f14e538ee2ed84b69c631d242c64e278772025c37382b4988f04941db8f350e920cca0fec6e103f92ace5598e27188e1aa45eb4e278d3a1a445e84ab394f62ab43478ab29c3b0ebc1f74e118e8e1d0c3a4868526e65482706c04d22b5382e36586d105b208426fdc3c514dd37de7f98217259537d6a098de3847e35826efc23f1b931a746b0458f8c12163a6c3c73f0e82175c7ec4d0f9982094a099c1330219330631d82030cb9230e461860b0f0a13ca5e7c791261106760aa819c956f2adc0c6818b1c892ade00181891bed2aae03c908e94df29bc9eb8cc1179e1ac45554a6f94de2f6ca7b8ab694df29bc66086a314f52ff628994fe80b3016405445ef8bde1454a17444f8a0e113a50cc3ab07390d8e3b485b525661d241a44355950e2fec3518bf486934d94a3a42dd85ba093a0e3c5ff0c19055e3c8879717f9018e3a5856b0ad200b202cc03f1f3e02dc91180630406016411b863514310166a6e838700b100de74c8e9d1bc639dc7188ea1006e3a6a02cd4dd007e3e7c05b92230162018c6c3820300b2055c3398a19060a02b432581c682af055ca6e803f1f3e02dc91187670162018c6c3820300b219d422a8a1927f637240e3c34906661e149234157a9ba00fc7cf80b72446343c86090bb217a37b2031d4dd007e3e7c05b922302ae006402c820306aa0d8c0318635038d018e01f8f9f016e488c0ab805904060064a6e83550ece361c5ef806286c7537401f8f9f016e488c3b380191b0e0164031863d27d50d561888305226608da1a4c203218208dc1da8332838f028c11b41578692055c246803f040642ec1aa82dd121e0d8c8608237038e0a7c85e8ffd1bbe38c474f81531cf13436018818d23e10d8e1b1803f01623e7a1b1c35505ba243c101803f1b0e016489993f70ce62f7a1aac03f06aa53846c694992a2643021aac203007e382ca6c825086930d240ab848d217a39240a48ed2869312340ab8df4838f488c3b3803f1b0e080c02c8237060a0ed47cf902f01620ac415480ad0dce3db42204157891a071ca6e8157069200840148101007e361c1018059029605347cf8f4f016e45c4451922306aa1b946864349a9ba00fc7cf803f1b0e080c02c80b1016e37ec7064157a9ba00fc6c3805902ae227407d835b06c602c40314157a9ba00fc6c3820300b2055ca6d9171208a488c1aa83490c6a02c49f5806282af071c24681569bf71d9c91141579d3e055c74741c7890241dc7678f831da213e401f8d870406016485d94dd1f3e40bc765833b016202dc0678dfb244601bc3b38e0d01e60c4407d80fd020239e475580ad038e3b5415f903a9c1b47a48998329046d382e240876724e137d60a2814d1ce937b61d883ee9bbf0d4ca6e4d0da56e18d468644e589ca45ca6edc1c90a2e461a507c1ed141d01fe335807e9bb3160c096427784020b0413b4dd788fe270a6eac6db0c8a0a0436641479aee051c6744dd3875637461419052931b01ec4c64dcf816a)) (q (ReplayFast.packedGroup 6 0x2a62238c4710d99412603790488b4f1d242d35125860a4a1a132c3bb04c93f8647d8fe091031d444404c5f8dc6449201cc1c500710e961d28c5e93b31b6c4ec52af859e53c2889c4f92225412e0e29340a0234ceca534f4d8dae4042311c6c10c452a4605f8a909e93412c8fb4f479e8e3d242338f4c81ef049407b52ada78e3e9a344c7650e8e1a2482152858e920c9c94252a3855211060258440a53f1d4c0b49380a5331d9422d855b0ba244b22bec74b055215f4a43521da5ce07be4b0921d03dd4a5e1db93eca52b46f418391cd023e3862344c45f0d114a3e3a49285953238961848f4b0182410a248c4971c4a12423d2d0bd0f4936763048d9ca507089c85051db85aa0b749af4e1183ca4752151c2a323b522d62e888b488ab1d4c00c8e1108aa410a927c5cd249d49ee17f8948a4f30bfc5ad52778ba246b2938c42b269d49762a183c4a4af05e47f785fb0e9237f27f7c1790bf93b561d886e11fde2a0a6c0c3b51b0105d618a8567027a05d40864ea38e7a3842723c5491da937ce2d9847f0b712c2e5858e471be63a8a92ac3b307ce0fa40fa8fb6a49f171c5b5522d8e8e0c241859221a002260a6cec12527592a3e60b85bf18792a36547876b151a367214cc02b0052005c11a82989b3b4e946ce521d885a107482152198eca116c2e8855b101e4eb2907c38306fa292a905cdbd07d207942dc52098e920c2c89651f996f216fc5b851f7876e451419c8121208547ce1db8e7920860cca0f0c1e503c216da0b5c2271efa39e40b551f1816e02d405c81f707a21faa8f6c3310666111491650a1861242827b7d3611edd47a61e58802a3c71cbc328482da1d220b4393889b07dd0b563b282d4a3c304b472744c9a69613228ebcfef0559252608c923e8b13037c15845618c12049479b89490b1215847be51d18dce37328e0c0e3056138663a88e18a37350346be5127a24e1c9a8dbc0e3258546be9b683d08d571aac8fd51598dc62502355c7990d5645628d3c12d0005466ea108a7ca3271e443cc8b78a3231e448c6c799154d461e52d879514a115e63a786570af145f62119082a2f74fac09544ef812213ba8bcc02d211e4d928b7c56722ad45862189082a2b32f1c3588aa29a530e0c08b85c71ee934262e385cd18092f568f794610cbd018e03187d495631b946944a798c7218ec7a547d1816e032c2a846998d321dac6848a790d362f5234cc6b10d561a6455847c98aa203b490f9079243e1f242a844e78e9e18dc5ef4241a4524fdc36641cb8e0249ba031c0630f221e642738c3c80c7072c12080190dba491c9a8841f22b2089c0318e790145018e3b381cb048234f400c87d10e9e18d436e9247085e4d448ac822700c6523c30686dd235145660e5824122b2456e37f9494a2b31b74923842f26a21d9c1188cc105a9455e3b4947a8af315e43a54fefa5860ac2383c7470e0d344e05494030cc5287e7be863910151c1e9b1865c8cf752541e2889b048d19ce31c8d1285d7151c29f80cc848309043c89453283109060e5876b048109361e283b109ba255a120ccf526a2013431a86dd0e9e0064120824d28de156c849424d8ece1d3c21d83fd0bb229fc175845f0ce616ba120ccf50862176400c8cf526a2013421190390e9e18d482d87670cf61b748f38bdf069209049188ccd143e4384493870706d6545c12680cd07b23fba8a8c15f24312a362df8a8d29a92a3e34686a7274a16fc547514d8056005c11a514b8a221c6c2a48aab07d53dee009809c951b1a6c5464dc59b8a3dea8a4c799187936766ce8a9e9da73b4c3c88f7aa26b156c2dc51338ba2115c8624f7b955e1a6c6244ed38f22371634686a71569367634d8c3094eb07d41f4499393263b4c4c98a748427084c367467f8a9a40cc07783ec8cf71c14230867e849b05041e786df0ece36746e294bd0b6e159c7bd824d06de060c33d81e707ca1c82894c7990339449e071936e8fd30ec43f4511f8daa1bfc38f41b583ee06d20e5c7910f32072a887c42d221e126a88ec7511eda424a887c03d0b15442e2a08549019943d692e8494a1e74eac57e50ef8e920d6c2dc50ed8efa1c9a862c49925463e7a7a5c127218921f61568f4b056119ce33d867310fa05041ad925520bd43aea7c8588a1d31e0c39050e18e8a1694a3250df8d4e1a7c3eb50d5870e477a866d2870eaa04fc1b145df8bbe41b2862c11f005942e61259464a0fb1e5c83e50b7879e033285ac3ab292142ce2b2909ca037405c98a41d783ae406c0fc50af8dbe250280bc791202d16c62db85b108be270a855c6df25252f0e3ca8bc28e1753849f047098e121c2c0664fef8a8e1c9a7a5c045046d3d1617c8fee9ae30bfc3df4bcd8ea235c253aca7517993d0e3a88609075a472a2efc1610bbd297e1be838514bd386e36c8dcc9c33156c84e4a15942e173450a4e17876a16344b285610abe08a4111802c99a705b48434cd18c1246fc2c48561034d26b64d68cd1097a12ec70b4cd19e86130470c46fd8dfa334c25d84c119a126b670d8f4b097e3d120d3c1a7037125de4d68976a15329e43cb8a7aa14f4ffc81650a583c216e2706c3251c19399611f8e64a1431d5419b498d81c2027a028c05113192aae0288aaa86c701441b1406380a2018a1a4c051069134be0288d2e92df01444b74d0b80a2342a1a8c05106a1) (q (ReplayFast.packedGroup 6 0xebc1e185d9268a42846ab8adb087a066c98d8bb12151066e1c3843d267a0f6c1c683c30bb24d141d790a11aae2b6c16d86df1282066c35e9021052110f61c683c30bb24d1421e852d94de36d221ec3af07d642141c683c30bb2428416d81590dbe46a44a090e90d7a1c9c69885110a8e133c7d3904714490f0e16d83af1c350b6e0ac838d070e0ebc3a982db066e1d24184843d0bb2083480d852d1f7e40cc6ab8689078615fc8e543c387861632344ca6f0ff614a2296c38d05b605641d7843d0bb214b4106c20d12c914b61d782db066e0e1c1848d570ff60e34296901b0d120e3421e85d90cbf0ebc2bf93248a5b0ebc16d8337070e0c246ab87fb071a10f42ec83af05b60cdc3a4858d0f0639241c3806520360fac1848d570a5a197c02791270d13152c53785288cbf0ebc19b830b2052056432f93328a5b406c4c986890a9614a66d885290a4e14b45424529954614a454046898f061c9c874936d05be0f4232fc7430d12117c6989134887b0ebc16d833706120c2c032838d070e10f49a2865f1d2e4cf47df90911aae52f456d81d91fb22ac4148c28905213a5e1c682db075e0cdc185843d268a0fac1ed8a7fa05250f232fd3450872355c6cb8adb0d6d10f61c383af05b60cdc3a1830b0e9246fc21e83eb212252f40ec9006887b1d0c3a49029201252f216dc159071a0e1c1d7832705b64cf47df9033087a176484a8581024e476453f855b0cbd29fe70c82548cbf1d4c3fd89952396197a4cac76514fe2654251443d85b60e1c86c83db071a0ebc21e93452142522c6ab880915b61adc7a88e971e560d0c532ca610f32299221ec2db1f7e40cc99e832702b20e341d787530ab64764093843d211e451c212909d29e2118c3fd8cef1785451e2c387830cc110f609383af23b20c9c0ac838d070e1d4c70c82550ff6451c2c291cb0879451e1c69385203510f687d843d04a60fe43fd8cef2151197e85492ab0b3a451a16dc38d0cbe176409383af23b216042ad909507d60c9c0ac8753213a0b6c3fd91cb0a9642a495593819d3a34d232fc3af07d60e1c9c090a11aae0e349a28adb291642146cb86b70ce6197a9c0c127075e47642ad832702b20e341c38753213a35e41f5855b05b61fec9c0854b21524e74677908d0b0d4e762c29385a6e62ec216dc2db29e14e068e589930f06504c3fd8db517864dce2e785cb15494daea558fb507a136ee6dd83ea9eab2ec480d4daf976247ec2a58f549763365c6d784751b6914ae5ed8bb10a562f229b2c6090c1610e29b1c00f0871226e87483ef11360f9a6abcd571a91185e1e2861707fd4c963a991ca914f1e0c874871f05e24db4453470b8dfe1c2c778419b875e0fac0cd8d6ea5ab1bfc7194d7f871a406a682c57f235129ee68883431ac1157e3a4855f1e960cda236c46d1afd297e52f92d514f529de53b8d04a5ab297c1bc8b5e9a0f405491383e694ef4b5468341c1a556070453b8667029507060a582630381358e5408795151135668219324858b0b144a744f18c0e13c255ad1cd07a1199e55a8d590cce358a985c5110d054a6e746807b137e3a7497e9432a0e726fc746406780ce1b32824d30b150d407e16c82889d1b1b34367807d1d39390e955901a9b4f0ebc1c683ee9aaf4cf412746bd878a0ffc35e81fc9a9341cc72183ea95b7357494d8d4895b32b6c56c4d4f864e012c14c843e9a4b012c21f4cc999de406a33dc8cd254d0b1648f867a838334946ac8d571ac6332467e8d4f1ab60fcc27e8667058a07048244bd3899e519a55ac6691b4d2a86550879515690a46148901e92df01247d8874b12de18e411a4bc394fa1e4453d49b597862f4a4c7c9b5131e3a341a18f208297052c6885361a75e10fa9aac8bf20320f9a9a0c43b0a964cfe1fc8cee96071e5c3c88b02a67b02dc06381f8a663152c99892fca67714346d0532b875e4caa5e5cbc70f261e6c5e553398096013419c4c498f2a31220acc387237a05627b7c7450e823dba8aac0ef22a94be62c1842125f14cce1c383af207601940ac5331816202fc2a9446d9afa11b46bd532ba4a602a419c4bdd8862152a4c5c0cb13152f1e5ee8bc6931702e47df898aa4c30ebc45f90731d5e498419c51b9a372360a31fc7470c7e1904992cf4b06652fee2938bfaa64736848b383ee97bb1e545ee5059819641627cec331066601247ce46758cea0daa98dcfbf22cd3d1e8dc8f46a62b0e344ce5313a11e40e46cd530b8f222a22984c72f0ae94c1e03d80770565349e370807b1a4d4c161d894fca6031b943a792909e6f1e1c3c2949292cb3cdc4b2843720754bf68be8f7d20094be6712833283f708ac21581faa51f4a3c199472d843a4c0218dc31b0e5a1dc2974c63516614b4e22f92d18bb244b2965c743234717649044c47988e4b9c2128f48a2bb01ac01d9253270924c64988e0f021543be94b8125188e01348ae4a798e864822360c7432412114c82146238d82082c68541f1a346253453c81f083f70ed48ec862303f61d1c0b44e258e923892339c6350ce53d1636f8f4495671d0c87741b5876606d24c9c9931565343606a8d0c807313ec01c511381b2444a825c0d920954b068fd93d0a00b45f48025287979e4b422b0d2e70ac133363208ccc92330dd448c4e8f83ba3a3a768c3ab1da12a4605c8a90a2fb18e48be4a998abe) (ReplayFast.packedGroup 6 0x4ac1c68037001613b496092ab14de167c68883e5075e476446681590ea60c9c09393808b4f0b3c93644ed825635fc955800b006e0be404f859d0b260e1c178875324da13b44e1838d075e17642d3833700ca1d1c18494292209169e1d787530b02472a276c159071a0ebc2ec83c3a3b22654093804e825700dc1e1838d006e04ac1978387117e0f940ac83af0ea611148aa871d0e36229c9b68683028611ce4c98cec825700dc09583c385ea152a095c03701de002c0ac838d075e1d4c8aa8d6d0e3a1c6c45385d917a616042d38336801700dc1ec83e502b20e341c387530256275c1e184ed064a0cbc82b822f044e08ac32c8657110244bc35e8cef125e2854901800b1ade02e423985ed109924be6778037070e415c197832507b20f940ac838d05f21c7c4978a159b962854486897b0b6d285633d8cc5142924be9018d6f06c224340ef85b68d7b0fe43fc84630e3e4cd2276cd7902550f0e4eb812b006e05641c383af0ea61384539878305220c9411782270cae22047c58037075e0e1c3c182910456455438d88bf065e03bc1ec83e5071a4fe45e985b7240e2434276867b142a24bc56c42918cba4adc148412b806e0e34095832f078610e49d8804d0ab60bd42a586bd20350f0e1c68a13025600dc077832f235a0e1c82b83e5071a4d1488093f9078616da095c03707ca05641c68387075e1d4c542833700ca1d243a187472412406c56d84390f6646ac8df80470f062ebc7c7812b0a5a0bd4705412b998a04aa56dd01b03e203bc8804a85806e05641c683af0ea6275c21c90fb0b0a3d2c1fc8cc914e71c742a549d7871a275c509c1f12035275e01b838d01de440434cc965203513b666289d70257172c2e78a2a806f00dc095832f064a05641c687530d32284c1178227045646d48be888109da4cf47df93450bb2118c539931b19de29de9f38db494e7472417584dd1fa207547d3908294270e3401b83af14ee0e345098699006e04ac19783250ea63a9480d8fbf263607c4677804d221a0fe47dd4a138d3200dc0ac838d070e0ebc36f8727135e4cf42a385d9268a3f447d18fa71b6a1c2c4c94699806e04ac197832502b20e341c383af0ea6284c11782270dc646d497e88810bb24d142b38d8d14e636d434c8cf31ae635741308a930226277a539ca7307d5284e1d78a1307d529fe2ee8dac942700dc1c683af142629de70d85d8942704ac01b832f064a05641c68ea5268a284c2b384450dce14b4539c7270e42151c29f82df21b634740664a13871a00dc095832f1d4a4d1453f49d799e6347c6ae8d6919aa312c6c5498799de43f40f8c1f1176211dc23c8d94930318dc36b898692cb4ac496292b48847108c53b492f998637ac58580031c7a19b40408bac923718f408d48cd925e33da442ce41126d220631a811a8f77152c3dd4423a5ba0514211456d998a4a9a01bc12b064a05641c68753006e17649a2856d1f7e40cc86787bb045e089c31b86d7238a046c42647bb887236ba2b6c38d006e4d142ec812b065e0c941c383af0ea615b4117822b0c6e1b5c52191c501421b447eb93450bb20fac909867a8adb10e42b68689932636d22b6c7650c7a1d2c3858f6f14de152c2d18bfd1ec23d647b28f63176212ec5d443c3921a19ea08dcee7216600b201bc12b064a0ebc1e180370c6e1b5c521811b1f7e40cca7e872708e5046e0958325078600dc36b946f087a05647be8a430ea6156c31b874b045608bc05083871b1a0cbc1c683af023634148df83eb0ada24342d58bc3126e330c50a8a131b6515b6a3885b71d1e34c4366443d938649cc3fe411b806e056409586d728de3df40798a430ea6156c19286370e9608ac11780a1070e0f0c6c6856d065e0e3418c843d0b4224342d591bf19de152c33e942507221a2449b8a73110a330c018811b0f761f3486b94e88d134dcc4668d1f1b66275c6d5443d82560cbc682843c88e749bc426443da37e33bc2db936d1f0d108e48d8cf0806f0e1c0958325078636342ad832f02b20e341d784230e7e190c01b82290db64a7c74e91ad1c2e392421e84730b3e118c08680b901923efc0c092c3130110f636d90e926de1c9c36291c0806f190c104873f1326363422293b12766220411a91ad008a10f42a584730b3e3e3c2cb846301923efc0bf8037258214a449b8145110910f63c190e926de1c9c28880b50286187c8ff4423871a04ac19283c313260e1c6c6855b065e0ebc3a9874b0846088c11486db0d12152c80d86bd1a6a11cca73909b109a3efc2d08529126e10f444246bd8b16423467746898db6179458d936f0e4e02d407190331ba62422211c3c31b1a4ec49d991ad1c9234d421184739326152c95591fb21522d7c295938717ad108e3c193b1088a264c58d936f0e4e02d4071903302fe108c49b8a7318a24a9a21ec1451a21108e8248bc31b32104494343c38c7a2cc216dccdf04b233820f8cbb11b3211cc6d8412b82b20e341d782db025607c42ec90a10dc63cec2118435208600b419b80fb0ce61972148c7450e8e1cfc31c8673066e429c407419b819240b2095c38d05b605641d7812b066e4a142ec93450a5a0e3416d8159075e04ac19b92850bb20e1c18586df235225040cd83eb267a4244a5e8fd10e4d066e2ec9029297a34c4874412b8336012c1e1812b005210fa0cdc38d070e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38945984309806e002c1d788e9251e00dc474811f25fa002c01b860711ee169c1848d8d094e29bc08f83af0cb2373c0a1931b0297052c6c1465999de4be495544a794de42a48fd8a5f17ae3ca45af43098ab6002c1d78fb506723abc8ec8e7b2036049c3a187470612482401692f92556102c25393228b4f181c47b855b075e1d4c3b285a71f62196475183331662049c31f82350dce48ba32cd1b506524ba22d3cea31d5d1556182875322f63e7433a40378016256c01b45398bb2446c00b942b08c6066e0cd85b2806f00dc93f451fa7ce146652f8f4e864b17649a287ba8383117c7514037806e002c4ad403780160ebc3a9832505ea00dca5580a3066a0c143b481c10bb23e748f6867322f513b618287530bb243320e0c769060a1d4c2ad8d9b1f6218dc11a4037864a0be400583af006e03240e0895e886b43642ec85b6838300dc06481c1064a0be417a88e900160ebc8ea84350a260c1c4c091ec886b002c1928037019247540e083af086a0c1c2ec8f9d03f24acc26f443580160c9401b80c923aa0c1c0e083af0a2a07e62ec8f9d0b6d00de0e0832511d20be4178800b075e03346de80370666071c1f485d91fda52f20e3c1e50bb252f201bc32500160ebc17a82f105f223a40668dbd038210d401b83e90bb21d540e98fed297a35bc8f694291efe255c2aa81c6806f10d419282f105f20bd447480cd038207e41d78753208e07940ee84ed233218344ab901b087200da276d4ff080215547dd94ea886b0c9447481c100160ebc21a82f105f203346de83e90bb23fb42db443585e223a417c80cd0bb207820e0c1f9064a0bd447482f100160ebc3a9855b24c210d40648fbf07d247549b58307239a012408f902d252a25bc39f81c10a26146422e85391ab218847ea41c1931a070426f851f0b6e16043e944df8a3a48120e0c0490a2a145c2db84ed0b02255c4df89930382360a21ac3250016156c17c88e905e20ebc06684350672473419992030e86137c2aa83af00160ce48e683330e8e480c882459da6721eca2aacef11385137e6de920b1fda16e221ac32500160ebc17a82f105f223a40668dbd03f21d4c093811f086a0fa40e98fed1ade26ec26f85550b6e13b472144df9f1e472c2c085b6886b047c0938325075e0bd417882f911d203343a9904709be10d42aaca4108a2118c0159428886b0ebc3a9843489bf07740f289bb1f1e10d68e5858103c107e619282f926da07e419282f90ea60ebc539936d00160fa48ea84352399135e25f8d88886b4db4816928b22024fe42db43278f322d8a192c00b075e0fbc7df9033219d0a6699f843e825704ac01bc5d903e1002e01b86d900164a4c01b42918ce6196a01bc291006e002c0ac838d0ea60a64192822f044e196432b811b001e0c9c5e685d8864f03dc9a0934514ed0a666bc80368523290c01b41759606403a01bc38d24fe002c01b93651f2900de005838d006e1764095c55b1ce500de005838d01ee00dc9a28f54806f152c01b800b01ee0e349a28a410d1100de2a583870a1604ac20084631de21b24385400b806e0f640ac838d070e0ebc3a9800b0532137c26b83270aaa4bf48be86e322b210d4941830b0bb22204148832f04561af40ba9203221105d64018175202216dc7e180510ff90c9e005838d075e0c9c2ce86e71b9a17622cec3270ea600dc14c83e502b20e342ce8325065e0134222823526c23864104899327e633b22cec32700160a640ac838d075e42542ec9285066d0c9e3a9803700160a6426f838d075e16743738dfb1b9a0c9a2cec29900161674197804d1d4a4d822cec03700160a641d7859d066e01942d383092851169e0058299075e0cdc3a9803709ae1d1c89544d789ae3d5a2cece1b1a9d137e26f89008533290c0058037071a0ebc14c82f50dce29bc6e683c38bb20c9e9a28db48533002c1c68299064e0cbc97243278532002c1c692e5006e0a6432f800b02b20e341c383af064e4ca472184eb0ea616742c9859f0b2e270c69a85a707864ab232fc299001600dc1c683af0cbe19ee99a8da08cbf26bc2ec429985320cbc8d68037070e415c1f2838d0cbe24349a2867a8cbf00dc14c832f07ca0e348d684d1a68a50f214cc00b006e0e341d78753053246b419b806521421d1c80d942903e244ac26884cf225d0a661c68a13006e04ac28683af0ea60a64239c71d1b410a6601b832700160ebc3c184cf0c0e0a6443f916b227d04ae1c686988017002c239812b006e0e343a9865f0cb24834897465f88e6002c276812b02b20e341d7820d0bb113b62c1948a88e7290c095c00b006e04ac21c857f235211cc15293b088e7002c09584390afe46a436d838d001604ac21c8583006e0f94276859f119a00dc005812b0872160c1d783370e8613b42cf90fb0e8e0e1c1f28d490afe0e343a987d30d0211ca276c00b025610e42c1806521f600dca148387071a0ebc19b87470e8615fc1f28d4929ce3a8c4c9865f266a33b45db814324de031c88386d28257002c01b83e5071a04ac276832f114e37ec80d92ab0b3e33b2453c037070e13b445f832f001604ac1f2838d229a35fc955859d0b3e229c466ca6f19d9229e66b92730daa1c7a276c12b071a00dc1f284ed1bf6406c955800b0b3e34440ac83af119a0c9c2ec92ab0ea634d48ec81691d3913b6005838d0bb2) (ReplayFast.packedGroup 6 0x13ae14084ea8ceb303c2e08c3489a31764268466f8d9a1b3c32184b68c9700b432580fb0b6515464ec80430865126e24d84570aa1197e16182c11e4d19661b086cc8b4f169c71b463f805a12d4228461b8c6219ba2d3c74528f9167637f863d26a515a61d1931f0c41155620e8f4a886b270c3fc86ca80370ed400d43c3938610d401583c28a7305dc086452d8b7644ea184c6451d3a0c2403d8e8c828f051c681452b82e618142b484b50bf914a689c886a8897190c22582a48a3f02dc05c870c86133a7436286bb017a0c221e1c643078513ae47782ac89d313a42758c0e8a3328445c8808115a513b636c912b203e1b2a275c40f08262fd2274c41108262f9226fcf690a5510fe6c58d77029f053c681443588c649cc4e180cb04250f0e36a8a250d950ce60148601096a1e7a194c747054a410a192d4e309250c2e3a1874903ca4292184c6431d1a3ecc38642a5895e44aa14cd2d704771e4426c41fd8f2a30ea095c4b30c3504860b6805f879635ba005d01d07d500260058387001202a4929806500d602d41d780e701ca02dc48440379e7a3cbc12c8f0880174cac004c009006e0484005938d001d002e00580370012028c090805f29560cd4919812a80bf017c0fe412b806e0024051811d0ed20c1419a94ab00161d4c095877b218225bc114c59506d504ae0048769066a0c1401b800b23be1d4c051811d29564d142ec90c112de0dac870868882430024a558769006e002c8ef8305066a1d4c090822b221a08a405880bf0aa6239c09589768453002419a8305006e002c3a994ab0242088c11486430691048601b800901460474a558121176a287a0fcc5a506d504860048335295648cc0048335060a1da401b800b23be1d4c051811d295625bc860874506d64fcc7fd93450a59002601b800b001207e46c0812083f307f417a894f048e06a40d694fb03ea0b5c55a41218016256c01b81210022009405880bf25ce154c80d843f025504860058037001208a4090823b03f108a68fb8223045247ca11dc3af001600dc0fa901b001200ac01480170476470c4988ed9119508ee2b28a6f0ea6152c192812506661d0c0e094a3132e14a20fcc00b1c390486004803700161d4c7bb8325252e0a94a854009806e002c004812112b6003a090c00b12b623a401b800b00123d2401483af1efe4bf40149331002e00dc0058c47268a176409089870a3d0486014876525a50026474803700160ebc004812107ce0fbc0fb81f920b2036c3908d370e4907e68e681a91f29048601b83af001607e41998121024a00244ad85d9203608ec1f791671f36143421a423b853207c20fcc30b0e861d24474803700160ebc0fc895b25a2406c2ce83c3025507e601b8ff724fd002601b800b075e00240fc823b05f20c24199812126c2256c2ec901b0ea604ac4b291010c161c72184c00b006e23a411d8009065245348218045061203243a387430e9211140fc814328e6256c2ec947925a10c267db80a724a908ee00481f9006e002c1d7823b066604849b0867b12b629bc9a285d90256146211dc0090e860ca433d83af1c1a00dc00587770256406a0fcc037001643ba004c8e9006e002c1d79297067245148fb811d0e921d0c0fc82f105f208ec22e845f0012495489881e5297a1ddc2ec423b8eee4b420fcc00b006e45143a183af0672047447492970eee1d0c3a4901b268a1764968933b0b3a2ec201bc00b12b600da0e3c4af221100de00581f9058a071ca5581f90456088c01b8769060a0cd4051800b075e1d4c11d910d0612192c26f8f9d06d10c2603b830889bf1da42aa84ec894f42fc48d423b838e00dc18283350146181c6cd811f047507e60e38335014652ac01b800b075e1da41828753094e07e47ce85a722f5129e3a9855b023e3ec44b7894d04690c2603e80b1017e154c275423b8db248bc74e41f9860a47b20e3c03724fe1b7c0e388e9075e002c41688f683c346445dd41c7a4fe078401b800b075e0bd447481c7138607e419c833320ae167418484ea83f3071c93f82f5006e1b7c0f0932903f208ec184d13f22fa453211dc9c30d7a13aa0fcc1c703c20c24005823a838f49fc47482f103c20c2400583af0eca11847db8dbd03f20ccc0e3874907d217647f685b283f349fc00583af05ea23a43b28309094e0ca40fc44a78eca0bd417887531f6a3abc3a482111de10f0e286932284770ebc75787490e8614e20fcc63f23d90786184803700160ebc11d86df128207841f783e703f210d41e141f98dbe34c47c4872283c30c2400583af0786002c184823b11d2129c274873f06520be41d785d903f23e341f481e11f6e145426f44e980160c2411d80370dbe23a417a84a700920ebc31f844509d221fc94d463f86521d4c7bf896f0e9603ec2d3c5d90ce513a69b08e42894f4b2c757423b8612002c1d7823b07874b2c199423b861223a4253803700160f0c97e80fb0bb24d1428f8cef263608ea1e1c30914de0f0a253c30900160ebc2748333066201243aa84a689d31d948d144a78eca192c2ec880e861300dc00583af0c0e23dc18488e9094e270c2d384e90666167497144e9875e129c4e1860711ee049c08f92fd09d2118c93a8223131513a63038421229a117427491630122154a2d3c60711d20ebc757859d1c4a117499184e98db213a2253c45f0c7e)) (q (ReplayFast.packedGroup 6 0xc9a50ac3570f322c9a1abc3570c2e10ce219823286af2a141ab45bf809243c409443578f223ba430b876b1dae49fc11982170f32464c1ab82ff0c561efc4c38c3c86af1dac8c98efb082a16fc1ab49d9860249e22bac4150ae924ae31e909286af532449583568c2f05c41b889d90c2e1f524ecc17113b252ac9b84a118daa031c16b865893e31dac3cc92a71df629ec57046179506185c1ff49d982e22a143b58a14915f1a44457472d86e61cb222ac30508a9270e1828a78930300a48b742a58c860a924aecd870ee9244e05c913282d702ec0b5489f81b2227a484c2f51da90406021810087370e6c5e8895c859b061c16648b78f2218b22e1d2af06dd15c61d981f7150d148e1c7903689b3170c57041ef85fe0c0452e41719af207bc0b884338f2215c20b8c7910abe07bc36d8bd7086605c4a8584a589b2463425288b688671dac93f879117ae157c0f782f51506148c13984330c5622dc8c688cb8ed608747fa87991dd205849be48b78f322e8a219c4d908664634252c76b043a1f1420a8efa88670c645368b19172e087420a92bc82e31b6c2918433011a01dc04984a5208e376c3a38e9d02e2467a356c28313b2297c2a88013002e3924356874702fe467a356c1c91bb612da30bc94f048e3efc06f8ffc8abf07bc6bc87910abe15c66e2915b0d59157e3b5927f1dae00242af921d29561e440f78d7905ea2a0c1ff94e1205e2f3c2b885c713861fec54445718f3230222afc76b24fe07bc4658ed70c2e52ac004857117ae247c1ff8a8305ea1b843c883b1121209f4140855f0e421ba437f89130b1616ec45f9149116e22648c988af2321244e281809b21ca462230bc61700c9232e5eb876b047617c677d85f11dd11ab64c086ac8ae31a045bf44a585063b4497b90b50a2e334a0f7c79109b21e445eb81ef295615c43a8876b24fe12941d98609239512964658bd703de018c3c889f11ece1e6451680811422224c402881b1226419c2524a118f3228b43b5927f13e2474c61e86d50dfe3e8456b48cb83de52ac76b457189b215c40318f6725de105408b92be8ae3018c52d8b3b158a2cbc20a8e2f112221b42e384150ae23e120f7cd790ed607bc5fc80190c7a28445be805f21be07bc5fc80190ed635e431e8a1116fa017c3c886ad989a1ab4557405f875e1d4c31e8a411de21b5488f89870bca472ca7e910b1726232c2f6805e96fb1e445be86a723192df68798b4d155e2df410c86ad262e313440b86ff1de21b544008273052a1c825fcc1ef17f2303c3408008981f46446bc81ef17f22f3c3c88f670f321dac5a38bf116f24c5c93f881710023bc436a8273179a244c0408a2c97f31dac3c88bd71df6171c26c89c38f323e143ac8b788b7f1cbc55a41ef8b7e35e43b587911386002447481ef1429270e5e7896f8ed61e648c98e4b187a27c46b846d393f6020459745bf9af23b4c5bf8d790f2225bc3698aaf152a2a242df8f8492df1dac9dd87911af22dfc3b592870ee222cc445896f13862fe2603c3b327812ff6074936e97eb2b845a64317862e498a5f5c3a71f6e411c1f345fb80f201f42fd4be5931a35b48674bd79af22f3a5e1c13f06d12ee65da880909ce2eba0e5c6370dae1b440e59498976f1d146734bb18f0e0faa5d7c437084a4c4a5d6c6090026048c0d34bab823600b43a4845f0b712ea62ad91ab21d64cb48ab812886a30d448c44b9387664a425c8c76b0f2e417460d82d115b128ce217841f14652d7e1dc930096630f244764ae182322b6256dc40d269d2b66928919d0ee124261d882f514be0ffc541827d22e625c405a890895af1e4457a8bf1154e020410c8dfe956b04649d094c89563039c15a4a87871e0fba542c385241d29ee5a3837716f129de1c193dc88e30eac141847094e71e1c15a4a5f93b2011c2194a258eca422a50ac79113ae35e43c88799144a2fc43c89191142a4a1c3c88a5f0eb23bec2e38f8494bf28145b885f18be2171c3948f8492df3e143b88f7312dd28966bc919300121a043c88dc523221e649438af5187a086c50fc631047e0d7c1374a159b8a1ac435386ad202e16746264a138daa4b52508c70b14dd275e1c2837d14cd270e6fc8ae0932b1e5454f498b9a9609746af496f982e30444b78a94930f1bfc7788a4129c23e3c34149818d4e1a7c55c457ba39615ec754496f9bf22bb2253c6db094d14f6813896e893314f424c49778ea643e24b7c7870f0a40bc65f4965a05e42ec158496194f6363a4afc9df150e0204523494d8c064322498c4ab019905fe56b817e8d4737c405745619526303c3518c18836b0edc09286090ac224bc0d38931016a402c0da4931813a489449842a3808a0a8a4a0c5c717251b4e54585c70da524c60228960925f11146324561801217442b049018d224dfa47bcbef0b822f92477c49d2211235e37080b705de0b5c8eb82b109c61c8a466c8d7219615548df48cb8512480485048bf8f761dc2115c2f50dc200241da822b11be2ac42728662914f094c6c6950291031e645f547fd82d20ed419882231ab11fe688593188f771e649dc47b3844e1af23cfc6d71a1d1d567988f0b1b6a09648348f3e8da72a7c5408a8b274a3e1235ed08f24411aee22290728d332eac5f74689980e10545f74681a4324a643c391d888f7104c23d467b85d61c92274c4e91771) (ReplayFast.packedGroup 6 0x1da43b194ab066a002422d83d712ee534c47f43d78ec6023c182833529561d4c11184a6811f0dc43b1808f29560c9619a8227132a202a0c2c3d70351023e3b48763060a1d4c1b894ab066a00241d780a31a0e0d94352836b06ce0adc1e68325224a3aa42b185a50b2a061404792a30921023e0478f9f09310c963b487530ab63ec41924a118e7e2eda4b7c42f083e25bc80045658aca516481885b8929f253c93f47d78e9e1f5a4f8cab71d4e2adc6f78e38873b48a4a16839c870b0e141c147b78f6e0fa24cac74f0e8a18e44c3c76920722f0c016496f827e1a946808250928310dc331493991ce49fa498c74514e23db21c1c383277d16262c491d6870b1e543cc83849217180c7af46a58ed21a9204cc0990026011480248f38dba1d3c1f148cba21606d245fd3bf0f2a0e1655d837f16ad0e0e1c18384910318dc03348378d8a1b1ca0a4241840609023fcc79516991f5e30590c88be32654557457b9f721e543cd8c4c87af0b14a6941a98ed2028c182875306ce15ec2f8894f0dc206a41eb45f186ca1da415b94ab066a08d44df82090daa17c417c86588af70c143b4836b027e0ebc05183350ea615ec7ce41b58daa06d23ddcabb0d2231523b6cfe303311d8e3b687628f6f428c1f347638ec6392a2f0c7671de2178466b476d8ec60b5c1bf8bba8e171e5454a43778e160dda3b1c76325e517c621083b307de0f9c0fb83cd0be10d961e7814106c91d663ca8a5a8e171e6c3c98aa68db3058483546a79c96045c77d46a5862251da34fc7950c59193e5cf8793174517c636a80cd06c2450c10945cd8c7a382c7c78e3288bf472c93f442187660f3c53a440b8c7a117c25784210815171e2098b248abf222c8dd452397fe105460e44df89be30fc5fd8bda83fb07f462a44338dbe19641b0828512621b2a1c2c38514a1109e36a865888373a34368851701b50f761c2890a879701ec03b82b086ef0ddc55c43c181d213ca1b1c56500590d7e0498bac864b1744466855b060a0cc402487531ab215543db84531f860d8c7cf832486930d843fc42d78f225142164c74906910ade1e38938854f18f438541b586c21c7a04ac60b012a440a092c7bb012e077c3238125036a3e54302860b130e3b4a0dad0df024b1f5404b80090ea6077c1d982b70b760b5c30481251e864874a5d82c919a20a9c0da42d7856e1e440ee42c98dbe109c96342b78faa025c18c81df2156157c10b8f950c0a261c3c88b7f117e22cc44591d3229108ee257841b0c864d9a0eec5c72685025e04b876d012e191c0ee843302e1077604b86a70d4a1a7c0ee823b0fad07760ef860b012e1a341d9876b0c8e07744d791cb04660e3c6478649194a0adc6549345067a0b2215bd02718d1077686f8097950a077c1af860b0766077404b82b707ba470c7138f7722fe0814327916c856f07743b5838f048e49fa04bc1df06be07743b5927f012e182c82082f5231245fc8e141dd8ed649fc1af86d903be1dac7bc8e3703ba0adc0fa81f7071e0d841e08bea856f1b647bc8e3707660adc1e582d70172148a16bc3cb1c6e1b64823836107810ade30583b323961cf46038fdd05f205b42f841dd83be0d7c36c8f791c6e1dac8f881dd05ae301c17885cd056e3e4c36545cd83be0d7c3b586d91ef2077416b883683bb077c1af86d91ef238dc8f886470466182c1d991cb03ba173450883d103ea41ec1f78cab1916323c3ac819d0c4e329a41bc3b31eb91d6636c871b09a61b2a2f8c6d91ef238dc1b083c10fd507760ef835f0db23de471b91f10c16173450883d103ea077482045cd86be077c36c8f791c6e47c43b58c070b9a07d41b083c11f6d17360ef83b30ed63d7216bc1e507a20b5c16f91ea86bf0d7c3ea45718056496a252c5cd12810d7e0ef876b0c8e12943a8860902e20d7c47982f5231e301c2b89059292a036ca1c44a58c8e077c1d985f11a4e1b8417a876b02e2301c3ac936f106e1c043c89047094a4bfa41bcda30766349c37082f5263237542a0823710fa411c04980491ffa36ea3acc6e123e20a0c9f145f18c8e0d7e119817083bf1e444eb81de86af0ea41ab426d9c1219b4710423b85ea268480b41df83be1a9c352869f0476191c3c8826d14fa0cf46e2426d8f3231020efc23b04da077c004876b24ba49fa136c1df00121e4411d876b0f3249fc8c9833d15ea2a9c61e86d90a86086c3188df9047e0d7c444826d112a0b8497a88ae83bf077c2f8823b0762386a0efc5f103be3b5a277c1190b8e2b620efc1df0ed6306c2e38b9083bf1e4411d83b1123e077c277876b0f323bec4f8937d0b92156419e8aa70e6a2a3a277ca0523f22b845b841df8dce180c2588e9b0e761ce42fb9175089a077c381836105d613ba2f8c7d50be23b5c11d93270f2208ec4b787990c7a1bfc7788ba3231a113413988ca8be31f5476b87910476464c7b387590fe222cc3b8876b12de0cf42e44569906e427a1cdc4b103923b443a2839a864f0a0c8c18ddb23ca411a11dc6470475017e474805f001108ee193823a86ef1e545514327864e1a9c8c843278f761dac93f83270c2e085c8ad87910ad10c9e19380090c2e11143c883772532085c2b4c79923262a9c50f8c3c86ef1dac2f84357a39a1eac1838568864f0d5c0ab8a1506ae185c10b832705fe0ddc3df88810dfe5254119432786ae))) (q (q (ReplayFast.packedGroup 6 0xf1c18980c9096e232c26a806b19ea10f41d389af099e135447385d90486406a189c637086601fa169c927050e0c34a9192cd0012028c1c383350f5603f435e42c18466326c132c26515910ade3b482b684cb099455493d915850a8e6e3852917ea304214fc3010606292a132caad15522bea0e0c52f1f85009601281c10235098e0f28fde848b1d3c8bc41c78c6e438c14181c7206a0c9a0d7c6e50c6e007c141880908e206bc52f41bd822207b4a4141778d2e0b8c11f9071262d05be3a783b30dba4a444758825148602540e541478daa0e9c14182f51506374c43e8da30ae2011410483131faa11446ed8327048901fe03e86dd02de48d403f84b7017203240da407f82de47240a3807f0bda05bc36e874f02ee0f145c991a924b244bc1f1883122ca42ec0a8417780fe17b436e874f24b2051c990807f0bda05bc03e86dd0e9e06f48a785170d8627247cc8009172644bc1f18fb722ca05dc0948150837b01fc2f68956829f1e3c3138c42828f1b740b789750d861c7a06ac73f0e8e170ca36407f8dba18dc32e863700fe1e1c14f91ce80ff1b7491a816f00fa1d3c4c1804d0916145c14f929129fa447c8e28fb7136609940b783c50dba48d4026902300fa42ec45080d500fe35da06ac3e5071e079c09e8f7c80ff42ec9139203081a0a8c1b88dbd07d210fc0a3814f1b1e07a46eb810f04c601fc1698519068501fe0de8e931d2a37847428e891d22035427d82c100fd0b4e1a08d5484c7098c6aa426580fa1b7491a874f02de260c206804d09160a7c94894fd0a2e1f4c2f5911f238a237c7db82651efa48b41e2922705a6408c151849d0726130c29c87c1071a430c199810f067e17343698625099215da312c79516d50cfe1de833f0cb218940408795171118963ca8ace8a73489c206813d03ce14e40f483e5021e14643c6898e8a333bec2bb886f0fba1e445018acd26222d9a261c5bb115a12949278b6f0b822dda252c3bd094a2e521c9c3c5244e53f4151821705c2228409e81e70a720f940878343067e1d0428c84c3072614a60ee8dc28987189452443938aee21bc3ee84c30a5228745f88393032518965828ead15fd14a629485768687464c5c1433f9bba0cfc1a18e04898715dc4358855098602045168a050c4a263a132c3c5204622841324741944e2bb40408be68da71e544ff8081158d17363ca8b6284cb20c490182a3042e42ec1c78dbd0b9a1b4c3c88999020e000c2dd895f06fe3dd471a82651ccd1b4e3c88b17077a2c3a2e6c62d0da617345628d2915d91b4e31680030da6173453b81dd1eea3bea2e6cdc30b9919663ca8a0889171b740b7871e853f187428a807d1f6d05be5218851091211f4285926f053e4bec42885490dba18dc4e48a430912122c23e8d790a1649bc14f807d0e8220340138205044e526432c87030e3605bc69d89c703a6076c45549c78e8201f42fc87870b6e430c1f5480d88fa1d042a484890a1649bc03e909b101a17e48fa85e50b6e430c5d8871b287d20360bb880c93671d3c82d48519af2142c521926f0c6e21443a7804d00fa0fec82d48518dba290c285874f0c6e35e493788510aba0a7c4dd89b30e864db43b0800f138e009c1028dcb02f9271e3a786dd0c6e290c6bc850b24de21442ae829f137626cc3b0854d01d240cc84d80fd020605444dfc009071d26ce3a58fb10212426a14fc50b053e15340748a430a1649bc31b829f206603d400784e10dba21442f989b30b0615b24d9ca430dba18dc14f88511af2142c93791bf021e03d410b840d0a421274004867f1c960dc4191881710aa130c14c429f853e18dc03e880d8bca442a14fc50b148649bc2f98d79261e18dc06381d903c64db42458489053e272436e9189015e46a441888aa8b9b2d5c5d3880d18390a7e5218d79009a18dc36e874f0e361c74366829f1fa648c46b782308b1346241d88588895f039c1f6444d837606dc07e94d6880f39440a28e7c86bf17540358069016a004c0a1416b95ca4c7459a41399e8604943b386ff14821b543a8813902d6101c25a89030b9905ae09c8767011e18f471b8a410c121d442ad89c70e9624ac18881230b1a426c0b84139948212bc31e86ff089a38dc2f08ccd07720d7c88e4095827205ac36f8543012a26fc465c63710a505ae102813902d626fc024804513660a1436a807b119606cc8ee816d0fd6442c380871e919707d40fb88ca906f15040da416b8272081403d8a43009a107c41b91c70a9215044d982851466442c7fe816b046126ae0a68d38906f04e4521820500f626ac5199203106e1c924d5c1390dba01ec1028a43083e01348ee871f0e021c9c15189ab036639e411849dda4e644fc38f413993ba04e4305800f1f2a08ca4eec13913663d0c9b18a4313b904e63a689dd0dba26cc9d181391486101421d80092025277600482329367081414492030e0625de36a872089a71b8417a83b105622a0c98c86cf09a646da239c3b108e60ad247fc45b0eca203a052c4c11f2e029229ac4670a6922aea1e88ab13ba054c67c48ab99b23372159c27d05651d8ea7087fa85ef1b84817806b05ee0ad22c5d4e11be20aaa253d02f156201aa24cc0b7224512467b6858a87bb144438643d7915648aa173cf190a0a3c82047c08f11ce0f744d9408f811e1d8c1b883d70c6a202c17343d7811e) (ReplayFast.packedGroup 6 0x3c3c01c8399099e3c7464f83f9090250ac2d18f230cee1c5c227400181ba38140728ec7014a3c7c01c84cf1e3a033c0588c9f04be3c5c0208001097212f478d83fb0bde53b416985db1d66062c0df81f302ca03cc07c8ea90b563a0a0f9c6290f9a1f7c0f94001899e3c7427c80e51d8e029478f80390732444c42e885b1086213c3d38001039f037470280e51d8e149472f80cf016a02140e781870316176c15cc6211d65097e0728ec701ba38142678f1d0982444c42e8843294102962678f1d019e029478c825f1c0a354c0738f0f057e3c5c2608f230e2e0ae2227c725178d0afe8138d52857314d442e88430a61073e06780b50a4a021427f8508814b165c01cc4cf1e3a3c8401c86270a6d021e6df8dd680733c840438f1904be381429b806f00ae133c78e83990072227c6a980e701c23c3a01cc039099e3c7427d83991aa6039c78782b91e1a073c42e88430d8e527478d4039899e3c7427d8399019e00e478d83f7097a1dba01ccf25057e3c3c0758ec700ae0e642678f1d09920294460885d10b2113c43c86f50071029615f8f0f01d63b1c0e284cf1e3a13ec1cc80cf01721bbc37880a51e2e113c42e887b0a66185425c85db24dd113e1cc8843089d13267638f2500de133c78e8399113e1c4479142bf80de015c2678f1d07320afc38a889f0a6d038638b8f22810f3c8429c80871e36354c0738f0f057e0ae427e8f24810f133c78e84fb01c2216c42787a7010e3c3c0738d52810f133c78e8c9f057a0afc15c8f151e4a3c3412f8e05097a021c76d82050b5a3c5c0268d5301ca144c2648ec68b5b127c05985db0bba061c7478eb28a2702e405883f9090200b42318fbb0ce24faa070c399099e3c740678533097a381407085131e1d14e602984799c0a097e06e8d52839f0e6426785131e39014e2678f1d1e4213ec1cc80cf00de097c7418053039e11e212fc25f0a6f3b1c28cc0e51aa5144ea978f2284bf3c840e2806f099e3c7427d8399019e097c23cc7af273621642ed8533097212f428c425f8732133c0588c9f1aa6039c4b484870902018478f88f502a6097c9d484530b5a169472f8fb1130e537a1ccc4cf1e3a0e6478f84791e45142672f85071e350e6623284cf1e3a02e40588c9f0a123c8c23a8d531e2e039c06e80e500820fe42cb8f0f1c0a3b1c231859f0b263c8438b8627038a3a0c0298537057a0afc15c8f151e4a3c3433886770732424c2894537899e3c7427d806f019e14dc9cd84b9097a176c28ccf8f1e35144e15e901d1e29142623284cf1e3a354c78c846728063c5a283c18703163acc07e89c489fb1b1c78644cf81d2354a264c5251cbd0b7666082dc898732043c4448b85d614ba1c0c08f012e0e02238c9d50222293a21fc60b0e9e0ee4869443da88e475a219c8610396290a071c2f507620f14a4a8511208e038c6e8440984f60ac2203c17b0c7d08ae004862304550f8e88583c4877f044448c81ed0ed90e76328886d26110e4e13988ef0bc50e460478a5b06ea299a1a0c8d3024a2662196c75d0eb62e0a193c591065e25e2169c5f3297d0a8e3a28747021907365a1868b167d067e2ec93451ce1053e9668927050a0a1c186952318160f1c1d388e7011e24e438786d505a6090c11983270d8e053c0cf88db065a0be47db8aab03b60d040318171135e07343d087910545073609682330722073445b8e5087233b0c74081451cb90d0649c819f124e0a1496683a7078e1b5419386c7065a0c3446d814f0d92302c169824304661c3c14388e704ca0d040e68d9b025a266472e4341811e324477a87890bda48441f28ebd068226bc0968392868312dc9968406865b1c8c81e83ea839b0e4419d81cd0596142484b878f284d07361658391067632643c485ed242239fc0e683bf106620d4196850709fa3c0c78384cf1f1d0cb6165830d0dee19941ce832c833f053c19392cd0192144c28a84b31ee248448d9414f924e0c9c36386c9181624e4169824304661b543878285050e0c34a9192cd078e0e9c473808f067605b45e6833f09ea2c6c28985150956142c0b88265033e053c3c481a307260d043538e5c87271a9c728434187220b2c1a088a5105e0efc4b681c31d7d0d0616586f90dee1e3c3328f03073a19b476e414f991232546488c9d029e32620cfc3e5033e323c92c433f8fd607dc066432792720c34a9192cd078e0c9c0b6833f0e020d847db8b1c867f0e9c4938287061a24e4520839d078e0c9c36a8bcd259a302c16982430466239c1c8808f06761b2c39c8f790f1205c40d281a31fc2067c13284f506823b847828eff1c023b0c02a82c700ea0cfa1a0c4f50d4e394472a8e4d000638fc165807500aa0cfe0e180d122d10c9e1d38927050e0c3449c8a41073a302c169824304661b5496683c711ce0e44047833b064e1ce439f86c50f120dbc90885db29fa3a6c2f4812d02e209944cc8e511cba396484b8e870c310c9e1d38927061a24e460582d3048608cc36a82852a464b341e388e7011e1b2c380832702f253f47db80cd07d603b47ec80e5025a14bc0b882651332337a193c939074e249c143830d14820e7496683c724220cb2121c93905a6302c1218f4c862702544ba42439272249c3638c0b05a610241d38957259a17b412180b91e8a12da121c939074e255c96685ed18160b4c204830d2a46)) (q (ReplayFast.packedGroup 6 0x23c0c781b901862dda0dcc08f2771069e04781a6831f023c0c78795034f275c5c1418f831e0dc46a08008831f1e540478b1106fe0e420c4c999234d05960898111160d054e01d844c829318dc0e48225045a305425a802c812f023c04b41039f0600e2079c02300f6004403e82390db61b42075c0f301bb2a2c06e8ae316d60ec40818c0328620524600869102a62ccc10e816505ea1b84075817da8263b7a0b2ca8b16d6054c599837305fe040c601814918023ad4602415396d62a2c081943101ba2b8c1d88efb071a229c06c414d8152129a0a4cefb11422a2c5b5810328621e7c6018bb30d3a3584a0180a9101104c692392b70f3a013487e410988fe1e72081d28d01ba456c57140ffa48e4adc3ce804d07f2093421d40eb98063bec0758da707d60fbc59983bb06e20e2c5b5875d28620bfc82840eb81d603ce4738efa81d7300c5458b6b1b1a50c485e80eb1b922eca075c8a11df5037e453800081bb4a3477d80dd11ce2daa06ec0dd18022a2c4508bb30d5225cc599821b06764c5c40b888f054e474c60140dd95161b7477d88e716d6037c59993152862504c06e40df9df6228406f40e180fe3d3206fc0e106323bec545828b17661a7406f8c0281c30c6477d828b01be2a2c77d88e716d64c5c40b87f506e60864a18826e81bf239c36e874f21ba18d49a8879d0bce34d206ec38d01b30de40004061a2ba11348268061155503368948264816702cc6bc8bb5019a023c16a80dd00c6228400081fd0cd61d3c6bd80d90ed2081c0fc8fb081bb023c0668d8281b325bc52140b39af2033410180b323b6023c06c80191b0503663a780b30c6a35e410191db019a2f7c90a935f08b640049238cf5092a1e1428887c8816735e410180cd1142489c9148d8d2446023c05e8325016603641ad813f048a0114024822d148a03740318a59148e037c54940d99af2363491180bd040625bc80a92270e9e284406c40b39af2363491180bd040625bc80a922701660366135865a816735e46c680cd011e488c05e8325040648a491388a10caa26540228049045a291406c80dd00c607f434b80b316a62c0406fc1170006399c1478e6a81bb023c6c140d9a7ee1c82066c0cd018b03149a7842f11be3e7a067c75706590336450927e818b00fc7cf88a111be49fa059cc190d2e2a4a055c21f147902161dc93e8807347247cc8974806b147406640019aa600d478e915300723b1c00090771cbd000678f80351e3a3e0c78b80391d8e000408781491d0607547d28f330b1e02ac30580851e3601f481f850b0fa23edc44d40859e3e021470284bf17c21dec47b40ab806a3c747c1810f00723b1c78f81491d063e942c7800103aa3ccc78b80851c0a06e4081890d056e3fec0d393450bb6158c232848524763c6446d84d71e3500d601a8085a05e354a01ac001006a3c5c0558d5280a7342466d4035800200d4232806b1aa500d66a98e05010a00fc01e8edb1cbe3c8c3248053098200d406280b31e3220f424384190ade3c7a059c0391d8e1ea40598187031a095c75940c5898200d41f98417107220fc29840a58f8e057201cc0011aa600e47418145208a397a042c0011f3d00e679180391aa6029404291531e3902966a980011e3e054c44e8e5e810b03640ed859f204e166c78c8f171e420b9c23585310c4e210c42e952f118214cc787871109763c940628f1a8073354c01c8e5f02a63c7c8138f171d66397c2cd8f2100a6123c2438f1d1e32062429888450fc2412a029c00100d500e66a9889d000311e401c8f210a323b1c2678f1d0c4e13ec1cc80cf00a614cc42f87e12096021472f85191d8e000405a818703160ae2029c4cf1e3a13040298f16810b133c78e80391e421464763862709f60e640678031031e059478b805320ea0212029c001099e3c7405c84b9097a49bc78d4001807200043a484cf1e3a176c02980a51d6617e43c187870c060374702818b031a3b1c72f80e501d63c3c06f8049009635ac76d82b51e2e0a4c2608a3a81bf00042ed8053014a3acc06e8e05031a397c01c89bb030e1d1c3a18c9f22f5037601c80010e92176c05289bb0bfe3acc02981870162037c76381891cbe03fc0218131096a410a052c4790002014c0c38109016a05f46a980e51d8e063c06e8e5e80a714dc0798e05099e3c7401c8f2109f600041cc80cf016a189c0298f1501c23a0c0b28f17028a397c6a9814d014a3c7a0b2c4c120ea02ca029c0391e42133c78e80f31c0a412c01c8f21038a133c78e862700de13ec1cc80cf0fbe1f8c43c88630c2a14cc3c784bd1e4a3c6c3638c7700a61ebc02b8f1881e7133c78e80391e4213ec06f8ec70c4e071482587df10f2184a070c105242d037601e8ea0814b123492940399aa6039476380391e32165c2d48f1f029a3a0a01cc0391e2e03747028035099e3c7426085311082213c3d381ce807300e415f8f1e807300e46a985bb00021d0c3a480b1008202942da83f9206a40e480e40a580021d0c3a48359020a16a489640398a6e07a42578d528003354c0528f1f00720e642678f1d019e02d406e80e51c0a3b1c31480011e2e13040708187031e062c72f8eb30a0e188478d85db09ee15a424f40e181ba38142678f1d00023c5c26080a51e3e0394763862901ce3c3c1cc80cf01661eb443180e10a7500060008f1901ce) (q (ReplayFast.packedGroup 6 0x1e9c07c807d1ec201dc715807b1e72023c7a7818d006234340b18f630e560d34798800d1a5a0fdc1fa86651eb63e2c7ac44278f32037220dc6310e5a087434889348833239c0f5c1eb01c5105e3cd80ea881711c4089811713a1102638580ea880f44bc8dc43c38f0e0f0a0a4cbb5029105e6a91817882ef0dcc0bb42b38db60aca1fecd8d0b150fee71b842682af055c34c43398aba0ce21fcc64121710fce3b28baa87e30b7c46b43c38f0620b21e0c3050d810eee11787b2876f41fc33a43a58a5a4d12184c63d06110e6e36a83c2816302c48f843998222064a012c6350e9e1b942218225144a046c186802486fb333c58e806a845308a487c41ff8716400a0f9d32f16ed07ae1268a4281c752541e28511123e12649b690332312038c1e841cd89b203aa07fcee5010f2284043926916860ec407f818f81520bda0becd8d1ed62a0a07fc8a1163e021c9348b4314a203fc5a0869d0dc2239c6fa8b0881ff228458f808724d22d0c52886e1133a43741c585bb078a148442580eb02fa03fc59f417d8d5211ea098c70f16a904263af9247026204247f3416f87e2073a043c1eb161205bc0438b4102fa18dc0e6873f0e8a3b5c5a2874d14a2528c0ce8233260505f6528817d031e2c7a0f5ced711ce2d120c7ced711422d120bec18f02fa35e40ce418f88ca05bc5a1808716821a5c76b8b4504661b5c120818f1f32358411f837c831f1194560816f16860b8c0438b411dae2d140c7838b161202a411f8d50831f021c560816f16860b8c5a08ed7168a239c584823f06f23c3a0bec16f1686021c5a0869715820b8c7798ed7168a239c0b78b43010e2d0434b8b091be24c0a0b7c17d1af23b5c5a286370bca021c473854f161205bc58f86d51682294411f839082fb3b5c5a288e702f905be0c78a510daa3b5c5a28087168224cc4738b09282608fc000817d0c6e290c6bc840510a63d3403f895d11be07cc0b781eb22e634ec840841b07b222144f9417d94a2021c5a08b09047e1b5459f819d04661a440be4087968e3b5c5a2875f0e9a2b0452881ff01ba0e6c1c58b09064a22841de8b43163e0b8c35783990dae290c6bc8f4d1fce1e742f3808687333b5c5a2838b16120674119839907a60f7c776439b9dae26745a241ff9dae2d143af81ff0eed0e665288379073107fe5608ed7168a29440a7832516860b8c1d3874d06e2228458f86af07321b5c5218d791e9a24743c484d503fd0e665288ac1167e067413887f311164f2c9e48b271c3603aa1c8c4650d3a344c6b0437d91ce2c221adc7510ab6102c49542ef87560bbc204432d8daa1d3c31b8313172610ca0d7c79b01b905260a481ae862b00ec03594030781037606e88a11f79036611f80d881bb3ef419680dd0c9e0d6c5ce831526a10d6e5c2835b0c9e0df406e86dd065a344c18a8d4c86fb193c10b88eb01b90d6e34e8a68865b24747de40dd9f7a0cb43278b9b11ce0372196ca6900122c541ad8b59170a2e6c1968b8886b70b4c4738ba0865b1044354821d25761cb2173c81d111103765348125174222845c286a914d22d641968b15024a2e841928b9d01ba4974173432d96b20cb40ef8ba1064a2e743ae823f06b6225c30d86e9119200221adc32d03be2e841928b9d111600246fc89a105ea2b3a196c3b7271204945d043258daa1bfc6718bbd0e410c5607582170ec222844568777170a16ec05481b9064a0e2458a81171eea10342078cf5062a2e22192c8a1170a29a4054821716b20c945ce8d8d1bbd0c965ac81b9115a16ec07586dd248e103498a8b15022e38c4944431594d22e7434e831507122d646c68de2862b03ac58a811719ee04b402486b9087e439a06ecb5906e60372175c21d0abd03765c2869d16b208fc0048b1527ca087439a8557120a09bc087811702221fcc06e8a090fda194a173cb15159e3b8c39642d38f222e8a15fc68b03f909b61368e2c85730ec49f442b7822228aa158c11f024e1ecc938428f811e049213fd0d5024909ee31b89c884d7053c092425fa9c2406415642579f061ed4331424580120e1211cc04929e50896a21865c83ff013431a874f08760ff49a49013139e00920fcc6390cc107ce8bb8974839f51144a241c98e9e20aa0e0cabd149628e410f8a628117371c5578afd04322d32028c051011506861328c8e82f3411c6e5409184ca3be2045c6df0c0612c42d387ef089244ac367840702f21d14381836105d617dc04581c080a312c436f860324b21b7c301873b1fde17dc048852f0a7e151c7fc80510e41024639d86030bee3fbc048853f0a8e3fe402894c681231cec9ed80910c061b7c84c81a081231b7c30183ab039e072492b895703fe349c17a81f3056a0ab4048827b00a20bac39141f383921b7c30183ab0f12255c0ff8d2724ae073c0f9827b0542122a0f9c2f50e7a0eac69386df056228640488fa90e4614fc82341c9839e0eac36f86030be612a40f9878907561cf417a8dfd218e0e8c7ef80910a8e07220f9c1cf095a12a42f9807d07561b7c0138013062a0e946fe83a31fbe3f6c04882b50c06255c0ff8da2839f180c2fd839a83930eac36f82b1056a4e9c13f909a838b0de406141a7838a069c1bc8aba838b023ca2741bf88b61d9494c85d1295d06e606181b906fa51320dcc1b906ea030a0dcc973031f030c1bc8a508187) (ReplayFast.packedGroup 6 0x4a1a080c5d1115a035445e927701363c4c01e90cb222a0ec40fd932d071e0e1491587a507ae040434380ed118a26b40ab40f38ec21dd204dc09b01ab445493b85d105ea0bcc822849b092d026e1d88f130f0622f488a9277007a0ad404d8503016e02d41f5855107a102b636d86450159030636d8237041202b6140804e81131b8417a8588808f38540bf802c800f001c094404182524eb43c18237260d00f601e816906221b6c05680412a1604a201ec0410db61d440258049008600f488a860709e213cc2558472807b1da49ca80410092010c1ff804102d2012c02486db0e8e010c18783b1056a00f400b80110ab6011c2e886870d96022422b921f221d02263b485b5092605040024047811e02b40b4830d0082012c0248123061e185c01e83b101aa152c36d87510f1216040f840418db60ec4a7e804102d203cc3a3855b01821b6c7c78047085a10d4520804d923a49fa023c0410db605a43a3855b01e603047c786cb0a36005c3b491ad24ee174c231840324fd01060b480f300f21d1c2ad80c1002e1b6c09f830f009e010414d82a1009a00fc93b8047297e0acc9648ab323360d2c4cb40478e8e1b2c80d830d0622060c9558511206615b2020c6db02d21d1c07980170ab60304187804f04fa04fc1868079002202b404783b10c2e010404489c1008e49dc06a829d05661b2c9fe8769011e3d1c1a583470b7200d41f542b3811e52fc33e92c906963d1a027c6cd1a561b42020c55b01e603040b480790c2e0c3c09f80ad0db60ec415982b50672010493b8ccf009d0106008830d0ed2023c2ad842d008215fc06a923b0b6a05041a58fc108d90ce62ad80f3018205a418680790c2e0c3c09f80ad011e0ec43a893ad0b1a035402086db056a472c897854b23710c3e36d930481e71b6ca8580f2827f1da42ad85d31996400a079c169061e0c441d886db01e64c1c016830d06720d643a38e0f0d960d8c54c8bb9015a07fc59b808f0c2e01a49fb8993027e1fec5358a59154a2a6c0de89de86b305a4187831107621b6c0799307005a0d8c54c8747015a1da42ad87511c92124479a85d306ba0d642dc83f30802117442683ff05ea449a1acc14106b20d2c3db435d811e0c3430b80d507620c441879307005a1d1c2cb859b0ed201a4a2c85150aca51040ec842281e705a43a380ad01e60d721b1c41d24ed03ce5da80f286bb05a43a380ad0db60d7432d830f046d0d760b4830f062202b45d7823682d307fc6cd80ad02d20c2617a927e82d318dc32286db076221f4362897724fd04fe0b882f5199e137c2a58db081ab2efc5908b87179206f450b40ad8146156c4e786430c8a0c140b486db023e3d2c48f8308800f001c09f8769015a004c013856712220c4406a835d025a10ac11b435d8ea60cbc1b440d5a956001c09f8769015a52bc23e80210026009c1b18567122237cc07e812d0ea21614217813f0ed252bc06a88ad0622009c5ef835d06de516c1c4442f8ace04fc188876906d10d760f292a10d7e409206ac567027e00a40098021004e2f7c4c383d901a902b600385d1025a52ac00385d1025a1d4c2ea84890ed2159c09f8df3062200a4009832f1a021a948d880b3244602b40f290f906ba0e26392927e86bb428c4a740078052001c69294e71076004c3a8813f0ed252bc08f860717520e240148021004e192c2b3831106ba0dbc0f283db079a04fc3b483110ea252bc2b3860717520d741b78677002601a41c4802107b219ec21788ad14dd10be6da89ab1a210e262b3831106ba1a92003c0130ace04fc18880290ed21d3c1c48d010d4a072400343898e9e04fc1888769071204b46ec84310ce615f21c4c56706220e248f3898087130e2484a400d803217649a2800c823710bc20f90390e9e116c31a83f9023512a616c8e9886c7115ca5783630b69129e46989e50436102a057c1f5015d0fbe83c83ee893f31fc3c44495835a48aa01ac1d9006905fe103820502fe3f520cec19d03da1e821cfd047073d0b0e16189fa8917338412e8cde855b53846f882ac890304b481790770899066e09691ef1eee45da0c6c19b031911fe10e821915b905960b289fd022e27b20cdd32d025a118ca15855b033506360c6812c873b087420a831f102e2064447839c88f71e6c6184479a2ba1e0c0a6447192a61a8a227d02f201a0ad2224c54905f2433a21fc90d205a050c7bd81b2887b368c35c43f5847e0dcc000436d8f2a022a1a6c37312d50b6e4a98df107cd0b0e3c989f684f31e54043427785b6339212ccd151a32096468b40379dde3c4412e803684eb1eac9014201847e037a0c6c55b101d058e0b1818d1d8a099c764418d84ba096476541639d763ae41308ec081f3013487c4085824a2dda03cc7510c120212018c6371242220428f843c801b023c7a7807900f601dc75b8f391c56003474f8353069e3cc47a98201006209e473a4031811e3d3c0068e9f069601ec79c8353069e197c03c872b00ee38ac0108023067600c47e686b90c12156c6cd85870cae45c2018cf311e161d541b68274801b01dc715807b1e7201e475b8021011e3d3c19d926701f21ef482a87cf001a39d4018834d1ea61cac89082c304ea061c7d78f0a806301e475b92670f8640ac3de905500f63ce40118f31215a1d54451828b04ed003619d80791d6e499c3e1902b0f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc40981af185206e459e821d20ce09ac5cc41af953a05dc61786b1032206a417288b3102606bc6bc821703724bb459e41af9af206e459e8b75153a05dc61786b1032206a417288b31026085c8338243173106a60bb8c2f153a023c1bd8b7482ef05dc0d48c2c82ef05dc4ce838b054d05de0bb8c29153a30ac4738b75035e06e62328008835f2cf41b9823f0d3a0bac10e880682ef06e461681af18562a7423281bf0dca2bbc0bb8009167906fe11f833b1a1e0e420dcca9d18561a7423286dd1a2606bc19d8df4835f239c5ba41a98f36309a0cac117230906462e58c2682ff2a7419d9359185e4c540bf823f185505fe1d7838d262a037a0b9c0d318fd05a635c832f271d014e0298a8d057e0eda0acc99900c60d020abcd611b4a19b46dc413f976a04fc2158157044e08bc2e8849082af3cdc106413f856249fa09dc79501fd04e61c78494826718dc17a8b1b0bca0f8c1e282c51a1652543a782b9076235e436a82250266237c120838f079e04ec8c480d500fe23f48a58f8d0bfe01d2099cef122b6420208fc6d51bf207f477886ff04e60a543914101871e0fd2079c6912549038e36e83ad02e614ac31b82250626047a06ccb2d13f20204561406f80de1e440378799136d01d631b827b10a61832018c283038e00c2039c12d0ea253ba038c1e50b3101be03980e3020201bc1d7838d262a239c45389a70f2a0362037c0f3026604e403a807100de465c45685d3133501be456874d00e201d4037887510ee21543ee88290732268c45085d311aa25544b194a512fa149c2634139915a174c4944133915a16ec8ca81330226231c09c8825124904e645685bb00ea01c4432840f0baa248a099c07500e24604439886926ad03ce45685bb0e9a01bc49680470ba617544c48967032a045c079895911ce251c09983bf12fe49ac46c413380ea01bc09f40f3a342268a071c0731362267c45685bb12e6174c04380eb022e4652039c0f300e6038c47388ad0b761d34038806f008e04cc0ca92e11726180c09c85d502ae07b408981910fb2205443494c30ae61ccc18e8923081e24920abc07500de231c46788d1022e04fe293840f0aee4d2c262413980e201bc043894b1fca2372099c07301c60e9c099813901d504ce03980e311ce0e9c3a6813302730654a7e413380de24a44a18195077e2e4c46a40e391ce0e9c1c69315114e038a06cc95101b2241a039c073075e0e3498a88e705b6038e4d3813301b2038a099c9510f2a252a039c073035e01cc3a68139032a2e4c09f813301fd04fe038806f1346209c3ed918b0f26239209cc8ad0272174c07541398f3601ce4c288a100e5038e483879511f1030e363949480e71d3436a8b9301c6239c07a87f7027226743bb80c3134e0e6c39f85e504aa04fc25989a70daa01c4037807302b2055c6f38e0322fe1b1c33f871e827303d43fb88e70e9a1b545c988ad00e201bc0398773054e504c4d3839b17ca04fc0ac81571bce380c2fa813882b3269c09f806f00e6384c363826c82af01bc334866b1c461b1c6c9413f80ea01bc70f8e068273084417884990951030e35a898d0186027a071c90b11ce038a099c795127504063ca89ca81e7272c3ca89b0810b04043b592a7051e0214079411fa06a0e8a079c79101e61dac3cc927f027230f2042c0f304fe3b5c3b5821f0f7e1e6417f8301010a053c06e40f38516191c3b5812501e652ac19a82350046047c93f40f3824a018c047876b029e03cc3c88ed7043e1e6477d82d30fca2fc2079c791024a053c031808f0ed63b5c10f87f10f3249fc45982d301e60c042e487bf067a30f2080c7990f222a9c10d876b24fe26e40c381df011e0a2c323826b01ba040461e8df91126206c83380ff023f52ac1c394d3035104063b5826b24fe061c0ef828b0bc103ce031808f0ee20c6c394893481ab02bc19f40c3a03a0fb205ec7510bb24d1465440ad8022348a04dc3cd216d011e0618375037207143ac404180f601f405e80bf223100867f88d3280170ec43a880f308be008404d842d083a4454300800b008202b4016400b807a03cc06a809b222a0ec435683090f060ad4272897100150106013809b0856011c216823680430354023809b085a10ac1d880230042010206ac90301e649fa023c03d11d2174406a8223119a367404d842d083a00f41d8802d008e06fc45a813d1f863e3482f8d492731013e5f8879117dd011e2e88047115a013c98c927e809f013c02383c51226211a027c0d50446026c20e8f4b275a1e0c2ad85d1119a367488a803d009e0404361811f018e02d406489092231047e39f83b1200e243499b905f011216bc28f8457210e475a080c5d101aa088c4668047222a244c33740d5813610b420e803d076223a481d83b1007a23a46ce809b085a107488a8f4b0db613aa023cd9d013610742e8803d076211f427089c3008e0cc4340833707fa056410a8f4a808f174404d847d13863674270842d083a445401e83b10ab6088c4668f81008e4eb4199878302b200b406a8e77020216dc90d813d009e1b2c13e910b07b90406a71813281ab06fca7188b4808f174411188cd1386367404d842d083a00f41d8811f0aaa011c73d409ba4ee026c45e810111520ec4789878301aa0f2c45e927701363f2c2e8832f29ea1ff43d283d708a603b42494123824a) (ReplayFast.packedGroup 6 0x1d443be807b18e2167c63780570a0a1764232854909121c8463a8c6d0032444486d884918d60af40e8806f01ae31840ea836080f7001463387810e9a1d443be875301a6316c07d937723de316415a8c6305262baa033cb51000a43b2030c63105f50176817844c80ab1d343a983851936323c019c063071d00be3a7874d06a9003606480b9106d001604b8033000a1cdc02e8141005e1ce43a68751269a1a14230859f268a003465c8fb700a901760028033005e1cdc39e836b07b2545a002c033000a0f941a9805d191a32143bf87810efa051463a906909850176019800506a60f943a7874d0ea6018c5a882f5046609946448c83028a318c8348c7c800b00bc019877f0e9e1ce43c0874d0ea21df43a98cad0032018c03082f505e6295c537856108b64d4c08b849f025a497c210805d000a042c24090f480c31d3c3a6875304660682019c03316a101563a787390e9a4d3453740338e9a1d4c1c7874f0ea60bd4119874d045100be017874f0e9a1a4c04b8cad07ca32341ec8caf03861d3403d81fd005e1ce43be80e705160bb403080c91f22019c4268cbd24522afc03e8ca118f6326c02a866d00660344659840101061bb43798c5681070b2c0648fc700de12e444184b70bb6187430c8cba80c301ec07382ed0516025c65683e5191a0f6465781c3005e01843bf87390e7a1e043be908709ea019c8c1812b24522afc03e8ca118f606dc64d8055058e00cc0688181042a321c3d3818b0105039e3a7874d0ea60b0204bc74d0ea60e1203dc02f00f647f203ec74f0ea60a6c119407b8e9e00bc83e8739005e1df4a2380670d1a01ec65e83dd0e1a146c28b8cb709ea32cc65a83f700fa210442784a1097a2afc63d407d996632dca4e853108ca31d468d8cb080f700bc03d88b3039e049203dc68d0efa1ce4a23806700f60a6c64d87970e9a1d4c7a0821d06ed01ee445868d00f61d343a9807d1e821fc40ba407d8e9e1d4c375808b122d01ee3a9809680c31ce43be807b00fa1b42017c7391c6e08ac0738061005e454c0da402f80c208ac07387370e76264401785af15223eda097c26518f9018606480c704561dfc3a787810e9a1d443be8753025e3f3c837902f070a127c0308159195904be1168753025e1cdc39e874d07b20dbc1c7422d8f021d343a98141071e36f2115c74d0ea61d3c17a823304560994631422b85ea08ac3a9874f0466018c64d82f50e9e1d4c894422b8e9a1d4c1c2874f04660e3c114c0cd191d04be17482cf0ea21d4c12a8251011e0054013812f18d20d4c1f28c5d0f163182018d01b11ce00c2105c11725d507ae91e834c8063406c0188325179500c60f5901b006203845e540318012406c0188279164500c64da901b2336106c10587950061082e80d88e716b900c64738b60803f01041d5801f006107ae5ec8795178906ee15b80fe812308cc04841b7836e28840dd41e5a0ce0372099cabb0436313a07ac3130865038645080f5114222b407080350dba0024099870712b61dcc1ef85d303d6082c2dc874503ca196a105c6dd115a00d400487070e9e18dc9f941eb8dba27742c981c883cb00d436e87070e9e10147a691cb09aa45020abc66702ad038645686dd0e4e03842448a4281c3079401a86dd0e4e04cc0708a4309ba15fc202843a81c3239c0f286dd25c2038436e872703ca00d462f84cd1e99038636e8727093246bc07041e58dba1c9c00484890cb61cfc9c840e1806a0382099c017202651bc8be943680eb2c3c11f8a58806b01d447382f5123e0b141c38035134204ca01ac075123e0b14a4a83c50a22110c473803507621b943a7800f1af208b431b91cb14860934306903328de24c41a8407580ea07aa0a4c7950f322aea044c009071e0f5a03ac3c5123e342c1628035076201d41058a43091222b41c7403585ea0ec448f86e50e9e2d7c4a68789006a0fc40a48d0b11be0f8ca4a856b23ae0f3c0444149858a2d7c372874f07621e2401a822b0c560f6c0a4838b069e053409684d082931b943a783b10451022601a917f16be1b943a783b10f120fc44a680890d8e17fa044c1e502920f4201ac3b10e9e25345af8089006a08dc16c8499263108de01a83b10e9e25348c4891f078a4db4113403587621d3c4a68b5f0112462448f88df00fe0f14a4a82d9229600d48cc42298f1208ac20c838e80731b7432e8f9917fa00e20eec63b1f91046e08d81cf1166204c04782431af2085c833842682373b5c00483870235073e3b5927f0f2207740e7876b0f322bd404292870b9e14a413d901a839f1dac3cc8063011e1e440ee8af5010a4a1c0a787710eae073c61e41dd8f32018c0478791007a03ac0ee8771045e08a407f41dd807a0772117c387058908a608b9250844f0f14830949480df01bc3dc421580de1ec20b9c1731951046e52182150032046a10ac45b1af2023c31a946500b2360a108c769060a1d4c8608228841b52c419b4209882a08740e2839d0e621ccc32892490ae907ee410887102c20e4c1cb41f19b1a0ab20efc1191ace0c820dfc3af037e0f9a0e3c7130822171a0dfcfb504ea200a0dcc795162101d603a895683531e540d441af911e03ca0d4d359185e05de4569359185e05dc2ea8bc082ff4d64617938d16ea2a741bc817e8323088c125828124f905de0c88a9d02ee30bc35881a905ca)) (q (ReplayFast.packedGroup 6 0x4dc06981028067034c8c88063043204dc16b80f504f600cc03781ce81eb04dc30b883125e2464403182190c6e0b5c3b58983081a1e44316852900063dd43a040d3976a04dc12180d3012e00cc46f800d1e9a411c03f40d380be090c3cf91910f2e04dc3b587911702040462940639606018c30b82170c6e0b5c3b580d3130610343c88c9313d61acc57640d380c6185c10b813705ae09ec07a81cf029e01be45988130205018e36b8b03012e053c225806f160604dc465803100c60b5c06941378406185c09b8125176a18dc405402980520eec8a6405180a20d5a101c7d5001202143b588cb250d04de3c881368247032c091413780be464409b869b229105be1978002826f1dac95381250c6e017c5bf82d70ed604dc29487711166219c3cc80eb0f2e530c9bd8c40826f04dc004411ba15e015a02fc1250faa1b5c31e93511de208940b790810012485408d805e83cb476c10182d483a304940c8c76b0489040e3cc810282e3454402b41258ed60214943406380c6290c04b84290d5504563fb80568207079407f4097919600ca042c28f024a025c01e8084812f04943ea809702e24bbc10b8085045e021404b8063039e22cc32984151026222c135915b23a62e348338b2a812f04940e788b300c6025c08182170229040e04286e707621f5417a83ff049a138c39340979dae040c04283b5024a191c04b4103832202143738ed70082002488a81250476074419a8387020608a20e8c3b5044601ec85041919dae049419a8085024a0c1437380410ece18f40a9819103a102163c8808483ab0ecc30581d481cf039c02b4085824a073c4598813011e191c042826b15a6099404590671589099613280850daa04940e788b31116018c32394ab066a085c35d86ff23a62bfa132c0851605038e2fb805680fb038c03e4251881e00c2100c33b038a08040fe424d8dbe05620a3c1470315092e1d981c2840b0ec43708204848b00d493f4241839e03d211bcf3d1e120a4c714422d843e0c8a115c78314e50016002831681f3001407c419b800a066a114c005130d08560028886840b001494841d5800a434a0e8c0051235073600292a08397001487c41c3800a472a0dbc0050fa506d600294e4835700140d541a9800a2f7a0d0c00527d5062e002918e830b0014897417f800a49620bbc00524d905d6002871c82e70014154416b800a3ec20acc0050f11054e002874a82832c4c503811713dd04de13d87d4825f2d5c1808ba682570e0445f4123850a05e2085ca0f01b9040e0028745059102ae055816a81eb00cc3ea40e7800a2e4a069c76b0f32392c0e68ee880bb180c02b403381ca00d4153800501ca290c019863700621b740698009086a039c8e4810300ba101a073c005148635e436e84cd09ba4964a12403381ca039c0048d790066290c07240e781ca039c0048d79000a1b7431b8a431e9a4584112807f2102072c30083d524b240749b740e7806a03963b5812281a71dac122402f8cf200ba068c6d705ba00ba02bc0d30012011c0d4935d115a174c02b85bb01a60024068803116e603fc9bc80ea80af03949ae882500ad03960d48be881af0ee423c40d391424d72068c8e726b9030634a8030817b0014a524097a9560e1c17a92370309021e00282f5231e053c1418dd3028e200c8f481a5060e2cc2041c571018101f631b80f480f700147bb4071882600c202bc05726b901be5da84e70c6e156c3038ecf1a5d015e473805680cf10548f1857480af4d6c02b8c2480bb290c26a8f4c80af228401888ad0b76015c2e9817700ce021c5148b7301d60b349cb82ff008e205c40c8949113221b42068413081e15cc60f8be90e5e03843718c23152e491c357805d1841019e3ca817680bb1bac9c1405780ae00249ae805d075e0e3445685d723da1d0c9c8405d80ba4d741c682c480af015c02ec05d02fe1e54611405d8f2605fa02bd35b01c2309200fc0e10dca009400f405587520c1c401931f237a00241e483e280a704fc0044033806a26f2017d4e12a21001602b874f0f021df43a98005007e08cc8b6820512c90016029803300ae00143bf874f0f021d343be875300aa123c2468727205e0ad427980e704ca31e4017405580aa034c0198057000a1d3c3c0874d0efa1d4c64b8265205e0ad202ac0570efe1e043a8875309021df4002878100ce0ad4019874f0e9a1d4c097405380a600cc02b80050efe1d3c3c0874d0ea21df43a980a90076054c15a899900de04ba029ceb100ad00ce02b803301ca42f43c88057000a1d3c3c0877d0ea6113c045805480671d443a980330f220174316403380a61dfc3c0877d00ba01bc261874d0ea600ca02ec75100ae1dfc3c0875300b9019e817805680b303ac08b80fe80a7025c02b800500ce014c247848721da32b40028ca300ae1d3c39c87370e9a1a4c1bb868504ce01646474053995232b402b80050e9e1cdc3a687510ea61cec0b994d701f616d4488848521da014a02bc07d00f6015c5a880050efe1df4393872115221524038407d96a201ec02b80050efe1df439d87270e42152403e947d0c3a0d8203ecb510efa001439387812162015a038c2df00e101ee03d844718e101ee3a68751268901be3a887530259019e3a680bc80af1cdc39d80570b66015c03381370906111a02bcc73000a319c0338b510e9a) (q (ReplayFast.packedGroup 6 0x4848e687ab037e048c0d188ec848f00b41438e8d0da2145c71d404191f601020acc3ad03ce056211ac01b24fd001628b800481cb3ffc072819881eb087c49a822c81cb03d407241cf84f609442bb40f5810203d20c4c0810311035606a811901a5064605191d507b247320bfc3eb076227941718d7481b736dc53f8d208183035408880d280e7128c039402f923a00ba022c1cf0f2a0642017d27f008a0304123847d003205fc24480db085a115411a83f9005d08d62168f6d0aaa08d4106402f94823bc436a8ceb005e4a0206dc17f048e078488a8f8304da138406d804504664a9c7d582990102331a06dd287043a036c066426d8c12092a123c17f250e088e14081e082ff0304a479351086e006c00490811de1030606081fd02fe08a4136828308564a1a0bfc0c103fa1e540bf842b250e1a44117417f8f2a03040fe8283045d03060bf80c10446091c0428aa0848f03842f8422385060a040708c4918610306060822302fe05ec1bb82811889088e2158bdc840b1e545b440c18e1e05fc06082630a9610c423d417f891222b20bdc28306ed05e62858e3a804f088c02e84ed048e038c013929c806b18dc5da86dd12ea089432d817f083e40d401a83bb02f60036723800d017d00d65da86dd0c6e089432d841f206a25d401a8f4d21020814723817880df1da4037417f801200d436e86370cb608944ba8f4d0462088c9a481d902fd00160028e3a8063119c018428588de00c2141c69d00610a06354803084ff11d4018427d88d600c213dc5c5006109c623b803084df16f4018426b8d5e00c2131c6a1006109762ed860c84af176c30f41818bb606020c1c5db0305015e2fc8056848f17f402b42278bfe015a111c4b100ad0816259805682f705ec02b41e78c0a015a0ecc60100ad06ae2b18056828f00d40a3401f976a007a0c7c91f044d062e0e2839c80970cbc21e40078096001a05fc3a7073d0266387927e8057038401540618a820182006c0bf001901de03b809882fb0714137413f838a09c2091c0b702450346068879e8273257409f410d894a14a2074c37f2499026604c809e81b7006c82e40c981d2095a063d1531159030e0f3936d1bd2060a057c4110061029e1958ced0916051467d825d19f900ae01580152a3a43ea04dd2b928d21944437873125b102262938030810708a409b80d504120402030c7050e3d017e1d886e109c6056202ac009076200d437080548037011400d8009076217649a2818f00be3f140968cf280bf0ec4370804500364d142ec818f02b200d403d9365048a365a022c03d0089015602f82f6808b0bd4370872700360bd402280ed137e37b2022c2f500360ec402280550112062a02ad059203a47442a64045848e26fc00dc00b04f6011413e808300aa031c00d83c50a860a6200dc4b9008a09ec13e808301920ec40e1801b0c1a026c8c48aab03b2018204dc3b10386183413d804504fa020c064826308d2018606191988037015413d804504fa020c06483b10386247c17a86e1015e07d422791311bda018400d872680c30a8491c80a68037006c0d888b11156120c185405584f6011413e80830192247c17a8061015e026c1d881c300aa04e41ff405584f6011413e808305ea0a8402a804900c2029c0574083923e0d22030c00b006a456c17a89a100c207f2019c79500650186943812b1f8a0784041869101aa09ac03040839f8a0784348879501fe09940304055808a0a8401a87e8808b09ec1d881c3123e0bd401a86e120a60abc022805501b6475c102808281b7011426d8da308a1015613f8055018f0f3c1c3824680ab0bd41d882af0446015413f80c9018e414c022827b0386247c370817d0a860a9419484db0e4600b4882874501b646241238aab21860cbc08640db81b644c483294f5050105f68ad817d04fe032406382f50762414c13d81c3123e1b848eb8495035606c4057844f226222ac393832703c10a061518e9c84ff09ec1d881c3123e1b841b083fb09a64c643678643040a182c2a084b684f71b8472341ad8762056405781ad1db253ea13cc795068500ce0198b4a840300cc100412f806604ba085c033021501d60198074826700cc09940918066024213ac033283d06ee01981ba81b300cc06c41a78066069a08fc033023d07ce01981f2831300cc0c441fd806607f2136c0330f7509ae019852284cb00cc34442538066137a122c03309d1090e019828c848300cc515423b80662c5a117c033154908a60198aba840700cc57941d180662c120e7c033187d06f60198b76832300cc62b413780662ffa092c033174d040e0198c42820300cc60e40f580662e3a072c03315a103560198b5681a700cc51b4097825606f2042c68f006101be186815280c71b841d88159123e411c1f580d511c20bba019c1d1024a00cc3b5832d0fa90076a70825312a60072019c125032200ca02fc03b1f3200fc8444033826e3b5c09b9191006608cc031805f043204dc16b80850ed604b446983231c9e206c1c788b9039d017e031803300be464416b808515ee279c572869b09dd018e0198063010a3faa031c1370f2e00cc1198617222a018c12088b3102602148c882d70432504419193270222282a031c2411166204c072919105ae021457c814f28222e92019c7d505ae018c8c882190066025c0e788b31026) (ReplayFast.packedGroup 6 0xe60178387001216740fe80cf0036002c1b88241040603740de81f3045e0ef41ca8303068a046c40f804f111602046fc80031d564a1a017c1130481009e02285c1005e044c3ca8026806b116c751402781a608a4004801b0daa16740ea832d01ce07f409b9287004e2402017c0090b3a07f401787950036034c0e88229006624f4435888f1bf20cb4943403383ce092a017c01b001607f42e0818703da1e540e88229024a359408d8137010206643ec888d10d237e42bb9287081a4d3c5f2816e805b15640fd401d8356015c07191650b6100360d581c88017003400e80070016053c93f83a706323bec0168957250e0334007802e805b0074003825d005900be02188171032223c4368067053100b60038efb003a002c0a7927f005a0bfc95381e1053204640c58035250d00760058007029e49fc1d3802d05fe093402e8033005e0074954826f034e490200ec319000e232c2a19287019a3bec953801d0136077c0fe840d0b764ea2017c319040609040758383045e156448a9241156a086440b888f0fea200401788cb0a86047c94340338632003e019800e805f10340388ad504de09d41389287043205f467a81f2805b09e40de400f81aa0402005ce4b001649fc2ce8008801749fc72583a9038607f40038009001e002c374928700121b540f08efb1f564a9c0328df91122224c42b8805005a0a642a180510e460f641709368805b105402d91370995003e00380351a7a0972005c1e103fa4a1c318814f019e1a440058889112a186c0fe81e103e622bc13c400b80ca1932003c91d001e4a1c0058223123a49fc48e800b000e26fc48e800f005a04ac007891d00360242016c00b0011003e48e800b000e26fc48e81a7001600fc8da800f04a6152c6be800b1d62002c01d891d034e00fc8da800f04a6152c1348e6f000e3b340a28e8b121a06cc020400f94861b74005891d001e00fc8da8007005a00e4024802f019214046764049801e4724a0189bf2146054201cc02d0072001c2d08143020a15e46bc402d807215fc21b86dd28de00fc8da800b123a001c2ad80bb0092168409e908f005a25d41038152809302d4036936d239226fc4798150807300fc8da800b123a001c8d586dd00724d44a0189bf2826096c0f040398cae00e400d8009137e1e1c08391771b8100fe005891d007e0134007801b001208e201fc04d007e002c02485830ce625d2024d34f009900fe01f8785000e273407d8049007e1e144a04049a11e197201fc03f101210c421b805300c20cc400390d901f624348168129016a0122030c007001624744df4053901210c421b8007139a03ec212803f211e40b43a1800721b2156c05a81db00e6012603c924a807f002c003855b0f0618242c28581007e01248a381f90e7e18ec31a89cd1e960632024c03f01f616143c180070092196c4e6908e807f16042c287830522002e005804d007e04e452289c903ba49c201fc04d0ba2156c01f8911116a078c02991ab0f060764030825680a7014c01fc03f00162474943806583c2086c7d5403f923a174403280f703fa44540059287009a001c1d7892f11d207847d58299254e37e4040889111261f6c42b8805052e09cc01f92df093a01bc216845080df174402691ad024e114201fc91d0ba203dc2ad840d007e161c087812703b206640cb83c102be05841d1810a80cb24740fe8007250e392c00ec01d0f2a078420d81bc80a71744003855b11fd010e1918321038a0bfc532403d8f2a2cba003c1ff0086001c0298769007a156c5dc816b0461010e0038437148501060dd879b0485001e3b4803d0ab6001c0208127039652aa013c13303a1001e48e803d0466009c00381d90c121da42ad814f12f6060c8b285b301fa15fc003860903b2009c0218607007a49dc03281d3029e0602032d2870f0e0fac66780cd1a8602bc14c4043878e0f3c0c04027800e181c01e86090f0e009c82786b5131a541495383ef03c2392c0888276804f001c30492a700ca4a1c013821f1c95009e0038607007a18240ec87871f564a1c01389a9011e08ec06e81ed022203947f1822c804f05846f280d90102025c0274007923a025493f8075007a053c943806f021e1da4047833b0ab616fc00380ad0b0e0e947258fab043e08b403e938b102e206405787ff111e1fd43d1829903c2494c14080f301ea05740ad817d027e34fc0fe824d0c5e18cc0f48135047a0aec17083d306b6284c08f80270352553412c80430b2e030c0c0407580de001c789406f807a023c2ad9393275a163493f9287081a01d4078807d00de18bc725821f0ca2224c40d822d03761e54060407d8106392c943808f043e1e5403e812481e34e4c04ac24b24fd020e943808f01fe037410f807d8f8a17844c94075a726019601e8faa80831da401e855b060a00242e8927701f2083201fc40d24ee02ba014c415250d003601486d7001900a693f8235008201f4006401d8686106c114400d817a49fc11a814f003a26fc1c78d9d237a0c1c1d686d503860564014806503460032014c307024646f4090910b075a070c36a8445005202540b4880324ca23b40c881a50e461c041b08e3b01e200fc228401d834e08d40a783ad24fe3d0c0e18efb037e08cc066801d0b3a4d941228ef6803b069c94381fd003a00040f98075022e1e5404141bf860e)))) (q (q (ReplayFast.packedGroup 6 0x152c05e901c806b000400b88e70032003c07f80e1016200d404382330ff61d6201ac00111ce0a9c238400b8002239c1d988a10046002c6a48471041e457c28885531dd61532005c00100462284007800b006a00ec9858552806b00044508eeb0daa4dba011c001114214348808eeb0aa5002e00088a100164cec775910080170004450887f002e0ecc00780ff000e1a0c01d80e105ea3bac0ba823300164fe40f38023011618444c5803480130004009800f11421d840048eb111ce1ddc6d8803f07b6032c2868511004e1a0c0ab896116190026000800f0026005c6d883b3006e03fc3b088e70eee33b40218d4900121fec1ec89610371002600088a1001e001c0cd80090095010e00780070a89005e00083b3114222b4817925306fa333c054915d2806454c034806b118606cc3c181e70456005400b80b7017238ec39391dd22310106003800f149e0ecc038825114a61f5c526403f800222848198eeb22cd00d67968a548027000400788a1000e04b401880131d6200d4016c02d19ed00d6000800f006222840098eb107ca07a4003812d006e00a401a88f0806f003c8c340138002003c07f80130062001c09688a1006e33b401f81ed19ba00a4205403f80022744140826b13ea03844fb403780020e2c456800f000e04b407f88a1205e333c054915300d201ac00a80b7049e00fc0f689e313a208dc01b82610052398a01fc00f000e04b40b1840b1c8900c64ad8000802700043b0877700020ec40078007025a03fc450838b00260bd437080550062462412f89790eb100c600083c5292a144410a88a100aa0ec417a9237001e03fc99e818f01da3f4481981d317a6017c02e83ff0eb2003c003812d006200a406d40138002003c003812d1142004c758931b007e0b44678403f801e04c2009c0010762003c003812d114200fc010902f199e02a403483eb0556004c90989f1058500fe00088ad1142003c2a591530dce3d7c67684dd0076491c01f837705022d2201fc26304d6294a01dc17b169e09ac52a4039891633da01accdd006300041c583e5267a243c49b402f830e001c0968cf6805b0004003838d00b200041c680070d3d0036000838d11ce001c0e6818525c23eb487b83e1005a00bc0068165028200a4018817f05a100c600080e10c5a08cc25383bd1df900a6000826b05020b4407088d2801b0004017818525c23eb487b83e1005a0e34003812d11ce33740148721001a03740f68cf704d62832006c001030a239c1c68007025a3eb487b83e1005e00a439081cd115a00b41b885bb19ca00c49228cf701fe03ac133817b04d60a0459c8cdf187230cc2f3800c806333dc674826b14020ef451a402f8002001c45692e121ee0f84016838d025a0dc447385bb081600bc14f803513aa274491f80710062276a01ac001000e0e3445683710b76491407f80eb044201c454f803181c20dda017c001071a001c205812d01ba49144e9402d91420002014ccdd126e0b74119819d19bd008e0118d4c804f000412a81770e8a457a011cd4304fa351200ec01d1b62365413e8d9e803b007413f82851b2100766cc80311b49006e00087450e12457a008c117032a0292007c9730001002e0008439001303842a54003a1a20c82000c00701323bec00881170002392c022800906e2006c0f08fab1df60864191881910da000c022801b0daa0cb40ea80e7250e51a449e82648007000409680011f8a011400d800b1df6000c2ac80011c9600249538371001e183c01185df01b9000e022800900061b7c02e81851342176418a934519e5003e95380451df600240008e4b06e2006c7d581e104320c8c40c87db1022208400180270f2a003c06e8e59046600b4465805d0bb20072013c12f0206490c0b88192801f1e543c680dd0db20452001c001001e011400d800b008a006c7d58efb0532009c0019117131a028404f92f1002a02dc1448e6915b600a2007c00f1c95009e7d592a701020a62004c001008a006c0048233008a000400d8027001220c47e28047033e3eac95388cb1d56062414c4027808a006c0048001065a08ca011d2430f2a04ba008c0011c9500260008e4b03c2011400d800904323eaa004c045001200441d9860b049900460f081c500023bec73691e0801307840e2800100121a9c727400f8002003a004c10f1df60a641048d79250d000602280270036002c0178001004600444d28e7a800300bc004801b000252ac0518335060a534c3b48fe906ca0dac1b3816b079a08442d2910b08924312000c03b005e006c1d78009007247b401a800080730ebc9aa8009000200d49a686fb234900060f081a7075e4d54000803903e500ee0d383af00123abc01a80df03e60ebc0a48039840209e2017c1a70036002c1d78009018a237c69e8d790166079473d895703fa037c9168f7f07760f0c0f991a5023a03f407d825d005e0fa40a58e110cd2361438d893e805f075c7c6807f044d009e77d8045004e040c00d800b070e0dc4004859d03fa033c017832d007100be1c380090b3a07f4067801b00160dc401792391af200e694381fd040603740de81f3045e0ef4181834505ce37e2017c02f0012167400d800b0072090400d838703fa033c1b88009040603740de81f3045e04341818345103e222c4118df920c64a1c0af88df00ee034458583db1cc1) (ReplayFast.packedGroup 6 0x48fc00288a100e1001600080031dd60ecc3eb857a80070004001800f0062007c070803704660034456838b000e0c9436a824b01ce1c7c8a9800512ee504c01c83d905e2497c0d181790d96084c3a38fdc800b000401888ad003e000c36a871f22a6003c0708037046600341c5810f00160f945de80a70002007c17c803107ca00dc1c580048017007c0018976800b10fc450936c800700040078031003e038401b823300460ecc00688ad071600ec01e82e107ca0f6417c8719227a039c002832506c21c045de816d074202fc13982fd00160054001810f036640bc01540038042003401883710012001c18f8003102e2b9c0d78ae4802b00c41b892430011002e0068009001e001c075805902aa08240018af0800b00c400f803d0e32039c1b8800500160372002c001002e0ecc00f88ad006200f40db82f907ca00ec00780e1006e08cc006838b000a06c404e80151a9200ae053859b02cd0016018801f007a1c640738005002e0f9401d802300561bf2002c001115a00c41c58773001e0012015c001001e00c4070803704660ecc00688ad07161dcc003802b036a11046a48da9014d005e018803d07ca005a01ec03b219e007a01dc001001e00c400f80e1006e08cc00688ad0716454c38d87fb064a532a01bc00101c20034018800f000e0f14a4a80c705ea00cc0258da3006a00dc1ed902912f100de17a86e1292a0f140d69188806b0004018838b117500ce00082f500620f14063800d07161d8c541401f8002008c003800d003200c41c58371001200cc437881b006e2db408b820920da2dec5ad801f006900de019886f1036001c01b803d01d500de000800d001200cc437881b262e008c1d9801900620e2c003803b007a2ba4372802703e200da01ed397001100ee000800d001200cc437881b262e0bfc0118019000e00ec08b818b15f2228406b854b04a2022421c8d9480770034004803310de206c00c80070e5a3032019c023003600040198008806f304c11f88a10a9602246898d5a806b000445680310ee6003c5da86d7148618dc6bc80e70e0e05cc1129177048d00ce08b88a1039d008e0008007003222b400485bb00462f8c08b80331fe64a2407388a10fce1b5c5f940338002002400c803107162d940038be3022e43fa011c03500660004011800901c2003423f88ad0b7600dc08b81eb1fe5008e00080310716008a01ac00101c20034456803106e200242dd83c5292a085437082f50a22079c01b8117167200d410b821d07fe02345c5809300c500de00392da806b000400680310716002445685bb022e3fcc437881b069a008e1028b62801b00041bb8035001a3bac6b1400d800200c401a837707160024011800d0f2a299c54493750dbe00b602e802c801b008c01a837715021b7c00640358002008c0048031022e12e41bb80e107160dc445685bb001e001c01a80370762349c0a381ef247e228435b40378002008c0048031022e12e41bb80e1115a0dc42dd800f006e1e540458aaf13c210543594035800200c41bb86d50012008c08b80e1115a0e2c1b885bb001e039c7f9886f103600d401d8795011625ac533403b800200c41bb80e106e2002454f822d147d00d6000803106e2002408b88ad0b760ddc36a80e716720ecc070800f1a4e051c06e879514d9008e00384088033001c00c8416804300240078007015500660008031001e001c010812d0f361e4c387838b115a0dc400485bb00b20ddc5bc82ff003203a420688a1186e4d1c01180a91e7500b600088ad005a00c2006c001000e00c40078059071622b41b880090b762984920805d11420c5400640218f361e4c3878035004100de000803107160dc400488ad0b762a7c5408a61082a4c3201ac00100f600c41c58371001222b42dd837716f22fc408b82ff2482062c07386e5186d008600087930f3600d457a870f00620e2c1b88009115a16ec1bb8b79262e0bfc920881901d2039c4368c371142073c0104035822e0022016d0f70a7a0032013c00100620e2c0038108804709ac67b40218dc6116200ec69f00b1006e003928c8033000400482ff000e22b42dd923f2519004e5b2820916f5002e0008009115a16ec007800700b22ce407540098002228400780ff0012022401e8001003a3bac0058001001e011c45680ff000e22842dd8013167627ec316807103da1f2a009c00f0275002e000800f003a038496740098002002447388ad00322284005835f1b62152c0ea80128033000407088a1001622b4004859b0b2a003c07f800711ce0d7c4868db700322cd45a6861100ae017421c8b2904a2366200cc00101c22284007800700263bac21c81c71b31004e00087610eee003c003812d0059002e00088ad0012167c2ca800f01fe22844738037050209ac00580e10ff1002e01d8b491d460722004c00111421d8400788ad0026002400c88e70eee002c0fb81f507ca008401f80230196143c28885b9004e006c01d80e1031e08cc2c88a55010a294a010c0011142002c758800f01fe007407083c504660db46a3401d801e2d52005c0010ec2002400988a1001e001c00b800b00420074070803b0c6a06845ea401d80020024473876100260ecc00b800b0042010c6a48777001e22b407f88a1000e1de4025801d1b2a165c0b380408017000447383b31142002c07783eb006a)) (q (ReplayFast.packedGroup 4 0x2dec140802e80170004001801900620034456838b001216ec500800b145e0874038820a8017000400680190062000c471800f000e0b4400283b1025a22b43b980090dca09246898cf7050628c4013802500ba33fc50640058002000c006801900620e2c00488ad0b760014070800b003600444f48a010432082a008c001001a0064018838b06e2002445685bb12921acc17f82191595002e00080190006003c00280e1000e00c416888ad06e200242dd800b064620643d18011144605740f680ea8023000445685bb001e001c00180190062001407082d100120dc40058323103221b47f982510f46000400780070006006401880e105a20dc445685bb00222fb40ae81ed1435004600186e30059002e000840d000a038400680190012001c10b82191e762ba41288ade800b0004001803106e2002445685bb001e0014010819d002100160008005001e08cc0038003025a0034456800b005209fc66f91531cad002e0078233000e000c096801d1cb50016000800f046622b40028015204e002a00ac00f000e000c096800d1ca600a4780400b801e001c001812d001a337c0148d4c800b0004001803107160dc400488ad0b76003c0e0802124f61e82001c001000e000c775928d000222b401880031dd602f400c8009071627641b885bb022e) (q (ReplayFast.packedGroup 3 0xf14a4a80c705ea00cc07580350d3e24da004c001000a003c0038003025a0034004800b078a525406382f5006600d408b89368017000400283b100060064456803106e200242dd800f000e0b440088249001635e46fb805c801700040188011115a00143728d130016003c003800300320b441d8812d001a0e2c1b880090b76009c0f88039042e1acc1288b6517ee05ec73240118002002c00c803106e2002445685bb0022004c17f894904a201c45f940138002003c0038003003200c4168800d0716004c004401180020024005800f000e000c00c803105a200141d8800d115a0e2c1b885bb0dce3d7c0a6805d2482) (ReplayFast.packedGroup 0 0x88a10002003c0038003025a003400280090036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33177 : (runProg 6 (evenMask 217) (s33177,get4 s33177 0) p33177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h96 h107 h112 h116 h117 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33177 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4963,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5768 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),Z6958,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨(R u117 Z1056 117),(R (R Z5141 u84 84) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1848,(R Z6162 u116 116),Z1848,Z1848⟩,⟨(R Z2661 u116 116),Z7214,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4177 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1992 7),(R Z6754 u4 4),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2854 117),(R Z7544 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z649,Z4531,Z649,Z649⟩,⟨Z1409,(R Z5507 u127 127),Z1409,Z1409⟩,⟨Z2175,(R Z6845 u4 4),Z2175,Z2175⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,Z5015,Z888,Z888⟩,⟨Z1743,(R Z5818 u112 112),Z1743,Z1743⟩,⟨Z2459,(R Z7020 u116 116),Z2459,Z2459⟩⟩,⟨⟨Z298,Z3800,Z298,Z298⟩,⟨Z1108,(R (R Z5173 u84 84) u112 112),Z1108,Z1108⟩,⟨(R Z1894 u53 53),(R Z6442 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2678,(R Z7290 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z483,Z4266,Z483,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),Z5361,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2030,(R (R Z6777 u4 4) u116 116),Z2030,Z2030⟩,⟨(R (R Z2926 u116 116) u128 128),Z7594,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z684,Z4639,Z684,Z684⟩,⟨(R Z1497 u125 125),(R Z5570 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2225 107),(R Z6865 u4 4),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z938,(R Z5067 u84 84),Z938,Z938⟩,⟨Z1763,(R (R Z5851 u112 112) u127 127),Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z7069,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5201 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,(R Z6714 u4 4),Z1937,Z1937⟩,⟨(R u117 Z2755 117),(R Z7409 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u107 Z538 107),Z4330,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1349,(R Z5398 u112 112),Z1349,Z1349⟩,⟨Z2062,(R Z6797 u4 4),Z2062,Z2062⟩,⟨(R u121 Z2956 121),Z7738,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1575 u32 32),(R Z5686 u127 127),(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u12 Z2255 12),Z6887,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3427⟩⟩,⟨⟨⟨Z180,Z3694,Z180,Z180⟩,⟨Z977,(R (R Z5095 u84 84) u112 112),Z977,Z977⟩,⟨(R u107 Z1808 107),(R Z5970 u4 4),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2611,Z7098,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z363 71),Z4111,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R Z5267 u127 127),Z1182,Z1182⟩,⟨Z1963,(R Z6735 u4 4),Z1963,Z1963⟩,⟨(R u126 Z2813 126),Z7500,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z609,Z4474,Z609,Z609⟩,⟨Z1386,(R Z5453 u127 127),Z1386,Z1386⟩,⟨(R u121 Z2119 121),(R (R Z6816 u4 4) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7838 u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4920 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1644 96),(R Z5710 u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6908,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4972 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R (R Z5773 u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),(R Z6969 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z285,Z3775,Z285,Z285⟩,⟨Z1070,(R (R Z5147 u84 84) u127 127),Z1070,Z1070⟩,⟨Z1855,Z6294,Z1855,Z1855⟩,⟨Z2665,Z7229,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4188 u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5320 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1997 7),(R Z6758 u4 4),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2863 117),(R Z7559 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z653,Z4559,Z653,Z653⟩,⟨Z1424,(R Z5535 u112 112),Z1424,Z1424⟩,⟨Z2185,(R Z6851 u4 4),Z2185,Z2185⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5029 u112 112),Z907,Z907⟩,⟨Z1750,(R Z5827 u127 127),Z1750,Z1750⟩,⟨Z2472,(R Z7029 u116 116),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5178 u84 84),Z1121,Z1121⟩,⟨Z1899,Z6554,Z1899,Z1899⟩,⟨Z2682,Z7303,Z2682,Z2682⟩⟩,⟨⟨(R Z487 u76 76),Z4275,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,Z5367,Z1322,Z1322⟩,⟨Z2042,(R Z6783 u4 4),Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z7602,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z691,(R Z4662 u112 112),Z691,Z691⟩,⟨(R u126 Z1533 126),(R Z5656 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u107 Z2233 107),(R Z6869 u4 4),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R Z5072 u84 84) u127 127),Z943,Z943⟩,⟨(R Z1787 u43 43),(R Z5856 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2576,(R Z7080 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z331 71),Z4060,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5216,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6718 u4 4),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2764 117),(R Z7421 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4342 u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1369,Z5405,Z1369,Z1369⟩,⟨Z2075,(R Z6802 u4 4),Z2075,Z2075⟩,⟨(R u121 Z2963 121),(R Z7752 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4730 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1581 96),(R Z5691 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2259,Z6891,Z2259,Z2259⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3710,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z985,(R (R Z5108 u84 84) u112 112),Z985,Z985⟩,⟨Z1820,(R Z5990 u4 4),Z1820,Z1820⟩,⟨Z2620,Z7110,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z367 71),(R Z4128 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1206 u32 32),Z5274,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1971,(R Z6739 u4 4),Z1971,Z1971⟩,⟨Z2825,Z7509,Z2825,Z2825⟩⟩,⟨⟨Z625,(R Z4485 u112 112),Z625,Z625⟩,⟨Z1390,(R Z5463 u127 127),Z1390,Z1390⟩,⟨(R u121 Z2126 121),(R Z6825 u4 4),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z758,Z4934,Z758,Z758⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5725 u112 112),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2325,Z6920,Z2325,Z2325⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4978 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5778 u127 127),Z1724,Z1724⟩,⟨Z2404,Z6979,Z2404,Z2404⟩⟩,⟨⟨Z289,Z3782,Z289,Z289⟩,⟨Z1082,(R Z5154 u84 84),Z1082,Z1082⟩,⟨(R Z1865 u116 116),Z6366,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2670,Z7258,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z452 12),Z4224,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2013 71),(R (R Z6762 u4 4) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z7583,Z2884,Z2884⟩⟩,⟨⟨(R Z674 u46 46),Z4566,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1447,(R Z5541 u127 127),Z1447,Z1447⟩,⟨(R u107 Z2216 107),(R Z6856 u4 4),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3611,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z911 u84 84),Z5048,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1755,(R Z5838 u112 112),Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z7051 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z318 71),Z3854,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z5184 u84 84),Z1126,Z1126⟩,⟨(R u117 Z1905 117),(R Z6622 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2686,Z7314,Z2686,Z2686⟩⟩,⟨⟨Z491,(R Z4287 u112 112),Z491,Z491⟩,⟨Z1336,Z5374,Z1336,Z1336⟩,⟨Z2051,(R Z6787 u4 4),Z2051,Z2051⟩,⟨(R u57 Z2946 57),(R Z7628 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z696,(R Z4667 u112 112),Z696,Z696⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5661,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u107 Z2237 107),(R (R Z6876 u4 4) u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3384⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨(R Z966 u84 84),(R (R Z5081 u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1791 u43 43),Z5866,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7086,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z4079,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1953,(R Z6725 u4 4),Z1953,Z1953⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7481 u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 Z558 12),(R Z4367 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1374,Z5410,Z1374,Z1374⟩,⟨(R Z2080 u112 112),(R Z6807 u4 4),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7772,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4905 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),Z5696,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2270 107),Z6895,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z996 u4 4),(R Z5128 u84 84),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨Z1826,(R Z6014 u4 4),Z1826,Z1826⟩,⟨Z2651,Z7133,Z2651,Z2651⟩⟩,⟨⟨Z386,(R Z4152 u84 84),Z386,Z386⟩,⟨(R u96 Z1217 96),(R Z5292 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1975,(R Z6743 u4 4),Z1975,Z1975⟩,⟨Z2834,Z7518,Z2834,Z2834⟩⟩,⟨⟨Z631,Z4490,Z631,Z631⟩,⟨Z1394,(R Z5472 u127 127),Z1394,Z1394⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6834 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u12 Z776 12),Z4944,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1659,(R (R Z5737 u112 112) u127 127),Z1659,Z1659⟩,⟨Z2334,Z6928,Z2334,Z2334⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z875,(R Z5001 u127 127),Z875,Z875⟩,⟨Z1738,Z5786,Z1738,Z1738⟩,⟨(R Z2427 u43 43),Z6995,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z294,Z3789,Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5167 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),Z6390,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2674,(R Z7270 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z459,(R Z4252 u127 127),Z459,Z459⟩,⟨Z1288,(R Z5339 u127 127),Z1288,Z1288⟩,⟨(R u71 Z2021 71),(R Z6768 u4 4),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2908,Z7590,Z2908,Z2908⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4584,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1484,(R Z5565 u127 127),Z1484,Z1484⟩,⟨(R u107 Z2221 107),(R (R Z6861 u4 4) u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R Z5058 u84 84),Z915,Z915⟩,⟨Z1759,(R Z5844 u112 112),Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z7063,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5191 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,(R Z6694 u116 116),Z1924,Z1924⟩,⟨Z2692,Z7398,Z2692,Z2692⟩⟩,⟨⟨(R Z519 u43 43),Z4303,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1340,Z5380,Z1340,Z1340⟩,⟨Z2055,(R (R Z6791 u4 4) u116 116),Z2055,Z2055⟩,⟨(R u121 Z2951 121),(R Z7683 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z703,(R (R Z4672 u112 112) u127 127),Z703,Z703⟩,⟨(R u126 Z1546 126),Z5670,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2241 107),(R (R Z6883 u4 4) u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z5086 u84 84),Z971,Z971⟩,⟨Z1797,(R Z5954 u4 4),Z1797,Z1797⟩,⟨Z2605,Z7092,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z343 7),Z4091,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5256,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,(R Z6731 u4 4),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7490,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u12 (R Z567 u4 4) 12),Z4391,(R u12 (R Z567 u4 4) 12),(R u12 (R Z567 u4 4) 12)⟩,⟨Z1379,(R Z5424 u112 112),Z1379,Z1379⟩,⟨(R u57 Z2089 57),(R Z6811 u4 4),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z7813 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4914 u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1637 96),(R Z5701 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6899 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3750,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5135 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1835,Z6046,Z1835,Z1835⟩,⟨Z2657,(R Z7200 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4163 u84 84) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),Z5300,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u7 Z1984 7),(R Z6749 u4 4),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u53 53),(R Z7529 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z641,(R Z4510 u127 127),Z641,Z641⟩,⟨(R u12 Z1402 12),(R (R Z5493 u112 112) u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2164,(R Z6840 u4 4),Z2164,Z2164⟩,(R Z3120 u128 128)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4950,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1689 65),(R Z5746 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u125 125),Z6942,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3533,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5769 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),Z6959,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z268,Z3757,Z268,Z268⟩,⟨(R u117 Z1058 117),(R Z5142 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1849,Z6178,Z1849,Z1849⟩,⟨(R Z2662 u116 116),Z7217,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4179 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z5311 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1993 7),(R Z6755 u4 4),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2855 117),Z7549,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z650,Z4534,Z650,Z650⟩,⟨(R u12 Z1410 12),(R Z5508 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2177,(R (R Z6846 u4 4) u116 116),Z2177,Z2177⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,Z5018,Z895,Z895⟩,⟨Z1744,(R Z5820 u112 112),Z1744,Z1744⟩,⟨Z2461,Z7021,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z304 7),Z3818,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R Z5175 u84 84) u112 112),Z1114,Z1114⟩,⟨(R Z1895 u53 53),Z6494,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2679,Z7294,Z2679,Z2679⟩⟩,⟨⟨Z484,Z4267,Z484,Z484⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5362 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2035,(R Z6779 u4 4),Z2035,Z2035⟩,⟨(R Z2928 u128 128),(R Z7595 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z685,(R Z4651 u112 112),Z685,Z685⟩,⟨(R Z1498 u125 125),(R (R Z5571 u112 112) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2226 107),(R Z6866 u4 4),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z940,(R Z5068 u84 84),Z940,Z940⟩,⟨Z1764,(R (R Z5852 u112 112) u127 127),Z1764,Z1764⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7075,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3955,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5206,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6715 u4 4),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u117 Z2757 117),Z7410,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z540 u76 76),Z4331,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,(R Z5400 u112 112),Z1358,Z1358⟩,⟨Z2068,(R Z6798 u4 4),Z2068,Z2068⟩,⟨(R u121 Z2957 121),Z7742,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4707 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1578 u32 32),(R Z5687 u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2256,Z6888,Z2256,Z2256⟩,Z3428⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3696,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z979,(R Z5096 u84 84),Z979,Z979⟩,⟨Z1814,(R Z5974 u4 4),Z1814,Z1814⟩,⟨(R Z2612 u116 116),Z7102,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4112,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1195,(R Z5270 u112 112),Z1195,Z1195⟩,⟨Z1965,(R Z6736 u4 4),Z1965,Z1965⟩,⟨(R u126 Z2815 126),Z7503,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z620,Z4475,Z620,Z620⟩,⟨Z1387,(R Z5457 u112 112),Z1387,Z1387⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6817 u4 4),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3048 121),(R Z7844 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4921,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1646 96),Z5714,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6915 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4973,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5774,Z1706,Z1706⟩,⟨(R u126 Z2394 126),Z6975,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z286,Z3776,Z286,Z286⟩,⟨Z1076,(R (R Z5150 u84 84) u112 112),Z1076,Z1076⟩,⟨Z1857,Z6310,Z1857,Z1857⟩,⟨Z2667,Z7252,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z431 65),Z4192,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5321,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2007 71),(R Z6759 u4 4),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2864 117),(R Z7562 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z654,Z4560,Z654,Z654⟩,⟨(R u96 Z1427 96),Z5536,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2186,(R Z6852 u4 4),Z2186,Z2186⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5040 u112 112),Z908,Z908⟩,⟨Z1752,(R Z5831 u127 127),Z1752,Z1752⟩,⟨(R u64 Z2474 64),(R Z7032 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3825,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z5180 u84 84),Z1123,Z1123⟩,⟨(R u117 Z1900 117),Z6558,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2683,(R Z7305 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R Z488 u76 76),Z4276,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1325,Z5368,Z1325,Z1325⟩,⟨Z2044,(R Z6784 u4 4),Z2044,Z2044⟩,⟨(R u57 Z2940 57),Z7608,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z692,(R Z4663 u112 112),Z692,Z692⟩,⟨(R u126 Z1535 126),Z5657,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2234 107),(R Z6870 u4 4),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5073 u84 84),Z958,Z958⟩,⟨Z1788,Z5860,Z1788,Z1788⟩,⟨(R (R Z2581 u54 54) u58 58),Z7081,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z4062,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5219,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6720 u4 4),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7442 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u12 Z552 12),(R Z4343 u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1370,Z5406,Z1370,Z1370⟩,⟨(R Z2077 u112 112),(R Z6803 u4 4),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7754,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4731 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1582 96),(R (R Z5692 u112 112) u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u12 Z2260 12),Z6892,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3439⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3712,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z988,(R Z5113 u84 84),Z988,Z988⟩,⟨Z1821,(R Z5994 u4 4),Z1821,Z1821⟩,⟨Z2623,Z7118,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z368 71),(R Z4131 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u32 32),Z5275,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1972,(R Z6740 u4 4),Z1972,Z1972⟩,⟨Z2830,Z7512,Z2830,Z2830⟩⟩,⟨⟨Z626,(R Z4486 u112 112),Z626,Z626⟩,⟨Z1391,(R Z5466 u112 112),Z1391,Z1391⟩,⟨(R u121 Z2128 121),(R Z6829 u4 4),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071⟩,⟨⟨(R u12 Z769 12),(R Z4936 u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5733 u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2326,Z6925,Z2326,Z2326⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4994,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5780,Z1726,Z1726⟩,⟨(R Z2423 u43 43),(R Z6980 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z290,Z3783,Z290,Z290⟩,⟨Z1088,(R Z5155 u84 84),Z1088,Z1088⟩,⟨Z1866,Z6370,Z1866,Z1866⟩,⟨Z2671,Z7260,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z453 12),(R Z4227 u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),Z5330,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2016 71),(R Z6764 u4 4),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,(R Z7586 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4568,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,(R Z5544 u112 112),Z1461,Z1461⟩,⟨(R u107 Z2217 107),(R Z6857 u4 4),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3612,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z912 u84 84),Z5054,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1756,(R Z5840 u112 112),Z1756,Z1756⟩,⟨(R u57 Z2516 57),Z7055,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R Z5185 u84 84),Z1127,Z1127⟩,⟨(R u117 Z1911 117),(R Z6646 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2689,Z7322,Z2689,Z2689⟩⟩,⟨⟨(R Z492 u76 76),(R Z4288 u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1337,(R Z5375 u112 112),Z1337,Z1337⟩,⟨Z2052,(R Z6788 u4 4),Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R Z7630 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,(R Z4668 u112 112),Z699,Z699⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5665 u112 112),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u107 Z2238 107),(R Z6878 u4 4),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),(R Z5082 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1793 107),(R Z5867 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7087,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5234 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z6726 u4 4),Z1954,Z1954⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7484 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4368 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1375,Z5415,Z1375,Z1375⟩,⟨(R Z2081 u112 112),(R Z6808 u4 4),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7792 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4907 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1633 96),(R Z5697 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u107 Z2271 107),Z6896,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5131 u84 84) u112 112),Z1023,Z1023⟩,⟨Z1829,(R Z6018 u4 4),Z1829,Z1829⟩,⟨Z2652,Z7158,Z2652,Z2652⟩⟩,⟨⟨Z387,(R Z4160 u84 84),Z387,Z387⟩,⟨(R u96 Z1222 96),(R Z5296 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1976,(R Z6744 u4 4),Z1976,Z1976⟩,⟨Z2842,(R Z7520 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z635,Z4494,Z635,Z635⟩,⟨Z1396,(R Z5481 u112 112),Z1396,Z1396⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6835 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3107⟩,⟨⟨(R Z782 u32 32),(R Z4945 u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1663 1),Z5740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6933,Z2336,Z2336⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,Z5009,Z877,Z877⟩,⟨Z1739,(R Z5787 u127 127),Z1739,Z1739⟩,⟨(R u107 Z2438 107),Z6996,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z295,Z3793,Z295,Z295⟩,⟨Z1103,(R Z5170 u84 84),Z1103,Z1103⟩,⟨(R Z1870 u116 116),(R Z6394 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2675,(R Z7281 u116 116),Z2675,Z2675⟩⟩,⟨⟨Z465,Z4254,Z465,Z465⟩,⟨(R (R Z1310 u30 30) u58 58),Z5352,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2022 71),(R Z6772 u4 4),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z7591,Z2914,Z2914⟩⟩,⟨⟨Z679,(R Z4587 u127 127),Z679,Z679⟩,⟨Z1487,(R Z5566 u112 112),Z1487,Z1487⟩,⟨(R u107 Z2222 107),(R Z6862 u4 4),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z916 u84 84),(R Z5062 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1760,(R Z5845 u112 112),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z7064,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3866,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R Z6702 u116 116),Z1925,Z1925⟩,⟨(R u117 Z2746 117),Z7400,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z531,(R Z4311 u127 127),Z531,Z531⟩,⟨Z1341,(R Z5381 u127 127),Z1341,Z1341⟩,⟨Z2056,(R Z6793 u4 4),Z2056,Z2056⟩,⟨(R u121 Z2952 121),(R Z7695 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z704,Z4674,Z704,Z704⟩,⟨Z1553,(R Z5671 u127 127),Z1553,Z1553⟩,⟨Z2242,Z6884,Z2242,Z2242⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,(R (R Z5087 u84 84) u127 127),Z972,Z972⟩,⟨(R u107 Z1799 107),(R Z5958 u4 4),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2607 u116 116),(R Z7093 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4094 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5257 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1959,(R Z6732 u4 4),Z1959,Z1959⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7491,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z4396 u112 112),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨Z1381,Z5428,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6813 u4 4),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3029 57),(R Z7828 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4915 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1638 96),Z5705,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2295,Z6900,Z2295,Z2295⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3753,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5136 u84 84),Z1051,Z1051⟩,⟨(R Z1844 u4 4),(R Z6094 u116 116),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2658,Z7203,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4164 u84 84) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u84 84),Z5301,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6750 u4 4),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,Z7533,Z2850,Z2850⟩⟩,⟨⟨Z644,(R Z4512 u127 127),Z644,Z644⟩,⟨Z1403,Z5496,Z1403,Z1403⟩,⟨Z2169,(R Z6841 u4 4),Z2169,Z2169⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z811,(R Z4951 u127 127),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5750,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u125 125),(R Z6944 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3534,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4965 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5771 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),Z6961,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨(R u117 Z1064 117),(R Z5145 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1851,(R Z6226 u116 116),Z1851,Z1851⟩,⟨(R Z2663 u116 116),Z7218,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4182 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5312 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1995 7),(R Z6756 u4 4),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2857,Z7556,Z2857,Z2857⟩⟩,⟨⟨Z651,Z4543,Z651,Z651⟩,⟨(R u12 Z1414 12),(R Z5525 u112 112),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2180,(R Z6847 u4 4),Z2180,Z2180⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,Z5019,Z897,Z897⟩,⟨Z1746,(R Z5821 u112 112),Z1746,Z1746⟩,⟨(R u64 Z2462 64),(R Z7025 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3822,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1115,(R (R Z5176 u84 84) u112 112),Z1115,Z1115⟩,⟨(R Z1897 u53 53),Z6538,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2680,Z7300,Z2680,Z2680⟩⟩,⟨⟨Z485,Z4271,Z485,Z485⟩,⟨Z1316,Z5363,Z1316,Z1316⟩,⟨Z2036,(R Z6780 u4 4),Z2036,Z2036⟩,⟨(R (R Z2929 u116 116) u128 128),Z7596,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z687,(R Z4654 u112 112),Z687,Z687⟩,⟨(R Z1499 u125 125),Z5574,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2230 107),(R (R Z6867 u4 4) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z5070 u84 84),Z941,Z941⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7077,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4058,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z5207 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1946 u46 46),(R Z6716 u4 4),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2758 117),Z7412,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u12 Z547 12),Z4332,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1363,(R Z5401 u112 112),Z1363,Z1363⟩,⟨Z2069,(R Z6799 u4 4),Z2069,Z2069⟩,⟨(R u121 Z2961 121),Z7743,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4722,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R Z5688 u112 112),Z1579,Z1579⟩,⟨(R u12 Z2257 12),Z6889,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3430⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3707,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z981,(R Z5100 u84 84),Z981,Z981⟩,⟨Z1818,(R Z5982 u4 4),Z1818,Z1818⟩,⟨Z2613,(R Z7105 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),(R Z4119 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1203 u32 32),Z5271,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1968,(R Z6737 u4 4),Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z7506,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z621,Z4482,Z621,Z621⟩,⟨Z1388,Z5461,Z1388,Z1388⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6822 u4 4),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7849 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4927,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1649 96),Z5715,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2322,Z6918,Z2322,Z2322⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4976,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R Z2396 u112 112),Z6976,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,⟨Z1077,(R Z5151 u84 84),Z1077,Z1077⟩,⟨Z1859,(R Z6342 u116 116),Z1859,Z1859⟩,⟨Z2668,Z7254,Z2668,Z2668⟩⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨(R u121 Z1274 121),Z5322,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2010 71),(R Z6760 u4 4),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2876 u127 127),Z7568,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z657,(R Z4563 u112 112),Z657,Z657⟩,⟨(R u96 Z1433 96),Z5537,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2187,(R Z6853 u4 4),Z2187,Z2187⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R (R Z5041 u112 112) u127 127),Z909,Z909⟩,⟨Z1753,(R Z5836 u127 127),Z1753,Z1753⟩,⟨(R Z2476 u46 46),(R Z7036 u116 116),(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R Z5181 u84 84),Z1124,Z1124⟩,⟨Z1902,(R Z6562 u116 116),Z1902,Z1902⟩,⟨Z2684,Z7308,Z2684,Z2684⟩⟩,⟨⟨(R Z489 u76 76),Z4283,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1326,Z5371,Z1326,Z1326⟩,⟨Z2047,(R Z6785 u4 4),Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z7615,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z693,(R Z4664 u112 112),Z693,Z693⟩,⟨(R u126 Z1536 126),Z5658,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2235 107),(R (R Z6872 u4 4) u116 116),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R Z5077 u84 84),Z961,Z961⟩,⟨(R Z1789 u43 43),(R Z5861 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7082,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z4064,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1951,(R Z6723 u4 4),Z1951,Z1951⟩,⟨(R (R u117 Z2767 117) u125 125),Z7448,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4344 u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1372,(R Z5407 u127 127),Z1372,Z1372⟩,⟨(R Z2078 u112 112),(R (R Z6804 u4 4) u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7761 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4732 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1584 96),Z5693,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u12 Z2261 12),Z6893,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3713,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z992,(R (R Z5114 u84 84) u127 127),Z992,Z992⟩,⟨Z1823,(R Z5998 u4 4),Z1823,Z1823⟩,⟨Z2632,Z7120,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z369 71),(R Z4142 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1210 96),(R Z5276 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1973,(R Z6741 u4 4),Z1973,Z1973⟩,⟨Z2831,Z7513,Z2831,Z2831⟩⟩,⟨⟨Z628,(R Z4487 u112 112),Z628,Z628⟩,⟨Z1392,Z5470,Z1392,Z1392⟩,⟨Z2136,(R Z6831 u4 4),Z2136,Z2136⟩,(R u64 Z3089 64)⟩,⟨⟨(R u12 Z771 12),Z4937,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5735 u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2330,Z6926,Z2330,Z2330⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z4995 u112 112),Z859,Z859⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2425,Z6988,Z2425,Z2425⟩⟩,⟨⟨Z291,Z3784,Z291,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5156 u84 84) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1867 u116 116),Z6382,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2672,Z7262,Z2672,Z2672⟩⟩,⟨⟨(R u12 Z454 12),(R Z4228 u112 112),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u121 Z1280 121),(R Z5333 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2018 71),(R Z6765 u4 4),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z7588,Z2888,Z2888⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4570,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5549,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2219 107),(R Z6858 u4 4),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z5055 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1757,(R Z5841 u112 112),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z7058,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R (R Z5186 u84 84) u127 127),Z1128,Z1128⟩,⟨(R u117 Z1914 117),(R Z6666 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2690,Z7337,Z2690,Z2690⟩⟩,⟨⟨Z493,Z4292,Z493,Z493⟩,⟨Z1338,Z5376,Z1338,Z1338⟩,⟨Z2053,(R Z6789 u4 4),Z2053,Z2053⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7631,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z701,(R (R Z4670 u112 112) u127 127),Z701,Z701⟩,⟨(R u126 Z1544 126),Z5666,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u107 Z2239 107),(R (R Z6879 u4 4) u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),(R Z5083 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1794,(R Z5868 u127 127),Z1794,Z1794⟩,⟨Z2593,Z7089,Z2593,Z2593⟩⟩,⟨⟨(R u7 Z338 7),Z4083,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1955,(R Z6727 u4 4),Z1955,Z1955⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7488 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u12 Z562 12),Z4383,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1376,(R Z5416 u127 127),Z1376,Z1376⟩,⟨(R Z2082 u112 112),(R Z6809 u4 4),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3019 57),Z7808,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4911 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1634 96),Z5699,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u107 Z2276 107),Z6897,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5132 u84 84),Z1044,Z1044⟩,⟨Z1830,(R (R Z6022 u4 4) u116 116),Z1830,Z1830⟩,⟨Z2655,(R Z7168 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4161 u84 84) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R (R Z5297 u112 112) u127 127),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1977,(R Z6745 u4 4),Z1977,Z1977⟩,⟨Z2843,Z7522,Z2843,Z2843⟩⟩,⟨⟨Z637,Z4506,Z637,Z637⟩,⟨(R u12 Z1397 12),(R Z5487 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6837 u4 4) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u96 Z787 96),Z4946,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z6939,Z2339,Z2339⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z5011 u127 127),Z879,Z879⟩,⟨Z1740,(R Z5788 u127 127),Z1740,Z1740⟩,⟨(R u107 Z2440 107),Z7003,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z296,Z3795,Z296,Z296⟩,⟨Z1105,(R (R Z5171 u84 84) u127 127),Z1105,Z1105⟩,⟨Z1871,Z6398,Z1871,Z1871⟩,⟨Z2676,(R Z7285 u116 116),Z2676,Z2676⟩⟩,⟨⟨Z472,Z4256,Z472,Z472⟩,⟨(R (R Z1311 u30 30) u58 58),Z5353,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R Z6774 u4 4),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2920,Z7592,Z2920,Z2920⟩⟩,⟨⟨Z680,(R Z4588 u127 127),Z680,Z680⟩,⟨(R Z1495 u125 125),(R Z5567 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2223 107),(R Z6863 u4 4),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,(R Z5063 u84 84),Z917,Z917⟩,⟨Z1761,(R (R Z5846 u112 112) u127 127),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7067,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5193,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z6710 u116 116),Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z7402,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u107 Z532 107),Z4316,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1346,(R Z5396 u127 127),Z1346,Z1346⟩,⟨Z2057,(R Z6795 u4 4),Z2057,Z2057⟩,⟨(R u121 Z2953 121),(R Z7725 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z705,Z4683,Z705,Z705⟩,⟨Z1566,(R Z5680 u112 112),Z1566,Z1566⟩,⟨Z2253,Z6885,Z2253,Z2253⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,(R Z5088 u84 84),Z974,Z974⟩,⟨(R u107 Z1802 107),(R Z5962 u4 4),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2608 u116 116),Z7094,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4095 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5262,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1961,(R Z6733 u4 4),Z1961,Z1961⟩,⟨(R u126 Z2809 126),Z7498,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u12 (R Z572 u4 4) 12),Z4411,(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨Z1384,(R Z5447 u112 112),Z1384,Z1384⟩,⟨(R u121 Z2115 121),(R Z6814 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z7830 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4916 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1640 96),(R Z5706 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2310,Z6904,Z2310,Z2310⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3754,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5137 u84 84) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1845,Z6114,Z1845,Z1845⟩,⟨Z2659,Z7206,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),(R Z4166 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R Z5302 u127 127),Z1235,Z1235⟩,⟨(R u7 Z1987 7),(R Z6751 u4 4),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u53 53),(R Z7537 u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z646,Z4515,Z646,Z646⟩,⟨(R u12 Z1404 12),(R Z5498 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2171,(R Z6843 u4 4),Z2171,Z2171⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z814 1),Z4956,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5751 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u125 125),Z6955,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4969,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5772 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z6965,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨(R u117 Z1067 117),(R Z5146 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1853,(R Z6286 u116 116),Z1853,Z1853⟩,⟨(R Z2664 u116 116),Z7224,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4187 u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5317,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1996 7),(R Z6757 u4 4),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,Z7558,Z2858,Z2858⟩⟩,⟨⟨Z652,Z4547,Z652,Z652⟩,⟨(R u96 Z1421 96),Z5530,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2183,(R Z6849 u4 4),Z2183,Z2183⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5020 u127 127),Z899,Z899⟩,⟨Z1749,(R (R Z5822 u112 112) u127 127),Z1749,Z1749⟩,⟨Z2463,Z7026,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z309 7),Z3823,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,(R (R (R Z5177 u84 84) u112 112) u127 127),Z1119,Z1119⟩,⟨Z1898,Z6550,Z1898,Z1898⟩,⟨Z2681,Z7302,Z2681,Z2681⟩⟩,⟨⟨Z486,Z4274,Z486,Z486⟩,⟨Z1317,(R Z5366 u112 112),Z1317,Z1317⟩,⟨Z2041,(R Z6782 u4 4),Z2041,Z2041⟩,⟨(R (R Z2930 u116 116) u128 128),Z7601,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z689,(R Z4655 u112 112),Z689,Z689⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5586 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u107 Z2232 107),(R Z6868 u4 4),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R Z5071 u84 84),Z942,Z942⟩,⟨Z1771,Z5855,Z1771,Z1771⟩,⟨Z2560,Z7078,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),Z4059,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z5215 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6717 u4 4),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2761 117),Z7413,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u12 Z549 12),Z4339,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1368,(R (R Z5402 u112 112) u127 127),Z1368,Z1368⟩,⟨Z2072,(R Z6801 u4 4),Z2072,Z2072⟩,⟨(R u121 Z2962 121),(R Z7746 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4727 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1580 96),(R Z5690 u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u12 Z2258 12),Z6890,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3433⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3708,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z983,(R (R Z5101 u84 84) u127 127),Z983,Z983⟩,⟨Z1819,(R Z5986 u4 4),Z1819,Z1819⟩,⟨Z2619,Z7108,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z366 71),(R Z4126 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z5272,Z1205,Z1205⟩,⟨Z1969,(R Z6738 u4 4),Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z7508,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z623,Z4483,Z623,Z623⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6824 u4 4),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7852 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z754,Z4931,Z754,Z754⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5716 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4977,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨Z2401,Z6978,Z2401,Z2401⟩⟩,⟨⟨Z288,Z3780,Z288,Z288⟩,⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨Z1862,Z6362,Z1862,Z1862⟩,⟨Z2669,(R Z7255 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z440,Z4216,Z440,Z440⟩,⟨(R u121 Z1276 121),Z5325,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2012 71),(R Z6761 u4 4),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7578,Z2878,Z2878⟩⟩,⟨⟨Z663,(R Z4564 u112 112),Z663,Z663⟩,⟨(R (R Z1444 u76 76) u84 84),Z5540,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2188,(R (R Z6854 u4 4) u116 116),Z2188,Z2188⟩,Z3231⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z910,Z5044,Z910,Z910⟩,⟨Z1754,(R Z5837 u127 127),Z1754,Z1754⟩,⟨Z2507,Z7039,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R (R Z5182 u84 84) u127 127),Z1125,Z1125⟩,⟨(R u117 Z1903 117),(R Z6594 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2685,Z7309,Z2685,Z2685⟩⟩,⟨⟨(R Z490 u76 76),(R Z4286 u112 112),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1328,(R Z5372 u127 127),Z1328,Z1328⟩,⟨Z2048,(R Z6786 u4 4),Z2048,Z2048⟩,⟨(R u57 Z2945 57),(R Z7625 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z695,(R Z4666 u112 112),Z695,Z695⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5660,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u107 Z2236 107),(R Z6874 u4 4),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3382⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨(R Z964 u84 84),(R Z5078 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1790 u43 43),(R Z5862 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2584 u58 58),Z7085,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z334,Z4075,Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5228 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1952,(R Z6724 u4 4),Z1952,Z1952⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7472 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u12 Z556 12),Z4350,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1373,Z5409,Z1373,Z1373⟩,⟨Z2079,(R Z6806 u4 4),Z2079,Z2079⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7764 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4904 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1585 96),Z5695,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u12 Z2262 12),Z6894,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z994 u4 4),(R Z5127 u84 84),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨Z1824,(R Z6002 u4 4),Z1824,Z1824⟩,⟨Z2635,Z7132,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z370 71),(R Z4150 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1212,(R Z5291 u127 127),Z1212,Z1212⟩,⟨Z1974,(R Z6742 u4 4),Z1974,Z1974⟩,⟨Z2832,Z7517,Z2832,Z2832⟩⟩,⟨⟨Z629,(R Z4488 u112 112),Z629,Z629⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨Z2151,(R Z6832 u4 4),Z2151,Z2151⟩,Z3091⟩,⟨⟨Z773,Z4938,Z773,Z773⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5736 u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2332,Z6927,Z2332,Z2332⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5000,Z864,Z864⟩,⟨Z1735,(R Z5782 u127 127),Z1735,Z1735⟩,⟨(R Z2426 u43 43),Z6993,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨Z293,Z3786,Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5165 u84 84) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),Z6386,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2673,Z7268,Z2673,Z2673⟩⟩,⟨⟨(R u12 Z456 12),Z4243,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1282,Z5338,Z1282,Z1282⟩,⟨(R u71 Z2019 71),(R Z6766 u4 4),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2897,Z7589,Z2897,Z2897⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4582,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5550 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u107 Z2220 107),(R Z6859 u4 4),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z914 u84 84),(R Z5056 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1758,(R (R Z5842 u112 112) u127 127),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7061,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5190 u84 84),Z1129,Z1129⟩,⟨Z1919,(R Z6682 u116 116),Z1919,Z1919⟩,⟨Z2691,(R Z7393 u116 116),Z2691,Z2691⟩⟩,⟨⟨(R u12 Z499 12),Z4294,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1339,Z5379,Z1339,Z1339⟩,⟨Z2054,(R Z6790 u4 4),Z2054,Z2054⟩,⟨(R u121 Z2949 121),Z7639,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z702,(R (R Z4671 u112 112) u127 127),Z702,Z702⟩,⟨(R u126 Z1545 126),Z5669,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u107 Z2240 107),(R (R Z6881 u4 4) u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,(R Z5085 u84 84),Z969,Z969⟩,⟨(R u107 Z1796 107),(R Z5872 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2596,Z7090,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z342 7),Z4084,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5251 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1956,(R (R Z6729 u4 4) u116 116),Z1956,Z1956⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7489,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u12 Z565 12),Z4384,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1378,(R Z5417 u127 127),Z1378,Z1378⟩,⟨Z2083,(R Z6810 u4 4),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7810 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4913 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1635 96),Z5700,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2282,Z6898,Z2282,Z2282⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3741,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5133 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,⟨Z2656,(R Z7186 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4162 u84 84) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z5298,Z1224,Z1224⟩,⟨(R u7 Z1981 7),(R (R Z6746 u4 4) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u53 53),Z7523,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z638,Z4508,Z638,Z638⟩,⟨Z1398,(R Z5492 u112 112),Z1398,Z1398⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6839 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u96 Z798 96),Z4949,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u1 Z1672 1),Z5744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u125 125),Z6941,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5013,Z882,Z882⟩,⟨Z1741,(R Z5817 u112 112),Z1741,Z1741⟩,⟨(R (R Z2451 u112 112) u127 127),Z7016,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨Z297,Z3799,Z297,Z297⟩,⟨Z1107,(R (R Z5172 u84 84) u112 112),Z1107,Z1107⟩,⟨Z1893,Z6410,Z1893,Z1893⟩,⟨Z2677,(R Z7288 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z476,Z4260,Z476,Z476⟩,⟨(R Z1312 u58 58),(R Z5356 u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2024,(R Z6775 u4 4),Z2024,Z2024⟩,⟨(R (R Z2925 u116 116) u128 128),Z7593,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z682,(R Z4623 u112 112),Z682,Z682⟩,⟨(R Z1496 u125 125),(R Z5569 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2224 107),(R Z6864 u4 4),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5066 u84 84) u112 112),Z926,Z926⟩,⟨Z1762,(R Z5850 u112 112),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z7068,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5198,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R Z6713 u4 4),Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z7408,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u107 Z535 107),Z4322,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1347,(R Z5397 u112 112),Z1347,Z1347⟩,⟨Z2059,(R Z6796 u4 4),Z2059,Z2059⟩,⟨(R u121 Z2955 121),(R Z7728 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4698,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),Z5685,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2254,Z6886,Z2254,Z2254⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3692,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,(R Z5090 u84 84),Z975,Z975⟩,⟨(R u107 Z1805 107),(R Z5966 u4 4),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2610 u116 116),Z7097,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4102,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5265,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1962,(R Z6734 u4 4),Z1962,Z1962⟩,⟨(R u126 Z2812 126),(R Z7499 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z599,(R Z4420 u127 127),Z599,Z599⟩,⟨Z1385,Z5452,Z1385,Z1385⟩,⟨(R u121 Z2117 121),(R Z6815 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z7831,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4919 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1643 96),(R Z5707 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6907,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨Z247,Z3755,Z247,Z247⟩,⟨Z1054,(R Z5138 u84 84),Z1054,Z1054⟩,⟨Z1846,Z6130,Z1846,Z1846⟩,⟨(R Z2660 u116 116),Z7212,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5306 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1990 7),(R Z6753 u4 4),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2852 117),Z7538,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z647,Z4523,Z647,Z647⟩,⟨(R u12 Z1408 12),(R Z5502 u127 127),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2173,(R Z6844 u4 4),Z2173,Z2173⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z817 1),(R Z4959 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5752 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),(R Z6957 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33177 ok33177)
