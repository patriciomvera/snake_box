import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260709) (lf 882796790993436704) (lf 90117)) (node (lf 15369281669) (lf 963882479772155980) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 954865383100809274) (lf 13356277955) (lf 13356277955)) (node (lf 15101305041) (lf 6272568601973985820684) (lf 15101305041) (lf 15101305041))) (node (node (lf 106507) (lf 3244363) (lf 7453340380972290916390) (lf 106507)) (node (lf 24741897609229) (lf 116558702215196) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453641) (lf 9150639022727563657306) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 909804096851623948) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161191059) (lf 3449251) (lf 8560226100085774745656) (lf 14161191059)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 7231754255613330292744) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 8560081965106489327636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279039888305635340) (lf 1116978478823964700) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 2039993) (lf 954857686519414828) (lf 2039993) (lf 2039993)) (node (lf 14832803989) (lf 747672311242735624) (lf 14832803989) (lf 14832803989)) (node (lf 2015470) (lf 7453340372176197894166) (lf 2015470) (lf 2015470)))) (node (node (node (lf 1138823) (lf 3457325) (lf 891817184522125344) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1035944469373550603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 1026937269984591944) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 7305604284502109274124) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3490133) (lf 792726999214194730) (lf 95118293082253)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291233317385855918090) (lf 1103473177297993736) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196226605860044872) (lf 675621314274443284) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 99516339626117) (lf 11543830572) (lf 8560226106682844512324) (lf 99516339626117)) (node (lf 103916265447573) (lf 126458870415456) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412365) (lf 7305577260705321746440) (lf 53331750412365) (lf 53331750412365)) (node (lf 1666396739890462770) (lf 7674737328758622568468) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846487) (lf 1053936880133685292) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221082) (lf 98963563282484) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577650839) (lf 8560081958509419560968) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 738675003700281370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 6789167521225479897124) (lf 1409392645)) (node (lf 15637717129) (lf 1035947767908483083) (lf 15637717129) (lf 15637717129)) (node (lf 954875284410613892) (lf 123152819290184) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497435301) (lf 7674584201973245181964) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187975) (lf 3375461) (lf 8781559999676346351658) (lf 1187975)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 1103492969447112726) (lf 1679437) (lf 1679437)) (node (lf 130307900137643) (lf 765693303332274196) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 8264961085922410414108) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229322190992) (lf 675614717204676616) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 738672804677025814) (lf 2023543) (lf 2023543))) (node (node (lf 158336117121052) (lf 1116991671687872523) (lf 158336117121052) (lf 158336117121052)) (node (lf 11732412989545260630046) (lf 1116991671688364084) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558295504352788506) (lf 7674737322161552801800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 7453232287984164061210) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 3350935) (lf 7453376408669798318116) (lf 1105927)) (node (lf 58827831861283) (lf 1117018059967332363) (lf 58827831861283) (lf 58827831861283)) (node (lf 98531217785703672605851654) (lf 8634103159368411021388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 8560081960708442816524) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940557) (lf 3539307) (lf 8560199074089963962416) (lf 14026940557)) (node (lf 1369155862660497452) (lf 14630469704) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 121510062301381) (lf 134703328510020) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 7305658332095684329492) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 102814874558611) (lf 15704612970) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 1008892085954936860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698602707) (lf 1044909887320227848) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7453232285785140805654) (lf 16577650871) (lf 16577650871))) (node (node (lf 1351717) (lf 117657073008712) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 981884781841825846) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 6124985642184786214924) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 891806189405683744) (lf 155659)) (node (lf 30239724199971) (lf 1026932871938015243) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 1035930176393625658) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 7305586270103599759372) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3391821) (lf 882796792738512934) (lf 1155211)) (node (lf 1351104630041640972) (lf 126454307012636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729259970569) (lf 1053965465624068192) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 8560226075896518934540) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3187075) (lf 7674737351848366751806) (lf 12013756563)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (node (lf 7449731147) (lf 630578720930889736) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 7674674278363839266836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 103914386186389) (lf 918828887084204043) (lf 103914386186389) (lf 103914386186389)) (node (lf 32439015923739) (lf 8486511174787770613804) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761367) (lf 6789167505832317108232) (lf 1761367) (lf 1761367)) (node (lf 16510730430) (lf 7674728322658879438870) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1204363) (lf 3211569) (lf 909834881834975264) (lf 1204363)) (node (lf 15637733541) (lf 116557561593940) (lf 15637733541) (lf 15637733541)) (node (lf 55531042021381) (lf 1117009263874179144) (lf 55531042021381) (lf 55531042021381)) (node (lf 55531981545509) (lf 738667307118886924) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552966797) (lf 3424599) (lf 7674674290458467172394) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 117659824472116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129206509478091) (lf 1103492968507588616) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016101) (lf 6272586620770541846548) (lf 16712016101) (lf 16712016101))) (node (node (lf 810733704834072708) (lf 12080734260) (lf 909835982688829510) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 126459138850916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 8559955857719852957704) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 909808494898135060) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 1116987274916986924) (lf 4228112411) (lf 4228112411)) (node (lf 1548475) (lf 954862084565925940) (lf 1548475) (lf 1548475)) (node (lf 16711868629) (lf 7453313342881852227592) (lf 16711868629) (lf 16711868629)) (node (lf 3260681) (lf 828746997589868570) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3309881) (lf 8560054952304818077732) (lf 4630683653)) (node (lf 15637880969) (lf 1117012563684425818) (lf 15637880969) (lf 15637880969)) (node (lf 1026937276964839556) (lf 125351842578504) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074083391570215076) (lf 7453232280287582666764) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302667) (lf 3506533) (lf 7453313364872084783152) (lf 1302667)) (node (lf 11879702695) (lf 12482838586) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 1103509462390210586) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 891794094777696276) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 963870385950048390) (lf 14630469643) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 918820090991411228) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 7305604282303086018568) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 855766396733489174) (lf 7986798679) (lf 7986798679))) (node (node (lf 2886000675) (lf 100063074762763) (lf 2886000675) (lf 2886000675)) (node (lf 11732412989545260630046) (lf 954863182198407222) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120960977617050) (lf 7674755336560062316552) (lf 120960977617050) (lf 120960977617050)) (node (lf 3195157) (lf 7010528444612839030810) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3227973) (lf 7674755351953225105444) (lf 581639)) (node (lf 90068884532266470469812234) (lf 1117019160485757030) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 127007486173379) (lf 8265105231896812109908) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 8560117989505461846028) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 936845489248239752) (lf 3342703) (lf 7305793459875714990136) (lf 936845489248239752)) (node (lf 1450159) (lf 15704342600) (lf 1450159) (lf 1450159)) (node (lf 130306155323533) (lf 1103496271471706186) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143666995246) (lf 8560036929110215540756) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 810742498443296812) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698569875) (lf 7231862342004387381256) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484920) (lf 7674611229068567592982) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10773348923200854310916) (lf 125351037042699) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819308721) (lf 1116992771199991862) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034767) (lf 7010429357724455305228) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391773) (lf 8560172040397571784730) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 891809487940616224) (lf 548883)) (node (lf 10847144907794593103878) (lf 112159515082828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 1026932871938015304) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 8559964867118130970636) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3178833) (lf 8560181054193896308774) (lf 1155085)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532530700077006856) (lf 9150621013826612281444) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642343) (lf 6124994653782087483412) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 29139004465157) (lf 1105931) (lf 7453376426261984362564) (lf 29139004465157)) (node (lf 31339638464533) (lf 14362214486) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448523) (lf 666607513789169672) (lf 14027448523) (lf 14027448523)) (node (lf 7583965233) (lf 855765299369590804) (lf 7583965233) (lf 7583965233))) (node (node (lf 846763051944411276) (lf 963864887317676076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1414162721943142426) (lf 8486322028001467220020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232641372183) (lf 765686709752250376) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7674737329858134196246) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3326257) (lf 909835981346619424) (lf 1597587)) (node (lf 12416508041) (lf 1008923973604081750) (lf 12416508041) (lf 12416508041)) (node (lf 117111747289283) (lf 1026940568519524424) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603336999258325028) (lf 855760899175350284) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 7527046286980976582794) (lf 3473755) (lf 7674728333653995716650) (lf 7527046286980976582794)) (node (lf 1433647) (lf 128654940913716) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 1103490769752735756) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 7231817312605183361044) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7822230220957683957892) (lf 12483387450) (lf 1044943972181196870) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 15435956326) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632502292552) (lf 6124994647185017716744) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1859795) (lf 1044916484390502420) (lf 1859795) (lf 1859795))) (node (node (lf 6375858207) (lf 963869285364187188) (lf 6375858207) (lf 6375858207)) (node (lf 1548469) (lf 8634058110177997701172) (lf 1548469) (lf 1548469)) (node (lf 16644751572) (lf 7305766411889671651336) (lf 16644751572) (lf 16644751572)) (node (lf 3195149) (lf 909811792090497050) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3473723) (lf 8560081973902582349860) (lf 11074084997)) (node (lf 1044936279761125512) (lf 1053965467436007520) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 56629748359235) (lf 1117019159478976584) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029942616103) (lf 7305676342096147333132) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433735) (lf 3424615) (lf 7453367408067613327408) (lf 1433735)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (node (lf 1495239061920055308) (lf 1103490771497566246) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1062978719843958954) (lf 6125057704176870785044) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 50031738724379) (lf 15033524320) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 1026906483658915868) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107619411) (lf 738665108095631368) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 82469680578582) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476967587) (lf 1035930175722176523) (lf 11476967587) (lf 11476967587)) (node (lf 1564859) (lf 1116992771199664182) (lf 1564859) (lf 1564859)) (node (lf 15101305051) (lf 936823495592640520) (lf 15101305051) (lf 15101305051)) (node (lf 3162391) (lf 8560054946807259938842) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3260743) (lf 7453250308979743342630) (lf 1630343)) (node (lf 6862972516324592599178) (lf 128652189499498) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035941177349128326) (lf 9150593983432754987092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7453367388276404027404) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3422724115) (lf 3391859) (lf 8560172056890246201400) (lf 3422724115)) (node (lf 1450129) (lf 123158993305676) (lf 1450129) (lf 1450129)) (node (lf 8117504253868195217548) (lf 5534653800828964536328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 7674611227969055965204) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 8043618171440365453450) (lf 954848892238331932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 171531867463732) (lf 981879282807144492) (lf 171531867463732) (lf 171531867463732)) (node (lf 186922681647172) (lf 8560027915313891016712) (lf 186922681647172) (lf 186922681647172)) (node (lf 1121531563521933496) (lf 7674638250666331865110) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369281699) (lf 9060614216) (lf 15369281699) (lf 15369281699)) (node (lf 12752224432) (lf 981886979388538938) (lf 12752224432) (lf 12752224432)) (node (lf 12913153249393756454942) (lf 7674512144379207122956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 7674755346455666966554) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 909828284765110304) (lf 1138821)) (node (lf 15503515811) (lf 963886877818667092) (lf 15503515811) (lf 15503515811)) (node (lf 46734143692867) (lf 1117004865827602504) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 6272586616372495335436) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887652997285959254020) (lf 3375445) (lf 8560226090190170095654) (lf 9887652997285959254020)) (node (lf 97318390243469) (lf 117659287601196) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829979623499) (lf 1117019159479058534) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 7010438369321756573716) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981059645083369476) (lf 136348502523915) (lf 7674755369545411149892) (lf 10182981059645083369476)) (node (lf 1387139475112755220) (lf 126458467762266) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16040714443) (lf 6493920521460625080328) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7674728321559367811092) (lf 974899) (lf 974899))) (node (node (lf 8117414155484147122316) (lf 1008900883859898412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911276715) (lf 918833285130944564) (lf 105015911276715) (lf 105015911276715)) (node (lf 14430134471) (lf 7305703361494888349704) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 909809594409762838) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3473717) (lf 111056983244832) (lf 872488965)) (node (lf 11879620745) (lf 117657073221718) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 1117012562409111624) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 936825693675978764) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 3277151) (lf 8560181056392919564330) (lf 647199)) (node (lf 7449485359) (lf 112162400469046) (lf 7449485359) (lf 7449485359)) (node (lf 8634004080183119200394) (lf 1103489670777962516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630361895557480490) (lf 693635712783958036) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256632915856606773254) (lf 13691347020) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 16643981424) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 7231799291609604079624) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 7231817313704694988822) (lf 2040053) (lf 2040053))) (node (node (lf 158331889238044) (lf 1053941275965161483) (lf 158331889238044) (lf 158331889238044)) (node (lf 12685058205) (lf 1026919678603984948) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 7674728314962298044424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 7453223280784909303834) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3211583) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 32438747504683) (lf 1035953267681312868) (lf 32438747504683) (lf 32438747504683)) (node (lf 56630151012419) (lf 954875278705459276) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029808136231) (lf 6789194529629104635916) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 3391851) (lf 7674737344151785357360) (lf 1695919)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 1103490772705525816) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 7674584206371291693076) (lf 15906726061) (lf 15906726061))) (node (node (lf 85232590957989897477251082) (lf 15436144742) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135801968320663) (lf 918820093407363100) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150867) (lf 891787497707929608) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 7453223278585886048278) (lf 2023639) (lf 2023639))) (node (node (lf 12013854883) (lf 112155286896651) (lf 12013854883) (lf 12013854883)) (node (lf 1564831) (lf 954863184077553718) (lf 1564831) (lf 1564831)) (node (lf 15101305045) (lf 5534689831825006821388) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 7305739400187512029210) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188989884648439812) (lf 3424585) (lf 7305739406784581795878) (lf 1188989884648439812)) (node (lf 8633913991695749628042) (lf 136348770959472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120453701) (lf 8265123247394833252438) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 7453376395475658784780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570224147) (lf 3539315) (lf 8560181064089500958776) (lf 5570224147)) (node (lf 3959873587) (lf 119860995244116) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898083468) (lf 6124949611188743929864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 7305703368091958116372) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143888236557) (lf 1053928084040663068) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 1116987273641525292) (lf 16711622839) (lf 16711622839)) (node (lf 186922681532436) (lf 7231871349203642138632) (lf 186922681532436) (lf 186922681532436)) (node (lf 1941693) (lf 7453313350578433622038) (lf 1941693) (lf 1941693))) (node (node (lf 11611185285) (lf 136348770959432) (lf 11611185285) (lf 11611185285)) (node (lf 4765294659) (lf 1053944574500208698) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 5682272791614206427148) (lf 6510338129) (lf 6510338129)) (node (lf 3293473) (lf 828752495148040224) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 891803990382395424) (lf 155653)) (node (lf 125906229436549) (lf 981896878281670732) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624713411) (lf 963872582355566650) (lf 13624713411) (lf 13624713411)) (node (lf 15101296848) (lf 6493929530858903093260) (lf 15101296848) (lf 15101296848))) (node (node (lf 221195) (lf 3260747) (lf 7305793449980110340134) (lf 221195)) (node (lf 26941055082509) (lf 117658213859356) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 1117012562409291866) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076843046387410583718) (lf 8560199054298754662412) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 3473785) (lf 8781695115361749106744) (lf 10403111059)) (node (lf 12148170899) (lf 14227996756) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 7305541231908302716936) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 7231952420594004721684) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279038238836817932) (lf 810742494416699403) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1531963) (lf 8265105209906579554348) (lf 1531963) (lf 1531963)) (node (lf 14295802005) (lf 8560036922513145774088) (lf 14295802005) (lf 14295802005)) (node (lf 16510730430) (lf 855766398881218582) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1204359) (lf 3506477) (lf 909831583300042784) (lf 1204359)) (node (lf 11879637157) (lf 1053958868151468043) (lf 11879637157) (lf 11879637157)) (node (lf 55530505183301) (lf 1035944469373550664) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 7453178237092054122508) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3539285) (lf 8560081977201117233194) (lf 112710479126669)) (node (lf 130303739076749) (lf 12080185396) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291233317385788735498) (lf 1103478674856214536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 8559964871516177481748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 117108525670533) (lf 11543085067) (lf 1044942872669569092) (lf 117108525670533)) (node (lf 101716973625493) (lf 128657893703776) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412361) (lf 7453151213295266594824) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 891794096388620308) (lf 2023669) (lf 2023669))) (node (node (lf 4228128799) (lf 94565516541963) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 1116991671688036404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135804116066455) (lf 7010591485112017682440) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 747682203089240090) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 7305676355290286866468) (lf 2483134469)) (node (lf 12416589961) (lf 1053962168901124186) (lf 12416589961) (lf 12416589961)) (node (lf 1026932878448541828) (lf 1117015860944044104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 8560027917512914272268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302673) (lf 3391845) (lf 936842187290312746) (lf 1302673)) (node (lf 7449468967) (lf 128655075131446) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 1103475377529241626) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 828743699054985236) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 118209782210711) (lf 14362001419) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 8486322014807327686684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329751184) (lf 8559964864919107715080) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147495) (lf 747680004065984534) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 1116991672963498036) (lf 1335331) (lf 1335331)) (node (lf 1432179320012849182) (lf 8264979114614571089974) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 121510733373595) (lf 891787499318853640) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 747682206847385626) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 3547567) (lf 7674737337554715590692) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1117018061242564708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 1035940071998275660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 7231952416195958210572) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879456905) (lf 3162479) (lf 8781560002974881234992) (lf 11879456905)) (node (lf 167133284016174) (lf 15033172040) (lf 167133284016174) (lf 167133284016174)) (node (lf 130306155323589) (lf 1103509465208782916) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7453232284685629177876) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603027) (lf 1106032) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 1026906484464451612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134467) (lf 6125057697579801018376) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7674593214670058078230) (lf 2039929) (lf 2039929))) (node (node (lf 29140078338083) (lf 119856096297032) (lf 29140078338083) (lf 29140078338083)) (node (lf 12819292319) (lf 1008906379606097974) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 7305793443383040573466) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 909820588183601184) (lf 286731)) (node (lf 56628540137507) (lf 1035940071326973963) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161600707) (lf 1116994970223247418) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 3440973) (lf 8560172046994641551398) (lf 1269899)) (node (lf 1351106279510409228) (lf 128653330300956) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57729796874249) (lf 1117015860944175200) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 5682272796012252938260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161240211) (lf 3219847) (lf 7674755366246876266558) (lf 14161240211)) (node (lf 12550824083) (lf 125358687682646) (lf 12550824083) (lf 12550824083)) (node (lf 6375989319) (lf 8559919828922833928200) (lf 6375989319) (lf 6375989319)) (node (lf 7584161873) (lf 8560117993903508357140) (lf 7584161873) (lf 7584161873))) (node (node (lf 103914386186381) (lf 918828891312324652) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814629418) (lf 1008900882047959084) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641470535) (lf 7305676339897124077576) (lf 52232641470535) (lf 52232641470535)) (node (lf 991345) (lf 882787996645490710) (lf 991345) (lf 991345)))) (node (node (node (lf 1335435) (lf 3244337) (lf 936856480001851424) (lf 1335435)) (node (lf 12416589991) (lf 1117009263874179083) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 981902372551442504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 747674506507845644) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 6346382602072256233604) (lf 3359067) (lf 8560118005998136262698) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410282221763) (lf 134699301978120) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 6493947549655459119124) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 954848892909928580) (lf 12214919222) (lf 8560199086184591867974) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 15301738596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 5682272789415183171592) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 8560199058696801173524) (lf 2023651) (lf 2023651))) (node (node (lf 6375596059) (lf 98960878764043) (lf 6375596059) (lf 6375596059)) (node (lf 12685107381) (lf 8265105214304626065460) (lf 12685107381) (lf 12685107381)) (node (lf 16711950551) (lf 7674674271766769500168) (lf 16711950551) (lf 16711950551)) (node (lf 3293449) (lf 855768595756744730) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 6789194542823244169252) (lf 4630814725)) (node (lf 828759099600830600) (lf 1026943869671735392) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 1117018059967332424) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 7674593209172499939340) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1433739) (lf 3539301) (lf 7305766433879904206896) (lf 1433739)) (node (lf 12819243183) (lf 112162668904506) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104516) (lf 134703462531104) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071986469458690250) (lf 909808493555613716) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 963870386419851398) (lf 14630871130) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 954848888547246108) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 7453178234893030866952) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 882787994900365334) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422871587) (lf 100064887177270) (lf 3422871587) (lf 3422871587)) (node (lf 12819325111) (lf 981884780365283382) (lf 12819325111) (lf 12819325111)) (node (lf 120960977551514) (lf 909801897828368392) (lf 120960977551514) (lf 120960977551514)) (node (lf 3227925) (lf 7305676349792728727578) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 3162439) (lf 909817290991157284) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 1117019159478976523) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023044291) (lf 8265123246295321624660) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 7305766414088694906892) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3408241) (lf 7453367412465659838520) (lf 1204243)) (node (lf 1450157) (lf 917576) (lf 1450157) (lf 1450157)) (node (lf 121509793800333) (lf 1103509465611436106) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 6494019607249497178132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6862900449933387776138) (lf 16644104312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 171527639580724) (lf 819749697698054188) (lf 171527639580724) (lf 171527639580724)) (node (lf 8043744303020015894674) (lf 7305649318299359805448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 7231916392896497319958) (lf 16712130793) (lf 16712130793))) (node (node (lf 10773348927598900822020) (lf 125353654517832) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685090993) (lf 918836583665827898) (lf 12685090993) (lf 12685090993)) (node (lf 52232909938767) (lf 7231790286609372577804) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 7453376403172240179226) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 909823886718533664) (lf 548899)) (node (lf 10847144912192639614982) (lf 1117004865827602443) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8338874188302428700867) (lf 1035940071326974024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 693631310576697356) (lf 15772459235) (lf 15772459235))) (node (node (lf 42333143932933) (lf 3211601) (lf 7674755353052736733222) (lf 42333143932933)) (node (lf 95119232770189) (lf 11543314476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1053967664647323748) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 6272568606372032331796) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801187861) (lf 112159246352395) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 1387139475112869924) (lf 136353804124246) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027448519) (lf 6051198663690790535176) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488242360368) (lf 8560145015501272629268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 990878240020267148) (lf 963864887586111532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105016045559979) (lf 819754095744565300) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104422856248672326) (lf 8560054936911655288840) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 891795195900248086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597603) (lf 3375413) (lf 936857579513495584) (lf 1597603)) (node (lf 15637880999) (lf 1026938371845161046) (lf 15637880999) (lf 15637880999)) (node (lf 125907840311491) (lf 1035947767908483144) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727093284) (lf 882782497342226444) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 8560172049193664806954) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 12080513076) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 1103492968776024076) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 7305604288900155785236) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 954862087519248516) (lf 1105992) (lf 1044946171204452426) (lf 954862087519248516)) (node (lf 34638441930791) (lf 136354877866086) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396716465226540220488) (lf 6272568599774962565128) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1859763) (lf 693636808134836246) (lf 1859763) (lf 1859763))) (node (node (lf 10671579287) (lf 1008905279020367883) (lf 10671579287) (lf 10671579287)) (node (lf 1548461) (lf 981883682330198068) (lf 1548461) (lf 1548461)) (node (lf 16644833494) (lf 7453340364479616499720) (lf 16644833494) (lf 16644833494)) (node (lf 3244301) (lf 936833390257373210) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 7453313358275015016484) (lf 13221568645)) (node (lf 1044936280432230536) (lf 123154362925152) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 47834058006599) (lf 128650377510984) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 7453250294686092181516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 3457383) (lf 7674728336952530599984) (lf 1695879)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 1103492970520854566) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071985919098699946) (lf 6493992585651732906004) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 50031738740763) (lf 15301927012) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 1035913683047874588) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151171) (lf 792708304429383688) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 1044917583901622294) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013838499) (lf 102262098051083) (lf 12013838499) (lf 12013838499)) (node (lf 12819292319) (lf 918834387058524214) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 8560226073697495678984) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 8781415875692177211418) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3293511) (lf 7674611237864660615206) (lf 1122313)) (node (lf 8633859947400709554314) (lf 1117021358502264843) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 1026937270790029396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 7674728317161321299980) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570207763) (lf 3424627) (lf 7453376419664914595896) (lf 5570207763)) (node (lf 1466419) (lf 125358016593996) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 5682227753418909384712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943847) (lf 8560054943508725055508) (lf 16040943847) (lf 16040943847))) (node (node (lf 8043618172539877081226) (lf 963856091493089308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639157) (lf 1008900880974020652) (lf 12416639157) (lf 12416639157)) (node (lf 186922681647124) (lf 6272640657369000624136) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007277) (lf 8560081966206000955414) (lf 2007277) (lf 2007277))) (node (node (lf 125905692565667) (lf 7516782603) (lf 125905692565667) (lf 125905692565667)) (node (lf 12752191664) (lf 1008908577555415098) (lf 12752191664) (lf 12752191664)) (node (lf 12913153249393488019486) (lf 666609716973174796) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211553) (lf 909811793433018394) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 936849882931986464) (lf 1204357)) (node (lf 15503581351) (lf 1008922874092453972) (lf 15503581351) (lf 15503581351)) (node (lf 55530236715075) (lf 963886874261880904) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 6789095450437302304780) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797112474035109892) (lf 3391829) (lf 6789194546121779052586) (lf 9887797112474035109892)) (node (lf 130304007577765) (lf 123156845821996) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829174300739) (lf 1117021358502314090) (lf 58829174300739) (lf 58829174300739)) (node (lf 66527500738633) (lf 7305586274501646270484) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 99516339626131) (lf 10470088732) (lf 8560199085085080240196) (lf 99516339626131)) (node (lf 101716973740181) (lf 14630649946) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040714439) (lf 6789068426640514777096) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 882786897133862932) (lf 811091) (lf 811091))) (node (node (lf 990895282651824268) (lf 1026915282100977708) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 105015911276699) (lf 954862082686779444) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430134423) (lf 7453277314084833198088) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 8560199059796312801302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 1044946171204288544) (lf 1409359877)) (node (lf 15637815461) (lf 1117010364392734806) (lf 15637815461) (lf 15637815461)) (node (lf 125907840311429) (lf 1026943867054456904) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132933) (lf 6789140486433576091660) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 647215) (lf 3318163) (lf 7674755355251759988778) (lf 647215)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (node (lf 8634058124478226456714) (lf 1103490770289606676) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407546245347) (lf 8559982885914686996500) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10256777031044682629126) (lf 14228185172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 8264916049926136627228) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159329751244) (lf 7305586267904576503816) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007269) (lf 7305604289999667413014) (lf 2007269) (lf 2007269))) (node (node (lf 1297089471455674396) (lf 98963563118603) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12684992669) (lf 1035926877858742324) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275530) (lf 882780300064096264) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 8560027925209495666714) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 7453367401470543560740) (lf 11074183301)) (node (lf 32438613270563) (lf 1053967664244621323) (lf 32438613270563) (lf 32438613270563)) (node (lf 56630687883331) (lf 963882477960216652) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427854647335) (lf 7231916387398939181068) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7600842271574581133446) (lf 3441003) (lf 8560181059691454447664) (lf 7600842271574581133446)) (node (lf 1450033) (lf 13690830920) (lf 1450033) (lf 1450033)) (node (lf 121509793849541) (lf 1103492971728814136) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 738671709057744916) (lf 15906676941) (lf 15906676941))) (node (node (lf 85232590957989897410068490) (lf 15436177510) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 954848890426392604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698586323) (lf 909801896485847048) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 7674584207470803320854) (lf 2023607) (lf 2023607))) (node (node (lf 15235080355) (lf 112159514787912) (lf 15235080355) (lf 15235080355)) (node (lf 12819325111) (lf 8265105215404137693238) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 5682263784414951669772) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7453313352777456877594) (lf 3162395) (lf 3162395)))) (node (node (node (lf 145140366778374) (lf 3457353) (lf 7453313359374526644262) (lf 145140366778374)) (node (lf 1417261) (lf 94568469331996) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 8634085150467459645526) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 7674737324360576057356) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10134659219) (lf 3252619) (lf 7674755362948341383224) (lf 10134659219)) (node (lf 3691405347) (lf 123159530176596) (lf 3691405347) (lf 3691405347)) (node (lf 1695823) (lf 6272523563778688778248) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7453277320681902964756) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944730714125) (lf 85769423388683) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515701) (lf 918828889500385324) (lf 1515701) (lf 1515701)) (node (lf 14295916741) (lf 7305658325498614562824) (lf 14295916741) (lf 14295916741)) (node (lf 1810621) (lf 7674674279463350894614) (lf 1810621) (lf 1810621))) (node (node (lf 15369347237) (lf 954875276826345483) (lf 15369347237) (lf 15369347237)) (node (lf 5033730115) (lf 102262098165818) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 675616912067182604) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 891802890870751264) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 909818389160312864) (lf 286725)) (node (lf 8412526040113556504708) (lf 1008918473160097803) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 981886980865081402) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 6789077436038792790028) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3342667) (lf 7453367402570055188518) (lf 352267)) (node (lf 1351106279510458404) (lf 123155772080156) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 57729796874309) (lf 1026943867859796064) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8781559983183671934988) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3506553) (lf 7453367415764194721854) (lf 12013723795)) (node (lf 12550856883) (lf 136353669906516) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 7584211025) (lf 7305739396888977145876) (lf 7584211025) (lf 7584211025))) (node (node (lf 1279039888305586188) (lf 94562832187403) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576115755) (lf 963864885774172204) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510330671253) (lf 8781397851398063046664) (lf 121510330671253) (lf 121510330671253)) (node (lf 2015422) (lf 7305793441184017317910) (lf 2015422) (lf 2015422)))) (node (node (node (lf 1335431) (lf 3522861) (lf 1044939574134423584) (lf 1335431)) (node (lf 12416508069) (lf 1053958870366240852) (lf 12416508069) (lf 12416508069)) (node (lf 55531042054213) (lf 1053958868151468104) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3359063) (lf 7305739408983605051434) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813212455107) (lf 1103483072902791176) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257893) (lf 6051225691885624573972) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136348821) (lf 11543863340) (lf 8781695121958818873412) (lf 117110136348821)) (node (lf 103915996881045) (lf 15033303136) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843434569) (lf 7674512142180183867400) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 8560181044298291658772) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 94567329038380) (lf 6375612447) (lf 6375612447)) (node (lf 846779546229620890) (lf 918833287546896436) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108003719927611542) (lf 7231952413996934955016) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 765696601867157530) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3227961) (lf 7453250307880231714852) (lf 4630618117)) (node (lf 15637881009) (lf 119854284357643) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276495052932) (lf 1035953265466703944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041039229092) (lf 7231871351402665394188) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433745) (lf 3424613) (lf 1044928579018407978) (lf 1433745)) (node (lf 7449600047) (lf 12214730806) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 1103490770692259866) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 855765297221861396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 819742003734659206) (lf 14362435670) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 819740901605031964) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734800) (lf 693629111553441800) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147479) (lf 792716001010778134) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 954863182198259723) (lf 2617548835) (lf 2617548835)) (node (lf 1432179320012783646) (lf 8412553067204515938358) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 120410684874907) (lf 8560181037701221892104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 6494019610548032061466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 3457347) (lf 891802892481642532) (lf 188423)) (node (lf 90068884478223274941366282) (lf 1053968763756265483) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 1053954470507790412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 7305739392490930634764) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14026940553) (lf 3285391) (lf 8560226095687728234544) (lf 14026940553)) (node (lf 167133284016172) (lf 15301640264) (lf 167133284016172) (lf 167133284016172)) (node (lf 114912724033677) (lf 1103496271203270726) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7674593213570546450452) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120409073885339) (lf 917515) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 1035913683719208988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 6272631650169745866760) (lf 14430134419) (lf 14430134419)) (node (lf 8121147497) (lf 6494019608349008805910) (lf 8121147497) (lf 8121147497))) (node (node (lf 55528894341157) (lf 123151745351691) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341497) (lf 1035927977370370102) (lf 12819341497) (lf 12819341497)) (node (lf 8265136760400524181660) (lf 6493920523659648335884) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326235) (lf 7453367395972985421850) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 936842186350477344) (lf 548875)) (node (lf 56628540203047) (lf 1053954470104891403) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 954875276826345544) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 7674521151578461880332) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 3457357) (lf 7453376409769309945894) (lf 1400971)) (node (lf 97318390292645) (lf 10469900316) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532530700077023300) (lf 8634112179761805312100) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500755045) (lf 675621310113693716) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 909831584642318398) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 126458199326806) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449731143) (lf 5534689829625983565832) (lf 7449731143) (lf 7449731143)) (node (lf 7584161841) (lf 7305766418486741418004) (lf 7584161841) (lf 7584161841))) (node (node (lf 103914386137229) (lf 954857688062918700) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629402) (lf 1053936878321745964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 47834326425623) (lf 7453250292487068925960) (lf 47834326425623) (lf 47834326425623)) (node (lf 991329) (lf 8560172038198548529174) (lf 991329) (lf 991329)))) (node (node (node (lf 1597579) (lf 3260721) (lf 107758448312352) (lf 1597579)) (node (lf 11879637129) (lf 981902375571374166) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 117655261069384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727339076) (lf 765688905285763084) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 7453340383171314171946) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 125356405981236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129206375243971) (lf 1103509461182251016) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 6789095454835348815892) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519248530) (lf 12214951990) (lf 936857580453101638) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 136354743648356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 675614713043927048) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 936830092662407188) (lf 2023635) (lf 2023635))) (node (node (lf 4228112407) (lf 918833285130780683) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 963869283820683316) (lf 12685107373) (lf 12685107373)) (node (lf 16711950549) (lf 828737104535552008) (lf 16711950549) (lf 16711950549)) (node (lf 3326217) (lf 882790193923620890) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 7453277329477995986980) (lf 9463472261)) (node (lf 1044936280432230564) (lf 1035951066443415563) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 43435608825923) (lf 1053968763756265544) (lf 43435608825923) (lf 43435608825923)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 3359079) (lf 7453340386469849055280) (lf 1695883)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104460) (lf 134703730999328) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690218) (lf 936830091722489876) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 981870486714122268) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704933443) (lf 7674539163777948139528) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 891795194289324054) (lf 7986667575) (lf 7986667575))) (node (node (lf 6644097059) (lf 102263910105146) (lf 6644097059) (lf 6644097059)) (node (lf 12819325103) (lf 1008906378532159542) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 8560199052099731406856) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277077) (lf 7453250302382673575962) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3211591) (lf 8560199067492894195748) (lf 1237127)) (node (lf 129204227498147) (lf 1117019160754192486) (lf 129204227498147) (lf 129204227498147)) (node (lf 127008023109831) (lf 8634085149367948017748) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 7453340366678639755276) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3482023) (lf 7674728341350577111096) (lf 1543675923)) (node (lf 11879686289) (lf 16643981384) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 134705744511070) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666798638) (lf 6789167512429386874900) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 8043492070650799079562) (lf 16643981323) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1405189058262908980) (lf 918828887084433452) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7305703369191469744150) (lf 16712130745) (lf 16712130745))) (node (node (lf 11611185315) (lf 126450682888203) (lf 11611185315) (lf 11611185315)) (node (lf 104466222612656) (lf 954865381221662778) (lf 104466222612656) (lf 104466222612656)) (node (lf 105784551419033653416149022) (lf 7305577262904345001996) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473693) (lf 7674737332057157451802) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 882806686598234144) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1117004867103031372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 1053954470104891464) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 6051225687487578062860) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217674757) (lf 3244369) (lf 909818390502785062) (lf 42334217674757)) (node (lf 130303739125925) (lf 112161729380396) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 9150639028225121796196) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755017) (lf 6493929535256949604372) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182836931262867980292) (lf 126452897726475) (lf 891820484667686980) (lf 10182836931262867980292)) (node (lf 1387139475112869908) (lf 123159932829786) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16040730831) (lf 6124985639985762959368) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7305793440084505690132) (lf 974947) (lf 974947))) (node (node (lf 990895282651873428) (lf 981879286095626284) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105016045559963) (lf 9150404814656219037748) (lf 105016045559963) (lf 105016045559963)) (node (lf 12618104422856248672278) (lf 8781415865796572561416) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 8560181045397803286550) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1044943972181000224) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 1035945568885194763) (lf 15637733513) (lf 15637733513)) (node (lf 125908377182403) (lf 1053962166686400584) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132963) (lf 891789696731185164) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 385035) (lf 3539291) (lf 7453376411968333201450) (lf 385035)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 1103466581033435156) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 7453178241490100633620) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1237015) (lf 13691314252) (lf 1044949469739335760) (lf 1237015)) (node (lf 34638441930775) (lf 15704391786) (lf 34638441930775) (lf 34638441930775)) (node (lf 12396716473473078771784) (lf 6493929528659879837704) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1728691) (lf 6272586621870053474326) (lf 1728691) (lf 1728691))) (node (node (lf 12819095707) (lf 1026919677798285323) (lf 12819095707) (lf 12819095707)) (node (lf 1548445) (lf 9150566944242804670516) (lf 1548445) (lf 1548445)) (node (lf 16644833492) (lf 7305793433487435923464) (lf 16644833492) (lf 16644833492)) (node (lf 3260685) (lf 1044919782924877850) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 8560118002699601379364) (lf 10000375941)) (node (lf 1044936280432214152) (lf 123152819290123) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630151028807) (lf 1117021358502264904) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 7674611223571009454092) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433759) (lf 3309929) (lf 882802290296651824) (lf 1433759)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301387) (lf 1103492970789290026) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726117) (lf 7305649324896429572116) (lf 15906726117) (lf 15906726117))) (node (node (lf 85231410240267290920763402) (lf 15301640203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 85769423749148) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586627) (lf 828737101985218568) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 6272631657866327261206) (lf 16712130743) (lf 16712130743))) (node (node (lf 15235063971) (lf 102263910432826) (lf 15235063971) (lf 15235063971)) (node (lf 1564855) (lf 8265096208204882935862) (lf 1564855) (lf 1564855)) (node (lf 14832853197) (lf 1044909887320735752) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079)))) (node (node (node (lf 145136138895364) (lf 3342663) (lf 7305703377987562766374) (lf 145136138895364)) (node (lf 8633913991695816810634) (lf 1117021359777448042) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035945575865442438) (lf 1053958868554301524) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726941383) (lf 882782499087351820) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812127763) (lf 3473779) (lf 7674737348549831868472) (lf 1812127763)) (node (lf 3691421747) (lf 13691125836) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 630578716770140168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407411994831) (lf 8781415872393642328084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 1026915279751938092) (lf 12416639157) (lf 12416639157)) (node (lf 1531270608053633044) (lf 6494001586253917896712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 7231952421693516349462) (lf 2007261) (lf 2007261))) (node (node (lf 125906229436579) (lf 9329049672) (lf 125906229436579) (lf 125906229436579)) (node (lf 12617973936) (lf 1026922976333332538) (lf 12617973936) (lf 12617973936)) (node (lf 12913148743045081579550) (lf 8559955859918876213260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244321) (lf 8560199061995336056858) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 101161378447392) (lf 1335429)) (node (lf 15503646887) (lf 1026937269984591883) (lf 15503646887) (lf 15503646887)) (node (lf 46734412128323) (lf 981901273039798344) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 7010456379322219577356) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887797121270128132100) (lf 3424597) (lf 7305703380186586021930) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 125355869110316) (lf 103915728511117) (lf 103915728511117)) (node (lf 99739700883462732043010058) (lf 1103463281693196296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642313) (lf 7453160227091591118868) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525670547) (lf 10469212171) (lf 8781560013969997512772) (lf 117108525670547)) (node (lf 99517816152213) (lf 136354072559706) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 7010429355525432049672) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 8560172037099036901396) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 1026915279751708683) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 1008905279020531764) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650887) (lf 7674638242969750470664) (lf 16577650887) (lf 16577650887)) (node (lf 3318163) (lf 936831192174034966) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 12416491657) (lf 1117010363385823243) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 1035951066443415624) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132901) (lf 7305649320498383061004) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9961593105864873558022) (lf 3342687) (lf 909820589526040618) (lf 9961593105864873558022)) (node (lf 4228243499) (lf 117659958689846) (lf 4228243499) (lf 4228243499)) (node (lf 8634058123378647646346) (lf 1103509461987557396) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407546245323) (lf 738671705165398036) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10256777044239291965446) (lf 14227767307) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 774704905331245084) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 7453160220494521352200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 7453178242589612261398) (lf 2007253) (lf 2007253))) (node (node (lf 1297089471455674396) (lf 98965375549492) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1564735) (lf 9150620987438333214772) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 8560172030501967134728) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 6272640667264605274138) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3277119) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 58827831877675) (lf 125351842578443) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687948871) (lf 981896876469731404) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 7305703363693911605260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940489) (lf 3457387) (lf 7674755358550294872112) (lf 9731940489)) (node (lf 167129056133164) (lf 14227767368) (lf 167129056133164) (lf 167129056133164)) (node (lf 112713566560397) (lf 1103490773510832196) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 6494001592850987663380) (lf 15906676909) (lf 15906676909))) (node (node (lf 102815008792731) (lf 15704580202) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 963856089681149980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916739) (lf 936823494652723208) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7231871356900223533078) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013887651) (lf 116553870278667) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 8486466144289054965814) (lf 12819325103) (lf 12819325103)) (node (lf 15101304989) (lf 666609712812425228) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 7674674281662374150170) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79174032212100) (lf 3162443) (lf 7674674288259443916838) (lf 79174032212100)) (node (lf 26941055131685) (lf 100066027552796) (lf 26941055131685) (lf 26941055131685)) (node (lf 40136939708425) (lf 8634103164865969160278) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 8560181039900245147660) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3375481) (lf 909828286107435064) (lf 10403094675)) (node (lf 12282405043) (lf 125358553464916) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 6493884492663606050824) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 7674638249566820237332) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143888187405) (lf 85771236016156) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622837) (lf 9150503889449974857772) (lf 16711622837) (lf 16711622837)) (node (lf 14295916693) (lf 7453232278088559411208) (lf 14295916693) (lf 14295916693)) (node (lf 134156258083004) (lf 828744801116946454) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12148056197) (lf 954875280517398604) (lf 12148056197) (lf 12148056197)) (node (lf 5033746499) (lf 1116994970222919738) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 6051207673089068548108) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 909817289648668704) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 1044926379994693664) (lf 548869)) (node (lf 1368103) (lf 1008918476045942860) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 1008908578629353530) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7231799293808627335180) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3375437) (lf 7674728331454972461094) (lf 614411)) (node (lf 1351106279510458380) (lf 125354795368476) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535120437257) (lf 9150612004428334268512) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 936825694615896076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 3539321) (lf 7453376422963449479230) (lf 14161207443)) (node (lf 12282388627) (lf 119861129461846) (lf 12282388627) (lf 12282388627)) (node (lf 6375989323) (lf 7674476113383164837896) (lf 6375989323) (lf 6375989323)) (node (lf 7584210993) (lf 7453313349478921994260) (lf 7584210993) (lf 7584210993))) (node (node (lf 86322065875085) (lf 94567328710700) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576050203) (lf 981879284283686956) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 6494019600652427411464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1949886) (lf 7453367393773962166294) (lf 1949886) (lf 1949886)))) (node (node (node (lf 1597575) (lf 3178801) (lf 891820483057057824) (lf 1597575)) (node (lf 11208532105) (lf 116555749425163) (lf 11208532105) (lf 11208532105)) (node (lf 55531042086981) (lf 116555749425224) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 8781343810401557757964) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 95118293049477) (lf 3408215) (lf 7453313361573549899818) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 116560312827956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410416455883) (lf 1103490769484300296) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016103) (lf 6125012668180596998164) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283269) (lf 12080701492) (lf 7674755370644922777670) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 136354475212896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192783) (lf 666607517949919240) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 7674755343157132083220) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 1116987273641295883) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 8265096207105371308084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101255893) (lf 7305739390291907379208) (lf 15101255893) (lf 15101255893)) (node (lf 3227913) (lf 792718200034033690) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 7674611236765148987428) (lf 2483200005)) (node (lf 15637815433) (lf 119856096477274) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172895966150788) (lf 1053967664244621384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003056068993060733092) (lf 7305658327697637818380) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695889) (lf 3457381) (lf 8781695107665167712298) (lf 1695889)) (node (lf 11879702699) (lf 136351656640566) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 1103492969715548186) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 882786895388737556) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963857191810515078) (lf 14630838362) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091751) (lf 837755300114546716) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 6789095448238279049224) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 828744798566613014) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885984291) (lf 100064618741814) (lf 2885984291) (lf 2885984291)) (node (lf 1432179319744348190) (lf 837769593765707830) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 120960977617098) (lf 8781541966586139164680) (lf 120960977617098) (lf 120960977617098)) (node (lf 3178773) (lf 6789167515727921758234) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3195205) (lf 8560181053094384680996) (lf 319495)) (node (lf 90068884532267570048622602) (lf 126451354222603) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118211393151171) (lf 1117004865827897420) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726957799) (lf 7453313345080875483148) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 3309935) (lf 7453340390867895566392) (lf 14027202705)) (node (lf 11879702701) (lf 15435874376) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301325) (lf 134703462727750) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856897103) (lf 747678908312502292) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 120409073901723) (lf 1138800) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1053928082228723740) (lf 1515577) (lf 1515577)) (node (lf 14698569923) (lf 6493992579054663139336) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 7453250300183650320406) (lf 8121032761) (lf 8121032761))) (node (node (lf 10773132750418740527108) (lf 123154631229512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819341489) (lf 1053942375879884854) (lf 12819341489) (lf 12819341489)) (node (lf 53332690034775) (lf 6789068428839538032652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 7674728324857902694426) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 882802288551657504) (lf 286739)) (node (lf 10846928735012479320070) (lf 112157702848523) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 981896874993221704) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 675616916227932172) (lf 7181459523) (lf 7181459523))) (node (node (lf 1663115) (lf 3490125) (lf 7674737338654227218470) (lf 1663115)) (node (lf 97318390292621) (lf 136349911810076) (lf 97318390292621) (lf 97318390292621)) (node (lf 12101532530700077023240) (lf 1035953266137808996) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 57731273498697) (lf 6051207677487115059220) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3383707) (lf 8560199081786545356862) (lf 1220629)) (node (lf 1482805) (lf 128657222615126) (lf 1482805) (lf 1482805)) (node (lf 7449862223) (lf 5682263782215928414216) (lf 7449862223) (lf 7449862223)) (node (lf 62129454063665) (lf 7453340371076686266388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572181645) (lf 954857684640038923) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414164371814563866) (lf 7896026217641687826484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65427317907527) (lf 7674611221371986198536) (lf 65427317907527) (lf 65427317907527)) (node (lf 925793) (lf 7453376400973216923670) (lf 925793) (lf 925793)))) (node (node (node (lf 1335443) (lf 3309873) (lf 1044942872669356064) (lf 1335443)) (node (lf 15637815463) (lf 981902375839809622) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115943860034904068) (lf 1008926169741606984) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339044) (lf 828739301008474124) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 7527046280383705464964) (lf 3440987) (lf 7453367404769078444074) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 126455917625396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314784459) (lf 1103463281961631756) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7010456383720266088468) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 954862087049461892) (lf 12482723851) (lf 8560226107782356140102) (lf 954862087049461892)) (node (lf 1499191) (lf 128658296356966) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 6051207670890045292552) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 8560226080294565445652) (lf 2023603) (lf 2023603))) (node (node (lf 6375596055) (lf 954862082686615563) (lf 6375596055) (lf 6375596055)) (node (lf 12685107357) (lf 9150548929844295155764) (lf 12685107357) (lf 12685107357)) (node (lf 15034138836) (lf 8560117987306438590472) (lf 15034138836) (lf 15034138836)) (node (lf 3178765) (lf 891797393312579610) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 7674638258362913259556) (lf 10000343173)) (node (lf 1044931881714614408) (lf 1053965465221333003) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 47833655337027) (lf 126451354222664) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 7231889365801174908940) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302663) (lf 3408231) (lf 7305793455477668479024) (lf 1302663)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (node (lf 1495237412451287052) (lf 134705744511008) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458493610) (lf 81370168950804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269787) (lf 15033171979) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 1008892084880998428) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933395) (lf 8559982879317617229832) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 909809593067241494) (lf 2040055) (lf 2040055))) (node (node (lf 11208532131) (lf 1026922976333217803) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 100063074910262) (lf 12819325087) (lf 12819325087)) (node (lf 120410617757850) (lf 8781559980984648679432) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293461) (lf 7674611231267590848538) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3227975) (lf 936838888755429412) (lf 1368199)) (node (lf 129205167038635) (lf 128650377510923) (lf 129205167038635) (lf 129205167038635)) (node (lf 963883583311200390) (lf 1008922872280514644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407143526599) (lf 7305793435686459179020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3359091) (lf 882806688343162936) (lf 1812111379)) (node (lf 11879686289) (lf 116561923440716) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 5460866824533992112136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503521126143398363182) (lf 7453250299084138692628) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 8043618172539944263818) (lf 16644137080) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 171531867463734) (lf 954857684640268332) (lf 171531867463734) (lf 171531867463734)) (node (lf 46734814781461) (lf 7674584199774221926408) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712016057) (lf 7453277321781414592534) (lf 16712016057) (lf 16712016057))) (node (node (lf 12148056227) (lf 128649974579211) (lf 12148056227) (lf 12148056227)) (node (lf 12752224440) (lf 963872580610621498) (lf 12752224440) (lf 12752224440)) (node (lf 12913153249393756520478) (lf 7453151215494289850380) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3490077) (lf 8560181047596826542106) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 891813885987192864) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 963886877550231636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336097181763) (lf 112157702848584) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789603) (lf 6125012663782550487052) (lf 15369789603) (lf 15369789603))) (node (node (lf 42334217805837) (lf 3342673) (lf 8560199068592405823526) (lf 42334217805837)) (node (lf 103915460059277) (lf 116559775957036) (lf 103915460059277) (lf 103915460059277)) (node (lf 50032947060803) (lf 1117018059967430756) (lf 50032947060803) (lf 50032947060803)) (node (lf 66528037642341) (lf 6789077440436839301140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182981046450943836164) (lf 9060614155) (lf 8560181070686570725444) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 125358956118106) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13893198023) (lf 6272559592575707807752) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7453367392674450538516) (lf 974931) (lf 974931))) (node (node (lf 990895282651873420) (lf 1008900880973791243) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399583387) (lf 837768494254080052) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104419007622332438) (lf 7231916385199915925512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 7674755344256643710998) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3424565) (lf 936859778536783904) (lf 1089541)) (node (lf 12416589989) (lf 117656804786262) (lf 12416589989) (lf 12416589989)) (node (lf 125908377247941) (lf 119854284357704) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425509) (lf 909804095509102604) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385055) (lf 3162463) (lf 7674737340853250474026) (lf 385055)) (node (lf 4228259887) (lf 12214403126) (lf 4228259887) (lf 4228259887)) (node (lf 8043708269824413548682) (lf 1103478675661520916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545428901930) (lf 7674539170375017906196) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 47832446984211) (lf 13690830859) (lf 1071984262045827166) (lf 47832446984211)) (node (lf 31339772698647) (lf 136355146301546) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085573325) (lf 6789077433839769534472) (lf 123709085573325) (lf 123709085573325)) (node (lf 1108019663920054450) (lf 6789095455934860443670) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12819095703) (lf 1035926877187244043) (lf 12819095703) (lf 12819095703)) (node (lf 12685058221) (lf 1008905280094470196) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 7305649328194964455450) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3162431) (lf 7453340379872779288612) (lf 11074117765)) (node (lf 1400875) (lf 1117015862219309152) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 136347495825480) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391780423) (lf 8560054939110678544396) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695903) (lf 3359083) (lf 7453376415266868084784) (lf 1695903)) (node (lf 16040452263) (lf 12483166266) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 1103492971191943216) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 7453223277486374420500) (lf 15906726093) (lf 15906726093))) (node (node (lf 85232590831888008332066826) (lf 15301959780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 1116978477548503068) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107586579) (lf 882780298318970888) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 6493992586751244533782) (lf 2023655) (lf 2023655))) (node (node (lf 11476983971) (lf 1116994970222805003) (lf 11476983971) (lf 11476983971)) (node (lf 1564847) (lf 8486457137089800208438) (lf 1564847) (lf 1564847)) (node (lf 14832853149) (lf 8781695088973470040072) (lf 14832853149) (lf 14832853149)) (node (lf 3293463) (lf 7453277323980437848090) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188989884648439812) (lf 3408201) (lf 7453277330577507614758) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 136347495825419) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8486466157489704943750) (lf 1117009263874408532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 8560172032700990390284) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3422740499) (lf 3506547) (lf 891813887597920312) (lf 3422740499)) (node (lf 3959857203) (lf 136353133035596) (lf 3959857203) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 6051162634893771505672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 7010555462912068419604) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143888236565) (lf 1035913683047514123) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515703) (lf 94565516771372) (lf 1515703) (lf 1515703)) (node (lf 1531270608053633044) (lf 6789149491433807593480) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 7305739397988488773654) (lf 1941725) (lf 1941725))) (node (node (lf 12148121765) (lf 136347495497739) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 1035930175722291258) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 8781559990880253329434) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 1044936275599491104) (lf 1597573)) (node (lf 127005875298467) (lf 1026937272601968724) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042021443) (lf 1008922871206674504) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442819) (lf 7231817308207136849932) (lf 15772442819) (lf 15772442819))) (node (node (lf 95117487743109) (lf 3473749) (lf 7453277332776530870314) (lf 95117487743109)) (node (lf 130304007577741) (lf 11543642156) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040712) (lf 7674521155976508391444) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283283) (lf 10470121500) (lf 936856480941473860) (lf 117110136283283)) (node (lf 103916265447589) (lf 125359358771296) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535523156041) (lf 7231790284410349322248) (lf 44535523156041) (lf 44535523156041)) (node (lf 679987) (lf 7453376399873705295892) (lf 679987) (lf 679987))) (node (node (lf 2214846491) (lf 1053936877918584843) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 1026919677798449204) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14430036119) (lf 792708307516522504) (lf 14430036119) (lf 14430036119)) (node (lf 3416479) (lf 8560226081394077073430) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 7453232293481722200100) (lf 4630585349)) (node (lf 15637880997) (lf 1008926172627337306) (lf 15637880997) (lf 15637880997)) (node (lf 1026937276964839618) (lf 1053965465221333064) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 7453223273088327909388) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187979) (lf 3514795) (lf 8560199070791429079082) (lf 1187979)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478159274122) (lf 1103489670912180246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245291) (lf 747678904554356756) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 84023517546408279781031942) (lf 14228217940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161703) (lf 810733702350274588) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912791199888) (lf 7674521149379438624776) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007221) (lf 693636812295585814) (lf 2007221) (lf 2007221))) (node (node (lf 158336117121054) (lf 1116991671687872519) (lf 158336117121054) (lf 158336117121054)) (node (lf 34638576148511) (lf 9150639001836842729524) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558297154224209946) (lf 7453376393276635529224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 7305658335394219212826) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3309887) (lf 882795693226885156) (lf 13221798021)) (node (lf 58827831894059) (lf 125353654616164) (lf 58827831894059) (lf 58827831894059)) (node (lf 98530627489893313900199942) (lf 9150593979034708475980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 7453277316283856453644) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3506539) (lf 909823888060923952) (lf 11879456909)) (node (lf 1369155862660497452) (lf 14362001480) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886871693) (lf 1103492972534120516) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7010510426915794632724) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407194837147) (lf 15704342539) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925142) (lf 981870488190664732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 74773099184136) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7305658333195195957270) (lf 16577781943) (lf 16577781943))) (node (node (lf 15235113123) (lf 116557561364552) (lf 15235113123) (lf 15235113123)) (node (lf 12819325087) (lf 963870383332311094) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 6051198665889813790732) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 828747000140202010) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138699) (lf 3195211) (lf 828753597209968678) (lf 1138699)) (node (lf 26941055131661) (lf 10469572636) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874311) (lf 1117010363386036310) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 7674755338759085572108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 3408249) (lf 8560199078488010473528) (lf 12013707411)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 6789032397843495747592) (lf 5436465223) (lf 5436465223)) (node (lf 7584211049) (lf 792714904586289172) (lf 7584211049) (lf 7584211049))) (node (node (lf 1279039888305635348) (lf 1116978477548142603) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622837) (lf 8265096202707324796972) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 7674593206973476683784) (lf 14832804037) (lf 14832804037)) (node (lf 16577847487) (lf 8560117995003019984918) (lf 16577847487) (lf 16577847487))) (node (node (lf 15369412773) (lf 963882479503720524) (lf 15369412773) (lf 15369412773)) (node (lf 97322144410151951708749891) (lf 918836586081779770) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510223393) (lf 6124994649384040972300) (lf 6510223393) (lf 6510223393)) (node (lf 3227941) (lf 90166262005792) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p36988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47cc43652df8f1e0b8a96ec27b05b94b6e260853ea5b3160c09552d78cba4b5647888cea5a717e429a52d1a4ce06fa967c00500e9481e90380bca59b0aec8e752cb81ce4b1a964c86d10ff242c43f52c7811a0b1c06d44bb811e12ea962c59f028d4b0e03180bd0f7624243d18079000a474a95ec5f90be148260a8891e90df02f4904813a8f7f02f43dd87bf121223ec3d1886f257a117a25fc08f097d4b0603782c901b54afe03192bd800e01e295dc33d23bd4ae6135800f02a94ade01c809ca56b48fc40a52b38a0a4a72957c4fd00c60ff495752b180c64abe2408460a55b1e9c955c8fb10560b8a954c50b0ca64a72953c8910a651f163e280bca54b02f43dd89090f4601e2951c5fb0be14a86031813aa527030c0649292a53f16e42fa529d89061e660318798a53709f416e52998f7602f28e9d1d304214a1694280bc91e324344788720a52f139494ac4010b061102946c06325194a4e27280aca5231004237528f80c601ea946c03d00e94a2e15a91dea513018c01f848900ed4a1e2fd8534a3bf018c90a88bb101a083c007800523bd485603187ab0fae4852903d20704294a163e0885d91ca2172941c5fb250302f48f1d1e3037d49fe90587dea3df005405e91ef0f2949f645d8818a4f306a4041927890d323ec434527b81f6493243ac86110e949e61e0815510be49de45d87e2a4eb46f49295203a40602f2939c7bd017949c692081b8a4df48fc3d9526d81ea04e2935c5510bce16f2131c08504c52136486884ca4d3018c0d081b90272499e90587f4a4cb239440b52638132498640c88bb0f6d497e04480df053248c2545cab11602044c54551e5a3ca06f23d0c7a1114122b648688ac8f871f0c05e489b921a226a92ec2f70629496e17b838ca2f320448bc82dca4b30724916d22d239d495e47d8809239d4956111835ca4a70bdc18952518a2a036a927c0dd0f39472606180c92391493603681b70692051291dc2f72475492e1329249817a47bc409524792122042922c0bd240e473a921c8fb101149063fa923f91f61e9a91bc067246d48f603280bd241204fa91dc313236a0e32425c90f109548e6409921105bd48de01d80748f63242c3d852358f76204405e815304d5475e39091d7118148ce070923180ae02aa917c08500ce072490d922d84ca201c915c90b1025481e9038808a453019c90d5227833e05e4912c0bd0136480e3dd89090f5d1e76044804d01551e4e402880d0f261e743d188732405488e3df80bc8f3302f43dd87bf0f261e643d1886f2407480c03c522191f621ba90fc8052435487640688bb10e5486e0e48210a4330ff42c88464a42f019405e87bb0f7e1e4c3cc87a30fa6485603a800302710b8617080bca427026416e87b12423242c414520f811e144406d520da41202f2902d2050179482e47d87d2a4131f4c903c8fb0f7d48163e0917102710b863e182e1105f1e744175203800e1182900c9090fa147fe032803d23fb01d48e5c0bd23961e8a8fdc8e50fc147e68bd82dca3b7476c40251f7834e04e28fac909100947ce48587dc90d7242443551f1817a1f748f7c90b0f79220e3f088e5110547b604282b323cd47ae033820f23d306e440289090fe1479e0dc91e5817a478e8e587f082df022c0b751e181f605123eac7d511ca202a8efc13900ea47763e891db92121e8a8ecc7f30f93242c3e451d7921e23ba8e8c08d23a147563ce880c91b3243446c51d3901a02f43ce87c2a3a30b4413a4173811605ca8e7c1c9041d05ce0818172a39b0b7405e8827239724243dd51c980aa02aa8e3c1ff22fd47160458172a36b46d442551c383b2076c39b51c1876a46523d0c7a1120946fe0a8817ea37b23fc41ac90d106946e639f91b8a3771d2422b8592a3730bf419451b783a600d241fc90f107d46d64878832a367152c2b948f391e61c828d8c7eb113b240444e51af8e9e1e0a3cfc10b02121cda2cac5bd115a1e7c4538594a35b22cc45f8852a3572264455c90f115546a62ee8196a34f1c84457890111e5229648788a4a34b0e841d1830904e5468e18a91a190761e844508572a33f466439b519d8fd620de4808836a33715442de5199805e00c431151958bc646528cbc1df05a609ca8cac0a3032d453e392914ea3270ed43be519185a209c28c7c2cf04e546362ef86db086e13ba2a2c6d70baa12bc277453b8a76031c2a2518b8a9215c28c4c01b006211028c3c3a1074a02340e882d104e50a460e8829104e146161e883a0a3070c7407f8128a2bf10248af5181811e145c20484bea2ff1cfc1bd83b1064d45f616f917b900a45e6484882690af242442b517787661df28bac07108e21d74237517390e245c647287d4a2df0eac17f832683ab0334069803483a7074c0ea8736a2db01c428b846ea2d71dbc2da5169820215aa8b3c06b00f922de48488b6a2cb03ec09551638dbe1df28b0c74f0eae1aaa8afc08f0a2e12da8aac08f080645528aec51322b701c42008470a2b301ac2898470a2af01ac072807ca2ab134c28884b6a2a7144c23741f5840607d401a51518dbe1c9c2f183bb0ef9453e1da914d8bc61df28a5c2d304e945260eb82709187243446151478e4e1b7c8a2c5db0ef9450e24c85c0a28319e489e513f8aba157c01a513d83ae0b3c110513b8a5244e262fc52b0a5e317a89cc4570919) (ReplayFast.packedGroup 6 0x48dc3d187a7121223ec3dd88110fea20ac05e8265037e06e4171827b04fa149c0ba8fb924663fc2975c2b7261d1f7604282b700da35f47e0900503520e1c9368ee301f605140a480c3212a4c3448587dd102609ac918800f25d54c3603187bd017a142c2cf908ca4db05dc931d2110371487e0339262a39f184c36841938db61df203ec07b00fa3f5c83b909f01060e1c03382c1039209ac40a88fb1012486c72f901302f2499c140904d047a473c19990c880fb01ec15b921f24da3f34041900b2436394c0bc930d00fa0fca0c8c1930ef60642986c03700a24114141921280fb01b498680fb028a030c03e530d9ca63bbc020900b1f9a05e4041921305064c2e11e9044a6131b7c1535305901223ec42d83c6a5f3019c40a92f9102549b615b80850392486c9368e2304fe20a64148264a4db072404282b7070e09ac9369304a60f09fc0bc9266a60b205447d880900ce0adc41491cf04fe4bfe1998e66a5f703ac07d922d25734ae40bc81771bdd4ae671b817b1d9549b60e4926d04fe09f4955c23d1c7d49b615b8085070e20a41355267810a0e1c135881911761edc91680030131498e19991ce9053204c485882924af0adc16e523584fe09f471f522d810a06a41c3930502a9487e15b90711f8202140d48387200a486c724827f02f2099c40c88bb0f6e1f8c91a521b80da0374026807ca42302143fb87f311ca242c40b87dd2571443e9088812a1cf498c133407b80f6443c84090cd1fc242b47c082b50106069c0e49023089a39b413f817904ca206445d87b70132010c82b823d21ce0cdc8f5510fa21e3f5c83b909f1ede020c0d483870582072419e931904d5443e226921f221e3f347b38e53201605e40d487d324ce06e2887c2b7010a07249168f3d1c160e1c1358815102623ec48587ff101220a490d910ea46b02640018154a43709fc0e48067047a3d64021921b05be07a434582491f3548b619e81c9010a019c15b92351c4609fc9165235867a07240428067056e0e1c92b521f856e41c47e08f611c9202140d4838701ea09fc133881911761f8c0aa91e382f240123cec08501ba1fd440a81b904ca05d413d879ca21f019c15b92fb239d1f8602691668fa706a4033833d24d91136026806b01ba01f2108c78f037d01ee22687e1210243347f090ad1b663e043e981a70392020c15a806700f6487c811407b84223c3c02a81a70392020c15a806702ea408c402928d00ea01ec3e89057007e03840519105221612042459107221e100431f8442900b069c93847d180f611dc132881312161ef43f980bd037613ec2fb85230a86442a23bc075007e4414044827b015e13948f1421181ea069c0e48083056a019c01d92370f4624243c887d1100a48d400a813b042213ec1fb84590b12441c03884768fa7069c0e48083056a019c81187d302ea487e90f922f04ca193440a881311f6242c3d387bd105201d403d80bd05be00fc22a930aa43f0ad4033808904f609f482b8057015603848f1d10b0fbe443223bc06723c611dc3d1864d1212487a948c033006208148c68130a3c701d401f929122091f7e97785fb23c51f4e07a81a70106019c0ab87df0fba23ec48587a70fa620243de87f300ea01ec9508211017a06ec01f84530c9a148c9845179a2f20992942c083260d1f8622692ff20ee41c46be8fc11ec20adc0428387035203d496792fb0fc205540ba930d00c6021415b826b246200140e380e1207e424c11f8075212e1e9c38792aaa4630214044826b04ce071c13d9231207d1f860318387010a0adc3ef87e111f623943d3881725094b3e0d48063070e0adc93687d112121e8c0318085242a22ec40c9285a59e09aa1e4d28507914bfe16092ff067a3cf47b3930f810606a41c381c904d64c36409890b10b20f1297fd2ff1a963f5c79e81ad25154bfe160806701064c440d4930d213d49662c18132889b113492c92ff20ee41c47e08e49056e02141c381a904fe099c409890b10b20adc1e252ff867a4bfc79e5259889a4964226808303524c3c83b90711c920adc1c3827f04ce4c66409890b10b20f22987c1a90106019c160930f1b36427c7b78e5f070e072407a803904d6205440988fb12161e5c3e988090f7a005409f8217017a4c5e1fb84590b12193427d9315a1ae4c4e0388476a61f0b040338083261e4c461c381c924af09ac92b8814a61f06a4986cf6725163632226d081219a3f848568db31f0239b403382b5010607240d380f5007209fc132922f102a204c40c864d11f6242c45d87970f4e1ef441487b7002a01e405e82df013a105c226930b8a4a4c26882910722ba442a92ccfc11fae388c7e680670582020413f9258a60f056c982c26b24cb49943f052ff81060b0419e8f6f1ece382c1c381c904fe45e4135485f9176217a93bc2c100ce4bfa406d27710194c0e0d39301866e477a97fc1a9070e473c1e4880911f6216a97ec72d0f094bee97d8f61066a41ea97dc33d06663de2442c86111091f6e48487daa3f3473c12e91f8a5f323ec48587ff101220a40f482110d160b7a97bc0ed02714926924826aa29702348a552f580a6455a979c28323994bc60338210a5df140405e52ed8f8202f2975c17502a94ba607392e78a26036a901d20301394b9617480da8f9b23943e652e380c647f2962c07125894b8643587a290db)) (q (ReplayFast.packedGroup 6 0x1548fb817508ee4a3c0dd80e10a46442a8fcc1c9056a0cbc8738807101648ac42e826b070e3ec40d183c6a3ef03ec02b91c9101204a40a383230ec20d728cbc59f08dd4336982820ea10343347eb909f057a0e1c0e4826b1ec320541b1d243041d0d6e1ad872f06c5216e90e846090b3209c422c857078d099e03c832f1f8242048389077070e0af40d488451c9209fc98c8266908b3f0484081a920e20af41c3907700f20cbc044844d1afa4b3c7b0806d200a0f048fb885b10b23b8c422922b00aa03ec13582670386003c0e3827b006a49e481f8175246202cc0709197061e0c8c1b5907a88ef018c23b51f7833e49b28e9c06723f145e61599178a32f007c94851918102484a8c7c08125e5460e0409202a2df019c8e9516d80ce481a8a9c04f22cd452604392b2921f0ad4954479380d21e4a486c1a123fd242e15e922c921314049434901856e0b8a47dc507243123e60d092f691ef01c497448f583424a82479c1a1251523b627f92b091d3020495b48e7857648ba03ac06300e901de031807682ab020c0aa420f80ce083a04ec081013909a6042826884cb021413241578106055a0adc08302b5118603484608133020404c449f810e127a22fc06908bd1196034846488c701a4231415981060562109c0670425085e0338216842b019c10a413f80ca04fa09dc065027504f6032813c8273019409c449d810e1272250c0870941026e040809a91cb14b4265426b810a09aa251c0870945099e042826691c7240447948d192022342454c901115121e648088789087240442148c592022312444c90d11112076486881c8fd324343f4479791f61e5a422c8fb10891ffe47d87fe8f9723ec3e548bf92124a623c8c9090f2121f648488e290c7242443e485590c6215241ec863107920964318824916722fc45948a1917e2282447c8bf111d1fbe45f87ee87ff23b41ff48dd91da2372469c8ed11a52236476888c90f723b443d48c791da231a3cdc90f0f35235e48788d6919b243c466486190c223a245ec8611179225e4308896917722ec47348d591762352424c8bb1091200e45d88029173239445c484791ca211a3fbc8e50fed1e56485879490cf242c43347fd92161ff2390c8f90e4123be47b872090cb23d4390479b91de1c821ffc86507fd00563cd80148f2f1e5c00a47958f2a00523c8c7910029147e031851ea2830e1c0d482bd078144f6031819f007605dc28f50e780ce4b3266bc0f500ca47da3eec19f0fb920a60469196903302348c74813811a4642404c05b23050a4604682908fc701c48a944b7811e12da059c089016502be04480ae8c8b1cec322432b8e7e0caa3e8c06f228112e604784b8897b023c25e422180de088213cc08d04f109c6046827084e702341394275811a09d23e0c08d229109de046827688e301c4238414580da05120a5c06d02950536036814c815b022405640ab811202aa058c089016105260368148828f01b40a346438e76190a325c73b0c95191e39d86468c931cec32445878e7a161a194c73f06510cb639f832c864f1cfc19347718e721dc20b6c08b02d905ae045816a82e3022c0b8447380e211ca23ac07108e911be038846e8f7b1cfc8b747bb881245b23dbc06f227902f6274877c80fb0a843be407b85b2494203cc07b00f242048668fe1215a0ad404181c900fa4a4c736407da19a408c7f0819f215a020c90d8db30f4e3c3c07d805503920ad4033806d028a0524061910d017a09ec8e481750fa21e8c48487bb00f902f60e482b500ce0994409890b0f7a01f605e850b00f91e9e0cf930c80fb167c883407980f601f43e080791fae335c83b909f1cbe020c0d482c1070e07241358815103223ec45d88090fc6487c864901302f21f749338efb04f60a043d3904c80f30adc03c8fc11c463f34040827f039220a203cc1a921ce019c03c8d8d1ca6402c01c81790a3d1e9e191805b01f601b40a281490192167c2cd85a1025e074c2c18205006a1854209451fa4e201d203cc0670352020c15b806d070e072497d826b028a052440a88131032030c06b88fb121622ec3d387bd0f6e4c1c05e807926224c7203cc06701064c7401c827f02f201e495b84c10a3e14fc81b531d9d02142c98dc59f1cf14c1e15b8d5b260e3412988c27f24cd439e04182b720e235f48028e49070e05e401c827f21cd4bbe38690bea52709fc8bc51e180da47823e0c07d00f61f047eb8d9b20ee427c04181a9070e018c16081c904d6204c40c890b11761ef43f19013017a1f7477d80fb00da052486f850b0b3e435a3eec08301de05dc0aa47c180fa01ec3ee8fcd20e2363404181a900ce402c98687c11ddd48ce30f80348f8303ec02a806d028a052485e80d701860adc3e081bf037217ec0ba90bb252648cc01f90ae8f830adc3fa87f711f623943d387c100ea4bbc01f90bb215e4c3e272853ea61b05dc9389236a6131b5c3be52eb847e42fa919c0890b3e42d485e850b017a47343dd827b121202bc3d18079090211f485d84e5215d208641c881191da20823eec07d00f601b43ee806725d6352c7d888111d6a03ec0a2814907e63fcc06b80c301f6068c04282b7246605d498480bd0f7624243f881bd0bee17ec2a18ff0a613142c2cf8feaa467030c02a808902524724056832306424c22408c1a30392019c04282b70112) (q (ReplayFast.packedGroup 6 0x3caa983d02904f64c1a9abc3571f6145f615a86510e0645f49785355a11a3f029a9c50121bd4d462c8813ea69b036c16c90e2a54f22fc953532190aa1c82966c02f04091e5e29381ba84cf0d5c846932104ce03740708dc9033e072403382b3010a4b343e188bf24fa1fc4132827b04fa35b419192a102ea06f42fd8dca84cf01e4846835726424d346548055033e072403382b3010a4d4c6e482670f8649f413280bd84f602ac057818d031e02f2133d3531b9249ec69e80f5195201543cb8d6d269206340c7935109f632a40e488e7247219343738dcf05b21bf4133877d0dae02ba3cbc4fb0392019c159808504fa239c132864d102a372c2858dbf22ba36dc238804b07ee1e5a9a9cca900aa072403382b3010a4b343e188bf24fa2244132827b04fa02ac0578d6d031a063c260877d1ec236dc11f8dcd0e1e1214299535184f602f4057534f8ede093a9a6c05522cd49fe09d927f02ad4c6e0cf8817245647ec3fb931b24e54d2e79385011e514c8699080dd01c2348c6e48177033e019c1598085268b06e43f892cd117d4c860e482b32642099413e9344802b1f3400a534584f61f846b68057260d4cb636886130c420812990c19f00ce0acc0428817245647ec3fb92730fc2348c0bb80ef263706ec0ab92d98bd2372a966c5011b954ace2009312a07709ec0574357a11a07240428357264140de03a928f00724c6473f80fb09024c6c0a3502983920acc47382652472205434992cc999b1404740483f8c9a4c4c73c45eb905e0b8a1abd32d211a01e499c8ffd268a17ac80c92f31e9e06dc1ab80e1206e03ec02b8145065e439c8ea87ab00ea40ec01f80a325b240a21abd01925e63d3c07d93391ffa0acc1a7c1b700da015c6668089039205140a3832f06ae0d3c873880723aa48ac3d5826500ea4a3c13d803f015e40a42729081206e00d424081d30b3240c22f5c06724f63d3c07a81a726723ff419180570566021441f80e1206e4acc0ba80a320761e8c90087db117e04ec0ab85eb207140ee03a928f007e122c814903b0c7e160c22452b3a54209ec959483f80ae33349a4818d031e099c057883f0ef949960aa926504d520fe41f84e9206e08fc387903aa6930c8c02b92a1015a04cc15182a1268f177c3be5345a65a4ce47fe8057211a07241598ecb246e1e8c3d59247105e099413d82e3260e03843889036a60f4c1c0555343a06e140481c534183a6081299fd23f00ed4cf628d915aa66f045499b8116a67713947935339856609f493c53338392019c1598085266609f476b80ef246e00ec3d187a523ea491c3c887c9041e48a4135860d022a045c3a58389266f494c2a693358f3620ca999c1c9056649e41328ed7102a48fc91b532da11a0724042932d26414cc61248e82a65f39fc9179068a65b11346ad532b8e120b8a994c65309fe45ba993c4e9015d4c9666d877ca64743ec9798f96a64338dc13f9178a63f06dc8f0531d9016211c1b553199cce4bcc705531185b24c3628d80da8553021490e917904fe38fa152c2a90ef20a92985d01925e63d3a91cc2b324720992983c0af0bc64c161da8194a5ef02148bc4cc1998202f47cb52f3866e4ba687387d519ad4ade0c6818f0ef94a6631f8444a4cf139c3be5261a402335a846d00524ce35f49308063033e0acc042921d207e015c89e8ee3256609ec95b803f210a4a640ba80ab01c2424c846928f259f1e8c3d487ab117e1fdc41781bf0a4e0b8a94cc06323da06e427d87f525324b3691f928ea533015c8469298a56f018c159808500ea147c3d187a90f5605d445f87f7105e02ac0df82e301c2149c84952b38566021416e917910560014958d23f00e9425e07084e5015d42362458481212e4234954c5830c7e100422252a180aa04cc09480ab016600bc070918d04094a6684980e1261d4a4e0cf851ea5231eac943c82f05b949e60e3803d04ca49b695a8074a4cf401422692619c9205e48c8c27f056602148c8800522f148c636c82aaa45f010c0e3922d81324984132521d810a09f490e521fa3ba01d290ec1c722f1484e7b0877ca103101c20287369ec3015c15184ed015d01f6151807c907f015c15180af0dae2cd2291c07523ba335a23bc7590f010d6e41f883284cf0a8c3be407980f20cbc133908108ee099c03c832f1ec23f348568e53201606a40bc921306b6148c6c6921b8072147a291ce5320163f340bc9203208a148c0bc82b50352085440591f50fee209c0de878f1201148e3268241217e194432990c1216a146c29152139ca6402c7e681792406411419792131b1a23cc89e8f671dde03ec02d8323025204bc2f09219876a065a909ce5320163f34903c1792616480e15a804305064642422c8450f4547fe0289166a3f3162423a4f6184ce072415a847700f20cbc7b08e2304fe47de13288151f03490c8734f6183920ad47b0826b04ca0e1c13f8e6c88ef099c03c832f21021134133807908ee3f348568d8d0352402c89e8eef065e23cc7b390ad056a3e041078005038a147c03a904502ea1eac8fb882f04f6495a7c0c32f11e63d9c856880b23aa47d43fb87ab104e06e4946925702ea411413d91f68a47167c23a447784ce0ad4226806700f20cbc04281c923f236cc7f0902311e6067c3d390e71f023c3c403880b23aa48ac3fb87ab0f86099413e905704f6) (ReplayFast.packedGroup 6 0x331e99c819f03920214033913d22f23b5c13d8057198e03847938f2919d3021415a80670fbd331e05580af02ea47b428f934b007e139478b445d9b5248746b68057033e4bcc69e806d036e11740ba81771a4632ce07d814502520cbc1878797a63a439a2f4c8471015117604482b500ce47b40dc84fb0fea1fe4921882f24520b8c3738dcf05b2036c0708dcb0a02372205ec079017a117483b8fd7213e397c0419013033e32cc6cd80390f2e3bec93d85e91edd32ce72f907705763f5c8098179108208f48264841850248ba3cbc36702f603bc01c81c901060aec03380750f461e948fa92470f221f24873922904ca09ac3a5860d05020e2499b445d817a01e422d82b5108211747e68e23039209fc1328815247e1e5c6a588e7807201d23cbcfcd03920ad4711827f04ca08f47dc804325f209247fa445d8f2e1174729883f807205e4949463985ee0e2a22ec2b50392117401c88e688bb1e9c6f7927b267238fc191823f056a020c0cf8e0b01ea117401f8e710f4e37bc99c8e3f00b632cc741883f02ea2014947848b090639fc73c85830a2610048ba846f025e11142cc80ff0c721cda41fc05b24b111760e4806700ea1e8c90091f5117e1e4447a922909f60fdc2c4845d107d1e5e3cb8e53240e36323cbc1c9056a019c6748cc7006e40a48ab8796a053341469e804124f6348a3cbc79724f6382c13f8179245e08f47ac4ce983920ad40338cc7006e40a48ab8ce8a05303d40418d0504fe05e498d826499d3072415a823d246a48e41248ce902f248bc997870f20d933a673f8e3f04fa48e438793308f2f4ae4674879700824aaa3cbd2b9033e020c6f78f2704fe099491c881724561fdc3cb927299d309f491780471bdd331e0e482b511ce341495581c9056a09f413292f92661239e0bc827f245921067d883572015116e7e0908d20e102f603c844d017a41dc7eb909f1b36404c22d90dd01c2067c04182bb0392019c0448367077a210c03a87a30f4a1f6c8fa9247117e1f24873922904d613ec17c874b11ce3dbc1a1806d036e49ec42080db1df622b416c80ef02ee045c871879102ae153428785ba91cf020c2f4c0f50bd1210e07082bb0392019c01b803f21a21394057827b04ca239c40a922b0c9a48fc939915d251e115486b45e98576072403380750f4648048fa88bf0f2204ec98b922888b7067c22d8f6f24f644f477d445b81ea020c22d803d007e413486885e90f464a3c245823f21c117a615d8067240247d445f813b245213ec27f85890c9a4acc86b445b8576072403380750f4648048fa88bf0f2204ec91484fb09fe0fdc2c4864d262902f62268079017a41c47e68d8d00ce0ad404185e91dde49ec7b381a701ea402c42190bb08b64114975832300aa099c93d8f67056a019c66a8cc70f461e9490088bf10ce04ec67481c30026001403e80e1015e081426084e50c4a42bc244842a99d3162427d91f500ce4bc4326845d216a4c4c8ae83f7215e00fc3c84cc780aa4a3c9448483215e4a5c85a445b80ce0714946803d121a1e8c3d2879509f648048fa83f702764bc42c4845b0c9a4c4c85a4843a4f63d9c7e681a700aa020c42188bf121a1e8c8228075251e00fc2458481215e42fc95490b48bd33f3404182b500ce0ef4077803b2016067c0bb92370f461e943d487db117e1f243fb87dd02ae045408b81bb05ee0e2c2a585e910a622cc2dd48438a0242f2133c0e1031e139c05640bd99d203849aa844d06ce01e41de935704ce331c6a588431d6a015493d8f3d034202f4888426799d24d5c9aa807904ce40a493d8055033e038428e911104f602ac0578175031a063c27284e9198244ac66f511181c2072403382b3010a099447388152456193491f920b24e601d494784fb000600fc22a853f09ca3e1c88891f911e94a5601f807499bf337c3be502986ce4ccc11f83672666015c0709359205209ec05580af09ce4c12674c44d19d2352c7f8933926be4d847dc4ce9a60e4d5c9aa807919d2099a895c03f100a01d2835d2ad00ed33a69a4927b00aa4ce49ae8ce926be41ac0ba80a3254208fc7cd880500ea4a3c01f848122364a5489552a1a6723d644028075251e00fc240905b252a4182835c27b033e019c15980850fbe41ac19192a099d349ec9ae827b2672015467490691f2e0c8c9508175014606340c7880500ea00fc3be91190c8208149b1c03308854d269a4836726664d7c11f9358a6bf0acc245870f255a4a3a9aec19f0392019c159808504ca239c9af8815245619347cb923f241649cc07a928f11ea13ec22a858908ea449a9a4c7a71e4d4c1e9aa844d06ce01e41de9357260e331c6a588431d6a49ec79e81a126723ee49a48175031a063c9ae9361847e3fd2421c1c9056600ec91b93390f461e947dc91f5248e1f2402b820f24520994135874b04f648ec17c80ab071a05d44278115108603b41a15307a6ae4d541b3807904ce4c1c02a805726654c1e9838067047e4ce40cf82b3010a41a43ef906aa6bf0acc042826524722054915923f24e614949475333a6724ccc0bb8ed6a60f067c983935f19d64ce4836934902ea06340c7927100ea00fc3be8f6122354d7e93d819f267240a413d80ab015e05d42f1818d26ba41a47ac848b100a4a3a9aed271251e4a242458ce9242644629adc7390ef94c1e98393598f4e)))) (q (q (ReplayFast.packedGroup 6 0x67c0db806b059635f440bc7af005206dc0a2832f23d2439a3ffc7ff1003067c0d590388fff01ac0db82cb0112036c27d804d0576072404280670f3a488c3e1924324fa0f9c8738265065e09ec05785e323c206523f0c7e104864c623d7c2bb010a019c06d84fb23cd1e7603580850112493c06d815984f613ec9254155817a0aec0e4808500ce01e40ac80e301be039c6a58db31ab634146b68dc9070e05e4908926504d605540dd800324561ebc93985210135056605e82bb00f205647f08d4b1f621e7471188171e7a20043ff48439f021fd2400c1c902ea05f475a804f01f6090c11c81291fb63ee4187833300860a040f3836b108e200240bc33d0f3a388c3eec7dd0576072414091f68f3b3ec40d182bb0392090c7ed83331f021e723ffc8410fbb08e47dc47d381da04e43eb91d521cd056605e82bb00f205643e987ff1b661f746ad47ff857621046cd82bb108208e44218ffc8fa7024415d81c902ea05e495c8d5b2046013c1c3826b102a482c3ff87d31e9e4bec11c81291ffa0c3c021828103cd056605e82bb039202140338ca91ada373c6d98d5b070e484413581bb102e48ac8fd927325b205626e7c7e11cda210c71b4d9b8472415a654c079017a0aec0e4808500ce05d46b68d9b195236cc6828d5b070e334c0bb826b053a0a7c691922b00aa49cc0568dcb0a02499c6e44d9b857607243f08e6d070e09ac40a924304864bfc8734d7da2a64ae26b6c1a9033e408a669c175249e02ac6ad805502ee348a134c33324ed02f67e080bd1afa09a472491e3200a067c90d490b8b6e056a134c07901be02f46be8fc120e2334c8028269252600f401f803b207e4214771925f1ec24ada273c1550f4601d40018005121505561c382bd0fb6491c0aa800f04d509a60cf80df02ea05dc92f8ee3207e01540e3803d015602b403a827b053a0a7c3d19279248e22dc05d826902a2334c3be84e7212a4a8c8494155870e06a40aa4843857a1f761c38842817b01e483880bd20f635b43ee43cf879e036a3eed0051c923f040bc80e3047240fc42087dd22a63b8a6b6cce900f11f760e380ef008e0c443d387c70f9e1f6c40187dd04b2079a674c04d01c6459a66fc12b026603fc1934843833e498a3e5c3f908bd099e2c48146817b090c03cc2671fae427c83b80bd219201e43e58d9b25e63dbc809819f1086201472f4843833e06dc04182bb00ce210c07090dd227a3bec07d8145065e4d4c92248438112067c0db806d01060aec0338ce921ae337c45f87a300ea4a3c421848121b933a6044819f01060aec0338d6d21ba210c03d807521c61e8c67488be9adb067c0db80830576019c89e93531df61f0c07d91d521ce0cbc2cf814c99d3143c86f407b836e01b403d47cb84ce427c05e87cb00f1337e27d850d26991f2e86490771fae4bcc7b781b72026067c0e480830576113472f81790f9621048269167018e039486e824121c2336c99490d699b7167c0a3803108dd21960dd809b0fe71ec43f947cb809e014477d904d02f621023d3c0470622045222dc01b22cd099e22d80bd04ce429c7e6900b033e1e9c6c687cb1ca6201601c81790a3d1f2e03382b50106067c40290bb06ae1f2a402c7df21791f2e07087cb02ea06e428f87f9007e20bc85782dd09ca40ea3e5c0e1015602b413d84e505ba42bc415803f25611e9e3d38fcd20160ad40cf817903721fe441782e32406411412092ee8f4f113472946e7866e335a292d2f1002611821ffc3ff10c90d5e0418067006e015402b805900ea3bbc82290af0f4a03bc0e283110f921ff43ca8119083e07aa154c7cb0f65099e22d81c904ce09fc97b426788b602f41338fdb1c4601e4154835708bb06947f94357a43a3ee402b81c9010a45e413d83571a96117475a852501c23fc49af8dcf1fea01d4947803f09023f949548fea88bb0ad4033803b246e147c3d187a90f5605d445f87f7105e02ac0df82e301c2149c7f84357839202148bc827b01120ad4033806b01ba493c3ce8175248647b48f581b9245213ec19b87f91e7a20bc0db82e301b61b9c16c8ff685533ec4133c45b017a01e41ab82671cce0724154819f263206dc4028d050f4e37bc02d845d02ea32ca663c7a90f561fdc41792df037d20167339319036e0724154819f00a211740ba8cb3257111760e4808522f209ec15482b500ce47b40dc84fb0fea1fe4921882f24520b8c32686e71d0a0b6437e83f50ef20ec4996426786ae116c05e8079089a11740cf81c9010a4ce46638055100a099c8bc827b0a4a030c0708cdb26be373c6748075251e00fc2408cdf01f6051c2cf912899bf3d647c38f8f25523e6a66dc1c9056a3e5c07d814519660cbc0ba91ea8a4b015415a8067015602bc0ba818d031e47b40dc851f09f61fd43fc803f247e490c417928f24520b8c22a864d0a4a336c27284e919bd336e88c915b224d099e7bc81b701f6099c07090fb1b9e4a3c24081470b3e43ca133d33920a6015415a80671ada43ec1338cdb015602bc0c684e92649336e66d807c9adb02146b65029a48206ea402ccc700aa4ce40cf92f320a6201407090fb26be43fc6e78075251e00fc24090eb255243ca6e7c085056a019c9674805a5e604d46638055033e373c888827b015602bc0ba84e5100a4a548754dcfa5e6067c04282b500ce43ec6b6c7df21f9) (ReplayFast.packedGroup 6 0xc9a1a7c085057a0e1c924433f81c6454a19cc33d0fa5079e45c85f2831f144c2384159825e05562f08196817b0a7c993407982aa01e405e815906723f340c78e53107e402a0c7c34f067e3bbc1f490a705963f3466a808901be079c0c6818f20160d5c9468075208a00fc90990ae86af067c04180670f461ea491f92010fee1b9c0dd8f67077e13ec91182c3218201ec85d85fb21790d3e7e6817503ce394c0bc900a83cf0cfc77783e9214e3f3466a80df06ae497c05580ad208a09ec14f829d038a00f494687a30f4a48043fe86e703ce3d9c18780fb268e04c219fcfcd227a402a19cc15902aa3f3405e8079215a0b0419c90a7066610bc822833f047642fa19fd0ad214e0ccc0d4833f1ca600e403a87a9108e1d9c1b7433f85820ccc217904524be05d4805851f037200141b187f48673055405e815900f23f34856834f1ca600e403a87a50f921ec40d4806701060b043d188bf23ea4aec7b38237048a411485f81c5085e4bc41978339067e194c20e90b51dde03ec2cf8148869f42b41a78fcc885f071494691db041d0d3e06f8089058206a495d8f6700da020c0338237048a411485f81c5007a4a343d187a523ea22fc3fe92f109f619343288653218242d416680db201642f428090bb22ba42bc31581e904f6147c89e817523923bba0acc155017a01e46c68fcd048610bc72990a701c608e41239045217e0d3c02181c50106019c077831102f605643e387cf0f9a1e4440187b507ee07ac04d86250c56130485780530885117628d847088b30bf4193442f99d236321a7d1531ddd056607787a682ab02f403c815502b20d3c2178e2300720ef415d81c900ea1e8c8fa924721ce09ac13282f9071a0a044278fb9106e08dc7ed8fb108ba00e403a87a9108e1fdc28f81bf02fa0c5c3c68370885f0d3c1f48fdb0fc2037c04482cb085e1e8c9468075251e3ee401b803f053202bc7f284e51fe2122c11d8ff4885f0aec042806723ea22fc87384fb066e0efc79e434f90020d3c15d808500ce0fa421780c301ce116401c803b1cfe37bc81b8e810f46140445f44598576021403380750f4622fc9a18805199a39fa217c3e905760b2c042806708b21e8c8fa88bf21ce13ec197842f036e0efc3eec02902891ebe3c78a78885f0aec98c8805085d116603a928f08b200fc01c8e7126321ebc11d8e828f5f120c2458e791cfe10042cf87e288b34a3403a80391c7d0d3e165808901be0aec0338085069e1e8c45f84fb077e0724923826504f61ea43fb920107d210bc22c913d0ffd116606f8055015605d40dc442f9e9e4c0c80c43bf80da06dc06d434fa51a01d49478037007e00ec1df80df059610bc92f8299047605d405785e308b206341a7911b19d6484a1a7c0890576122c3ee806d036e03ec3d7834e8fbb0aec66093232606139487544599e563c5c245933a885f037c04482cb1afa3ff403681b70f5e05d417580aa877f08dc12283bf20b63b5c8368401091641a42c184e508810efe11b824520c2120c836415982aa02f403c81591fc210bc22c87dd077e1e8a3eec8e71c4511660aa815900f202f42178fe11c4600e415d81c908b201d413287a3050247d47dc90e7066608dc7ed442f9fc210bc0d18fb0877f0aec0e491f5248e439c1df826a885f3f847d880df057607242178fdb0666439c403880b23aa48ac3fb87ab04ca06e403a827b02ea00dc055442f885e49c494682371f7110be06f82bb039205d492f8fb924f24a3413d87a5016202ac3fe88670982015402c8eb51fca10bc1228ff48f3b0fac3be442f807a18ac24481eb022610ba290c7590f0905660aa80bd05760214033807902b2037c0738d6d0a4239b4885803900ea1e8c45f8501221914866b682bb03920e1c22c826a82b335b405e815505760724042806702b2116413583871cda00e403a87a30f4a1ea445f87b10fee13ec8118179013606ec26085f70a421504885441d8fb6107222cc2bb010a019c40a922b247e490c9398075251e48a427d803f007211543268e7122b639e20acc079017a055422c82bb02b2408c89e8f0f00aa02ac0ba82bb010a019c0dc851f0fea1fc401f923f248622fc882928f245213ec22a864d22b6441a273c6d70da1116615d81c9010a019c1c384e704d605d440a922b24be48fc9219273251a01d4947922909f600fc22a864d20b6456c830441d81de05ec3c881570136045c30684590aaa10741ff415984f60a6493c905682ab02f403c815502b2352c3ee8f3d0fc21e7240bc6f70f011f8622e8fb08f3b3ec407181b700d60b2c15d81c9010a019c11c82eb1f721f8406d87af09f605d4939879d2456388c14082648fc30224711828112491f763ee81a11f611f763ee83e91f623f6c0dc833710851f760ba87e11c46090c7ed83370fb91f8615d81c9249e09ec13288152486439c19b82431fb505660ac80e301be039c6828d5b1b9205e40cf82bb010a019c9a241598fc2356c0cf88411a7a06dc03682cb02b234140bc881682b3067c15d81c9010a019c04487af01b60564669484187d24bcc6d447e185761f846548cb3108208e47fe819f036e01ac16588171ff932ce12181b7012205d40bc92b92032013c6594ca98576090c65488411b3536ce30986429b3708e46becf5925e6414a654c17926151ffe74e86e71e0d1f863f087ff1c6e)) (q (ReplayFast.packedGroup 6 0x24e60f28e1482230e044b7837b02223aa424bc1511295125675e81791bbd04460148019025238b412d825904ba1f74047808d01161ddc088897902a21b4439885cf249104460148019025238b4047808900fe022c925893f0bbe3e9c7118df91c26425403281a1127224a408884952472252a24ac495092e47ba7d3c27f050205f47d382371f41492e044808b1bb609fc1408eab046e3a92718c17d1e6525e64bc85d11c6149263c58a469d8318243174ea9811e022c2e54e2d811a3aa4716817902f63b02716cea9011202346f181771c59438e3c5897c92f3438c4bc5239811e022c2e99238927f247c4948113127d490641e88a282b302240148019011605640c852398ab6173291ac55122851f7606487dc8cc7198c39b52338112022c7d18ea702fa385a917c3b30112023417582aaa42309741c886b514af237442847af8f5e295a7d2c8c70c593aa6044808d011638647d2817d1d5136a62828da89443152c510884ea1c705445214fab811e022c2b085ce9c631e345284e1d9c623872762c42121c538c69088ec502f638c270ece1d1f5548b6044808b1f52386c0be8eac9edf1cfc7b7521b837e484e95887f486b7150c27a43438e8e0be41b4831506b60d0a712c17d02ee3892757c77b07e927563c589d49c3b3abc0be8e1ca42305dc0bc8de8a41b477409c520780b202ba8fcc1dd03be1cda8fbc08505661f0a8f6cff5077602b28f5c50507fa119496484a2a3d3019c0e28790a3cf14241fe865908c9478e07a886ea39f12e425f85d5201547260438507117d45e616081b1244544ae06f828f015d44a60da839d02d5449e28d8474a2230b1c146910f83a209c2886ce6900823c2a885c69b0d2e313a883c6910d2a1a3462451058ac2293287ec6090c6143ae26284c31bd5438e24c911899a7334c22f50e18da61b5c25b50df8a361e0286ec4ff0902334c23150c9881a1e043378470a1831abc3e950bf80b604ba85ec679044142d695887b2a15f1abc37650ad811a0b4406d509f8dae1b3284ac0ed01ea376a846c109238921be032886ea10b4ad4131507b84fe41de0e48262a0db017c01a506985de0ecc36f80a50555418615982dd221e098a132c2b3038e09f4132505b8a1a193c23050578366040c0a64ffd8a2e3ff2829c1a1241a04f2826c39d10253a1604b84d11d0a060a822c5a708810a7e14f903f81be02ba81dc3cb060a0e7a81cc5e30152066a81bc6070c5d408e2a48572a0272334460500b8ac21722099c0fd02d504b6099801b0259401616982909ffb102423844498c5a231446d443f887e007c2244ff581c202ba7f9c72b0c893fc641e83129fcb22c444684ce9fc30bfc1d24fcd9136230c316871b0ae13f062ad85869f6310dc2c34f9b8ec216927c3c3b103fe0cb27b7c3b10ef93cf61d883289e2f10dc3244f0fa36a4972535c6130d95299e2ea84af0b8d29962eb8a4d82ca1722520c617006928d604180871d3a152c4578a21913a15ca505c1230b0d27b630b8615006926de2ad85c6922b245479e8a66922b299c48a88b111ba223404380810dc627b45328a21136e282a510ca67122a22d442a8f6f149a176c36b8083010a28847c3877c94431ce478749ed810e021435b49d1875a1df24bbc2d90df924565338f6f149a3e6c0438081010a28d45208fc1141625dc2e585c70e4e1cb439887850f021b8c48a8a650d6e237c44789b7899a14ac4f64915836a0b647b78a4d122a01fc0438081010a1bdc06d89b70d7e394c0708602936f06d4368877d07260ed43f0497794ce3ec4510808301023f3478b87850f021af43c58a6b0e721df44e883b1076a214c4db89770fde3f6e08981829faf20941444fcd94ce3cf428c8fcc9f83299c79e8fc10b8e12bc2538a671f9b1bf416c8f170f093f0639687850f020b647e084af094e1bf27e0cf6f149a1cb43c2878105b2245403f85cb1f821bf428a86029f831cb43c281b50f020b6437b80db1f7314e43014fb194ce3c5c2ad85c90b8e1cf43c28781036a0b6428c86fd0d861af439b877d073604241da816a946b3dbc5268083010e3a742e08a210aa2169c51a4f9b8106021c2e885d914823a745104f9784de1b324e8c083010a0ef41c783d113a13e3e44688b09f0f0ea41d889d1136e3de617b83909edf1e3c5334f61810e02047a74ee3810e02147714f5985d60fb27a7c52d09993cf63c08f178e9e3c3e3c58a6a9dc7182435c4eb587021dc274ec54b0b813a1644687ec9d07019c439922123aa3a069118e7f80164bc2738c0870a1222fa72fc5e323820ed406d8089032d38de200846e9b9f4b5432f47f383721fcc04c4da987fa120c66a4d9b856e0f026c6c6190d9535f615b83c89adb17740cd4ce9807e11f466ac46119a74b8403b4ccd8ba2176c0b6801b0159330602680ac99670b3428a86fc995315842e348438366040c0b548418eb21e0a40ac335027120160d981448c1b068c28f454d835a0cf409c4119a6720aec0e48063010a00ec91b80ed0f461e943c891f5248e1f24873922904d61d2c19b833b067a183491d838d0232213c2a688e2900715842e885c6900343ec19b8f968fff1b548e747e182d605bc08585c68fa709f40e392388f9f188491947cd8cde19d439b47c783ce4bb23dac64d08e91e9e2f0877c883b1034205873686c721d422f43578772) (q (ReplayFast.packedGroup 6 0x104425c498b91ba22c238ac7430e8a1d1c38c87170e2a1e343c5898b11c221544cc89950a420ef44d0893107a22f845e385d12016053c1c649a18a4211dc16c83bd12620f641e88be51396271c5e386fb0de60e2c1c680db17ce09740a7815116d62d141dd80a12351262e4c5899992622f8a4c5c98b132b24c45ef4993875240ea4c5c52108ee1b8c16c899312620f645f289cb138e1bec37980db17ce262c3598499168a2f4c29c8944931724c41e88bc7077a262c4ea88b4932714841ea84770dc62f945f086f310062f9c24986b293170b64371893107b20f445f289cb138e2f1c37d86f301b605445f392110d6a450c5b5825720d22f4a313c833107a1e6c48386270ed1261e5568a8702262bf24c0ca91012e29f24bec3a90ef925d63ab878092e710944a8c6090c59252e38b8719234525162ee860292631d6c1ea8784925b15842e38ffd0b4924963bc83f090031c6c2b786308fbb065c0ca8055015d1ebe30987ff200a1b2a31ac4af09ed17e634786070c5a16ee2658541911e2322224c60908921aca24bc6e50c161aca12dc05901650966304862f012b3fc4465407f8112023417581f705490086498892d004201fc494891f0222025449487dd04b2054401480190b5a04ac400425984b217444a542599d52252a03fc021125224b470981110fba26a44c0807f0bb609647548a4884b326a453c85db1252260417c80cb011a00ac045815104b229d412e8fc71e6a0cdc19a8fbd1f92088412d8fd10cd608bc7e987071f89096e046808b04ba330c38686ff1f8a48441f386090efa1b6c53142598bb626a40478019011a00ac04587ff0dae26f453186d10e7a18643be89f914da1aac1d8868f138608140f28fba80ff1f74065808f01120234015808b142a025c03f825d14ea255c524815114be08840aac6190de61b4a03fc089011a022c70c815112ae2922010ce1300421eba03cc3b1064d008649681110fba033405f8089005a006404a807904b2055403f8fab12a214f422080211436279c51f8a070a9610842b8825b113222ac2dd84c50c6a421c19b90ec804309640aa878f1452044403f8fab0fba24b412c8155076a0be406680cb0192008405f808f011200b400c808d011606440cb8e5f07de043c3bb84410a7a0ef42a08497132a26844c3898b0a523b122a0c7531c1a1b4224bc78f092e152c2b9889910960e2c12e8a70892f02344f18a03148614a4210825d216101fe03f8a3882ab0ed4044808b02a9096603c807f0222025449687dd04b248e42d4854112e5096612c89750f1e25f212cc07f0222025449687dd0052006412c812b092e20022a0c08b13fa28ba12cc111012a1f74044802d00323eac4c98a1913c2096450080970842110412d42598baa096212dce071cc60cdc722407980fe033405f808f011200b400c808b00f248e47d585cb143e264c518897314321754220853d1402278404b84210a5239ca03cc07f125a04443ee854104b6252c04a808f0116023403c8029003216e42fc812b123e2006045808914be48cc91683371c623a2a12dc25b0bf316a44a2425b924a09740148019011a04ac716897504b617e42fe900c8a83044404a892d0fba033405f808d1496178c79f854114a220044ca8a3f148e280c12e852d1ed241cc19b90a89003033405f8541011e28444cc89a5131614b424c880121252846047808d04ba28447b390a7066e41c2508c499140e1e3c5084a5194a21e3c5384f3f94961ddc03f87dd011e0234368874f019a28e4706c73121921692525c3b50112022c0cb4a3994621e3c51c4a1f811e022c2eb85ca8c6b18d470684c31c0d18d626284c71f1101fe03f83b502221d3c3b887810c6a25c62c485ae8c6b1ce40478089005200ac04585e103321df412d857d0b060494278830d0e6e1aec31a86e092a3178c12c4095819600ac11080950ea21dc203fc74f00fe24b408887dd0ee202544b8894b0bce25424b8c08b12e248244a549fd82a225c67ef8f3f066e3f0a12dc0cd017e150a04ac0cb00561a9c110407f8fba48e404a807f13321e3c4d2407f84b2033405f808f011200b400c808d0a7a110403f8971143627f44ef80970a523954739825d0846287a03fc25912a21e3c03f4259819a02fc0478089005a006412c80cd017e023c04486db06b509662a1844509e1025691c892d0e9a0be4044802d003202343bb85d5088202544f3899912ea286c5038421012e15245258e4f04ba294204ac5d524721f743c789a5145201fe5088589019a02fc044807f005a0064046808b08de14f422089f5084214a47f38f892162444c73981a701ea019412c825b089e114c04a91ee9c271e2c4b349bd811e02343ff8089005a006436b89bc9bf31b8c3c34a5f9c3637e419b8e169497023c04687ff0da2292c302842711df23bc512c8a10ae1287e51287ff143d275642a8151071925e67618ead02f2379a4abc5d11d5104461c0896f0222255c4bc8924937b111427b497985d60ecc1b38089011a0aac15286d90dba07843c58a5f14e218241bd89bd24a620e4463862f0d3627d24b0c8c71071255e1c089d512dd24fe17a8314822304444984929876a022404591a882230dec08883b502b104461c0896f21c600a400c837b025209ec0478089011a00ac0458e2d04ba04449258fa712c224a43ff820512ae) (ReplayFast.packedGroup 6 0x25042d3854289c301c403584e10b06346c78284811e111386270906f1e111386791806b090213827e8c8bd0be53c8e0388f22945b1c543b444db80e215fc51684db1e4741bc7824a2d80d615fc270d06f1a35136e3bb8027002e15fc22081cd0baa3f4426d85e309c21dec0e5807100da008c24084831e123dec87d8fdd220204c42c885b920d20c9c51687351ba31cbc2d247a18f4215c2672c2b5117e21bc3d1800300e93376672848719b9372e0118017076e0eec0944dc992c218ca6e1c2bb2451367e06980c109c614fa6c8c07100de40f4723803d050642d44744d818bb611026b9cd491acb0eb40b54455856a071414184549abf030400b903a88ab460c04e84550f66342692192f099cf01bc03582b5056635ca65cc0d100d6009413d8271197233dc13e8cfa997309fc1418d6499571bcc3c145938502361a0e6c027002e1cf439d84448397294465c807100d6009c00b81cb0b2618046d68dc31abe32ac6ea847b039932ae0358cab048a367a655c06d00d635040d08cab01a6030401180170a7e196c6dd9211098201ac0378d81056a01c46e180d100c2009482f86df0dae13a46e582731a1214146c8804504fe460a32dc5830cb5164e0e58cb900d6009c00b85931ba211e40e6c1cd1b75196e32d858319c1229601180170e7e2292493c9270e7e3c8a493c023002e04bc094873d2325229639e812e8e3337242638d068b27072c03580711b85072e5288cb9244e01c40e58487091211f4673873d0b4e16b42ec857d225a01c487b896b12821d143b488ff11fa20d445287190b2615444a385c720be1df41908315124d417e06980c109ae14fa673c47d090e105406980c100e2417c3008ce71c3224ec3be84250a7e1b6c4a9505f80e201b4011801720e63e44097812b20660c8c0ba81a11e52418a0e5ca51244e072c65c4f9d8efa0c849044f2d81a2030400b80250db61b7436a893512c602bc49082730a5639cc858828120b933860138017088a1b6c220458da04e120481541cb804e005c0e5902d039b160c7ce41cb80e201b401180170396445487b8f930b060684097812b064605d47949064839701bc036848109063cb43008ce10b4e16b42c18941122225ac8918f8b21de422422b84530e8a16343b488fd0396073415a8e75848a4352670c0d301a203040118017004a41bc8918ce121de3864097877d064614fc27486df0dae417c73a892104e609141418281214141be01380171f3b111422086db0cb53cb60368023002e447c7ce91350b060684834812b20de05d4794d02925193c8e190877c9e3724d429589629db701c47598ec9032248e46f64cb9997201c47914cb9a466120c7989227129a48cc23e848119713b3e06980cf0182008c8e2816d075e4c3c6b64cb999723cb478d86011d9e496426084e309a6492c7948eb90a0a0ff47e885b70b8e12742bd888120d248fc9468edaa4b3034c060853ea49713042728df3204b05e48125249a3ba23d291cc179123548ce0358d26a45b01ac0378d15056a091468c41cd834245ba0e5c1cd03961e6a534c7690f3623f252cca5914d1489e2fb8a50a4231df47b79209876a04a28d4c47b1b71468e308864494b31a5434d8a5894e30a0c8c1465b8046005c097812b01f31cfc53840f7856a01849398a290f2a196c32a80f701f21e6c47e876912d545360419226a1c70b0495d46858a863cba340c6850e561a0276cc23f1db142a636f9176a14f091477e4cb9804e005c39e873b088a32e2849c03923f941ce87a907188fa43b2834c027002e4a62829c00d08c940ee0c680aa8313033c0118017031226941d58130a07315fc3be5025807242d404d42a982fa0aa27d7d0251f5e05ec71a502582fa05dc71047198e3e1c642c95005a40204e27d8c5df1f613fc619e82c120a53f9e0e28a289fbf0ff424e4fd3834e478a7e8c0cf004605b44f191c49a8b1cd42d24cf599ea344467781791a1d33d67e88cf502f635127e8c17d02ee33ca7e4c1e50c650aa604d82a9022d3f1e7dd8da69f8b01c40358d2908fe348266ac013000a33527e1c07100da01ac6a1847f1a7529f61d78a7c9f7b181c3164fbb8902121c8744fa78baa3dba7b3c0711ece3da624084871e293d9e038806b1e7f348423c8d1e9e6b1b748bb4ec58eaa0de43b84ea986fa3a2e3a787709cc71b743be4e5f8e9e3ad2722d28d0f46083445f4ce987f233a2718d3350625025604a90369c33008c00b812b077204ba68bc06d00d634340378d1501a2033c011802507660ea41da83e504e205ac68e8d171a1e0cf493b4e0d842e1f5409f4d9b86fe04ba661c3bb207129f62eb8165032929e619e90249497292c2224a7592b2292c4a94a7187724532536c3d107520fc2531c5d70ef9297e4ac893308ae2502528c9630f1e2532525c07100de29263088682948f034c521c0c10a8528fe3d4887109024afc22f4a398d8e1b2433e4a318346366a517d1dd027928a615a916e8f271e4c9784a1f821203fc0ca4a1b84f209cc1828a19875a0e8250ac1c514230b0c9784a078a62280e99f8894940313744fec403096d279e3ad878293c70ebc8a649e18b72056a4eac065035e1f0a4e5c4110e6d061e0c38132938f17542538ca89387069c07a817724fd26a60e4916e934b062409949a18776065c6b6899981fa47124cac5190d86))))) (q (q (q (ReplayFast.packedGroup 6 0x180472281a519763c1466c877d1d1a3a3c19287bd076e26946af841b1fb205e47324e8f8046005c0944e8d82ea106a65dc60100e201b44938cbb1d361df465d879d07ca3be468b8f0c9c8b01c401180171d92405c6658f9c9487034c5218919914a1224243818900e201b487a8f21225e1dbc1ba89189a2f0cf4479441ba05201d21bac023002e160409585dd0b6907ae4528489090e06240e5807106ea106c0f581c9038a391468b823f20c539160688071002e009485c9067052a0c8c13986d50409345e06980d1018201c4012853f047e1b7c36b82732085106e038806d1d363c84792905f1d9e3c7c76480870a0e08fc7914375914a00fc2438189013a072c06980d1018201c40368061004a41cc7bb905f035e14fc87986df0dae021c2838273214a0aec8fe41eb914a00fc24484870312072c038806d00c2008c00b8d171f2a44bc0d78a470bee40d448880750f4a1ea43fe87f7037605d409581290b4e0c3c19183751282419c495813703d6106c3ca4d178ede229401f81890396034c06880c100e201b401282451a2e417c29f86df0db61b5c13986ab122e19347228f6d213a435c0d782bb0a0e45ba722c2b525e247d46cdc7a300e9345e3bb807100da246630184db8b6a136c2d94917922e1e2c48c48a5831202740e58071114a444c2458d1700e243a488b876f1e2a366c2c485b10b02180a6cdc023002e25042d389450255345e03891130b1a17ec4a648a5948e01c404e818921d23c540118017114a294c4b585ad1b35294e34e8962920b184432148a5813a0624038851d21d2445c246876f0cb721ec4b5854f920628b20c4c483090211f40e5809d01a603040388a53031241cc2a185910a16153a2bac24521a506260e5809d08fa12042418a530b22142c06980c10a9e150c78c809d08fa120424180d30182072c2858a530b22153c2a191211282246c32d81888a9f25040d785f70b56169c4b5893b145a23fc44d85750a9e152c09d85ed117a1f6232dc8a5123601c4037806d0eba1694341857d0ede196c4b588a1120a28b2529c06d1eea3e3451bc76f145f25ac3efc78b12c5196e0118017025e16c449d831b12361d742ba85470e6d136e2be865a83131dbc23e86ab047e3cb4324409d8396034c060806d004e005c0c484db013a11042c187df145e12042418ea31e5e164429e9045128128be0358027002e11042c1857f039a3f146928d9f1a2e1df23efc1890ede009c00b809d0882160c0e584db01a6030403687df145e120429f8e9f0b2228ec3c58a36945f1f7c00b8027013a01ac220858309b6072c0368d0d0b2227fc06980c100d614fc51b852b1a491f7e00b8027013a11042bd807100da196e3ac85a4813b196c04e468580da01ac0d281af1a5902760e584db0a1606240e6806f00c21f7c34285db1d1a06bc2c8809d145e120c7978ee91b3e134c795808719ca1e747804a2f8b2206bc2fb850b00de01ac0308d251a2a34a426986531a4623ec0f38870813b072c26d81890fbe1a1474685910bee142c0358a530312072c26d87df1d1a16440d7850b00de091404e8a2f09ca13747728efd1fba3c9a517c06f00c237c46f08de509a637bc0438ce4813b142c2608e8d035e09142c8806f00c2020474784d3047e027476e8ed31d224a347228a2e813b00e4040806f00c2339403a8ed10f4a0a0c3d8809c9d23018477d8ed311f64b849464e8f9db23bf2746c06b098201b46868e9f090613947518dd91d1a069474782451d293a3e036806b1a1a00e42418ea300de3a440308455047e3a3a342c7df09b6072c03686850b22291c74f46858fbe072c26d850b031201bc0368ed509061a145238e9f1dca06bc78d8df109ba3c9c1228efd1fbb021c0308ce484171194007820b24793c6e52384c1214e3b6601c806f1dca018422a8ed88d0b034c06086849dab01ac5238d248fbf072c26d850b031201b4035848108fe343469485910fbe10dc76a85f722d53b560358a53928e02040438cef09ba348a4a3c06b245a01b468681af00c21f1a3efc4db0902062423f806b1a5248b43b781cb00da34342c881af00de345428586ab0c9a08fc7418d1308ca0714006916e89c3294c2d38a3689b706240e5807109b61384790807100d634842458f251d9e1dbc0368e9b035e14040378ee100c21f7c4a3922324863c6c355864d047e4bc40e28ed49e3718fc76a890d1d911f7e038806b1a42122c7928ec90fbe3c6a791c90d1da91f7e038806d1d3601ac6908ecf035e01842ea87df1bda137478f85c72392156c3d19069251a3b523efc07100da3a6c76781af00c202043ef4edb838a083a767c06f00e23b8415a82451df1251e06980710102021c6f68a011e3d246e038806d0e621cac2d244db8396291c26d84e18b0641ba26dc60100e207346cf877d019e030401180171d92136c8f68ded1db624d41da891b02d6025c1d6892089b701ac0388d2100da3a6c0d785f7019e130426984e51bda00e48128eb307521f840ba8864831307340388027002e136c2708d9f1e46110426084e5128e3c140c48e649d2f228c41e8318831301ac0388da7202e1df40c490251fb1251e4a38f2320dd251e2708027002e3c8c22084d30396034c060806d1d2e3c1c2c885431282200c76789470b723ab2791c4e1039601c403685831e0a3a5c2c880d30182) (ReplayFast.packedGroup 6 0x1c9c2e344558182005c05685db09c10dd60388cc509c10a860608175002e02ac0bb803b019e01c4037806d00c2008c14b82a1075a05ac7f58fb71f963f8c7df8f3b07f64a34076831b0f4903de038806b008a369c07b8d5914a217dc035807100da34ec0d080ed0276482c3fa8ca7019e030400b81bb06ea05d40be81771a06352405680ab199a458a192c17d01350c6e04281c90f29062601380170bb2360207bc06b00e20c6c0c485f70b12369c0228d5906ea03dc2d68a2e81ef01ac0388ca70b620c943b785db01ee33843be437580d601c40368d3b034203b40378d7b06ea06ec3fa920b0a9a0f946d8437580e201ac0be8d03019e0304038806b0046005c0ba81771ae602aa191c17d10c90c6e18d806b00e237146d3832312d61db44b186930d3229d2192c93b00e201ac0138017126a11042108db4864701c40358a531b890aa602082a886371a2403580710a3a369c3b7865b091d07ae32181cb8e62161a0c4c06b00e2369c2c483810b6502762da85b30bbe15642c3404581a60114060854303120274038806b0396369c6d284791b55072e04e81890b2603dc3b7807100da011426d40f780e201ac07b8db51b8212146e240f7914a36f423c8dd2808b062404e81cb00e201ac0f5804501ee35640358d5700d611ec6b0831b048a354a18dc06b00da0c8c69685911a2211ec6b0876f0d0a142c4cd8375056a11543be823f06360c9448c4455856a01ac0368d2d0d0a142c030845520be19346ad8e8311f50c8e23c806b1ab903de022818900d63552022c1eb0bee062404e81cb00e201ac0d280f7194a346c6d38da50a1611e46d58601031a01141918cfe808b1ee406980c100d601840118081008a1f1416082bb0a7e368c6c484c1013605d40bc831fa252351a0c6c06b00e2369c0368d370b22142c7e840f783d6062404e81cb00e201ac1ba899b01ee348418f807100d636d43e38d03008a0694301818d0ef91f1e18d860309c3082c3be432384161df418dcdcb1abd063606980d1018201c40358061004a14fc26086df0dae135c1398dbf1b16141c15d918304fe0a046cc82371ad503de04e81891336072c0d281eb0bee2634301818d0b5a169c10580f70642164451d869d09c103de0c4809d1336263430180f70417034c06084e90a7d03de105818900d603dc685420b831a169c0e5809d0312266c4c6860303d6069406980d1018201ac012823f048a14fc36f86d709d209cc19080f70b2233f467d8cf704fa26420c6c09d0312266c4c6860300d6063468f847b24b213a407b8cee831b07ac04e8023002e04bc191818d0d12194c1bf85b11236191c52c807100de1d74341418d8312072c036806b031a16242c885b10ede350a0c6c09d0312072c0f5818d041616c40118017025e0c6c095899b131a180c28581a501a2033c01292590dbe1b5c27484d7122e09cc0cb8803238a0e7c4d883e900d601843e282b50f8d26c628581a50bee3f424cdc023002e18042ec85dd0256164a4c6c1cb013a06240f5818d06ea1df24a3c06d00d634e4493c4791a7d229623f91a88b2701ac7b38d2486eb01ac01180170e7e1cf40978c9c841701ac01180170e721dbc2d585ad1a5236f450b812b084a10842ee8a33032627fa07bc18900d6008c00b80f70ede16b41bf812f1a5103de040809d031207ac0e581a50642142c035820b1b7a08fc1228d691b2e07140218a2908a203da105c081039602740c481eb034a0c842c8850b00d601841fc804506ea08dc11f8da1056a1f1407b887504150dd60228479031a142c0d280d301a203040358061004a164c6568d291ba635c41ba877d0a7e130436f86d704e6364c15d82812305164e23c8081034a063419085910a16034c06880c100d6009412285931a32328c6ce8d6706ea07143be853f08aa1b7c36b864d04e645bc3e3c2bb1b0d164e040850b034a17dc03082b50f8d115606980c10eee180c29f86db0d550c8606980c100da01ac0308d3919e211e423d80451a7e350c29f823f048a130469784551a690636036806b0642063418f8d0c864301ac23d8d1f063f0c841da8e8e831b1644068806b004a063418f8593047e34a46858e8f1c3208dc6e583af0b4e3684138899104fe364a2c9c06b0542357c11f8d28831b16443bd86030a1606942fb80c1002e22942c991ed09b2249c190818d1d1d249e0358d23010e251a452c77900d634a46de8d710c960c8470c8dcb0b4e22944d881e51465164e49382450ef2034403580251a32365c6b38cfd06423a3c6e583af114a09c42c949278ef61de403582b5064a24644938d1e92331de4067806b004622941dd83ad076e3a3c0b58cef1a1e02048f148a59322246c2d38649131a10944cd432580d632e41d583af1d1e344c1418cee83d7062404e81cb00e201bc036806b0046005c6bd8d771a6234546bc850b035e164423c847b1afe360c30081eb064238646e5823f0252169c6af8245075e264465c8d7483d701ac0378ca101a603440608061004a1df429f823f048a130436f86d709d2358c6ba827319f2012c6738a708313034c060807100de06244528487091207ac83c8ee1211e3344848876f06ea0c943be853f047e091426084e91b2241d2192c06f00e2372c11f8d5f048a248481e8e47050641d20f5c8a5007e06240e580cf00e207ac48c8a430bee)) (q (ReplayFast.packedGroup 6 0x1e8c11f91f51eb6071421792f10e8e114432a87690f2223fc07980f111e10dd6036894708fa12047c44209813601c4270855308fa08242c6818d0136154c23e848109061384104912100de421c022806106ea15d2104c0d3018208242a1431f8bbe161a104c0450aa6244404d848308fa00ec27080ed031a01bc03085f70b260684104908906ea106420b42098bee01142a9809b090611f4076850b0b220cec4a082090fb216ac49d88bd12d617b418f854c8b2701bc030902d200240bc0d7850b0b220914672900e8aa72944270818d013601ac3ef896b0ede16ac4a085911b7611ec6ea454d8ed21d1c29083d5125513860c68a3709c113962a5857089c3489c0c6809b004e005c4a68a2f0eda16ac2d68a4b14bd136e0ba912881ef091407b449b8c021df2148c393052111560418081010a0344067806b0046009422a8cf319f60e5c13883bb02d511560418087018201ac00b818b23da13646a5426384c649f48fb444f8c02150a20bc1a101da105c90587f5037605f473b82451cb5106614e921f082f0cec73a9122853b073414e43ff8102021c7244375834203b491b82b50f4648fc90091f511ea115c2298e80863f152c3d042a18b72270a104c5a712810636104806b031a36ac04d84ff008a01b469b80ed1aaa24440d09227063e482c150813a863f01ac0368d37034201bc6bb806100461fd491181bb05820aec0ba81771b460c7c6c4418d80d601b41048d3706ea1f646aa81a1148e17dc0c68dac86eb01ac104804500da34dc0768d55034204ec2c4806b00da082469b809b12820a862c88dac853b367c06980c1002e139429e91ed03121df2104c045007601d414e82a1008a01b448887a324021e9404d8481007601bc030901b1ef641f447c81a101da04ec227845304121e52150c1cd1b3e29443d487f7008a01b42fb86010efa0a847a38f7d034a06ec0be81771c0a062c79b42a1808a24443d19201013603b4150901d067706bc18dc59102750a8602280ed0f4648043d2803b013601bc03088f511f20684227859108a61e5483f8209841222fa14ec7a32402026c23e804500da3dd407690ef202a164447a40998506026208cc119090e12248974119a226122c88b40f7846e191204dc0f7008a01c408c90170542404404d8375053a0c6c19d80711996034c060848b20660ce429e431b80e20c6a1bac0710182005c057831b86360cee1229034813701c40368f4d01da01bc801803b00c2009c00b8e3501020cec1ba87b30136130411b8ffb251a07143d287950f92105c08b90270ada110219dc0711c6a01b47a6806f200600ec0ba8faf067640841a0c1ad21c50cee01180cf02d60e0c038912920120cec14082371ff50cee03780712006072415d926d04c50a86022807100da04647a680ed00de400c80b80f7019e008c91b82b50f46491c900854d20420a840ba833b1c6a3ebc894816b20120e0c83d433b808a03dc08c8071202e0a840ba806f200648dc3d5882f056a030400b92dd01550c6e24584892066139481342a180e201b47a680ed021e01bc80192370f4648042a690210f4a1ff43e487b10076045c2b682a120660c6c81384890842106481a809b1c6a08fc7fd91e9010e244c26c9030863701c4013801708821304272809b1c690a860378071200603440608027002e009428e84870916163481a9069088211147fd84c10c4a071404d81e91c6a09ec13e84eb01564024138904d075e065208cc04501ee01c4037806d02320a840d08f5f244e48dc3d487f703810a8607b80450076489c20d428f8342147a08cc2a101ee011406780c100e201bc0368023002e05d40be81770232423c7c88e7b1fda0684055816b04f60e0c18d925f051e418c85b928d038a0aec842431b8046033c0b5838300da01c47c8806f211e138491b92bb0f464424923912920ee42da08cc04502fa05d407b8071018201bc0368017090e122c26d81191eee3d7c7048f95015609ec1228f6d09c24a4491b4119804605d4067804501ee121c24584db02da05f422a8071018201bc00b81191c8e420c05684ed00e201bc32d8cd10ef904660d0804501da05d401180f7090e122c26d817702fa00ec03880610b26399473e82451cba138491b88f325761e8c3d28341067639ac900912911ea39440428119063622fc2a9849b0c1e0ffa32dc027002e17542bf84408b27115415080f70b26030400b80ad01561b7c067802302da175403884dd19ba1df22c9c0c1002e02b405586df019e008c0b685d509de07343be44e180e2008c15a82c10576432c894909c89b705dc0ba8071018201bc0368061002e3ebc7df8fd91e763f8c7f780ad034213747f58245010e13f47ea848fa46e0ad48e5445585421dec3018a508317033c0608023002e062c6b280aa85430a840d0806d00e206947c942a181a60304150854286eb00ec95842a181ee011401d921305410ce630084e0854317dc07b8045019e01c4037806d004606ec0ba817d0542391c7d78e0902d60dd41ca83971cd60ce47284375819e05d40118071008a03dc1508faf02da17440be806d1c1203b40378e471cca00ec1ba8d9f1cde122473e876f20be08fc73c80751c7a245c1fd91e90f450dd60388cb10ef90a860bb8175019e03040118017015a176c27284d905420dd40b680c1002e02b426c85db08aa) (q (ReplayFast.packedGroup 6 0x274c35b82f710a20e423d0c7790eee05943cac5c90e6a0e923c9ca6f0d0b1a141c7476d810602147bc4713818a031c139803309711c1e32c868712291ade0438081010a204444688dd0512133c35c81e1082a181430586470d4a2452342c08701021b7452e8ee311be195644784cf084627ca143c2870f1e253a307c72f073d0a1e143854c8bf307941444287850e183c32a85f912aa1b544af45f9850e0e3c0438081084e133c44588c5113a15e42b8871b100218b40f2868b0d2e245449186d90bf119561c78777010e02040428a230db21b544c78a1d03ca0a24411888f099a1474301460f850e0e3c04380810b5a183c36a86550db21adc383852b0846133444588c50d091c1e3c589f68d6f1a6434b89f68d0b18cc0f286848cab1e2c530460f8f1629ca143c087010a1c4c1c780870102237c44784cd0a561e2c143860f13ee021c04088df111e133429584cf1ec227942d689e9084e2772307c6dd13090a1e0438081010a195435b88e111be2094447860f050d195604080850caa1c1c1434655810e0204411888f0e0a13321c7c38f0db6283c3c58a130b271aa472f438f8caa1de40418081010a282436f86d7133a297452d876d050e0b6c2c988e110aa1e2c530838107da0ef41e8838f139d1db604380851036235c389c6b7092e1b8c4ba89148cab020404286550e26283c36b8a6f13463b8c0f28fd711c11c4e36f8a0e8cab19543b687130dbe27623b6c655010202140f282891036235c77189d90dae27ba389c65513091a163c589a68cb70c141ae46558caa196c36c86d71311196e32a86990f161e3c32d86df141a28145098ee311b623144b985ad13f5196e4cf89a7132e3b8c46d88c512e616b44c746558d32020404281e50512207c40d88c511ae18cc77184250f161e3c32a86d714e6288c2d68a4e8cab27ec50285ad142517e62ba8a728a9b26ec4d5854d135a1b6c36b89b513721a6477188db118a25cc4d7878b0f1e27042d689b28a9b26ac4dd854d136a108c2fc454d810e02044d589bb0a56133444388d70daa15344dc45f9810e14ac2fc89150f1615d44e0463b8d4e3a2a307c711099915364dd854d0b27021c04287070d6d16363c789ba8a9b26ec04380850a9a26e430789150b1a1adc37189748b1b238441288db118a164c2a689b90102021414389830dba1b7c4da89ad0c121632307c5930a9a26e40438081010a1b9424b88e111b220944758713050e260c36f89ad0a5626aa2c9c54d137202040428593136a1b7436d8983135a0a1c0438081010a206c41188d7111e1adc38084cc8b271a243458697122a154c4e0454d8102021436c8983050e153440f88c50dae26b436a89b50aea2454303868b0b1b18b421189aa8aeb1a9c2a9c7511d6915363c589c089db0f544f344e187560e7a26ec7330d05127630986d50c89123e87086cc88ab09f492b44518a320b4c36386fc885733543c94419a1fe440c35790aa882f2bd42138b02872f1a64349869d19210e56240811886eb2bb43488ae686730e94146918686472e7c610811316a10c8634586990d2e314214ecc4b220e311214bc1c50582083a105c0dd198108262ad85c8839b187401a418d88021f8a0c5c0b702f20a0402187f2831319a422e40f38d8e473a078c1d71031012e02584850c5610aa069c1032499034636b861f095a1b2a04dc1cf0441026613782a680c30164055404780a6459a022c6591421009e2f1819a802f2944104818d01360114013801708fa011c030803b0c0217dc03680d301821df419c8d9f1e963e2c70381a525b60c8a030c06d039a32fa023c48308fa01b40238061034606941f28f8280c301b4067806f00463d2c7a18f531ea20a74122823f035606c46fd8f451e823ccc7a4839502d605d49014047890611f401d806d00de01840238f4b1e863d4c7a8829d048a142c6fd8f4501020ad48fe4047890611f4037806d00c2011c92c80991f163d747c68e070a1609140c58f6b1e720ad491b808323950266036806f00c20a742698e111bfe383c70582450a16021c2478e02808f00ec2fb817d0835005e013806d00d608240c6809b008a327c6968d410d0a011c24d801708aa026467840178a1601b403580c1002e0a748f6818b1a72130426c8d2b07f234f407781770b7212744418156813301b40358209004e026c0c680471a821a142858d2d0c0217dc022804102fa02646a1806b041201b40378d310136194c2858c9f031a03446978fe70f3a34d2068c06b041201b40378d310136142c0c68061046e34d415a91e4813301ac036806f1a6201841228d35056a49cc3d88099047e34ba023c06d00d63504342806f1a62367c1058320804f01b40358209031a026c013801706ea03c469f8fc3048a34d4023863b088613b436f823f19e203cc69740478412026c1ba81cd031245dc10480f101360dd40e6818900da01ac69f818d1f8601141228d3500de34c411f8d2f038a1df402382b509fe034467880f385062482068c0d1018201b40358061002e062c0578d2b09ba03bc69e8d2d07fa067c8f740d181a201b40358025010a02040418d3319e234ac14b839704e103c604d820900da063424084831f3e1dbc104809b090601b42408f9f031a25ac07882451ee103c6488820900da026c240806f1ec6120c7cf80450076063403082b5246e) (ReplayFast.packedGroup 6 0x1d342de8595115e107c2148137113a238c00a902289c30f4417f84e11a7a07448bf4d81963e1e3c5954d759aea23226bbc96121f935d645084e49323264487e4d738dc21df26b8c69912e50c2e1d7802f0615359e3cd88c11d81359617a874d11c5358e0a781949abf182435a4d5d83ca09626adc2d3235d356625385ca9aaf01c49864d03806615aa2decd030b79355624c84ca9aa710749894d4b884e294a67cc59319f1352629584ca9a8f06540cb8d4180aa04ba29ec0d70a7934f61e884e1131209ca69ac6e3145d34ce08381489a63158c4ec49f18bce2c4200bc01713e134b60ff86469a5722ac0a78cdc9a2b1dc43a985ae9a0722bc67ec89d09c933ee305842111dd32ee397877087ff0f441ff42fb8f1a32ea08ac6e30f01005617d8015022933e65358cf399422c9a535c78d14d533c63088646997332e42e04ce791fe1da2670c88d113d16f62a585bc99bb152c8a14cd9803a00cc2204bd78e8e1d0c5eb4cd58c2e07c43244cd18cb228a21adc089011e02fc066835a999b005c4994ccb88de1a02662c08b00560e92660c74f192532fe28c8a2e99771e2c5db4cb9829e17f2658c60b0dca1ad25c7c7470e8a2e3a5dec69d0d262ef2653c3ef046e0fc2502c55913b10c2e0b083a4860b0ebc5028161075e2814182815d028d0c26184830b00693296045808903310ffe1d183a1011a0ffa4d6d181097626b42d245fd8bfa324a651c759192532863c78b389387270c27b4c9f89ee03842a143ff8e5e0ffa64ec3d107dd29ae3c58b2487ff0f448d283a305a61e0a1b2c7450e8e2f6a182c30507b61d6c535836483770e7c1ff8736822f045c8ec81ba99270f443c24c91880612e255fc369157d31de39d83090c2e1cda4d0c5470e3e26842c34c6f8d0619fc622c51b08dd305639d86db13c52f1620184bc9497292c34b869d188d292e649869b18a523861d488e114952e460a285a494eb0154538c0df015529ae078839e874b0e941d082d104e5297e087893e94b7185c0f8864491a31d7439b465f8666236c468865e94b3174c2ad8a5580be016c2c343a7860a0e9a529ca2512a125ce2128973144b28944644a4f8d123a2a48dc42712352936213842518291fce2138fcc8f9316446f947a18eee1e843f985190f91292e1e8860e948f235443949f3822627cc87e49ef93de2322521c16707be4bf42e44a4185ea1d2c3cd4a3b8e862e4221dc64b0c8a10ec5204a3785ea0c4a505c3af02ca282a519c73912f928be3a787809447133c2a08950943b015c0594a1785ea0da418949cb881e272a508c6891d69283e18a89ef1075283604b84ce94171724504c7270ef9281618283cb074127fe39685c893f7015c05649f39192232c41e88a113e60c5a4fbc1fb054d27ce38f857693df22842bc45fd8e5e17f24f4c5110971279e1ed875b0f092796213918a93c3102428b84b88c1f183c3c249dda362408a4ecc7590e6d273e92e831505ea2f124cfc3b3133d270e25f851109f126f634b869918a926e62ef8439141526d61d9935a936703f409449b1a35a0e424d7c9af0f1e1e2c63849af98de1e3463b49ad81ae05124d5c031003e04ba4d0c10f0629267e17582ae933b104425f499ba36a18e24cbc5771323228446449858a320b4c4c2498d8eae1a1a4c4c2d30f0d261613c8033097d260e47f883511360c544afc71f0ae523861e888e0929b1a8c48249478ede355249ac035061624862b287369237152c74e91ab0ae124662b281411f35245e391877c92273de48da92529223115c32e48fb884a462a47cce970af123ae0eb82cf04f123863c387850eae114246bc74f0f0922960fc82ae91070bb415748658d160252414c5dd1341206e2ce90c8869f06a41a740f38a3203ca40cc06722f10e5628e839481331b6404c4815890622923d7c7790f5d20160d589e08c6b175431a47ed8d1a442a3e0c1ad10291ece03488fa864b175c3d9404180820c923c9c5db13791c4e34590368e0f0b5c85e46b78bae4412342c103100919561bd8f86817b038405e45fd87524612270c2ff09c1153636a8a6a85230b4414843ff8d8a20a21c7c2cf0f810a1e85b90b108fa363a0c0c181050e1b5452e854d071e020404380850db2268c0f282890caa208a0c0c2870a9a0e3c2608083010e02040428a6f0e2606047298e230d0a03c44d186e107fe1adc428876d13a60e7473687850eb61d644e49057067a382a0c0c7130a9a0a1c537838f09821ddc04080850f26268c37086b70fda21443b689d3030225ec38387a1230212ec25e8e510a22100c72a8e4f08f227ca0c0c083010206040c18113021e289c40085110c0629542fe85ff1d0d200625d84b90ab6100c2c347078106020407887f301b2146428b827304ea00cc0ef84bd02ca172470b8e271c421cb438347f3897612e4019840f149a09da3e4c7770f021e1c396839d0b911ee632c842a8e2715341438a6f071e13043bc87130d0a1ee406f89a30dc21adc428876d13a61f1e1e883f08f7329bc342838f09821ddc0418087240e02c4057805513461b8435b885111621db44e987b3148a170474e85470b0e289a3d9c1650b951c4e2a6828714de0e3c2608083010a1ee406384bb0972007c34287130f6602ca3dcca6f071e130404180850f2602c4057801d003e12f425c80d904e61ece3d089a30dc2)))) (q (q (ReplayFast.packedGroup 6 0x3e6e7cd8f9f8f162baa7cec0c301ae14fa7cdc5ad15d932462888c909f2f025c5504f958bb2180a7c9c16b1eeb006c7ba4f8d8062006c36b86d508853e2e17c838c9f0f0d9c64e4f8586d22aca1a5c35306960fca7c1c5d9008e03943014f7d8e1211fc5754f7b838e09f48304f779bca377c90e8de29eeb00c42214f71806600c47b84f73951e1e2c5464f71861a42027b6c1a125a204e27b5c085056609f48e64f6785660b8a6d8c1031b613d8e027812e88b7052c0a480c308b53d7e28b840926253d7674184611eb700347a8c01322dd3b9636a8ee49e4b18447924f4d8a1e1bc27a5c3b31eb13d26226824a9e8b17442e44f4381f6052279dc113127d3ce62e9900a96fb293c5be878b16f514ce27e85329e57017c1024a4f8702293a65dc37f03fe32ec19387791e553cde30d846b0d053cce34285a48bd31b5c9ad436d8bd20db2796c3d307e53cae7f9877088b30ec422c4f258d4a1912791c373237111661b984589e3f017c6ce4f1b80c64a9278bc66d22b5012e261804a9e2b1edc33d87809dfb023416780da82af14141fe845e81df03bc0cf815683bf09d413881df0d953ba60d793509dcb184c36642098ba6082276cc89b10ed3b563b78f529d471864751485b8a1a071442d4ed388fa4482768c5e123251d46308807100de1d42767c6dd03961922751c6d91f2d3a7e16991f914353a5e15c932a9d230cdc9454bb58bae2ed24c2c6c713093a3e36d8f1681330eb404c46358dae18d25f4c5d717d1368e1d58da29d1b019c7f84e8780ca48126bec1a31af913ce12f91d289e313cc3bb84f09d030ccc14b4e79856e1f0c417890090b7196442d80449ceb121c01f807699a7202c3d48075000a4bc251fca3f090245c447a80110006334a737c0831fa539b602891b685cf0bbc17380da9cd717443014e5d80ba46240954e5b8e9e1e0416c88d69ca70edc0fb83269ca332cc3c34e4d82264972724c05d0881391e8df919d24b939161f78e3587b20f5c06d492587ae1e0c1668924993b0ea464e4e31855e0ab41738278910702844414e278112023c27b4e238e5a1cbc08640dd81ba02ba710c25d0c7138668f987a49c1f19dc39b4e0b876a35b2704c54b0aed381615d842a9bff066c0cb80fd217d37ee02e812e8407158c20941f5840607d2142c25d0509241e41e89070ed1372e21a855d0b0d372684d9041050639326cec08f1b392fa60b18be899970b1c13a41bb8376332a6dfc2c704e136ee12e838a8a7b030c29e4db18366051a6d6c1d104ed368e17f83289b3f06d48e24d9d880600d26c8c51b0b49103e20784b683eb0ee40fa4d8b8b223f4a6c3cd9d21a611f486c4c698ad2175c63485c90972058c0ea4d7782be17220fac1f519f2046c1944d67880233e26acc1070e6d24863b089209a7b046c01a4d3985ee23ba67cc301060600d2672c059212d33161a28736993315846344c879ee6164486d471780ce33922b8c7170ae131fe092832c98f714ac89c4c79861a1cda638c5b923d531b62ee935a820303fc080873698d71b643be47518d461d443414c698bae171a5e1c2f705ea2f0a60ac76f21d90d3e0e4834e981f02840cb482981b602844144be98ad2172250fca1f0e6d1e561dd826f17d205942eb879497d3305430986d904de1b343688519096e100c0fd864897b717743be43cf8aa217021e6c3cd079d2efe36c85dd22ed2e0e2b384b887bb00a45c141bb8eba19fa00bc0150bba0ebc0dd873d0efa005c37043059b920c4a00bcbbf002a0ebc1e883ef06ce005c18283dc977f00542ee81bb0e7a0ebc3be8bbf0dc12f567c48d3909023e125dfc305002a16b44b583dd92520f7200bc78b002d2ed60b285cc975f1004239498b8c121aca126c25323fe09321eec98b075e0f745054bab8d1e32625d3c37707dd2e5613183268ff7109c3fd41bb860a06ea5c1c019025e3292488c6e51221290e3708f6e8377328c0dd4991932213922b5c22906c10c961be83ee861718240f282f51acd06ee4c58325002a0c2c1d78cc50bba0f441f8839f058e09cc00e8025006615ac505912b033606ec3918d729417189c4a249bfa3ae1c4a4c5c3af07be05741d047fb884a30623d0c4270f4106ee1e881bb0e7e04ba3d0c425181d0f761ee8989073d06ee0dd87828c4f14e429b80da864b00541d78cc50bba05941d083a514860c9450583dd004a1e848ca8d5901b516f64c59142802b0c1400a45959aee0c4a182c72f1925005600a873d075e0c1466085b289c31d7439b81cd8c360732214c61d04321a0a20fc4310b0d0d9644b87fa860b15641e8875903762102131c1ef03fa00d200accf9002a098c182878b19090c163c68263802a330467c8c870f1e325a00acca3002904de1598262802b0ebc1ff8165060a005409b841f06ca13842148c7b17062eac5ed8c790c12079417a83690a9638c2214c015083e1e2c6448015026e107c3c584e1176e152418283650c122f8c17a83690f3623bc31388fd062618ac3b4441f802a33045934137875e0ffc0b28015060a33046368c7116fe31a46358bd50c120d942a884e1174e079417a83691c61005618283af07fe05940a78cc102ea1e343c7813709c2005463f83af07fe05940a78b370a921824641926b115e35945f441378f1a2c1200acbaf176a27044df8bbf172a15242f3926b0c12) (ReplayFast.packedGroup 6 0x42461238de4a11308d46f0505b8e1e14d2523c27d05bd1a7e3278deb0c5611ec82d8a470d3d26a604289a8a10b06946f94d9b99a61fdc98081b91bb205d46cd83331bd241fc04280831bc6376c0819128a0ff22fc8b7907d8f46001403a507b810a021c6f18def0a2242b26cdc21522da47d40008d9a80a301448ab50798026011283bcf7d1bea41cc83ac24119dd41ce161906f89021ee2835cdeb1923134c64846eb8e06194415a83a5010a020c0058de31bb645f4978839d05a209ec407827510c21ab437543a5856a019c8b787c31fce0b840e181c91176377c13d8de30dd60a4482688130d5a0e641d25069836237ca833c1a51bb9418604384fd2585410e6f282b90e1213fc24090431bea4184832c8730f564afc82d50618c9e417e45d86eea0870ae424087b91bc21c241148ddf007a41aa81ed03d1bb941060d58df2a07b067c3428ddaa07701146f650379c261c043818df11bca0b2c47b4f0f8cb20fe428684648ccf3c3c92d46638cce198a050c3bb0142066a7d6c3272372016c0954e998ab23eb24bcce9912f13d5e2ce85990e6d380e04d82549bfb37f4140827d1c0537f66fe827f1ead3c9e2d187369aef175c6bb4a0394063c9c2638df0940713242618dee8a67280c299503180ba04c2299c4c30a6540b615f90aea053103c25b9007a0061cda53ccf5314f2401a813c73707321b42812c47d205d4086084816aa03b03948a94f479e8e093a80dc48108f236f2468c55911a132960928ca4a02b468418b4e2d843a094a652c3b90bc23292713c6db1c4d384e7098e2c9c4f177c21b8e26a023122c2448f18923f02240458191123d403e39787330cf901fe1d5807f00413f8604b84d09c43212c7104faf87660ea40104e2d949e25ba08cc6890906046248fce2d123d125624a8ea49f4338a47d0817b1d79371e3298dc69c5705ec7154111a01e0442750cfaf1d4104460888fe0a01f0f44175802089bb1cbc26e462b9bbe18ac6f550098d123b127f0c3a31e9600821d1c08d01160e8a088c08d01160ddc08883a387520e8a1d5c08d01160eac7f0486d8f6621b44024f138eae1864789443b8db610ea801c03300620c32800c6db0c853d1e00e91668397177c21b81cb1d1d3b5676a8f469fab0eec7ea4ff3894e171a7f8c08d011e1ffa04cc26f075a0264056c2ad01be02b20f9c61703e63a3a7f7c78d0f162f8a7f5c5fb034a06fa7f1c78f164d23a693788e89fbb12a43654d919b221e027ecc1c504253f5e26885410c651c7638e83129fab0b9c1f84fd3a3ae18b27e8c78b15653f2e613878b18513f163c78c429f871a645764fb5956a07945964fad88ba16927d4c2f704ba0e427ccc5df0bd13e561be8c9c8f4f1cf41dd87a69eb30ecc1ea8f589f1b0f441f64f83877a0e2a798d1f904e53c4e379867c9e2300749b14f0d8de628ba780c7570de619fa488c69312213bfe031806500d234ea77cc70f1ecd3bde3bb8779032d3bb6948928c9dcf1cf42e9877c822f03b40d081169dbb17442ee816c81bb1ddc3bd82aa809b013406e480980ae3fd21d0c05b101204a40b483a09d333b7474c817b1f513b8636d864a9dbf17842c34edd82fa3a6270bc17d02ee385a75fc6531eb93aee13d838304e110a63ae84291e6e00d275cc6c704e51ee628687b89d670b4c13c44758a2611d2755ce350f09387e70f817b02ee38ca70fce1f02fa3eb2750cea11bd93a6e74d8de09d4f08b41a54ea19d9205e47594e9b9d4e05e475f4e999c5e05dc70d4e9582fa05ec7da43eb8b060faa749c7f710593a3601788129c3b00bc0944d27805a110a68ec1010251343e8fc8270999706d41ce87e08383484c0e043eb87d6024470585ad1ee51e762dc85f087d70fac2c185a702f205f42fb879d1d72069474a479d82fa36c474a81a503423a821f5cf950b06169c0c68f8307d605d40bc817d0bee34846878db1036a34340d08d270a1616440df87f50fe2482c45b813b0bda03ac2db816c88a747e440943eb8b0605f40bc8f83012217dc1f58d0f1c3a00e40d1921a87d73e0c2d38db11f2a3e6c0c6817d07d60fbc1d483b307e605d42ec857b0f3a332c229816b02e2171c68cc4d31f39114e04085f7003600c4075844309a61f840ce81bf0fea1fc491f920b08a6239c690445380d2346422988bf057a3bb43e08e9288a7114c282850b02763e6268ccf1106763a62665c5d902ea3e541f583f307de0ea421b8ccb1f3a1f82665c0e70a2214fa3cec0e7058e332c138802f02d605c406b85c7095e14fa1f5cf8302ea3e6c7ca85d90e7a169c2bd8583031a3aac68c83eb0f3a3f0c27180d901ae14442e387e102da00bc00d80311f1a0424221839f0dba09ca68cc5a70bee3e0c7ca8f9b0b060634755817d1d1a34740d18d191a423a5601c921a9a33020474d8d271a32142c15b8e949d3701a40d1808109063cc4780850b056e4a0268ecd1d1e1a120c7894e8d8b4e36c40c68583010217dc1198e8d1e223bdc68e8f0d1d323b7c0d2850b0b221c5a746c0811d363a3475d850b1a4e3a8468b8ee69d770adc0408e9580d2068c9404e8d9d2a3b7477f85910a163a3274dcd211d363be468b8ee09d5705e40be80911d72343c70e8eb3034a142c03184831d763f141228eab231e08fc7524fc5856e09147554fc387d63efe3be84e301ce14fa7dbcf9f15d9)) (q (ReplayFast.packedGroup 6 0x3794197819d10ae48048f191631bd1050e7968cef065e377c01e80750f4648048f18142a26b45746f641439e5a377c8f68de5045e37d41158de719de00f4197819d1bba44d403a8dd90f52050c3fb8847037e0dbc902c5f723ad47b67968cef007a0cbc0ce80750f46215c90091e31dda37a28f1c1b7036a47b46ec4eed856e3bb41e0827b04fa478a796c231045a3cb28f1cde307060e3a7b6cddd01ea335c7b687d70bee21241b791d78ec616ca8e9c2291bbd362e1198de090b317642c347b58f6a37b2231c59108c521166c5819d1bd20b144228235045a08c46fa8de51bce1c0c19a885905c521166778de9058a067489a8df5046608a46f38ddf251a0cd44224d8b836a376c6f980831b1646962878235045a37d46f282b90e0617ac4ea4d8b9be6143c0da8ddb0106067406b8cef1b160ae48eb91a4a26b44d46f491e523c637dc677819d23a6377c01e80750f4648046f9813d0b1216446f692038cf2449a8f6ccd71bb544d68f18df719de37a40ce80d51bca0adc8f5832f226947ae6778de9056e474c6ef803d1dda09ec13e8de303ae1f443db82731bda19343638da91bdd478e6778de923c6379438189011056474c91f91e9a51a377a8f1ccef23ae37a48f191e5866a476a8f1cde9033a44d28edc22b1bcd476638182e2a3a7088c11283f29b17362c8e98deca3af035c06a868919de0afc16282b91bc637a46f281d7036e06d46ee8dd91bb642546f982231bbe00f403a85230f460cbc900822111ea0cec2c48ded0ce638dc6f586470c56122457251d3810639bc9718589007e38dc6f551cb80c60b0c328907ea0fb22fc83e51bf858613ec37751b9a37e19e48dc51bf8b1200cc88991b98f9237b2889c51b262543ee15f8df7056637940e390faa16b120c05d82b107fa42d43268221013600bc6ef803d00ee1e8c435845f0b12444c0db814ca16b120c1fe80bb2169427670982b101ce4b0447b85150a2237b46fb8def0c9e08b46778223213a377a8dac2231bbd46c627f803d091601dc3d688971be61c2c96951ad846a08bc1148cef1bca377c01e84fd1bda468624080770f521fdc6ee8feb1be513f601e866b0a3a146c8ad91a11bd61ab424380770f46491c43182651bc611446f78a0309fa0fec24f51a98e021c248d2cdf5045e37928d0c2d70a361bf234fcdeb07f21a7a8cec22d046a37947be8df4a32f11fc82d45ff9bba01ac8cb864d0cb2194c6fb8df50f3a37bc8ce80e31bca0ad42ff8edaa33b146404782d901b606d46ed92e908a2378a8cbc1c5042617fe2ff880aa32b37948c7c2471be90f0e0c187e710963de41e145ff9bba06843fb85ff037d461e19a81c50582083c405924322e2488c0048138a19b0cd46ee81a1230e37840e282c12199461e1de8367045a0fca8c2c2311bcd460e244917988e210046f55135a26a48528b5c2c1078d458e15b83c6a26b217c1e3512d9c26194c3288ded262237da82fcdf70e12140c32682b101b216248968dd900ca06b410b8de1059e378c82f91f6842f06b4032833d1c1a488c91e9243001e085a706c00900163832896c46b232d44ae04281c91451448638492a6a23f37dc88ac50f1be5442e0d081a320af37646acc3531bd1071e04286791bda01a43358df5018e030c06280bf038e33bc07290d51be237746f284ff0e1e0acc13e908505c1071e0e381e10cf237b43358df50c9a031c01e848300ee36a43d187a50f5637bc9238d590ffa20bc6f282b304fa09940f482df0d5a18ac38784031be2134c25c4d5981ce37c46ac84ff0a0637b433c8df69ab337740738df1018600f43268085195e442c6f690dd0b12415c15e82bf1bd237dc33886771ab2444e3e48dd89ab30d4c0a681051ab1415e031890d117e37640cf81a31bb637a41a99056a217377403180850cf237dc15f9085117d441e0e382bb25e144160739103a1ee37c287fd1db00ed43ee0738df121ee038c67780e71be2377487d8de1034200f404280c7018a32bc8818ded21fe08841978075121a1e8c15e92011bd204f41a683550b12354a881cddd01c633bc0738df10f9228fa87fc0e319de039c6f88ddd21f637840ec81db0066031c6578f57262543ee04282bb121a43de2808df2a1e705146ec50ef856609f4776509b8b12164484d491985aa32bc017810912321cdc490875d04412466018802f05aa19c4110845d12314386435920121c20cbc1a9813d1bb143863e887b71bda19343358463090637d286dc3e91bcd43663568278a1af003c97850d580d6038c06d50d3865e0d4c66b8dd8a1970cbc1c183db078637a2864c383217f05d40b550bd83460adc45f50b9890642d623092e1251d42c604282bd244542be37e82290d5a3dda855c7bb1bdd420615a82bb1bca4b2c6f1506da10241b2853c06f195e4a3403a8ddf006e073c01f8035210237aa3cec79d03ce37ca3cec06909fa021c1238de521121e746d8d08524451e7627e922102ae16240348087211237cc0d285fb0b224bb46ec88b91b621e746ed5089856a42220f3cddd0bf60694043847f1bea091c6f284ff00d2090411a8ddf1bc2071415a8a2925da115c0f350a1856a13fc03480c70a3237cc6f780871bba06942fd88bf1122428423c80471bd5428627f8531008e43aa84ec03d1b51426e0a68dd8a12f142c6f94f0f9e1e196443991d51429) (q (ReplayFast.packedGroup 6 0xaec6f48de3036a03ca025c00f1be2026c6f08067033a03546f78a0307f614c444a8893112221a443f88bf0096127c15d82b51bbe1ab46f18de503a20a341394167819237b406b80c30c5611c2067c64d019237b40ce80d7019e11c47fe84011bde37ac0438166819f026c6f082c1041a37a406791e282cf00fc78d40c9801e37c40648dd91bba13fc0d98ddb0106067404d8de100ce06dc6f482c1117e22446f985fb02ce33bc240853109824bb445c80d70be216dc2dc8def1e3627f401f8dea82cf026c6f08067001e37c40648dd909fe06cc6ed8083033a06dc6f482c12446490c91080c302ce459c197805308b637ac2c484790f9503263e480c882cf026c6f080c323fe0a5a064c00f1be213fc0648de9036a376c737809b1bc20ad46f280c91bd2003c6f88ddd09fe28fc677809b1bc208e41218ddf1bce0cdc2ff40c9801e37c46ee84ff147e33bc04d8de10582085c3298df50482377c86680c8801f07a40dd8de502ce37d40078cef0136378406182430472379c6ef8e81038a37a40db8dd9066e084c3ea862b803e459a0f4c1bb1bca003c677809b1bc20674405917110ba07a46ec82431bce1b9c19b8ddb036a45ac6f441e9813637840db8de9058206cc6ed800f19de06ec6f282391bbe0714405885d100e1ff40b38df5033a030c06a82431bce4bd48b3833304d218ac00e80370782378c75d81e88377035c06185431f3a176c04d8de1056a059c6fa800f19de035497a916723fe18ac770801d003e00dc6ef81c50faa4bc440387fd03d209ec13e8de304e61b5c27b86c70d9237dc0dd8703191d1f56326865322b237b20b3c00f19de026c6f082471bca0ad404d8de11be6211468c80830012376c0d981b51bb237a40b3833d0faa3cb2422c50b108a37b2796cde9013637840078cef04820a5e14b8dde9a33003c67782411bbe026c6f08067033a4bb43e1917123aa3cb468c8dd89e5b026c6f081b71bd209246f383331db534660078cef0482377c04d8de100ce06740b39095036a37a48c380c882cf003c677809b1bc2067409c8337019309246f3400f81363784033819d001e37d40b38de9036e06d46ee8dd91bb642546f980831a3237b442280c922e21b9c47a8de70b1209140c68de51bd60ad475cc03f23f903260078df502ce37a46f981b51a3237b44228ddb0106026c6f08067033a1ea49468ddf01924bb2422c50f0a0e37dc4228dee8193026c6f082b5019134660b38de9036a376c0418df3036e376484a800f1bea026c6f0819d0a16164419d871722e237943d4928d063521162048188905b09146f341679bba067406b80c302ce06fc2fb854282cf059c6ec81b31bb6020c6f9809b1bc20b04033819d0fe21fdc45f8cd30a1619344168dec82cf026c6f0833d0582003c6fa8ddd1a2e10bc0b3431b8476377a0b3cddf019308ec6f2400f801e026c6f0819d019237b432984831eba0b046f4831b019f477494740c982ce37bc043809b1bc237cc007819d01ae033c0648caf239637dc4229289251a01d46f58ddf006e001471b840122ba1d742cc864d0cde1cdc8b78a2906120aec6f291111bc52116043809b1bc2067406b80c30f4648fc45b88191bd206d46ed85430b7217dc2f841678812026c6f0868901ae03546578ffd0f7645d43268d191bd600fc24480770f4647d46e18de3108a46048e7856102ce31c68fc8278908b1864363867e801f035c0618df30a0e37bc00784891bd614f6269853e801f44546fb8df30a1637b400787a30a0e37bc2048077006e00fc6f587bb09a6411429e400fa3ea1f6c90080bb01363784422864d1b864bc46f181c3001e31c46ec8ddd1be623d42838589215531c60ce80d701aa06cc6ed8df30a0e37bc20486c7121709e425f8383121521166f9882d8a0e3ff46f744558912120c6f58ded0cf2457204dc19d013637941168cef1e5a37cc3d487f71bba06fc7f585f71be2050e06b80c30a85026e638819d01aa026c6f38231046608946778df51bbe018c79687ab1be620bc0a18de9056e47246f7845524ae458c6f1827b1bee075c75c414398e248040a1819d036e06d418d8dd9212a37b4422813b1bee46e4383409b833a026c41687f71bba06fc2fb8ddd01ae030c6f985fb23b1026e1b382db028642f404d8ded240e377c12a866d23d9481e0e782290e0e37d48b18df6813742f46778f2d247e018c63892010286067406a831b1bd20adc16e92070452026c6fa864d1be6142c911800d2171481e13d82b706ce0b6c638887d028603546ef825504fa378c0eb87b704e6193433586ad1be63d346fb50bd98e248040a180d5046a089c6ee8df51bbe458c6fb91e91bc6075c3e88ded00d20c6c6f4925704f609cc3638def010e141485e431b833a06dc0da8dd9212a0c6c6f94c71828606743d187f1104e3cb4677822d044e37746f28ddf037e17dc63891ed8f6e378c8f4c2b3253531c611a8df5045a37948b18df701aa193410c86790cee37b48f4890105ca3d9c6f4827b1bc606dc0da8273147237646ed8df30d5a37bc2c88c70a3d3035c061870f23b3150c6f8516385724762796cf2d1bea44d611491e89e5b050c06b80d525124a3c9468deb0906377c6f6809b0cf238dc6fb859f108a37620a1c21d1e5a33bc0a182291bea458c3d19289251e37ac2458483226a37c28b1c1430446) (ReplayFast.packedGroup 6 0x40c6ed828d06a637a40d48105020e32bc1ac8737065e020c07a86731bee0d2c6f884ff0f86217c0d480f5005e45041e08de307061b14759434b8206376c146832f06a637a40a08ded0ce637dc0118029001e145406d80e7069519ce03481a9010603d428687c310be06a407a83c68ce314348ce8cef2086120411787990c9e37d20a0c28d06a604140838caf06b21cdc0a080310ce6444c3c4428d820e04140178caf04420a346f683938ce619ec39b428d820e041401782210206376c07a828c860f128c176c38321b10a3665785ed019e0a3467740cf9bee1434034844b0106033c11a8ddd1bca37d40cf87c3057b20bc8b1428d995e17b46fb850d0c9a020c007814b0eba1cdc3328df5090641043cc40f5856203d41468df7005e0e4c15e86f304410afe6f880e519de120c94742bd860e0cbc1468df701ea0e4c65782bd1bca0acc15b8de31bd21b141a98355068e248439b8dd91bce042c7b68dda857b003c111822d045e377c6778df5078642746f8428d851a37b41c980bb0572379415e8def07fa08b41178cef1bea193c85c42bd8572379414680f507260ac401782bd044208bc78942bd81ea0afc6f186c9057237941628de9072632bc197830706a60d5439b8dd90216376c111822d1bbe33bc01e8522851b03d41c98caf051a37bc17682bd1bed0bb6018802f0e0e19e436183070ce10af601482b10046003c1468def0a2e036c15c82f11bc90a361c980b701d60a341978307057a37a41a982ed1bb21f6c6fb82bf0572378c6f291111bbe08b467787e5807a487c09c47db806219e488985651232043215ec30701ea0e4c0188caf058a0af46fb8de30cf21b14338c92122250e9e1ce8dda8613008c01480e525cd0bb61ed828d892603d41c982b10062006c0118029005e003c65782210e0e18646c6866d0cf637dc2a686d30dae1b646fa82c5057209c46f48de5061240dc47b8223045a1cdc6f88ddf19de44fc245803d0a66111c6f540f587260ac407580230052003c07a8df7058a0afc15c8de91bc6379447580f1073a0e0c1468ddb1bbe08bc176822d1bea036c677909d007a37c424591b100ee37b43d185170fb637cc4028dee838f19c409f40f587260ac4075802f038e145428d85191be237b46f98def074e088419781e701ea37642c88ee90ce345cc0ab40f5805e0e4c15883a7044232bc081810706b20d4c6f48e9f01e9079e24081e719dd0e9e37d81c787260ac40118029005e003c06d83a704f2378c1598de50dfa071c8da43a780520ac401183930062006c6578309074e1bf42f6c6711c1d0e9e018838307260ac4075802f020e15a40858dd9097e376c6f783a70c9a19e46f6886d1be50e9e11083db14360e9a1c9c2b101d600c400d80230052003c6f082c305820ad415d8df71bd237946f187fd1be220b486a8ddd19de21741c18309073a0e4c6ed85ed0672377c37e803d1be61dfc2fd87e50ad212fc6f7928d1c3220123f2c64d017632bc39b87cd0cc637b46fa84811b52281c6f784c1132917b66f98de10576378c1618df70d8e37bc35682c11bd221741ce8ddb070620b40118ddd0ffa37c405d80b701d617ec2dc88050fca221445e84a3094217b41fe90eb0b1238dc6f6485d9bc20ad46f2800f00520ac441682c11bd2008c06d82bb1bc600bc1778812905b37841618df70a3237bc6f980230ffa37c415d8de3058237a405d80b7056203ac01786f704f20e0c1ce8ddb0b7220143f288bd0be217ec6ee47fd858637dc007851521011f563bf86c50e6d1f2e45c85f483b7146436191ce83b31f2c65781d903b63d5a3e5c03308e5140e32882c325e2203c43091be805700bc00790f30c9a00ac10c8de0805711540e1802b001e0b0c2818085010e378c6f782c703a2145c6ef90d519de18ae97891f50bff1e8c94645038586140c0e1916e88ab06846ee40739bba01cc07481a1065e003c90a885f2196147c09c91710f524a3c94684550a63377c1148df48a3f06840758003212a42fc28f43c3801e08bc6fa8e130bfe0bc496040f5857a378a008c1ad247e01948588de30f4621ac0048011000603d445f82c1056e37846f2822d19de14c43db822b1bce0cbc1e18ddc8bff146c8d88dec87871ea442387a310ae06b430683c306d514c6326867911da37b214bc22f1be9083601e91b483d3146c00782cd21aa384c8c7419d9c2637d20b3c2b503420714978880b23aa22e46f9850113aa17ec4d480871bc637bc36387bb230216242db85ec81e70b3492840cf848e08b434040c99bba069494140b5845e378204dc2c100da37640d693011059012e042827d05c1003e6f980cf19de012c0078df1019237b404d8de1033a035c061850123fe459c6ef801f00a611c46f5864d090a02d47f39194819f012c0078df1019237b404d8de101ae121c2458deb1bea456c71b864d0cd216242cf8df31bee376442282c3042e39bc6f481b51bb5012e0078df121ee059c67780c91bda003c6f88ddd1be617ec06780b5013637840ce80d7018647fc8b38ddf003e014c0e28fe708de37ac8b78de50586091c6fb8df501e6012a05ac0c91bda026c6f080d7010e020c05a8def1bb610240d981b51bb237a410b81bb8b1211ba0b3cddd001e37c40ce8df30bf64a3c3d487f7037d033e32680cf02ce33ba079c0c91bda102404d8de10582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d4075803108de162409d917119a6378433c911e837706ec09d42159bd242b46f1415b8062056c23841db81ea1edc6f180851e35056e03d8dd901ea03ac27d85171be637bc0d7808710de00c42c48472827f01ec6ec80f501d600c409f84fb0a2e37cc6f781af010e48f42c48473027e37cc03d8dd909f606bc2898df101ea145c6f7808700ca1f0c45d91d50a3637dc326815b1bea19b410a8de082b71c04377413f8036056c6f8813f22ae33ba09fc03108de15942c4847100f637640758df3035e04fc8b8864d00f6376407a8caf19a637841c98679021237dc6ed850f1cdd056e6f9803108e2193423785650b1201ec6ec80f501d632bc0d78501247a020c7068ddb1bc204241c9414180ee0014107410780f647946ec4103867a083a03dc0f501d600c46578103020a041c6ed808300f605041838df705b20b4c16b8de91bc637841c3806706b2056c6f68df303b637bc402850723e1056e03d83071bee0b5c6f0815b05a6378c0e480f5059a379497886531bea0b646f490e70666379c0818ddb070e08fc7bd8dde82b701ec1838df705ae378403381031bb60b646f482d31bc60e1c0e4814101b2020c07a80eb0062201c921922b23e6488c135815b0a0a1ab41a7435980f60c1c6fb82d71bc20b4c6f181c905b237a406c81031bb6041c08280f5195e19343e68ded0b462034978430780f60c1c6f282c70592378c6f08359100e0f043268dc287830d64403807b060e37941648de1058e378c0e4903b00f60c1c6f282cb0dc60364018884126250d660818ddb00f60c1c6f282cb1bd20b1c6f18387059237840e4814101b203d40758031245647cc135815b0d5a1abc1a7c5b7097e37ba183c34f1bda0c1c6f0807b01b200c410d859f26250d3e1838de1069e33bc03181031bb601ec16a8de9059e378c1c38141010603d428687c3105e3dec8b18530869f040c6ed807b060e378416a8de9059e378c1c38f7b044e377a183cdf30a1e0c1a1a1c6591fce377c83b805180a237c2183c14100ce040c6ed808301ea488c91087c323aa003c1838ded0cb201148b68013065e11942c4814a860f01ec06c800f19b50a3601f91788283040c09ad0411bb501ee6ee81351bee44540818ddb033e0c1c1468def026a37dc03d81411bc2019c04180f501d600c401792ed0f8647ec45d89a90de2378c356890a860f0c1c6f6828d1bde19342cf8f5e860f0a346f781351bee01ec0a08de100ce040c6ed8083020e03d401886590a1a37740cf87c311761e64176c6ad0de10a3609a8df70282378403381031bb6020c07a80eb005e14241468ded0cb237740cf92ed0f8626a48fd88bb1be6378c40282ed0de10a3603d803108de04d46fb85090282378403381031bb6020c07a85891be606ac2dc87cb25d904d603d828d1bd205046f080670206376c0418107020a03d40758031005e32bc3bf87371be606ac09a8def0a0e16e497687c523f622e444288050bea0e0c2c4830704f2378c4d4864d0df90c1e35686190946444c1fe8dec826b1b0c3cc407b828237841838de3039213ec14680670206376c0418107026a03d4075807b1bda145c28d8df30b9e37bc6fb81ab0b721abc3e187c522de0d6494291d5110a1944873834f1bea19543548bb10686320203dc07b1be205046f083071bc613ec03381031bb6020c07a83c11bee14646f98def035616e497688b925790f0627d81031bb603d41e0407b860e378c27d80c7051a37a40a08de10206376c07a80290a2601ec6f68df7078337cc32c81ab13510c1e0818ddb208213ec0a08de100ce040c6ed808301ea006c97687c324461f148fd91d5244222141838df707f6145c2888ded1be2196483c80c711da0f021fdc1031bb6020c07a84fb0282378403392ed23f61f14442830701d600bc6f7835904f20e0c4028df28783459c67743599bde13ec04180f500ce1f1444286ad0a9a0d3c2dc8df2869f13ec018801b094612841fd84c1088637aa183c4fb01d600bc28d85191bda37cc6f785b9100a0ff4183428d8282378403381031bb6020c08280f501d600bc1de81a906b219cc8fd828d09f6146c28c87c51bda37cc6f788850b7220141fe83870782128a146c67323f60d640818ddb077a05046f08107020a00bc657834f0c9a1f346f685a3051a378a2d1c1a901ea03ac01881c9070e26a46e1815b0a0a201c2db8def245612fc356826a851b1bcc146434f86b2040c6ed808301ea06a40a08de100ce00c408281070f121f14442867323f60ef4075802f195e37cc1a78def0b7220141c38de3051a1b14356873709460ff46f685a322250d3e6ed834f0f3312fc25c85d50b910d3e03386ad0d8e0d3c6f14789995e37cc28585071bda37bc0edd11303b63c9a339c031020a041c1ac81031bb606a404180f50282378403392ed1be632bc2858ded0f9a11721e0c6ad051a378a1accdf70206376c0d481411bc2019c04180f507824454911922106b216242cf8ded0cb23d4423243598206376c04180f5035205046f08067222a1f0c45d80311be60d6432c84731bd90d6607a8f4d0d5a0d621e0c00f07821d743af814a86b3040c6ed81a9077a05046f0810501ea00bc1ac43c18c9a37dc0818ddb03520ef40a08de1020e041407a802f195e1cdc30c8359851a378c1a5d11513510a3613c8a1904e505060a08ded00d2) (ReplayFast.packedGroup 6 0x1cc6f082bf1bc6076c84282b503a237ac01f8cc700e9074615a832f085e377c0e880630046017c6ce80351bde10040438ded0a0a47343e1827b10be432c13841db9bca379c6ee8cef1bc2076c6ec82ed8046003c0a242bf82b637946f38df5034e37740728cef0a2a01cc6f081db1bb20ad403181ba83b70cdc47941bb810a008c00781451be60cbc42281a5248901ce6f28ddd018a19ac11486fd1bbe1ab49468f770f461edc42b832f221601cc7769056834f379c28a85430a7e37940078df31bba21140d281bb1bc2019c0d3864d03b605a416c82d31bd2378c1998f81216105a637e816901b5076e035806d19de3a446ec41bb801e01bc16b866b1dfa42ba0d3c00f00ce0ad48958d9b1bc633bc04682d300d6036a0adcdf50a2a003c65780e7034e1934123866b0cd233bc6f08ded00c614fc2278df31bba21140d28ce91bd6134c7df8def02b6021c6ec907f00da42020d3c00f1bea1454073822f1bc232cc657853f0a861b5c24d8df31bba06941238cef02b6376403680f302d33fc43c985ad0d55056e87183e71bd104fe011800f04cd04368e28dda820f003c0378efd1bc61e8c43e8e1301b64b0416b8de51bee1c0c284902c81e7039c07940f5a1c63782075c2d705b2378468b8de88047041c6f69097004501ee0e48cd0804737cc0118ddb027e01ec197802f021a378416a8221195e042c08485ed12e901ee0868de1027e0b5403d8dd9035e041c6f685910046376c085810901ea03ac0178caf1dd21f6443a923d010a021c0068de31bde11941ce864d11d6088436483550e6d04fe6f4813f020e37b4075807b1bb2056c77487d910ea482c0868de1035e16440118ddb0212019407a802f247a42c40068de308ca0b3c32682210eb60d7a09fc15b020e37b4075807b1bb23ba43ec8875021a37840d7859101ea04fc22f800d2479056e0868de100f637640d781071bda164407a832f066a379c1188225027e33bc6ef803d00ee1eb40ed8f1b10ea1934829413f846608c46fa848319dd04ee32c80ce821b01ec6ec81af020e37b42c880231bb603d4018802f019e19646fb810d010a021c6f18def05a61464363827902d212fa086c07b1bb203d40d781071bda1644075886e819f3a0c7ad8464804704346fb807b1bb2069c04181071bda019407a80cf0f8a21d401185190a2a37bc6f98df107fa16440f3845e804701ec6ec81a701ea020c03280cf0f8a22f40118de102760cdc6f3833d1bd237cc0838ded00f637642c8810d1bee069c0188caf0bea17cc2db85b91bde12fc25b86bd07ca37743be85fb09aa37c209dc1071bda425c03d8dd9034e020c0838ded01ea03ac3e4923c821b041c6f6850d0046378403d8dd9034e020c03280f50f8647540868de50686011483e8cee821b01ec6ec80231bc2043419b8de7020e37b428681a701ea020c03287c323aa196411b8a151bbd04360838ded0a1a01ec6ec81a701ea020c0118de10cb245b2011c0cf00f637640d38083020e37b407a813b1bee008c16782d51bc637a40dd83351bce08cc1188df519de193c94e4023810601ec6ec81a701ea019401180cf25da45c40838ded01d600bc086413b810601ec6ec81a701ea019401180cf25da45c40838ded01d600bc16b810d84420cbc09f40cf820e425c6f64023829e01ec6ec81a70106041c6f6806501ea008c6fb810d019e14341148cef117e17fc6ef402382b637c409d82d500f637640d38083020e37b403280f5004600a4007866b0a2a37d406d82bf0f46425c45f415b8c9a01ec6ec81a70106041c6f6806501ea13fc33887c51bee21d43358df508fe118c6f9413b80f637643268de9027637d43358df702b601940838ded0a1a069c07a80830f8622ec0dd8de3060e0e0c17688ea860f01ec6ec8083034e03d403283c8837701ec6ec8083034e03d403287c310be45020adc07b1bb20cd41198de6827737a40a781071bda01ec6ec80230052003c344810d05ae04ec27d84ff01b637c415f80e701ca1e8c6f2920119ae0cbc8f5413b80f6041c3268dd9034e020c6f6806501ea03ac9769171027604fe7748df2827701ec6ec81a70106041c6f680f5066a379c118929d19dd0436711900f0cfa1cc4086410780f6376403280f5195e04fc0ad864d027606ec6f086790cda37dc6fa83071bb6020c0d387c311760c246f481071bca1c0c377430980f63764032813b195e056c0dd8de1060e376c0d380f5010619b46fa86791bee1934007903706110d3e2898df086131bbc43087c4860f04240858392837701ec6ec845500f6376409f833d1bd20cdc6f381bb07d237920ddc07b1bb20c1c677815b0c9a03d407580310612146c669917103750c2607a813b02b6193403d8dd9027e0cf46f48df7061237dc01887091be211dc3f14309874a0b8c0058d0910550c1e09f807b1bb20d3c03d8dd91bba068409d815b027e0cbc03280f5001e0c1c1848df106b2378433c8227045a37dc6ef8de52352012c78a8de286b3056c09d807b1bb237740d0864d027e32bc19b8de7048608f41248de51bbe37d47f386eb010637dc6ed86750cde1e7a183c64d0596086c1688de51bc244ac6f1413b827633bc09f807b1bb20c1c1a7cde9067a0cd48c28de0860f04ec67784fb004600a4007830701b60b6488f430781ca440a09dc0b909f6056c326807b1bb2)) (q (ReplayFast.packedGroup 6 0x144677800f01b213ec0338ded11ee145c6f88df31bde1c0424590610a0606ac0d881c91bb637a46f1839d222207146ef4067890610aa032ce1300a233bc00780f3059a37c406d84fb0a3614646f68def1be64abc0438873244247546d4803d1bbe088c6f088191b8637a46f186f722220a441ce83990671014e0a38dd880a301446f282391bbe08b46f081c501c6014c6fa8e131bba01ac011800f00ca435427d8067016e1ff416182c11be237dc6f481e9068a44b46f68def1be611fc1fe85fb08c221c443988b923aa084c197909b0be5019e0298df51c26003c0288de500ca435427d822d1bc2377403580671bee03cc0f48df11bda37cc23f8653034a3d72033c0531bea384c00780511bca019486a84fb045a378403382391bbe37743288a15248636c46fa8de10ca21b8c04389151bde145c340406580a237941168de100a637d46ee82b1059a0b2c1638df71bd2378c32881a3069501460298df51c2601ac00780651be203940b3851301b60ac40288df70462089c6f080670ca20d1c8b18df3105620bc28792431cfe1f0a118c0531bea01446fb8e1300d601946f880e5001e059c28980db05b6377c1ac8de104620b541f9435980a637d438182b10ca20714978917d248609f44158de312020b446f4405180a637d4709806b00ca37c4072800f02ce144c06d82db00460b5c16982d91bc2378c6f480511bbe3ddc7bd84f304930cbc0e8c33d21e5070e0e8816a82cf01946f880e500a637d47098ddd00d6003c6f68167038637dc28a80db05ae0b4c16c8de11bc637a404281c90346425c51441c39bda01946f880531bea1c0c02892f50d3d0146032805082cf03940298df51c2601ac00786530c9e37846fb82d724a104de28a854280cb37740328de1026e37640d081c302ce37b20e1c0531bea1c3c6ee81c3037e1fd43fc920b105e3d9c48082e522c6378c6f4827b1bee075c3e8904d21a6376a0b3cddd026e37640d080531bea050423f84ff037e0d9482d413780ca37840298df50e1e008c00781c3028a0d4c6f48901026e20c46f6889709fe465a032c0531bea008c00780651bb2070c0b392c51bd9059e15a84ff08fe194c82d88952442490c2924065856a014c6fa8ddd034201946f684ff08fe3afa032cddd03420ad403380531bea1c3c03290f70bd61f0a032c0871bde145c2048ddd00a637d4709806b004632bc3dd8ffd22ea16643268e6d1bbe059c4ba40539bba014c6ec806503420d646f88247046a09041248de51bc2377c6f39089066e3b6c405924323aa45c43fb882b027206fc17180090a4e1f0a1acd0910d1201cc6fb80531bb237740728df30a1e09046ef81a100ca01ac0079089046a09246f08de7066e3b6c8c392431bd241ec91140538d12081c2c480531be209040398ddf1bee167c97a8ded046a37ac7878de0868f42146ee40539bba421402943458a320b3486a42078046003c0a34053a122014c0f3cded026f008c00792c480a737743ce8def004604dc6f5806b00a6367427f8069001e32bc12081471bbe16842cd8f6b23f2378a0e1cddd028317ec6f9413789fe4224011800f08f20fe41208147028a377c2c4832f08be21cc8ea8edb1d4e3782022cded1bc205046ef81c5026e37dc022924310563a5a0a0c2b500d213ec011800f20ee37dc28c8def1be6021c1fe81e720ce3d743e188bf2446194c8ea87a3244237d422f909b065e050483a4137856a14646f78df303ce021c27d90a119de00f48338f1a809737dc28c8def1be6079c1fe8087038601a427d8023001e081c0e781d71bbe378c159827d20ce012c3e19223026e1c3c93e922104ca117c23086b12136163c2c585911b9e37641c28d5886873794387851b0a2e37dc6f78343039e075c6ef90c11bc50d0e28b8def010e37cc28d8df700460884199830919de46947538dd88613122c1844333835e06c482b430980c6021c15c84fb22423c6c8758037080207520cecdf3195e088c6ef803d033a146c28b8df71bde08bc6fa848b0e0201dc29987a31bd6480420084730b12167c2cc859d1bb2470c0d78221065e04f20cec1db045e06720edc00f034e4b020e8c383146106ee6f283f32216008c1a9834706aa0d340dd8dd903a2429c10e895a83a30cbc00787a30796480428f81388377379c885832f00460d4c1aa834d1bb24854417884906de06ec6f1891f214e1e8c3d492010fee335c0dc84db1bb506ee7b391e90d2214c20d3c2231bbe00f46ee80e71be208bc1e180751bea37dc3d6848b2352225c4848df282d30cbc0a2415b8c261922039cdf502b6379403981690466378411f80e519de377c01e82b5018a377428a8023001e32bc3b781a7057e37b40dd81db0c9a01dc37e86ab0f461ab4309924703a209946ec8de3121a0c1e22880871bdd0afe334915b03121bf4355840d0daa19220edc76f056a008c0078caf0376193422b86fd0d56184c0e88dd9121a4a34004924883a3051c0a2859b0b4233120ddc1c5056a18aa0d3c8451be505a60398df51b1637d40ad8de500e6092411f8cef1bbe00f415a8ddd0a2a008c2a185f71be621140d281691bb2345c486841b1bd2021404181751bc644a46ed41698a2a150c29f80670046003c657806d028a051c0dd83450b36378c33182d302d101ce0ad8de51bea14540d380bf018203140728ddd19de) (q (ReplayFast.packedGroup 6 0x37cc28085071be237bc90780eb1bb901160f38007868e008c007804504ce001a025c6590095001e84b80071be200940158de1056a033c09d804b8ca601cc6fb4045800e37c4012802b1bc20ad40288cef008a19340258df700e6425c033404b804a00ac6f08dd9056a14343e4813a808b00940158de1056a01446778063008a37dc32c850d122a41fa022c0071be200940158de100a233bc0398653122a243c6f94007889600940158de1056a0144677800f20e6011424084ff1bee10ac32680071bc6023416980db00da376422a83070095001e0158de100a233bc01290731bee112c02280071bd20b6402984551bb20efc045813480a700ac6f0808509fe01446778481004a0ad4025c063117e1e8c9474007805637840e4808509fe01446778481004a0ad40318023001e001c91187bf24861624107833d00a5001e27f805119de1204012802b1bc20ad4011800f035a3764025820f101e47d43d18077000e051c2c48362809706b46ec832f207900ae01282db00a233bc01582d71bee01946f8804b208637b2025c0651be200ac1678de305620364012805119de01ac78b8deb007e121c025406b805600940328df1059e378c158805119de37d4245806b0436377c7fe80b480d700f413e929100ed019601582cf1bc60b5c6fb802500a233bc0328df50e06032c6ef87d300d61ab4357882b1bde48fc64892891bd5032e012802b00ca37d405a805119de0b5c6fb821b1ffa37b48b18483105e419205ac1cf00a233bc01582cf1bc60b5c6fb80d9019601bc0118def0d5e041c9448deb00be00d420084071bda1b4c241864f04363132032c02b059e378c16b8df7004a01946f6866d1ffa02d46f7406580560b3c6f1808505aa37a416b8df7056200940288cef00c61434032813f1bde324420184d30d5a3b94221906900be1f0c6ef927d04c904fe01582cf1bc60b5c6fb8025016b0b6c35782291eed019601582cf1bc60ac4012805119de37ac01f847d00970144677822900ee377c3d5827d250d00ae037800f005637c49078def00ca012c6f64065805637c4037800f0a26036c0168e131bea19b40c7404b9be600ac6f8802500a233bc011800f0096120c6fa80731bee019415c805119de018c73887a32269012e2828087005637c4037802500a233bc0258df500e637dc15c90671e3600f48e94065866606bc879404b804a0144677800f1c26036c28a8df7057a4192015c06f004a0b6c0288cef00c6003c0328df51c261c3c24580db09f600ac1a18ded1efa37dc0258519044237cc6f7832f0666021c05a8dd906a639e46f440b58b22071c0ab800310ea1eb40b3402b80a233bc6fa80250046003c05a8ded0cf2145c2368df71be637bc10e8219029a00ac18440b58c9a014467780250e1e3df46fb85190dea37bc9578873105e3be41728de304f603c2032c0651bda009416d805119de410c8d68df680d70acc5234065804a01446778023001e19b46f9850100ca37dc0ec82b904420cbc1998ffd1bde021c90b81aa80cb00940288cef045213f46ef402b835e3762012cde5004a01c4032802b1bea003c11d822f1bbe378403587a323ea441c50a8de31bee146c963406b80a24a346774025805637d405a802500d637b40288cef027e37bc29e8deb08fa37b40158df500d6009409f8def0a7a37ac1fc80731bee216c18d413f810e00ac01280731bee0b0c6f6850d00ca008c0078df31bba06948b680cf065e426a012cded00ca37c40128def00a233bc95788750f5a026e240928e804b37c4035800f011e4b046f08ded00ca00ac6fa805119de04fc6fb82cd01b600940ce8de30d8e09e41e8809b1bd1067627f805119de1204702413f858604fa035cded00ca00ac035413f80a241bc677406b9bea0144677823b045e377c6f0803d00d637dc50a880f23ea21d43d181671be214446f98def0f66479c09f8dd882cf120403b406b80a233bc01e8023001e01cc6f88df321ba120484d832f00d503262cf8dd880cb00ac0328de10c9a003c174819d1be206c46f6816700a233bc03184fb0a2e146c6f98def1bee021c16180c8836300ac0328de105d206746f8805119de37d411d8ddf007a46820d5d2c51bb1059e038816701b50676326800f00e637dc32c8ded0a2623dc0b3c02d08e1019614b802b80a233bc0078e13005619340328de100de076c1118ddf02ce37b43278df701e606aa0b3c2c900a233bc0ce834e80cb00ac709800f0ca2194c6fb8ded059a355a015c02b12b20144677802b00e237b4241806f1bc201b434484dd00ca0cbc3af8361046e377c035cfd9007a43fa032c02b00de37840368dd900ca379c19b892a80cb00ac1f4805119de01bc6f0806d1bb20d046f4402b80ca37dc709800f0056378403592c701b6378c16580851b8637a49219115103237ca015c16700ca37dc709800f258200ac6f682230362377a015c4fb0592384c011800f11ee11a42368df1038a00dc0ea821f005507160288cef0592384c00788f71be2122c38080770f561eb446a88970d42481429a41679c260144677800f02ce37840ed82c90446377c0d88ded11ee06746f841b180a233bc01e8da91bde14440d5d1b11be1059e0328df700a233bc00782c300d64b1c6f18dc323ea1e8c0b38ded0a1a019a0b3c05119de460c0288cef051a01da035c2c31c26) (ReplayFast.packedGroup 6 0x3043fe8df100a233bc6ee80b7000a377c94687a90fee37cc2fd81be800b000415a82371bc9000e00082b71bd20acc6f182b91bee0ad46f080bb016e001c06380bf00a233bc0118caf0cf21f441a683551aa6162485390e10f4500060008051001237bc6ee90971bda00346ec8cef000a378400187a3240247d43dd8ffd0b12193486b88f48013141c6f940039bba00146f0800d1bb201446778009000e03a400090971bda01d400580031bd645740c6864d0b12334c8b888f4800b001400090971bda004c6ef81cf0e0e447a009c05119de00246f2928d002643bc6f140138f5620bc3d1887d001237940028001212e37b43db87d10c9a19b46fb8df50e060b7c13d80f10d5a1ba2004c001220a001a002c001017200346ec805119de0cbc00291df1bc1001619790971bda02e40068dd900a233bc0028ddf251a1e8c900813d0b1244549018df6800b088c1128ddd00a206ec6774001801a376422a800900023784002800d1bb20144677806323fa00dc001803f007a3a1c6f58ddf065e00aa002c0070046003c04280870106378c6f78ddb03ae0e74894904d238a170c0504001801a37640098de500021ea43d587f7105e377417181a1042100060288cef00ea0d1c00080131bca00346ec8007018e01446778063117e488c8fe87170f46490c0028589251e4bc422b87b4802700240068dd900a233bc6ee81a12602436a004c05119de00346ec8de9035a03d4009800d1bb237a40d6805119de018c00488bf0f46002c6f58025006e00f46ef802b839e001c06280c1017e014467780230442193401a8d9d080237bc1148ded229237d2012c00d1bb237a40d6805119de018c00491fc80170144677803f005500266f4800d1bb20004004800b004a377c01587a3240247d40818de1044a1f046f3402b80a201d467740259bd237740288cef0106376c000800d1bb206b4011800f0c1a4a340ba87a302d6215c1c183c4802700346ec8de9035a001c060805119de008c19780131bc2009404280870012378c6f781d7005637ac78f87e51bbd00ae012800900020cbc0068dd9035a001c0288cef005637940738df1090e483403b402b804a020c6ed8009065e00346ec81ad00a233bc011800f1bba04e493487d702ea217c0e14025865e00346ec81ad00a233bc03188bf24461fc49058025001a37640d6800700a233bc0318023001e37c40738ddd1bca335c6be8ddb219206e2012c051000e1474074802b000d004e0068dd91bd206b402890e319dd003617680251bc2011400682c107b637a2006c0251bc2004c8fa82ed065e439c6f1800d008a081c3b0804b1bba01446778063085e083c6ef800b046e22fc32d819f074d012e0039105001901160128de1002647d4176832f21ce378c45b8007001a37740738df1040e16240288cef2222377c2179105016e37cc2fd85f2805701440d38cee804b001c0288cef034e0032009c7a3000e00340738df1040e0144677859f013637b2006c207004a003402287a323ea21ac6f2802b1bc20ad410385890046003c6f9850b08be004c0b4820e801b01143d18de50056378415a82070b12014467784811be2012c0068df2808b37940158de1040e16246f982b50a16419c0288cef00c6033c0258df109020112015c207000e02fc0288cef0046003c0a2876106a200ac3d190a6808b1efc00081668057379442b800f004605141a98de9056e0cbc6f98333078d0036285886b00a233bc0318465001a419c45f4007800e011403240258b3e37b2003c0671be2014c0038ded00e200940158de1056a01446778023001e01ac6f1806d1bd600fc2438e751e361e8c043800b23ea37bc1078517065e42b40e88de880db001c6f6840100d6378c04680671be2001c6f68071004a003c0368471215a036c2378de905a6417a036c0671be2014c0038ded004a00ac6f0851b0a2e37dc6f78709010e02d4239864d00da0e946f440b5804a00ac6f082b500a233bc0318053000e37b428b8def010e1f1443080671be2146c6fb870905c209ec06c806b1bc632bc37686ad0b321674798406b80ce37c402980071bda00940158de1056a01446778063010a26a48fb92230c9a22ec91f8e751bd610047fe845d1bde37dc35787090dd9019e02980071bda01c4012802b1bc20ad40288cef00c6003c289806700e6384c06d82d31bc602140359223135248fc326928922ba37aa035c067000e37b40388513001e01cc70980db05b201aa033c0071bda014467780c90c9a45746f5803f00ce4ac44404067800e37b428980c90c9a11c41fb80671bde37dc0078071016a01ac8568de30d5e014c96d849e8193019c6f78df7000e37b4289800f00e202d403590ad1bc61abc0158de10392014c01282b50046370c403922b10fe09ac1c1853f098212842db8153021902d60338def010e001c6f6851300a601c4012802b1bc20ad400780b5135201b410a40b5804a00ac6f082b500ce37bc043805119de018c02980071bda19348ae8eb91bd501b602980250056378415a8023001e09248b6406ba0d237a2033c0071bda3ff4326802b000e37b401280671bd2014c6f082b50f76162410b80c880cf001c6f684090a26014c03880250056378400790ad1bc61f8c7fe864d2256167c032c4551bb1014e0228dd9000e37b4038802500a233bc00791151bee)))) (q (q (ReplayFast.packedGroup 6 0x1aac6758cc919da338c2dc8c310f42307226ac0b304b6015c0ad44c583ca2192251c5d5095e004466585ca894330a43fd8c4a892b1744398872b0b8e1b0c3c0446d954607945724469989e2394609446580de1f3a231c6f31d4511860378b9488bf1be43c1445d99261cb42e8845591c2171a228c5b10eb2402c342892c889f1bcc4ba444b80de048469e413982723402220c47d210d10e63058910885f0a7c0cd442b8dae107e2ed8f6e88370ed41fa440d8e7a17643be406f94a21f7c4b585ab128216b4499896312761524206875100de254c6b8895c881b33341b385ad12763a2c344893312b208343548952841b1094303820c8813025c14543ff8ba63f021fdc6dd0f4d0fe61dd80a90dbe0aba1f3c12507723b7c1edc735065101c608791b280df01c403786190de626321e5c6070d1618b2012c8c11196212c412883d00490f263c68c40872b108c7eb42bd857a374c769912e85a71b2c36882d31a1d0af61ca82bd1b8907ae36d84370bbe07aa1e3c73b18ee24d21e1c3c3092905de0bb817b02f23b320bbc00102ee38e21e2ca4b192a26f464d43c39f4205f40bb8e14878339a40be901e877f209414243b7812e00021d3c27d1c750e9622284410db6468a1cfcba305c31e2c5d041d583aa044c170439d8f1a32121ccc8c70a9d0e5e89f8586870f0ecc1fa4385884635221a8c4571d4103be0778e1906a10dde0da839b204109fe8238e4104fe413a1b9d2750ed10dbe3468a5286cb1cf49a3436387a20ea41cf41af834a06bc7a9435f951a044c55943598ba2172a1a9c1b7028906460c8819b0bae367a1a8c03b00e90d3e1db81f706590d36073854286970f44005434787aa0dcc1f743458e5e1ccc33f4343a3163b6424643418a3a39aa19ec41513410ce692091b2866722748d9432f920e4972192c6f31b190c6e00c8d268613022415241f984160a92014c029025107b60f681f9006906fe16e8e93037d0c1e8c49030860b2c14547811315690bb6810919f02d50aa607682a885cb08bc47582a485c726542e342e1a4820c5a16fc56120161d643c289d9036a408216ac92d059f210c80542c98ac211dc79c875904ca210c2d2892d0de62782160c72f0e521cd4638413b82761732109c88910ed071e30c81c6834f069c10942bd88fe406a15bc73d11a108de0178236856b0ed444140178c4a005a158c5051fbd0a7607381368173176c05c42978bbe107a148c5d11fe50a361bb8f5885071864780426b8eba3cda077c17701dd099e2ed8fb884cb174c4db41b38daa36ca0b9c1b302e509263548cba846f006c634423187ae2622116c3a907fd087e200840b0b0d087602d91b6842f0f9c3be42159f8e43d20edc6070d1a076a109c0150dbe278a108c72d1925083e1da816683b7076c8c5420d83b623ea103c10f1ac507a63088e8e83cf1b7c4e841db9f4a227a0ecc6070d1e19720ebc6dd07660bac4fb41d5822615e20e8c62f12c206ea0e7c08100c6424a0e4c8171d55071e3798d8d0da61b641c7410d821a37f470041c5a00610720e1c05d0b06462409741bb85ee0c5a0dcc6a91d8906c612581ad85aa08820d5c4990b7a1aca032c3d500c9069e36b89e282b71b540ad41a187523e320cec2f911e1063e2b08a6682d3079446188350e3a18ba0b3c2f107e9055e30387490e41054e17b8304829b0ec419241418eae04fe37d8780812b1a3404a413d80e2359a09dc5c702e104e66dc84c51b6d04d61dc8c6c821b02446fe8f5505063d92083c09104fe3722081c41d08dd03d600e802f025503c63538ec481d7044c47c40d18eae1e12067c19700aa0652065c05b00ae0662064c25d1961030635a8a57071502fe36c89b4816f1b4415685191401000e0018397016e1a6c34a8c8e816f0e5c05b8c9681731c8c85440b78c4a0e5c5d540b5806609c413b82d301a102864f6864681371b6413783ad055901ce323864b0e661de4195406d884e18b2035c439063d019e1dd819480cb0ec417e845906e649541f640538062007c094400980123984721827d1cad014639d8e6280970ed41f740458c32184c355402b8dbe14fa012c2f703ca3ea412e85f902f60c5a011c6dd0c91004e34d8632802312bc273400f81c202aa006c6dd03f63c92005c3b507e1002600490a305024142004c28304fe4122003c4d91fea007c4f4400587623c8a001c29d0fda0c8462b4001801a376400080051bc200240018de9056e0cd48ed8de48007001c1788009065e00146f0805119de000405d80071bca03a415c82b3000637dc6f18ded00e61edc85a86890c9a19dc6f78ce9147241aa004c0051bc200346ec805119de00040038023001e002c6f280e905720acc15b80031bee378c6f48ded00e6075c241928f00121e8c9308dda801700146f08001001a3764003800b1bc643ec8da400b801637a40028de1001a37640288cef000e008c00781d70012376c10685228017001c0738df1000a37840068dd900a233bc00080bb016e0b141068df700ea1e8c008900480130e74894904d238a175c050400580a233bc6ee8001016e001c0608023056a1ff416082bb1bca37c46f48de3000a376c1ce9129222205d46ef81411e5100160068dd9000a379c19b8001000e03043fe8df1056a37940288cef0dce148c8b8803d0f52377c947823b091637d2002c001000e) (ReplayFast.packedGroup 6 0x15d4619407186fa0ec43a7806507de0ef403883470a96176c2d585e9156e0be456f8a7f15d21d340a8860911c6213c7c540718a960df41d8874f00ca00841f783bd1d161a242f185e901f216bc0cc82f90f1e2dcc61f825d14a60e2c20a884f0196227403841998f1e2f3207cc37d07620ab41f740cb80de03e42f183b107de0f6479e832d0e660c04181908d019600d48e081991c6a137c86f8202870f1e3c61d436f9f6e042c39c86df076645141a3c78f15c50cce3c78bf282e705cc760432387aa2e9a179c37b07621042156c06f07ae0f6450542338ed20dcc47f86291f9906ae36f80a9055905ce1df88ca82ab0ec41a3413189321122085cadb021604c45728155183a30dc3d08c350f1e30bc2ba8c37186616ac3458c2b0a92294a0aacae5021604c40aa82330c120bcc4ef8c270f1e307c1918173169605440d585510b56306a0d5c1ab22861b8c45a91af09da21541de8f8b17910c8e61384991846125c2d588db183615443a488e305f224c45e442f38932109c272889f11ba34d44c5423395ca042c0988c25149a15d4119417380de05043a783b518da1b8449281728467314c1998c4c83b71bf428a894482ab15d41c3413189fe3f2c08581310eae055426c8427046630dc6298c570a9618240ed8765132223bc0f082f305ee45fc5d041db8932109c0ed423389f601bc085843f0262136421382331c260f1424c814109761c2c38686ff2232434488e8f9d01e508ce21382330932254422487050b7508ce3c58c5483b7045422441739052030c755415597f22fd45f88bfb17fa152c34b8d4a826313642138155186e314c62b8c4f0a960dba085c13103b63c343a7873902e628bc46b86f71b3e06d40188109021605bc2388737076a169435d8c6d0b5d076e22784ff1f96000c26c8155084e30dc2938c4e82ab150c21383cb1aea13ea098c3231e1a2b6c0ed873106460dfc09887770da2023436586f7046504c6191838703b60dfc39381550262307461080bf145e2dbc37c86bf221e09c43be8f6f003a0ed45cd80b3082e2d2a098c32303b6151c098842709b614cc6198a250795136e09883230a6630da098c1db06460dfc0aa8727017e04c45174453805e340a098c6f90d7e09c400e802f02610e1e5fa838717d90c8e2278322881f13745fd41c79e260a0c8af81c6864713fc7e581db00061aac21f84d9084e0dfc19184db186d0dfe3968817081d077637b847683b707742ba81dd03b60dfc4ed845286ff07740ed837f13be114e292823286ff0774572842708a630dc627854b0c0e139444f8899118e3ef43448e8b1d8a0dfc5e78a411741114e0ee8ae5084e114c29a8c3288d31e3c617445383ba14cc572441185d60fd21c3c42717e214345fd423380de1dec1c0851683bb076c3ba877703ba1d5c30c86f3064a1cdc3c186cd22be403c229898d046608bc1c341dd89fe076c7e586ab000610fc26c84271fd213f420881dd0a7910465fd8c5702a22d543c685dd18810c8e28184fa83bb05443c7878b188617745ab41db83ba076c39c874f197e12dc208873705e615d41918beb182e30346088c130d16181c05f8b6d08d21af451744698efa3dbc1da8b99169207460f2811303a10c8e65f84b70822007c019874f0e72023c1918c1d17da02fc23486bd09da40a41be85228a031e3c60f446996de30843be83b51ede2d2c0598b9b040a105e04b815112710c8e2498323186230dc61987a10796232444784cf012202fc5b8809724322d32191c4930a96105c191842708d2313c30388ef09ca1d2c44f8bcf118e40247de4469884e246c2728151113e231c44683cb08d2132c5a98c3d0a3a2512191ccbf096e104400f80310e9e1ce405f81310d7a14c4276902882632dd43be8f6f076a2d44191813101660eda20bcbf50a7a2fea0edc4ff089e076a1c4ccfd1115076e0ee915f09fa3f2c0ed86ab000610fc2a5850117f6315c6278c49082e1d0c3038fe921660e247e945018a96076c3558003087e13642138fe9222e42cc29e838902a214042a1c78b18a1140667186071fa6140432b877d0d7a449229ec4270a1b2fdc199cd750795076e36386c90d823f2c3558003087e152c1998c57189e312420b81db0c0e1d0c6718c2d1fa60bcc4ec43338d56000c21f84d9084e338c7f49117224a0ccc1c7908b0cb22fdc0a885010ef90cce2138ce322ed07760ee850d15b605560aa80bf066630c460e8c3718661e8429ac3cb11921e3c4508c2f0b56462c615433382aa0ccc56e85338e9e109c2998c4f09ca227c4638a111f7914ce272889f118e0f2c57345279aea3ef2199c9eb16ea0ccc1c085268a6327ac1be85278a46149637b8a2e8a4701bc3bc851782ce3912199cc2117ea1ce43be8f6f076a2e7c1918b51012e05447ed83330fd514360ee84ff02aa10fc28684fc83bb077428b87390e9e46bc8fc86f9017e09c228bc4ff03ba13f428b851f8eae32aa28bc43f0a1b000c35584d91f96140e21384da8a031e2c1da8b5689bb1e2c5fe41dd85a207743b986d91a1e1d5c3a7916109ba13fe60c878b182d137626e84fd986e13ee3c58c3889bb000c21f84db09421374279c78b184d137621384d889b7448c88d85b91fd11366625878b18910776168843f09b609c40ef81dd0de61f5439c84d889b702fc21f91770e4a1b2c37984d98006)) (q (ReplayFast.packedGroup 6 0x2c9411384fb1ee1089e1d28e4900b2382a075c69d0bae1e343b380eb167e2da45db83070402089c5d280b3012e0d7c34dc12d0001089e0f8814116d22ac43ab86110e76384c34486db200210cc8a283a9172e09dc12e869708de19c411282271b12120c85246978a42099c224430796d22cfc3448cf123461b6c5d2830704b6025c1af800081d71a2449885d70d3a1d9c3c687570c221a5c0f0869b05ea28dc41d88a10d421ac40758a8c8d6305040f086111c261a2420a8489090a10843218b590eee148c08985a1044a08f48d98c5b025a09ac6928c5d13d232a2350c73b2002105407584e523162d845af8b5d0bb61a7e64982de8d372d140758415084240045e946978d1233c48d184150db60c1c12d869705ea0d7c507469796d62d145e9809702260002348c5d10275093634e869b1655086e062821b04990b8e39882e30f010dd61ba8aea886710cc800468d8ec616c2341cee50ffe19f637b84b68cef0404095467380ae016c0cd46718c2229242008c6e8cdf1d8c2da466d886e4002039c1ff00e5196e2af864a8cb317748c9465785d6106a329cba5156212645d9464b840207c401a46338a6e180a039ce130d12191c03986318c2a185c2dd462b87ca1df2314c9fb0555189e8cc81008c1b2a1c5798097153917fe2e8877c8bf7006c05745f58ab216922f9c5611aed077e0ef86ce8bdb0ffc7c9820886c3156c2e9813b01fa17320a3c14706c117ae39e855b0e6d0f86027858686930f8406d414785fa0d240a380fb065116ee09385ba8bd3047c0e645d78b7a173e34d80648b871e345b045bd8f162caa2ddc11f0069168e17883f28963171c1488945096212d44f4439d8f160e722d0c549022640522cdc56309bd164616d85908b330bfc1bd8e528b230ef4005417f82fe0fac0c1434f86f60d3a2c7c609109e2144462881111ba18c42fc84c70d71162e2e982c90b6515e639e8ed08a9f12642a88151136217021a3c16709c1019657583471f36019219ec33d11e1151607983f289931b5c1b244c38ab2137a09cc1390e32130c2648d048a6314c43c2454387aa0084224453d8dfa1e1a29acd9f0f0904fe3ac813e8a67367c005453184ca367a293d1c52431145e80384b88a1b12941a644439ee2110a0d5c3bb0355140e3418c6f0a03400c08144ff928a036c0708d6c89fb06d41ac894509d23bda195c1b5032901960328cc109f903d607a832a88ab084422a43a3874611b6178846c89fb019427dcca30b6113b61bd8c9c872f037c058406f80de0e5a270c06f1c890f1e03783c6843b01bc10e41ed80de07b20e4c06f0391028603780a0839b01bc0e644df80de138226ec06f241d136e037906c81e701bc07944d980de3f52250c06f13d911b603792e488d301bc755442980de10a2173c06f05cd11260378e34887701bc6ce41f580de07d21e6c06f07990f260378cf8878b01bc313426380de098a1c3c06f08750d0603790ac81b701bc06d403580de00d216ac06f227d0ab646c88ce83a3187c698418f884e2b6a0abcf451706172a068c75905a9019603280d10682055c61381990a01055e03283410baa03443a78157055a0664234838718922d545bb818f18a618241c08e8b0d120f140e88ba0878b3a2c2ea82ad16ee314c12e83b102aa0fbc5e783bd07ae0be4224838b08da30b20c7c4af031e1b5c40b8325185a3e9c2508c4f0a922e8420a86070e9234e21c3c06501a20d040cc846902ae0f147458689070e1e3c1e444a18dae12bc2ea8c9f0a890f262ea82ad16e62d3c2508c3f079218241d881d11739128625786d7064a3e9c61e8b9d0c0e07421c3c0d100ca0d040cc838688d30194068834103320ed4038846907023a2c1f783d707aa11244b88c2c88db15243a6932088d3034403283410baa0ab403883b50332055c1c3878f079111262ea874f08910f265b98c3f0c1209741c083ef077a0f545e682f901821b941e444498ac2271c23b900b0dfa19a4799419992ae066220bc6070e9226fa207c25d01810f262ba8c3c86830d04571878f15d50f161c080d086830344032834115b90efe3f085ca86832b9456d85ab15be109c3a7878507b2255c2e88a2f13ca227c44683410b961f841c0836e8683124c1a084ca86df01bc4a280f308350d667ce894481a30194068836f18ae3f144fc835886df1e2c0688065079227d41acc5d504ce0b44498845081a33f2c06883591f8a315a1acc0d10f160f22068c0d115d50ce63f98ce681a30194498895709b2055c3c58c1909422f4417c833900061bfc168844f01a20bc462a83bd1cd6182406080e104ae09745bc83b305e60a941fa8ba303c20d9c2ca43398ba20ce44ba844f0dc631542248d4b0926151c2e3433992620cce2e8845085a301bc3ab81411d55055e2078bed17ea27340328bfb02ae2fac0cc8332855b1b7c4da419980de17543a78e5b11ae099c1ec8eab0c4e32fc1ac89450fc1055e19984270b562fbc8c5889f118e0f2c2ba8bf6821720f40ab40f986d22ada065c2791d660b443c1406595ba01945754071876a178c2f4406595c2042c1b78ac900ca01c41a380cb15262a8c53f846d02260ce40dd40cb92520ab4025407187023eda032c10b1f6e0dbc5648ae506fa0ec43a7806507de0ef439c807116e22f2c17c80cb186a1b5c8a284688197182412e80c10dca) (q (ReplayFast.packedGroup 6 0x1f6e3c5878d19111d7e659878089371e2c5e943d389360f14370435d823201920a3c3b105fa1d7c1ae83d305fa1d7c0a347d99ad635bc23c8d688faf35fc6bc84791af5110622084870902420a220c441211d00ee01d803900011f4e6cb84791b310af612981ad07d9046608c82bc8fa3176c30147cf86e2211c3d480748f97121c23e8f908f9306c41f647c380ba017c196448b8f86121c2458e768f873a242448e728f7f1b8453884f08d5f44dc86286af22651e7e8ff9167024e0cb23aac1670155085610a87bf20e236aa351c5830c5310c43cf461d886e14ea1b2c6db06c9186e399861b0c3a103e2dd832885cb449c51742ad8b5e0ab42d842c78d262ca2156c7c306fa3a2c7ca86a30eaa0ec42ba82e507de0ef41568b0d15322af4567860b0dca18a2156c37d1f2a3a2c17282490aea103c35185491ae20b1c54e8b29055a2b4a3e2c5d102ad103e20786a2855b0ab4064440f86fa3a2c7ca875507622aec56683ef05f20ef41be857505ca2bfc54b860b0dca103a351c6a30f87092403246a396062c441be8e8b0eaa3e541d885490d122b5c56282f90e9a25cc59586a302562cc467d8af48f8314a4633434d869a0fd23dfcfbb08f236923dcc3270652016c8b247758c7e130c03c4761868e1aaa2cccb350ec21662392c725065916663c78b22869f27bc1e542e587620bac1a7859903ee0b9466f4761966a16b458082490f7215d42d5876100ca1a643ba8b0e8f73176c2d6875500fe0df41d8873f228a18cc2914775841a2cba3b0cc8d18c231f4623877506871a4c295842106851d561be83b108b2001417e87550ec23b1407d856a8f6b251c6b04531887a048c1ff406f80de072a0f9c55f0a6101be71384370bbe1b6c6e589c300ae01bc0f980ab018e038425f918c895700c40b542c7965610e459441ab87f206ac1638c7082c732a480584ab02c600d216bc2d70f051ece36e873b14c5165e33083370b2d1eb63ab87ab8bae1cda3d0c43707fd1e7e03583288f3b1b745ed41f587ce329421a81f48943048c08e84a08ecf00340fd86dd0ecd1e668cc89d886bf0d7c5814789a03a11f46d74775991a115c6234767854e0abc3db8f488c633a3c713863103951d962ae881a80d71cd4035454387a2150a0ccc45d033118561d98c0e870f10cc1c345d78e5e175a2aec75921bd08de01882368867185421942978aba0a5a05bc0b70d990afe28d82be8ec30bf47d6410785b6041a04cc6d901311d4616187b888731d2421c41f583ea1a823a2d0f121f211e4880472986f61a9430881ff1a5a1954392c05d19bd05267a1814906063cf2390c6a519e1191636d86448e3b448c898847d1ba90b9602a804f05ca092a1b0c3610972035c09982088baf1cd42eb8f448e333acc340444780ba111a38bc42508462bba387c0d70bd91bee37d84e08e130f1430147078a920be453443b9877231fa382c5bb04c60cb2035c3010b7601ac1e445e98eae11841bd873f22fe3cf439b81fd0bd111861bd83b10e6a157c2ae84608e070bac12a46f58bba382c07e92188de30ebc0cd46ef8ce60a6614c903e8ddb0dec1a3c141068d170e3c585c28dd739441f846e98dbe1b9e2ef91768d9f1e345db46c98a2a1e02362c52112ee11da2dcc2f5178d03be2dc80ee8d87380c12946bf9d36385c7158fa28d631d1c51d454f8e86153a225c6a103fa07bc22545f38be615845f48b908d430ee41ab832d02420f22225c3b908960f24194469f93022ae207ac30101e91a563c68b408cf319e4127462985f2103a2a7c7450e8e2f72281cce1099d13ee34a8b30860f17648bb42e38ba20b8a10cc629054d01ce10c80730ec60dd2171c72b05c5086634a869d166201ce7cf8073001a0932075c6df06c901ce2c884fb060e03ac2ec873d0a9e0ed46b9807301d61cf418385d909f6153c1da8d730c2224c470986890eae05042d3877d0a06148c10c822519e210f421a82d5143e00d22a7c0eb049a01cc075869d060e13ec126861112622acc5628a8d153e2bd417a85d9166a2b5c12e87570282169c588854f1636055c2f585d786ee1e122c8c757192513ee34480eb049a13ce308866c80e7384c0398655238e130e21a83010b750c1e34e878d16490b8639e84c28233046440a8db5090a3702113c0e113f503ae2eb800d01d613cc075869d160504ae39d86db228903ae2eb80eb025619bc0ff87630d1233c48d186db2312089c00f840306f6012c20d87bd053e16c477b88031b3d04ae2eb80eb03fe0dec34491a30db633c48c483b1065a017409540eb81d60b843c5859101d6175c49887630d12314c5e78b7706d21e3462083070bba078451b883910662044425869f09f62fea34fc25d1f520a240a780912431164607585d712621d8c344839f0eae18443c5873b179e2d541b482f502263cec507883b082a228432191b320461ddc61b869f185903ae34e87570bae1cec49887630d1203ac1da85910f1a2edc2ee84fb0efa1b6c35086b11bfd1a8639d8cf11ee2089a2c8c0eb076a1a742eb873b12621d8c344878d0ece0c1c0f085910bba1df436d86a1084223e40878e0b0d63202430146a183c20ed434e89310ec62f4c5be8c65146e13ec653883317fe0ef47104591802a2f8c5c58c89180e28dc12e83a5907220cc408884b050a164431c43078eae1cec67891a30db6) (ReplayFast.packedGroup 6 0xc0438241cd839a16d2117c43f06b9073603f82c306f600141d8861b056e0c0c1808705003e0734111823b085107361d8807f000a0dec30d82b706060c04382801f05860bc429d832d0b061c840328119045e1bec0e642c38b6a0dec00283b105c20cb432a81ef05860ec419681fd00fe0d521a9c3ef06a617d21aac3b1065204d61f783c906060d4c09a42e186f60b84180831d04960d541ad436b8db245da1adc1ad07e50d56170837b063a092c12a80050cd611da193c47d20c50b8608f812700fe0dec00283b1064e471c17081ef05871aac15e41cd8eba0734343413d8f8604f20e7c4190d5e06bc16181cf26023842161c2c30576431a156c2ad1cf50d364d6803109790c6e2c18e5c8453375469482291ac10a8623b85150d8905e67508cf508fa387c00082a102f23ac2187cf691e3211f479042ff890e120486742f39e7e3492150cec708fa3b22114cd4f1b9a0a846a1419982a22b620c8c031088904d6397846b0be902f60c883f0800b00141d8822906fa0bcc2f182ff0b5e012c05e8da3065206640ca40bd800a08a417983b106fa0bfc2d78121061e0df4025841b0bc61ef41ab81350332486405e8602833306d40cc908c85ff329435183e685e70014114837d05e60bfc20d85dd07620cb43778e0a85ff0014090822905fe0bca187ce8b0476106a17fc37d0096106c4948135053e3bdc0da836f145d0bce00282290b5e17841d8837d024a3dbc1f387c3085e1f8a114c00507621cfc1bd85b31252177420d85b1024a0f9c0cd87c30cb21a8c14f421b994a0494314414998ae30642968c42800b0dec00240f588921baa022caeb15b614b4571400581ea0ec400281670f3d001607a83b10436052410d822901ea07fc0f7804500fe0c6c002842b0dae0d6a022c045076203d410d81ef05fe0bcc12987c30452103c200830f1e260af2187c03107621cfc17e834d09b50bfe3e1808f0806103a179c4ed01ea08a410d82f300fe0ec40f787c3081e187c88886d10da61bdc29142f3843603d42c1800484370114187822901ea0ec40d9821b08b201e4196825504a201fc39a830100ca049c17482f1081e088417f87bb096612b429f8118843701141d881ef05e6086c0aa82bc869b0d541f6421b808a0bcc12981ef03fa08a418780f5076238b410d807f08c2103c17f87bb1e250bfe30c873f08260e4c33d920305fe343c36942f384520bcc1d880f503de07f4047840f096601140d987bb095a0bc429f835c85e70bc4174822324be07bc0fe8045061e0bcc11480f507620dac0aa807f08c2103c30f841306da0d342768dbe86db187c209868106da1ddc30185b286db1cfc6c686d10cea0bfc6df436b8dae0dc2187c1f70e050bce7458045845203d402282f3076216cc2c1842b0caa0c6c3b042f3808a03d41d882bf0293160c19641478a522c942958af0808b08a407a8149008a051c0ad86ab076201e4180832d024e116403f840f0e5e1cd43de85811ede1b64179824b1b7e1fdc20986bd0d0d0bce11783f4828f05240ff8146829308a407a83b1061e1d8c2ba82491f320afc22c80790f7a0cb40a4807f0e6a1ccc18081270b0216b429d840f0f9202fc9ad822f053e36fc1a682f300c90d363dd87ec85e7104c10a83db08821af41b583370fb216641b68eda857f08ec3f1422981ea0ec4179834d0bb208a422c8079065a0eac18081271ede103c15f843109861b8215fc22905e611641d583b102ce0afc289851909c1144e11480790e5e1e0215fc5130452092c174834d01ea01e412883b105e60cb409387350b5a11641d58301081e1ccc3978413057e1e02289c22900f20bcc180845907560ec41f7834703590f6e5ea87cb0a2508a607a822905e60d3402f85d90762160c002832907560f243518f6f086a1b821d5c3ab004108a61d882f3069a03d42ec83db024e08a40aa858503fe07bc2f482bd1ede16ec3df45e9876203d41a685d907b6055403f831d0bd116ee3dd835c8b0b05541d8834d05e61cfc1fa83ef059607fc03f83d907a5129659c8699165908a607a834d03fe16b40a3c3b1028e1aac03f8346828f07fc3558229028d0d361d880f50b7601e4180832d024e0bcc22c87bd0042103c1a684c30b0a10c4521434d876203d42dd807906020cb409382f308b21ef4010840f0e661cd439f85b30b021df41a682490eaa1f2437084f105e212942704513924e34ea1a6c53b069a135c289841286d70dac22045bb8b6616ec11d8e8a8b771f8c2d9440f8792103a294c5290a5e2bd21adc58508620d6c2dd43db87b6161a1b8c5df09ed03d61d8873f06f603d41b88079065a1cbc399804f0ced0dc607a837b04730ec411c83f486d70dc442387a906d61f3c47387e481eb03d41bd872587620fd2328c6d9133d0ab619b869e81eb0dec15683b105e20bac174865108b203d4392807902b61cbc3fd822104a21aac0a687fd902e150a3fdc5750b6119462d8823b1d51193e3288d7b0c9e36123e4c5750f911fde3dd86690da51fd60ad843b0ffd1a0629f8f9d11ee145434047eda24e1b4a33ac675224d1f9601f83371c0d1f8e1d8837d07e91f5e02e86768f2f40bc7f48e77107e36f233acc450cea1072328c6511b8d0dae3cb836b108e1ea44738e4f090e39522ccc2bb05863652156c5b1055a1662220c4410fad1f7e59b878b1669))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe03f854d0dee0fcc178853f0c05051635283a90ef610f421a824d0daa184c0a2841509aa0f9403f854d0df209c4017812902e2475c301854f0ed2240c43d88ff111214743c58a9f07223a847f0838e87232d745b2913916a90e3e6318c5b08ae305a05bc3ad04de02da1b8c8e911cd026e3bd82ae8133026402c809a85a71cec39a872f0c261b541698683096e036468742038daa056c3098cd923120dc437c820304e21fd21becf7907220be45c9437b97fe301c6018c0922762fea1bbc689093a01ca1b8cee50a9a09c406c89fc86df198c3e6835c86db114c8e1421b843609da1adc6db13850d261f1834886af2c7424c8af686ab14543c3435391fe28b21a8c78d16750cfe37c86f701b508e63ac823919310a6602b8298865b1e345c540cba3f2032a194c15116390c761c88e9d0637095c24987fe8607156c17187ac86031e2c5ec42ff8ed21e2c47f8c010fe62ffa037c7a100dd0bf62ec8dca85c312bc3d742d787b205aa167c0d501ae0f6429e42c38462443a15fc52109fa2f6a15ecd8705fe1f4a15bca8716520d4458542838ac22762135d0f921e21e243a242639cb61bf2090c457024104960928f750d21094636886cb0df2443a126c68308061ffa124c7b70011090e33e86d0847327842f9422f8aca1e62114c221035a0b5a111ca1d072e493c05880b3049e031400e8220843b452c8e88782843709c4409845e8407007c00e86f90dee09c425b86d0828f05bc0da8784808b051c02240ab9386015400780ab09de031c4ce41ff8eb216c209dc55b0b6604ec7a286c702d606d43c3407f80fe12da0fec55103f901e623280790069058e7d5816283fb05442e041f98ba603420fbc13303eb3e7473541ef892a299c25192fc82931d5c0a441cf8e861d1c3c58be4839b08fc1128282836f3ff4132406d884e265c036418f91d61c620c4c24303f105566bb80da8293186484f838f0cfd05167fe933d0d9504f65968425160904d656e818f15c9049e4a88fbd165d04965e2870f100102be0cd80af01864712090c6070cba404c31740b58c3e01e605a8078815b02b4153411f98be052208dc24d094901fe37b878680f312b4273400586f60012035c2a5055e1b646384005800a08e41d883f5000a0ec419f832c800b0554035807906f6012c39f865909fa01ac1bd80790836012c165800512520ec4225816700fe00c42b180db238e05142338dd080ff01ac1bd80790836012c16580050b4e24a41d8844b02ce00c42b180db028a119c4a285a5078a1374395843f040501e603f807900d60dec1d8844b03ee0bac01983b9026901e603c824900d60dec03c81f50b6901e603583b106f6047c1948125000a049c03583b106f6047c1948121023601e41d580050fc61cfc355859b0895047e08f80790fc616d209ac7c90b69047e39783ab00d60dec00283b10bc204941f3813d032a1a142fa407980f2047c1bd80050476049e2da87530ee1047e035837b0762178409283e70f86086c14c819a80f30dec03583b1000a0eac35082f1059e01e204ed0871f120cdc60a407986f601ac1ab872f076200141dc832d0b6a1cd40fe406b82aa01e40fb837b07620fd41d5811f000a0dec03583b10652059c17480790606098c09383770b5607fc11d822304d6000c6d1911124be162409a809d083e10ac1e284d7196606dc1148f730fbe1afc35781cf0a0e143c95c8ff6826b16ac03285a7026a05363e8843e826b000c2c481190b3e3ff411487971ee6122c2438e951e5d049e1d883ee823f01ac002837b075601e408f813507620c7411d816703fe049c3e885370891049e39f809d045e1d947ab409d8a7e145423b407986f61c94175837b00d6047c09a82e907620cb403c87330e5e1cfc09387d7013a1ca432487770ebe180a04ec06b000a0ec403f85ab0dda0dec04e41358b4e0012093c3b102ce01e439787fc823f1484002406b86f600141d8806b0ea616a43b8811f08b20bf40e6411f86f60014035814d07ae0f643f1807f0ea61dc41d882f10476036c19680790aba47846a2406b82aa01aa04ec6ab04a101ae2da806b031200142ac837b07621cfc03f86a30b3a027408f8127026a087418e841c826b0dec1d880790c620c0435582bd05d20942093c46b056d01ae0c4837b000a0ec403f86a3013a047c093806b03fe07bc13186ab057a0ba4178835d0286051426e85f50e56080a035c3b106f601fc35180050ab201e43188733060201ac03286ab08260af42868118824f06241bd807f07621a8c04e811f024e00142ac873f09be01fc1d88134839b1ee42b5418982aa07341618189000a0dec15f4189800a0dec3a987710b520ec41968cdf003e06243c042c385860dec0e68005057f1d4c15f877085870dec0e6800507620cb403c87350ea607f60a683d923c216920e6c5b5058601fc17881cd000a0ec41bd82e103de07f4167840e85c300140e682c305e201fc1bd83b1065a01e409383c9059f119c27041cd8b6a073416182e90a760dec1d882cf04a207fc170832900ca0c6c08c42e187620dec16182e9039a0b3c12881ef00fe07f42078031000a1cbc1a9425180f209441808220859f00142ac807f076208ec35587bd065a01e43ba81270e5e1ccc2c0815b0792080c1a682cf0be9073603f837b000a0ec40e6846b0b6a0ade30d82b70606) (ReplayFast.packedGroup 6 0x1fe03f81f7000e1d8c355806520aa088c73480430b4e39a42ec856d0bee407c30183eb1f3a11d40a5826b1efe3c2c1e0811684072a7c18c81e5139d07de0fb807f0bb2180c00387630d56088c28a8f9d0a7e1e2c08880e5153e0924127407f800a001c3b186ab04461d8c51688ff11360ccc3c5835f00fe080a088c2f105d2044406d41f783ee0fa43c341f7800e1d8c35584770b6217643c3873d0c5607dc37043c98f162a7a0fbc3d107b20f5c2ec87810c061cac0fb83c9018e039412787b7044200cc24743c989ba1b4c3db8f47102507de2ec839303ee17b2164c5d305910f1e0029340877307942c7420d8d3208321d8c209134a17b21d5c4ab13d10e8e0cd80fd1b3d0e4e4ff8780872309bc307438f8a9229a21c5c0911c15055649485dd09620552092c5d90ab60514092815c87131cf436c83068673109c2b8833886c3108c0324331a006272a0edc1db0f010afe39884a11dbd0a862f08123033507ce2fd815682c317741da87dc82bb05141ff41578bba1bd4293413f876a298a003c931000a001c050c0a10f162b12050c78b1f09001e09f800702ae04ec7f7400782ae3fbc3c5800680131cb40f94007827e0ddc002800902ae0afc3b180a10b4e2b0c5c98715178e28b419788ff021e001c1b040a180120afc09f8005045a0584050815c827f055c7f780090e76177479a81570662002415f800506ee1cec150878b15862e4c38a8bc7065e28b408788ff027e0d82150c2a102b90cc600482bf02ae0ed400283770ec61ecc0038a2d021e23fc41a889b0f1608745c942bf82ae0e247f7415794d6002439d815707761e720abc78b02ad02860918929193a0d2c12281c301410a861168c9d07a20d2c0b082451bf6191c3958784827f24a41da85dd0a42180c150813f057e0f5c27f415782ae00241c483770e8e1da447f88ad1136213441a800515660cc42d38b3514be0d861da88ad109a17740ca814f02ba0d847d48c0517fe48d4601436196f62e1c91a8b8486630ed42ee8331127e043c0ca814f166a3ea40ae8c0506c22ffc600856f228505761da85dd032a0f441a5815d07460d544a2415780120e241bb87470ed223fc2ee80050ec639ac22e8007021e1e2c4268835127e055a003ce6b1c16001c2988ff4800f39ac7058007193216c20abcb6915622e5c17c825d07160df41de814f06aa055a1c4c00906f71cec36a86588047178401184a11d9d0d8660284e518010cb63c5832c86632e345bd8b81170e0b0666e820723650a0e3c58ba484e31e2c5d442318226252c4c187688457038c157414580a60d82004c763028a16d40a280090dba267c10582eb001a075c3db824b06ce0ecc00283770e7617fc3c5835f0e2a1da447f88351136080c10ec93f062a257c5ec4203975246cc5d9414580121b744cf820b05d600340eb87b7049600141bb813b0f1605143678367145a0bac1d987c703ae1cec36e8231120621ec47f884d04ae0bac00683b3058209e430b8cd5140a10541bd83f1077a18e20a2c0090dba1cec0ad857f22ed04ee36e873b060d01fe10e835f00fe04ec5a2809716d504ee17a836904060c5203fc12d06be0002004c009000a0ddc03f80f78f161b3c7f78369145a23fc2e1883506d21d8c79d89ae80ff1e2c004807f000a0ddc39d8763027608ac10e80f70289087662c8bd3043a2d62115cbcf184e2d5410ec3691e76080e8de8a2c828b05145f38bd9168a2dac5f08421093213946708a0c828b0da451688ff106a0d7c49f413b97522cfc5d28ba1084203dc5d28bb3071204ea07bc5d705c60a0c2d8400994d61e2c03f800506ee002407b81448013169c3c5807f06ee1a9479287570e4216440a0821d0ce2096c01085230456002454f41458b4e1c54138814518ca316c62e8ba518c62f4c2a883690c1629041014271968a2d7c5ae8b65167e2d9c17a85510c160da4534420391fa28b20a2c5a70e2a051420a8331145a080c1c788a7119e09c45dd8bb3175a2e845c9860b0aa2115c2cb438f8406169c38a824d05a62b12198c5a70e2a23fc4568b35049a0b4c5f08bdf093215448a18cb902a22f1a169c8350bb20da417a89a111e2182c598424d915a2eec5d98bad1726194c3058551197206745cb41458b4e1c540a288cf11fe28b4101824d04e30da4562424d97762ecc5d68ba1172604ec305855108ae221c33083310f35080e5588369158505164448b35153e283424c8b1a82772da43298a0c81ef0b3c2ad845d1e8a05ac132803113d239aa03fc0050e76184c0ad807f01ee04ec66c9189028a1d641418c93061905162f286d50e7625f4101413b80fe04ec2e98455059104ee03f815b086a10f42ac86131fe21cec3ac8a05078e0b4a07bc00500fe169c0ad918919b2184c39d8ca304060c34141407f8d1a01fc24e86a50ec616cc36a8ee70752156c3098ff10e761d8c2eb873702761dfc07b8e6b06ce3e742a2413b8ba63b943c38e8d027503de0ad8265092639ac28e854f06ee1da447f8889082a1e2c2658af480ff01fc10183d107521b543098c9d01ee0fc203fc15b0e761b5481c815b093a1a9412687b7000a05141b3807f042f1e343c58fef06d22eda0a2c3a902b61274352824d0f6e13540028377028a01fc1188271005e05c42e1858312f101fe3bd815b087a10d436a873b00fe085c12591570c05)) (q (ReplayFast.packedGroup 6 0x15a1f4c6851a66172205ec3b5025e02f21f3c4e900563fd212cc931029505ce17b81e51d8209740b9825911820b6c1b3884b1f060fb21c3c4330c960e1a1f2c0311eea0ffc25b42af8dba1cec0fd83e51dc20ecc17582ae87cb1aa41d9812b06ca16d2157c77d09d60aba0c9c3bb03250c6e72688331156212c74e831b1ef10f8e2d38b1286ab0d5426c43e1876a04aa0f6c99f135607b21edc4d30a7616b421f42d98bb61c9c39185c90f021e140da82d9078a39aa0b8c5831bf502be0578170879b007470e439f876a064a07cc3cd073e24c407c8aec873f0f34002839e879b09bc354806484df0d9c74540b78bba37fa04cc99b24b9004636e86130f2a09bc0ad80b7002202621e4c74f00ca0ee63548eb4876f18443528645000d09261d6824887370ecc1b382eb0ecd0e5e280846e871f2a8412e8ad886fb19a4893436187360c321a9c39b21190d4622981d286972a7c10fc78f1535064600d819080d3087c239406380c601a46d3429d853a28ba1a1c515145d0cfe0e58006867b3ed45504205805e006c1024339a2ce011c1f041938e76064a131c263145d05de0bb8fb302ee389475b43338dba056c718432f8dba1cec8bb432d88ae39f2187c45706850c267af84730816171a12ad24f072e287412a40b195422bdc096830501620edc54742c7858e2b920c9c5e303250c0621d84f4843f014c10f42fb87aa235a179c30f05e50a861d98410852f014c14b4291939612f20ecc77907e904860f2868f0241015e2128056804b0794012405788ae1d248c5889f11a607643c0400f80ae003a141d05920ba12043ec411f823e322c3e08c5683bf12a40ef42718d5604620ecc6e303b109ae12e83b91f51029e05382a08467023418441498dae178c1d78a0904e1004e00281490025081e05486d7133e178c1da8dfe804f1b5c2bc80268027028400941698e5a12c2093c7590ab23642013cc9d00421b5c1da83ef229e009a009c01302d2178c103873d2152049a051c5e30dbe0ed448b8c9322a202a4661921901fa0a0c5338d9e804f0f441ec8027014608cc2a140278bc60ed41358026840f081c3374283922e1e12138c4af176909ae90c80fd1bf618d48e2420782d2004c1038929076a251413382d10a6e03d2103c5e3076a4c243918929128a099c29b846882d33f443c58af50e2a1e343c58a2d11fe05a442688351186004c3b187f3153e0bac10389af1fde17842bc82f50db23224304833d12a1081e1da85dd00160d2c1de8ad724ba081c92d424d80fa37fa069d27b01a606520f9c16103e64712009c005002508ce36b833f1fb9004e0508012822304441f941678752059c14883cd07dd004e00981498c4a173a04ac6f30291004e0028095024e004c10ec73d0dd1049e7e8878b024e0d4a04ac763012a0f8c17d8095812a004c0ce8361012a1174141419d8172324a04ac763012a0f8c17d8095833a025410e874704621e2c126421d84620c0204ac19d00260cb4135874705ea176c36f922f21521d8c312878b04661a5c0a08094833b0cb400986df033a1824197922f043a09c43a3878b172e1c1c5d6432f8f162e4a196c19d065a0cbc19983390f1a08c45bf43399aba1e345e143338d2a0bd46ae8350865f0bec196c3610026176c010819d0c121ab4516828311fe236413382d1059e0efc24984a70d6611246fc421d8d2e271c141419d8026067436f821d0e7a1b9a10ec19d043a0cb43c58c7504622d9a196c3b304921d8c1f180130f2607dc3c5871505d208cc118824d98020d7c197423396b62d1c5ae8233071d087610e8ab084930f441c8421d85f60ccc00941f783ba1a5a0cec339033a08743ed80130bbe1cf436b897d065a07943c681f6843b0bec0cec19d043a0f220cec33915621cf400985df0dae25f40f785a7171e28b447f884d115a1e2c1268b9717262eb45d9855102a206742e0837d0c0a092219cc33907b61d8c1f1c5c3046226ba1edc33905f50e661d485db26121c8c649433986720d8610e878b170208c459e433980262ac4199c1ef05071e2c5168ba9176623fc2a5889b06be15ca04ac12d06be1aac65e40138c4a00142e7828300260254199807f03c2126c17a878b04b2319204ac44f0506004c04a833386d2126a04ac07f03c2126c17a80950f16318a012c0251d810a0e14180138b9e028400942ff80b64b3409442e985ee16e2169cf111e55004e032807f03c2108c1cc801284d71e2c5a2424d8f162cfa124c49304ae1b42111c4270aed08760b4835284071cf42ad82e30f5507de3c58c070e2a085c1b9407f94d624c403f415d95e62bf42108ae4826b1c5c09a407f800e16f403f80070b9d045e379847680ff001c2de800700fe1e2c002815d0712045c38a876911fe230c59a895106c22bd20e7c0051565057608b87151566339c093c11702d22a7a03fc00501421e2c002800706be2acc0ae807f07660bac38a83f107a20cbc17f407f800e0014559807f000a1644093415d98e608c45b1412786be1c54483820280ff001405080070b7a01fc0fb8389000a1e2c0e7876911fe230c0ae8ac5024e2cd420a82d282bb169c4618bbb15623ef4126841508ba05720fbc005000e28b447f8835113607dc4c3878b043a2ee20fbc005145a23fc41a889b0f160d7c10e8ba906722e9203fc07f000a028208bcf851589) (q (ReplayFast.packedGroup 6 0x2ccc3498b3881ab1a7427d40bd800a09dc1b38415017a001c3b481e1047e23fc1b981d91112133c56540bd9666071c57b83e316722bb463d8213099d01ee2c980578072174422e807701860efc06280bb1cd61bf435e80d10612001413382e301c203942eb893100ca01ec096845103fe10fc39c87370b8a0adc0bc8a831502015c544407b8762103203bc0391cd602ec028893108ba255c2e882d10a8611a446b872d0b8e3d1403b80d50df204cc12a8c91063e114203bc0bb12ae0b4401c807712ae02ec0fa80da80ef07bc37e403f807239ac05d895701ce03cc16882cf03de14fa01cce6b0072002c3c28787059a039c0aa4039876a05d473580bb00a224c422e89570ba217dc1de83d90a860f5c27f826701ce0394070810f05c6001420d819706ce49ec0a781c301ae02f4517897508ee1e0407a83090e46245c2b68117097209d41e9803307ee06b401c823f061e09dc3338ad88073189432381e100f6057c01f803900ee1e94433842d224a445c3a8908a82bf01cc599815f24762f045de8ba282bf2ff43498c0a80f701ec039864f166501ee6ea8dc51b42375c6858d931b0606bc285808100f5045e35686d50d82019400186ab007e368468591911b2500fe01c81c1204a40d201cc039007e39da05ec0d712ae0f5c1da80bb07b213fc0288543000a099c171893108ba1dfc05e80f50af217ac35e81da81eb39ac2e889ab0b62114408b89e8817b17441da8e6b00a202ec2a180e1032e035c2e2800504ce0b8c0738be91262117439c85ad017a1cdc00e836081af39ac02880bb0a86039c20d826510060e042d840bb80a211742e880d9018e035c73585110a6e145420583be80a324c422e89570ba20ecc028831b01760b5c16c85c701ea050425a8cbf000a049422840f58ba2117418d80bb05ae171c4ab82d9076603d463587230f02072436382ef1cd6038491840bb863617441d9805104f624c44ab85f70b6e05d44a2815f06aa0f5c1e2800500ca05a427f82e7203a1a140e181870e9e1d5c0ff9161036e000c38e81af017606f481a902f08fa358205dc7f90fe220bc45b85ef0be2321c05d82dc830f17440c785c712ae251418d815f06aa0f5c1d9845d126205a427f8187000a0f141718be9049a1dcc39e81ec849b2efc28b41dba00612e20c7c957128a0c6c0af835507ae0ecc22e893102d213fc173841b030e00145f485d10e4e1cb42ad8561177e0e5c12685b1025e076c152876f003a063a0b4c5d102d21b2216cc5d105b242a207ac5d108ba0c6c16b85c7076612e4018816b018639ac16880f485af1cb42b482d70f090c6e1d985d11e8a172c1c987270ace451c28c836b09710c5e18b893105ea2b1a187ce8f000d09de13b8aad0b26100a13bcfd104ee2ad2181cab30f162ad4552830f155e0c0c200430f8f1615d455a43038b5a16ac5538aa3061e2aa217cc55b0b920ffc52c89b284ef2a8c13b8575155d09de55984010b5616b455483ed154d09be4f3801283ff1d3c0ff425587561f820f5c357166d07661f58a790d3d071e57b8f97151d06660a8831a8183097417c874b0c161b94064865f018103363c78094817324c41cd409580d209bc4988b27157e0014555406992620d9c05080691d162b1a034c0cd00d20d9c0508e8b151d01a61b38e8b000a01a40508af7019a0d9c04a809787661b7c05c85db12de42a464e840d05b22b640a38305025a2c740a88cb4812b028404b8b2d00d22bdc59c8ab505ea03341b38aa1067a06642d38b13038e2c742a884171666327404a8ad9166e3f0c01241c7954225bc22e81ef15b2099c59b82d1064200920ccc0a116722ad40668367060a0c5c41c88c710221c4c5998aa1193a025456c8b37050a1c340124097814201a457b8b39156a0bd42ed896f019a1cec36d8387055e25f452d8097160a0c14096819903ee127458981e10b41066656c8aa112de2cdc13b825d1de61c2c37f870d1de23bd4775853905a232ca04bc01b08661b6c2ed81eb0cda10dc16a80fd0c263d14055406984de01a4050836716720ecc4b784c1019a24c4576800505d61d9c596811b0846025c1c48b3712a223042d38347119a2c4c21c8b32812f0c14096843f1e3901a6050836700d23a2c5504069814209bc59c80cd000a025c050836709820954137832b0bb22ad40e381e106220cf424e8aed0a56066420a85a70e4201a459941999d0a053c1048b1d045a06620e3c00501422ad417a80cd012e0cac196809701422bb429581c7165a046c1ca41c786ce02840028ab515da14ac1f3810f12de025c17e81c705b61024411888f09a2105442c865b0e41071e0508aed0a56184439e80a1098203341b383f503b20fcc1d48643077a2b6420a84d1110e212c18181c71b762cda1f3c097062e20e4408888d0812134416d841508462cb40ec8904865b033404b80a11666001419585d90b4e01a6589832b15da01a4349832c86570c1434d40a1800a24c40504161890a347a07cc197019e03841f340cd86ce012c20d8929076a03342ee81750bee083c32b846d065606d44a2921902c2407467284e901f2245c8a786430ee21df408d8ce3199e32b401f81c0819b0d9c02580c701b2033406b8945078a195c28a83d108171e040f981558e5a055218ec8af109e0c72008c1fb0021100e7e88ab488031e3c55543ed8e9e) (ReplayFast.packedGroup 6 0xf2c3038865118229040f08549056a062458940658db21d5c0e682b5039101761b3800504ee012c08b82f7167213142278b328097189459c800504ee0f444f38ac705ea092419e804b06ce219428f8b3280970f44025405b906e3e1c51b405988462bb202bc017022d0156075812d015237fa027c055009e015c0998a5c80af015402b804f00b628b400289bb009e24c41bb89c903c207ec02c89a280b7013c002893100aa3e1402a89c880b3013c04080850512208450b405791fe213402a8057009e297413789d30eda073a02bc00500ae23fc46c889b106a20743f48931009e020c04089bb13920da402d89a3127e01640878a1714de07840ad8007067e105451384e51fb629140a4897a80b7013c1b480830102285c49f81e1021e001c0c981cb12f63f6c5134059809e021c04080850d720a2430581e1076e245202bc9d3000a23fc426876d156501563c5804e80a31b744a6404f809e25b42d6893d0b560014028891d076a0604636405180a21fac44e8277022615cc2a4894280a3020c0408fdb04ed013e027894f12da0014041894900a224f42d4894301ea15442f3926b115e22a48dd85751229014613b808701063a7445a88551162223451a87390102044c3b6892f123a069c49b8f4f12c9013e0418081000a253c02889c100aa275c3b6885110a6204444687ef009e25fc7ed8183030228ac08783ff00ae1cf42e99177134d015e20a8087010202142fc8a61141a10dc509404f800a270402a89d70eda214446e888d10220204042804f14c217e477189a714e6028c5098f6114ed013e1da80050e76013a02ac005075208446518a3d00aa29944bf40559382020c04081811dce28ac08989dd1fb5014602880050b190146028874f19820204042892f0eda214440885f907722552028c00503021ce409f80510f1e25ea028c0510ba626d449140518106020402a818300a21faa02ac1130f1e289a028c89d106e020c04081830fce212c3b68051127e0c5438f8573138a01ec4c7405186ce3274497404f8302298a014c019005100fe025802f07b207ca01ac27724ba045a00dc035035a006a01ac73d00361b641d99177011206241778035013e229201ac73d051a006c027803f03ba1b641d98ee7099212dc1928471000a45dc044818905de16a42d38759006a14ec1558683041601942218270807f001402840358a42006c1d9873d0db245dc044818909923b9c0d781dd009e16a42d38759051a156425b8035064a11c401f80050ab21cf43ea810500ad00fe36c832505de0314002854d00ca110c01f806b03520384138403f85de1b648bb8293007e08f4757404f8492006e2d483b3003603ac02a807f03f60a34027801a80ab0a3400d83fb009f004c2d3839c80371d6414685590e7a006c02782390d6e26e40d581d30175013e027801b05d617841d9800b07ea034c39e85e121520cbc3ac8005051a1564536800b014e110c76f811d0a6618540938448809f006c00283b302b100fe29d80e88037169c1d980eb0a760a342ac8759007e02b400e800500360c3439e80cb009e0ecc075855900aa016404f85870eee0bac10c40558ab20bac15280dd14a9013e4ec801f003a0ecc02e805b00aa013c199862306de11da056c2eb14da0a3415082eb076603ac2d38759000a15642c4827b0e7a032c16480bd03ae051c1a680f5088603fc8bb80ad04320aac113823f044a031c08c811f038a11c42c0864d0252069407782bb05ba046c87240efa18640347788fcf1b1e03bc85d41a59056209c92188b71b86430c8068fcf21760694283929e8253426484384891afd03fe39e828d000a1d641d980eb0542156406581d70886169c07a80bd05d609ec3bb85870a76047c68e80ff0eca19341ae8287057a1994159844105ba45ec6e140ff825203fc11741af80661b64310826d035d06de14187d9090e0c9a046c31315650226044808d05d603720d7c2430d9906b636c87a683531134115916683470c4c13b411b823603d20c7c00514b202ec17c418983ba1d64234409984ee026408b418789c614ea0b5c119048a08520b4c68b0d1e2baa0b1c07302bf28b447f883506323f42055c29701550556760800503ca09da08bc11702aa2b6208bc15f15a615d408b8ad5159a03d434784251f7a2324450918b159e16ac568878f15ad045e08b8ad302bf05542c98ad882ab1e2c56b4117822e2b64099c9310025045e56b85ad0f1e2b4207ac0651f3e164c57640f3826a261a06bc00504ed029e1dd80a681ab1cf418340d1805e14d2061c1b506a502f611e8188817717540b1409383f60abc003407b86f23d6203bc49902a2391c333925d034620e4419883b11ba22ac42587ef228616fc7bc81830e3615542ab825f04c2024c359850f23dd01260f2860905ee097492989130b2a20e441980491022237442585f90d6a1ae431c817b098e0b1428481a92449015e3ac873d1d32014680181d0807f0bac53640399e5e121c78e402f8176014422e85d11cd600e401f8a2f08ee1e041c987870e5a0f642a185c702d604cc133802f04aa413477283e50b6100fe01c8e6b017611742e880770186099c01f844f04aa1f1201fc0570ba201dc01c845d01a2030c1df849304ce031401f805112620fa403d85b10412080c0b581330e821dfc01783ff07e6088405e837501aa)))) (q (q (ReplayFast.packedGroup 6 0x53c0178b1d1c1246ac66e40258036005c00289ab088e2cb457b8b05084e043c0ba85f70022009411b8d411ec604bc7198d01006e0702012caf700222c740f585031c11006e0088b37165a17741da801715ee382c0ca8091029e009400d8b05005e2c740f5804880370ed42ee8195029e382c048801715ee006c02c8b13005e004459b8af7163a07ac2a884cf1f1e450a024c4271fca3372012c3b50bba06540a78011166e2cb400b8af7000a09dc550826b00ad005e02780270bee004459b800504ee25a401283b500922a8402a8b2d0096005a02ac3e10049005e00282770022009c012804915422cdc596833d002e0c5c08b838f0749012617583f8804b176c01385f700222cdc0028277151e00940248117075204ac596805504f61b7c0f380eb025a0bac4cf8931054e32dc0488ac704ae0bd402d831506ce025a02dc839107623743f78d5f0306061415c819f037d01560088b370092045c1d4812b165a0094002827715420cf402d4049805e00142ed802500922a8402a829704ee2a3c0088b37163a05447d4884f10a620dc3f78317030605fc19e809106b501565478011166e001413b8b05005e2c740a88a211f51012601285db000a1b7c10e812d005e0ecc1c18a8f163a05448bb8cb502de06d417583f0804b2a3c2fb8011166e001413b8969021e0c140378b2d0092045c012821d154101260088b37021e0014182806f165a18242d38b1301ea1cf42ed81e7067a2ce408d862f1182233421c85911665009e0248055021e009c02e80a91c15017600280490766009c36f8055081a0c12013c0550092009c0f08011000a09dc02e88c11196212c41e8065022e494c1b38f4b0cae0ef4547830524b60494194406580ba232c41e805500920784002827700ca0c1406a82950536264c5638a3706ce0682032c05d118222ac57b8055021e01240088b370bba382c0338a7d0546053c58e87a719ba2c1202ac1e1000a09dc02a805d119620f418b405580920ecc0088b37004e2cb40f0800504ee03ac5828055151e27cc09e8aec80ab176c1d98055198501760138b2d00222cdc0f090fd00b22bda024c027165a004459b81e1000a09dc550804900b70c5c41c88c702360552024c005004e2a8459685f700222cdc13b896f12d2017454783050e7a169c5898025022e016c49886e1158e0bd43a6811b1aba0c2c1b385470aa2059c58e4025809e0124012405d809e17dc1da804b802e045c0b9804980921a2404a402783c21cec59c8027021e017441c8833106e2044446884b00ca045c1d4803f00b604ac550864100d60e2c025406b95ee2a840878011000a2a3c0e3830508120ffc38881eb0999019639d800500ca0ecc36e840d17b60c12032c00504ee0bdc1c18011166e2a841c782851f5236ec14482db077a05ec0058a8e80bb004459b8b3903c217dc002827703f62a8402e811724a624c404a8ac70d121a940608b3280bb001413b80270e7607842fb805b0c7a025451b89e7158d016e002897d0cb21764182402783c2001413b8027106e0c5a013c1fb004d00fe1d9873b0dba17fc58e88af002204ac06a81eb160a152c65c4027915e1cec0f08011166e00145508027022e0ea40958af7007e19642ee804b01223bdc6ff814f02ca169c58e92351625012e40f804b051500fe57b8aa1103e01745474027800a09dc55088db109e207c0088b37167207841c182f7050a03246dd825d1b5a0b6c59983bd0512002c35281c709e604b43868ef28023001413b8027165a004408b803f00ca07840418305037620cc4558ca1164e016c035807b01020b8458e408380ca078400282770022045c17b8027165a2ce44b78083106e0c5c189810f040207c416a8fe300d218fc42c4083804e2cb436a8b3900ca00fc5478011022e184c457878f164e016c01785a704a22c74589849303f9020601f8a8f0022045c0a88065004e2cb436a8613167225bc3c78b2704a207dc24983cf162501966508b2700b62a840138b2d093a1a240ad8415007e2a3c59c8065086e03d457b852b1fc2222c43c844f0b4e12345998457162501966508b27004e2cb40ad8415007e2a3c00282770022045c17b8b05060a019403fc1511c12227418e407b807e009c5968005038e1354195406b80b600fc0138b2d0daa1cec002812b0efa071c26a85d90655016e01f8a8f0022045c0138b2d0daa1cec0028277076602e41c485ff160a066458e403f804e2cb401f8b388023009c5968b39002200fe1bd8fe28023009c5968b39000a004439d86d512fa00fc0e384d5065617647f1403f80f62ce2013cb39000a09dc312802712622b1c01f811707520f441c8833d00b6207c035807b87323f8a035c0050c4a0cf45508a8f15ee0176204804b85b629b201fc44f0c4a2ce401f86ab019900fe4988ac716661d2c3128003000a09dc17a8027151e2ce44b784c510ca2a840f083b30db2194401f8b130036062458280a500d62bda01fc00504ee0bd401f8b051e761524085403f881a3f8a013c3b506460014025896f00ba01ec013820f031200fc2d9407b889e1b643d38b05158e012c08b86251672001459980030e9601ac1038af680d7181c002827705ee109c7e9878f0a962c9c032c02f16390176563800504ee012c08b82f7167225bc1b3805d15421b643d38b05040e2bdc21380651666) (q (ReplayFast.packedGroup 6 0xe601c8d2880271d3c009811906ce24c435380150495020e3a7800505ca03c403b408186220c0a03fc0e1068614fa010c77701350056010801480470084011407d8042189a03dc02106a101de010839680e70084117406f80421962036c021215101ae01082ec80d3008408140678042409a032c02123850176010807c80b700848bb405980421cda02ac021034d00760108a55078d002634980f4800f0074004878b003a001c641404f890203d201ac48301e9009e23e80f4804b109407a4021800e1ce400440178dae1bdc0ef401586da08a2009c0350231004600380088017372400b83a71cb1001e00980931262004401380070042002c2ed86330d2d002e0058013000e00440138015004a0e7c002807300aa1cec23b804f231a03da027c519009d002e008800b026e11da005c02700aa00940098007073e1d8c00580650b69002e0038013004a00541cf8763000a002c02d85b4801701540128013004e184430b822901ca0bc403981e10c6e094c1b3800a8023009c0128013000e0e7c00a893100b201cc008800500b6017202cc0131262019c30880270042009400385db059e01641eb870880cf001c009839f004a009c02a868d00cb1cec002830f00de07c4080857d18f10176039800501ed016e36d830f0bbe0cfc21b80aa804f0154649402592620154649805b0026009c0ad84150c260c3c003839f000a00547e883690f16019c01282e917b22f1c089807e80b700140098007073e113c01383770c260c3c02d878b15660ba400980051566001c1cf876911fe20d41af831480b71d1c3a18bd70d6208c45a14027802607c400380b500263fc4013865b0d1a004c0038027016a3fc42b2864a804f001c0098ff10c26015439d8763000a1cdc18681011f62009c0fb85b4804f004c00380550e76184c0028737061a04047d8868c800f0154009873b002a0014003802700b6017436a861304a20dfc19881d304361a0a02ec013004e01cc02d800703c20284005405b87aa016602a8784804f004c013800680ab01740098055000e016c3ab8015076a0dec2ee80270ce60b3c02c8ff512890176009805b000a01740098055000e078402d875b0eae1d643968015000a07fc2ec802700ca1a0c16780690c7e161c08780a102c501a60b7814b00e6008400381e100d2057c0878e230c95019600980550586001a02ec05305fa07fa02ac75b00b6004c0958faf0db61cac02e80650c86192411f805480cf2acc1b48b4480cb004c21b81fe80bb176c1eb83d90e11016e3ac91d680b3065c4cc819a80af0ed41d192188017001451688ff0f1620d400540139262004c2de404f800a0cc425f40159262004c00a802f073900460f080108017002c5594011800a004200ac0150ec600bc2da4015805e1d8c00a8007073e0d940f483a903f216ca00ac5d3065e1cec0178005009e0ea41e8897d0c821b541ff80150741013e3b1805707fe19042bc804e80af1d8c02b802f0b0606cc02c839f0b6624c411c40598ec6015c2c181b30ba600bc00283cd028a063c2d940578ba61cec017863d0c6e15e416f85b280ab08ec1f94011842e00140088a2c809f00bc21b858a8097013c3c840498e92048201fc1b511ad00d63b78214804731c42298278803b1d3c00e83b9162d007658d801d15f2008c3c78b150b5615d4583820d1631007658d85ad0039008e0118aea80231e3447f88350021009e1d483d1194d0096498836917c1008e3c583c9187100763c78b1480370ebc63640179b92041c140904a802309dc5e181a280170ba4046400999e600440028027002e002401781eb00162a840e3801b060a04b4058832b018a031c05980df0976007477d8ed704e609f4777401b8012005c00581c7002200bc0f58b1d15ee2a3c59b8b3900361c6c07a852b099a221c4559143029e0544116811680372ce400480170016071c008802f03d62c7457b800504ee169c589855101ea14ac266888b1aca24c4563400b8022005c01781eb15ee2cdc005813b165a182459c80f50236108c1c285410c59002e027802f163a005c57b8009151e004459b800504ee25a4582830500362cb405c8077022e00fc41b800a803700bc58e8b050a9600240028305002e2bdc54785f700222cdc13b8609044601b44518689107a0254005c9311e762b1a004c02f00362ce400b8af7004e004459b8b1d03d60024582800b00461c8459940238bba0ed424b88db11be227445982c080172c740048b050022005c0f58b390bba0ed457b8b37000a105407a91891a92351c69588868013004400b81eb167217741da8af7000a002420a80f51a92221c4558049029e065408e81708013006c39d8017004e004459b800512de008c15f86490c8e002442c810f024600941c78035053e002c20d83bd06ce026201ac35902ad009664e824514d900262ee83b50e5a1cd44928291004a0074067827306c60022012c55f0bba0ed42be8e0b032a02bc14f8a6c8037005c57b8b2d00b200bc00d810f00222cdc59685dd076a005c57b85f7000a07ac01281970122288c26786891116025441b85fd00690096008801703d62c740128b2d15ee2cdc0a78049115e22c4462888d11ba25446aa898b0e022ce2024c011002e2c7457b8b37228615441f140258036043c59685dd002e2bdc0088b37160a109c01280912432) (ReplayFast.packedGroup 6 0x50c51983db0982096413b80150ed6007400f87b51d863b5480b8ff91c5e406401d80ed11ce0dc41fe87a303c6012a00fc01f1a3633fc1548d36803f00ec03a87a30f4a218c3d8801f1e0a0004783883f056200c4756401fa27a010470d8e651cce005e01882b0802b00d48868daf203e3dfc1e0828e801f003c54f800f002216b410f400f8022002c0078437000e001413b8575003e00643b5801516562a3464e8017022d0056008805f0b5a001c005800504ee10dc00c876b003e2ebc2bf857b193a007400a8a8715122a0c54281e50072011c83140158022045c0058437000a09dc02f8baf0b0616b400b8b1f16162ca402380390029005e00882f7001615ec2bf8437003a160c20a800703ca3f240a983c31182053c01f884b00d60e3400b83bd00a1007e00f8b2b02d22cc200fc033058d00667458010801f003c008800b000e1d3c64e803f07723e4a00acf211cf605f4819400f80220014005800f0b260b4a007c011000a09dc02f800b0aea2ebc2c180070b5a3a2c00886a9008a05dc5438a891506079401c90628017004400380050b5a017c015876f003e113412382411d5e009c3bc83b3075200a4498823508b6003c00c801506720f3480e85a3102613e41a5800b021a09dc022827f00ae079419b860d1c95003e01380290752003a014c5930021009e008802b003e091c3b783f4801f00440028277022e0bdc003802b0b5a1a9c3b5868900be003a00fc01100561aa401380150d4e1dac3b78689000e00142d6805f193a09dc08b82f7001f003c08a801e801f2cac5468b11166200a40a88607001d00a64f88b24804f004402f802b0d4e0014003805308e60f343b785ad0d520a8449882ff00ca00a4013804e80530a74008402780220014015876f05421dac64e8007079a1a9c02f802912621aa417f80651b7e29d41788f430afa006c02984730b0216b402c804500da009c65f806900cd009e00882f1054211b42a1803f004d016600884f909e21de465f84e0804f016c01380591fd901a601380691f2101b6008809d0d3e39ca034c2ad211d019e2788d070272363c6b78281152901960d883f28057397c008400780220e040088e8b00221dac1dc876f041e1a9c34485e1000a16b402f893104ee327408b82f70f021b8c032801f003200ac0038cbf08d1007e3c78b21161200e42a88b1f0c0e007a032c0110ed61e04371800504ee1dbc64e811705ee1a9c344805f12ce2cc45958b11158a11a43a586070072146496b85510055016e6c78d7f1a7e4bcc6a640579522079456040078116001a015c0190055014649883670221002600480c0809f014402b8da5009e43a202bc05b00ae369a02fc5a90021016687a9109211e09a485b4051a1da36ac01390f4800f023c0034049801a0042010c02102b900d678580491e062ebc782803500b2346c97a8f08809301440248f0908ea3c12001c0110d12154c001402b8056004a001ca4f00be1874001405f8b5a004202ec49101e9016e23c80f480b311fc07a4057890e03d2028c48501e9012623d80f4808f14bc07a403988ae03d2019c69901e900c62db816e805f16dc8e240078b9a001a016c4a7000d00ae2e9800680471584003401781b2005a010c6250269007e3a492d68037019411440198ab6001a00ac3ff000d004e2e38006801f15448cd8749234d00362c9800d0b5a05342d68005001a2514096874f0b5628bc17d8c93001e0e0475a80f5002a176c757823b048e004a00ac00d0c05003e28d8076801b0054017800f0b5616b400289ab22d204b451785151cb61d3c3c28601001a0f7c1d7801b02b203e41e280c300b21aec13186110dc1005600785ad145e1d3c002812d0a2a180400a80fd00de1de407c4015800a04b43c2802f1a82015a007c74f145e003c28a892908d20384705400f9cbe28bc28a874f0f0a003400780e50a85003e3a78a2f001a1e14007851501ce150a007c005001a16b4517876f0e9e16ac1be80190d4e1aa437180f5005e24c400a82770496003c102802102f229ec5448a8700922a0a00cc74f0f0a16b4006802f22aa007c3a78a2f0a2a1e142d686a9087e111429c80190891007e51785150e9e00cc0168031003e101420386a90d4e10fc13184e300ce01e2010c02f0e9e00fc76e80d10de205b2006c00d004208f41208e8a804300843008575145e145403640218b56008417281411c6e014400685ab00420b940a080230e9e01a42d6800508de26ac71b80f503c2020c353819d08c63a2c01c8225068a1b8c01587770c0500ae07a85ad005e001c0028c6d130e03cc1af8a8b0d3204c44c88aee80470eb40414021801a16b407a802300ba176c010843f0055008e006802f0b561d3c2d6807b01ea0084011802b82321dbc1504023887e017c0c885db0dbe0c02010c1fb001b0bac006401385e605ac04081b6801b00bc3a7800d054a16ac72d85ad002614946498022802708cc00680210e9e0a942d5805b0b5a396c5178785005e004c1a4860307be00ac01189851e1a14fc00a84f7008e4d3c125405b8b5a00bc0068021018a16ac152874f00b61b64536802280db02fc131401381b60d046ad400d81ea01b451786010b5617742ed820b0bb200bc006843f00260b94334867880db01b403f8602801b00bc3a786a90372003400a824e807300e480881611a49))) (q (ReplayFast.packedGroup 4 0x4022802121da3c64188905c800700441cf820f0aea000402485af0ea6015400283b50bc60f740388003002201c42f183b5000a00040ca807d1a8d000e1f783f5059606d406d8003005e008c016801280070424039400180220e040088001000e002c150806101be15fc12d80c5086e113400f857b12621b0c3b5801b003a092a000c2a10022002c2bf857b0b5a003c30e8001003a1dac00c40018022001400f8015001615fc2d6800f25ea24c40c38a33022e017c0a1814b0a76130430e83db000e09dc0c680030a3a160c0048027007601d43d187a510c61ec40008311227a010471f8e15002e38f2000c011003e00540058583001e147497a800300be06342d68005126218741ed853b0982050c0a5857f030e28cc08b8277000e0024013800106e220fc01487e11d4900a60f28d80804f001413b82f71dfe24c40058583082a15b402e8877109a009c69080011a263434691804300ae141419a838d0c72062c8a64027862234bc1548cf6801300246a883111a2100264988143029614ec260802700023b2475e8ecb11ce0dc402b83fd0a0a1e8c0f2886316562ca4004849e804f0c447148ffb1e82239c07687a324020cec7ff401f8c76004200ac0110016003c97a805f031a018c001857f0b0615ec00380050b5a15b40c3861d0a76) (q (ReplayFast.packedGroup 3 0x163c7801101ae00340008c9d15a20bdc0018afb0e9e0ee400382a1000a009458f400581ae000457d81d5163e035c0f28004800f00440068a84800b00440008afb01ae2cec5c581130aea2e24012834e80070ed41fa800700060a6400483b5000a000405b400980220ed41fa8007000208ec68a4007876a0fd4175801100060ed41fa8001000e013407191531ada091c68a40078022002c00180490a7605d400280011a2a1aa421f8007025e03ec0228021001236e401e905c801700440018049076a0fbc0ba8001006e3454354843f000e24c498f8009800210fc024853b008a00846dc902b051e3e22003c53b01ae) (ReplayFast.packedGroup 1 0x110702004415080050006000464e874f01ae24c417483b9153e2cac581802503ca0752001c003151a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36988 : (runProg 6 (evenMask 217) (s36988,get4 s36988 0) p36988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h64 h76 h80 h84 h96 h100 h108 h111 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z7415 u80 80),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),Z4520,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),(R Z5548 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2491 108),Z6905,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,Z7599,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z4741 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1825,Z5833,Z1825,Z1825⟩,⟨Z2662,(R Z7024 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z422 65),Z3861,Z7761,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z4864 u12 12) u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),Z6723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,Z7126,Z2884,Z2884⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4116,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5274 u120 120),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u108 Z2175 108),(R Z6815 u111 111),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7259,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7454 u80 80),(R u65 Z24 65)⟩,⟨Z969,Z4571,Z969,Z969⟩,⟨Z1723,(R Z5666 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z6925,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3713,(R Z7640 u111 111),Z287⟩,⟨Z1119,(R (R Z4782 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1895,Z5978,Z1895,Z1895⟩,⟨(R Z2691 u20 20),(R Z7050 u111 111),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z483,(R (R Z3982 u12 12) u76 76),Z7810,Z483⟩,⟨Z1326,(R (R Z4884 u12 12) u76 76),Z1326,Z1326⟩,⟨Z2032,Z6741,Z2032,Z2032⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7153,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z710 7),Z4240,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u125 125),(R (R Z5360 u100 100) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2225 108),Z6837,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,(R Z7293 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7502,(R u1 Z40 1)⟩,⟨(R u84 Z1012 84),Z4631,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1760 u100 100),(R (R Z5690 u100 100) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2605,Z6954,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z319 71),Z3775,Z7677,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z4807 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨Z2755,(R Z7070 u80 80),Z2755,Z2755⟩⟩,⟨⟨Z535,(R (R Z4014 u12 12) u76 76),Z535,Z535⟩,⟨Z1361,Z4959,Z1361,Z1361⟩,⟨(R Z2080 u120 120),(R Z6761 u111 111),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,(R Z7188 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z4307,(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨(R Z1574 u32 32),(R Z5415 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6864,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z7326,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7546,Z88⟩,⟨Z1041,Z4687,Z1041,Z1041⟩,⟨Z1788,Z5739,Z1788,Z1788⟩,⟨Z2637,Z6990,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z364 71),Z3809,Z7721,(R u71 Z364 71)⟩,⟨(R (R Z1206 u8 8) u32 32),(R (R (R Z4841 u12 12) u76 76) u100 100),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨Z1961,(R Z6618 u111 111),Z1961,Z1961⟩,⟨(R Z2821 u120 120),Z7100,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z631,(R (R Z4036 u12 12) u76 76),Z631,Z631⟩,⟨Z1391,(R Z5039 u120 120),Z1391,Z1391⟩,⟨(R u121 Z2121 121),(R Z6791 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7221,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z864,(R Z4480 u100 100),Z864,Z864⟩,⟨(R u127 Z1597 127),(R Z5485 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2393 126),Z6888,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z7427 u80 80),(R u1 Z12 1)⟩,⟨Z928,Z4531,Z928,Z928⟩,⟨(R u65 Z1698 65),(R Z5578 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z6910,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3672,(R Z7609 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4746 u12 12) u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1834,(R Z5847 u120 120),Z1834,Z1834⟩,⟨Z2666,Z7029,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),Z3866,Z7777,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z4869 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1993 7),(R Z6728 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,Z7132,Z2888,Z2888⟩⟩,⟨⟨Z684,Z4211,Z684,Z684⟩,⟨Z1464,Z5293,Z1464,Z1464⟩,⟨Z2189,Z6819,Z2189,Z2189⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7267,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,(R Z7462 u80 80),(R u65 Z28 65)⟩,⟨(R u84 Z1000 84),(R Z4580 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1732,(R Z5670 u100 100),Z1732,Z1732⟩,⟨Z2570,(R Z6932 u80 80),Z2570,Z2570⟩⟩,⟨⟨Z293,Z3719,Z7647,Z293⟩,⟨Z1125,(R (R Z4790 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1900,Z6006,Z1900,Z1900⟩,⟨(R u84 Z2707 84),Z7056,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z3988 u12 12) u76 76),(R Z7820 u111 111),(R Z487 u76 76)⟩,⟨Z1337,(R (R Z4889 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2041,Z6746,Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z7160 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4248,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5379 u120 120),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u108 Z2271 108),Z6842,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3355,(R Z7297 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3586,Z7510,(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z4644,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1764 u100 100),(R (R Z5695 u100 100) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2611,Z6965,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z324 71),Z3782,Z7691,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,⟨Z2764,(R Z7075 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4019 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1373,(R Z4991 u100 100),Z1373,Z1373⟩,⟨(R u57 Z2086 57),Z6772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R Z7193 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4359 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1579 u63 63),(R Z5444 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6869,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3413,Z7334,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3635,Z7552,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4702,Z1048,Z1048⟩,⟨Z1803,Z5754,Z1803,Z1803⟩,⟨Z2645,Z6999,Z2645,Z2645⟩⟩,⟨⟨(R Z386 u80 80),Z3825,Z7741,(R Z386 u80 80)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,⟨(R Z2847 u63 63),Z7105,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z644,(R (R Z4041 u12 12) u76 76),Z644,Z644⟩,⟨Z1398,(R Z5205 u120 120),Z1398,Z1398⟩,⟨(R u121 Z2128 121),Z6798,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7233,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4491 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u96 Z1637 96),(R Z5506 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2403,Z6892,Z2403,Z2403⟩,⟨Z3452,Z7375,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R Z7437 u80 80),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),(R Z4544 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5657 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6915,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3689,Z7616,Z247⟩,⟨Z1107,(R (R Z4769 u12 12) u76 76),Z1107,Z1107⟩,⟨(R Z1844 u44 44),Z5855,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2671,Z7040,Z2671,Z2671⟩⟩,⟨⟨Z457,(R (R Z3895 u12 12) u76 76),Z7797,Z457⟩,⟨Z1302,(R (R (R Z4873 u12 12) u76 76) u120 120),Z1302,Z1302⟩,⟨(R u71 Z2007 71),(R Z6733 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2898 64),(R Z7142 u111 111),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z699 u80 80),Z4218,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5322,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2207,(R Z6826 u111 111),Z2207,Z2207⟩,⟨Z3317,Z7273,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R Z7468 u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z1004 84),Z4596,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1743,(R Z5681 u100 100),Z1743,Z1743⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6937 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z297,Z3738,Z7662,Z297⟩,⟨Z1129,(R (R Z4795 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1908,Z6074,Z1908,Z1908⟩,⟨Z2738,Z7060,Z2738,Z2738⟩⟩,⟨⟨Z491,(R (R Z3996 u12 12) u76 76),(R Z7830 u111 111),Z491⟩,⟨Z1343,(R (R (R Z4895 u12 12) u76 76) u120 120),Z1343,Z1343⟩,⟨(R Z2052 u8 8),Z6751,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 Z2961 121),(R Z7170 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4278,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5393,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6849,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3373,(R Z7301 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3594,Z7520,(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),Z4660,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1768,(R Z5700 u100 100),Z1768,Z1768⟩,⟨Z2620,Z6975,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z328 71),Z3787,Z7706,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z4819 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6422,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z7082,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z609,(R (R Z4024 u12 12) u76 76),Z609,Z609⟩,⟨Z1381,(R Z4996 u100 100),Z1381,Z1381⟩,⟨(R u57 Z2095 57),(R Z6779 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),(R (R Z7199 u80 80) u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4403,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5452 u100 100),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u126 Z2377 126),(R Z6875 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3422,Z7341,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3647,Z7572,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R Z4712 u120 120),Z1070,Z1070⟩,⟨(R Z1814 u100 100),Z5772,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z7010,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z395 1),Z3835,Z7746,(R u1 Z395 1)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z4852 u12 12) u76 76),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z1972,Z6714,Z1972,Z1972⟩,⟨(R Z2851 u63 63),Z7113,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z650,Z4084,Z650,Z650⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5250 u100 100),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6804,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u128 128),Z7243,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4502 u100 100) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5524 u100 100),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R Z2425 u63 63),Z6896,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3469,Z7383,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7447 u80 80),(R u65 Z20 65)⟩,⟨(R u84 Z947 84),Z4556,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1714,(R Z5661 u100 100),Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z6920,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z268 u8 8),Z3707,Z7625,(R Z268 u8 8)⟩,⟨Z1114,(R (R Z4775 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1879,(R Z5866 u120 120),Z1879,Z1879⟩,⟨Z2678,Z7044,Z2678,Z2678⟩⟩,⟨⟨(R Z464 u12 12),Z3967,Z7803,(R Z464 u12 12)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4878 u12 12) u76 76),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u71 Z2019 71),Z6737,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7147,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z703,Z4228,Z703,Z703⟩,⟨Z1484,(R Z5352 u100 100),Z1484,Z1484⟩,⟨(R u108 Z2217 108),Z6832,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3322,(R Z7280 u111 111),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R (R Z7476 u80 80) u111 111),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R Z4612 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1756,(R Z5685 u100 100),Z1756,Z1756⟩,⟨Z2596,(R Z6941 u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),Z3754,Z7671,(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R (R Z4802 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1920,Z6138,Z1920,Z1920⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7065 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4008 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1352,(R (R (R Z4901 u12 12) u76 76) u120 120),Z1352,Z1352⟩,⟨Z2071,Z6756,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7180,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u32 32),Z4299,(R (R (R Z779 u8 8) u12 12) u32 32),(R (R (R Z779 u8 8) u12 12) u32 32)⟩,⟨(R u126 Z1545 126),(R Z5405 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2310,Z6858,Z2310,Z2310⟩,⟨Z3380,Z7314,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3608,Z7539,(R u65 Z68 65)⟩,⟨Z1025,Z4674,Z1025,Z1025⟩,⟨Z1777,(R Z5714 u120 120),Z1777,Z1777⟩,⟨Z2632,Z6982,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z3803,Z7713,(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z4824 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,Z6542,Z1954,Z1954⟩,⟨(R u126 Z2807 126),Z7090,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z623,(R (R Z4030 u12 12) u76 76),Z623,Z623⟩,⟨Z1387,(R Z5009 u120 120),Z1387,Z1387⟩,⟨(R u121 Z2112 121),(R Z6786 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7209,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4471 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 (R u96 Z1589 96) 127),(R Z5470 u120 120),(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R u126 Z2386 126),Z6884,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z7355,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3654,Z7590,(R (R Z164 u8 8) u20 20)⟩,⟨Z1075,(R Z4724 u120 120),Z1075,Z1075⟩,⟨Z1819,Z5789,Z1819,Z1819⟩,⟨Z2658,Z7016,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z402 1),Z3841,Z7752,(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R (R Z4860 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1976,Z6718,Z1976,Z1976⟩,⟨(R u127 Z2866 127),Z7121,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z654,Z4108,Z654,Z654⟩,⟨(R u96 Z1427 96),(R Z5256 u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6810,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z7251,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u84 Z902 84),(R Z4508 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1663 1),(R Z5528 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2462 64),Z6901,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3473,(R Z7401 u80 80),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7416 u80 80),(R u1 Z5 1)⟩,⟨Z910,Z4524,Z910,Z910⟩,⟨(R u65 Z1692 65),(R Z5556 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z6906,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3666,Z7605,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z4742 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1828,(R Z5835 u120 120),Z1828,Z1828⟩,⟨Z2663,Z7025,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z424 65),Z3862,Z7768,(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z4865 u12 12) u76 76) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),Z6724,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z7129,Z2885,Z2885⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4191,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,Z5278,Z1447,Z1447⟩,⟨(R u108 Z2177 108),Z6816,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7262 u111 111),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3533,(R Z7455 u80 80),(R u65 Z25 65)⟩,⟨(R u84 Z997 84),Z4575,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1724,(R Z5667 u100 100),Z1724,Z1724⟩,⟨Z2556,Z6926,Z2556,Z2556⟩⟩,⟨⟨Z288,Z3715,Z7641,Z288⟩,⟨Z1121,(R (R (R Z4787 u12 12) u76 76) u100 100),Z1121,Z1121⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨Z2694,Z7051,Z2694,Z2694⟩⟩,⟨⟨Z484,(R (R Z3983 u12 12) u76 76),(R Z7815 u111 111),Z484⟩,⟨Z1328,(R (R Z4885 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2035,Z6742,Z2035,Z2035⟩,⟨(R u121 Z2949 121),(R Z7155 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4243 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),(R Z5361 u100 100),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2235,Z6839,Z2235,Z2235⟩,⟨Z3351,(R Z7294 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7505,(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z4636,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1761 u100 100),(R Z5691 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2607,Z6957,Z2607,Z2607⟩⟩,⟨⟨(R u71 Z320 71),Z3776,(R Z7679 u111 111),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z4809 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,Z6246,Z1925,Z1925⟩,⟨Z2757,(R Z7072 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z538,(R (R Z4015 u12 12) u76 76),Z538,Z538⟩,⟨Z1364,Z4961,Z1364,Z1364⟩,⟨(R (R Z2081 u100 100) u120 120),Z6762,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3020 57),(R Z7189 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z811,Z4308,Z811,Z811⟩,⟨(R (R Z1576 u32 32) u63 63),Z5424,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2330,(R Z6866 u111 111),Z2330,Z2330⟩,⟨Z3388,(R Z7329 u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,Z7547,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z4688,Z1044,Z1044⟩,⟨Z1790,(R Z5744 u120 120),Z1790,Z1790⟩,⟨Z2640,Z6993,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z366 71),Z3818,Z7722,(R u71 Z366 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z4842 u12 12) u76 76) u100 100),(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨Z1962,Z6622,Z1962,Z1962⟩,⟨Z2825,Z7101,Z2825,Z2825⟩⟩,⟨⟨Z632,(R (R (R Z4038 u12 12) u76 76) u120 120),Z632,Z632⟩,⟨Z1392,(R Z5044 u120 120),Z1392,Z1392⟩,⟨(R u121 Z2123 121),Z6793,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z7222,Z3071,Z3071⟩⟩,⟨⟨Z869,(R Z4484 u100 100),Z869,Z869⟩,⟨(R u127 Z1598 127),(R Z5491 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,Z7370,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R Z7428 u80 80),(R u1 Z13 1)⟩,⟨Z932,Z4535,Z932,Z932⟩,⟨(R u65 Z1700 65),(R Z5584 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3674,Z7610,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4747 u12 12) u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1837,(R Z5850 u120 120),Z1837,Z1837⟩,⟨Z2667,Z7037,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z431 65),Z3868,Z7782,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R Z4870 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1995 7),Z6729,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2895 64),Z7135,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z686,Z4212,Z686,Z686⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5295 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2200,Z6822,Z2200,Z2200⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7269 u111 111),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R Z7463 u80 80),(R u65 Z29 65)⟩,⟨(R u84 Z1001 84),Z4583,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1735,(R Z5672 u100 100),Z1735,Z1735⟩,⟨Z2576,(R Z6933 u80 80),Z2576,Z2576⟩⟩,⟨⟨Z294,Z3733,Z7650,Z294⟩,⟨Z1126,(R (R Z4792 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1902,(R Z6018 u111 111),Z1902,Z1902⟩,⟨(R (R Z2713 u100 100) u120 120),Z7057,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z3990 u12 12) u76 76),Z7821,(R Z488 u76 76)⟩,⟨Z1339,(R (R (R Z4891 u12 12) u76 76) u120 120),Z1339,Z1339⟩,⟨Z2042,Z6748,Z2042,Z2042⟩,⟨(R u121 Z2955 121),Z7161,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4267 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1533 126),Z5383,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u108 Z2274 108),Z6843,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3357,(R Z7298 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7512,(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z4652,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1765,(R Z5696 u100 100),Z1765,Z1765⟩,⟨Z2612,Z6966,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z325 71),Z3783,Z7698,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z4815 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6322 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),(R Z7076 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4020 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1375,(R Z4992 u100 100),Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z6773,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7194 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4360 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1580 96),(R Z5446 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6871 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3415,Z7336,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3642,(R Z7554 u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z4703,Z1049,Z1049⟩,⟨Z1805,Z5761,Z1805,Z1805⟩,⟨Z2646,Z7002,Z2646,Z2646⟩⟩,⟨⟨Z387,Z3827,Z7742,Z387⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z1968,Z6666,Z1968,Z1968⟩,⟨Z2848,Z7107,Z2848,Z2848⟩⟩,⟨⟨Z646,(R (R Z4042 u12 12) u76 76),Z646,Z646⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5219 u120 120),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2131,Z6799,Z2131,Z2131⟩,⟨(R u108 Z3105 108),Z7240,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z888 u20 20),(R Z4492 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u96 Z1643 96),(R Z5521 u100 100),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2412,Z6893,Z2412,Z2412⟩,⟨Z3454,Z7377,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R Z7438 u80 80),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),Z4547,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1706,(R Z5658 u100 100),Z1706,Z1706⟩,⟨(R u121 Z2538 121),(R Z6917 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z265,Z3690,Z7618,Z265⟩,⟨Z1108,(R (R (R Z4772 u12 12) u76 76) u100 100),Z1108,Z1108⟩,⟨Z1871,(R Z5857 u120 120),Z1871,Z1871⟩,⟨Z2672,Z7041,Z2672,Z2672⟩⟩,⟨⟨Z459,Z3931,Z7798,Z459⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z4874 u12 12) u76 76),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2010 71),Z6734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2901 u54 54),Z7143,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R Z700 u80 80),Z4220,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1475,(R Z5324 u120 120),Z1475,Z1475⟩,⟨(R Z2210 u44 44),Z6827,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,(R Z7275 u111 111),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R Z7469 u80 80),(R u65 Z33 65)⟩,⟨(R u84 Z1005 84),Z4598,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1744,(R Z5682 u100 100),Z1744,Z1744⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6938 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z3739,Z7665,Z298⟩,⟨(R u7 Z1132 7),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,Z6078,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),Z7061,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7840 u111 111),(R Z492 u76 76)⟩,⟨Z1346,(R (R Z4896 u12 12) u76 76),Z1346,Z1346⟩,⟨(R Z2053 u8 8),Z6752,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u121 Z2962 121),(R Z7173 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4287,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5394 u120 120),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6850,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3375,(R Z7302 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7525,(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),(R Z4662 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1770,(R (R Z5702 u100 100) u120 120),Z1770,Z1770⟩,⟨Z2623,Z6976,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z3789,Z7707,(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R Z4820 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,Z6426,Z1951,Z1951⟩,⟨(R Z2771 u125 125),Z7084,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z615,(R (R Z4026 u12 12) u76 76),Z615,Z615⟩,⟨Z1384,(R Z4997 u100 100),Z1384,Z1384⟩,⟨(R u57 Z2097 57),(R Z6782 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3047 121),(R Z7200 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4411 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1585 96),(R Z5461 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2380 126),Z6876,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z7342,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7573,Z141⟩,⟨Z1072,Z4715,Z1072,Z1072⟩,⟨(R Z1815 u100 100),(R Z5776 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z7011,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z396 1),Z3837,Z7748,(R u1 Z396 1)⟩,⟨Z1235,(R (R Z4853 u12 12) u76 76),Z1235,Z1235⟩,⟨Z1973,Z6715,Z1973,Z1973⟩,⟨(R u127 Z2862 127),Z7116,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z651,Z4088,Z651,Z651⟩,⟨(R u96 Z1421 96),(R Z5251 u100 100),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6806,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7246,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z897,(R (R Z4503 u100 100) u120 120),Z897,Z897⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5525 u100 100),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2426 u63 63),(R Z6898 u111 111),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3470,(R Z7385 u111 111),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7448 u80 80),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z4564,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1715,(R Z5663 u100 100),Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z6922,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z269 u8 8),Z3708,Z7633,(R Z269 u8 8)⟩,⟨Z1115,(R (R Z4777 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1883,(R Z5869 u120 120),Z1883,Z1883⟩,⟨Z2680,Z7046,Z2680,Z2680⟩⟩,⟨⟨Z472,(R (R Z3974 u12 12) u76 76),Z7806,Z472⟩,⟨Z1317,(R (R (R Z4880 u12 12) u76 76) u120 120),Z1317,Z1317⟩,⟨(R u71 Z2022 71),Z6738,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7149 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z704 u80 80),Z4230,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1485,(R Z5353 u100 100),Z1485,Z1485⟩,⟨(R u108 Z2219 108),Z6833,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,Z7281,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,(R Z7477 u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z1009 84),Z4614,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1757,(R Z5687 u100 100),Z1757,Z1757⟩,⟨Z2598,Z6949,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z316 7),Z3756,Z7673,(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R (R Z4803 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1921,Z6142,Z1921,Z1921⟩,⟨Z2746,Z7066,Z2746,Z2746⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4010 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1355,Z4930,Z1355,Z1355⟩,⟨(R (R Z2077 u100 100) u120 120),Z6757,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7181,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4303 u120 120),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u126 Z1546 126),(R Z5409 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6860 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z7318,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,Z7540,(R u65 Z69 65)⟩,⟨Z1028,Z4679,Z1028,Z1028⟩,⟨Z1779,(R Z5722 u120 120),Z1779,Z1779⟩,⟨Z2633,Z6984,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z333 71),Z3805,Z7716,(R u71 Z333 71)⟩,⟨Z1182,(R (R (R Z4838 u12 12) u76 76) u100 100),Z1182,Z1182⟩,⟨Z1955,Z6546,Z1955,Z1955⟩,⟨(R u126 Z2815 126),(R Z7092 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z625,(R (R Z4032 u12 12) u76 76),Z625,Z625⟩,⟨Z1388,(R Z5018 u120 120),Z1388,Z1388⟩,⟨(R u121 Z2115 121),(R Z6787 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7210,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4472 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1592 127),Z5474,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2388 126),Z6885,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7356,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3656,Z7591,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1076,(R (R Z4734 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1821,Z5798,Z1821,Z1821⟩,⟨Z2659,Z7017,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z415 65),Z3854,Z7754,(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R (R Z4861 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨(R u127 Z2868 127),Z7122,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z657,(R Z4111 u120 120),Z657,Z657⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z5265 u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u108 Z2164 108),Z6811,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3209 126),Z7252,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u84 Z903 84),Z4515,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1666 1),(R (R Z5529 u100 100) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z6902 u80 80),Z2463,Z2463⟩,⟨Z3475,(R Z7404 u80 80),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R Z7417 u80 80),(R u1 Z6 1)⟩,⟨Z915,Z4527,Z915,Z915⟩,⟨(R u65 Z1694 65),(R Z5563 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6907,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3670,Z7606,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4744 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1830,(R Z5840 u120 120),Z1830,Z1830⟩,⟨Z2664,Z7026,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z427 65),Z3863,Z7770,(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z4866 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u64 Z2886 64),Z7130,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4207 u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1458,(R Z5282 u120 120),Z1458,Z1458⟩,⟨Z2180,Z6817,Z2180,Z2180⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7265,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7459 u80 80),(R u65 Z26 65)⟩,⟨(R u84 Z998 84),Z4576,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1726,(R Z5668 u100 100),Z1726,Z1726⟩,⟨Z2560,Z6927,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3716,Z7645,Z289⟩,⟨Z1123,(R (R Z4788 u12 12) u76 76),Z1123,Z1123⟩,⟨Z1898,Z5990,Z1898,Z1898⟩,⟨(R u84 Z2696 84),Z7054,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z485,(R (R Z3984 u12 12) u76 76),Z7817,Z485⟩,⟨Z1331,(R (R (R Z4886 u12 12) u76 76) u120 120),Z1331,Z1331⟩,⟨Z2036,Z6743,Z2036,Z2036⟩,⟨(R u121 Z2951 121),Z7156,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4244 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1498 u125 125),(R Z5370 u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2241 u111 111),Z6840,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3352,(R Z7295 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3583,Z7506,(R u1 Z42 1)⟩,⟨(R u84 Z1014 84),(R Z4639 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1762 u100 100),(R Z5693 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2608,Z6963,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z321 71),Z3778,(R Z7685 u111 111),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4810 u12 12) u76 76) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,Z6266,Z1928,Z1928⟩,⟨Z2758,(R Z7073 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4016 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,(R Z4963 u120 120),Z1370,Z1370⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6764 u80 80),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3021 57),(R Z7191 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4331,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5425,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2339,Z6867,Z2339,Z2339⟩,⟨Z3390,Z7332,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3627,(R Z7549 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z4695,Z1046,Z1046⟩,⟨Z1791,(R Z5747 u120 120),Z1791,Z1791⟩,⟨Z2643,Z6994,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z367 71),Z3823,Z7725,(R u71 Z367 71)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u32 32),(R (R (R Z4843 u12 12) u76 76) u100 100),(R (R (R Z1208 u8 8) u20 20) u32 32),(R (R (R Z1208 u8 8) u20 20) u32 32)⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,⟨Z2826,Z7102,Z2826,Z2826⟩⟩,⟨⟨Z635,(R (R (R Z4039 u12 12) u76 76) u120 120),Z635,Z635⟩,⟨Z1393,(R Z5048 u120 120),Z1393,Z1393⟩,⟨(R u121 Z2125 121),Z6794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3076 64),Z7227,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨Z882,(R Z4487 u100 100),Z882,Z882⟩,⟨(R u96 Z1633 96),(R Z5500 u120 120),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2396,Z6890,Z2396,Z2396⟩,⟨Z3449,Z7371,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R Z7429 u80 80),(R u1 Z14 1)⟩,⟨Z935,Z4539,Z935,Z935⟩,⟨(R u65 Z1701 65),(R Z5653 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z6912,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,Z7612,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R (R Z4748 u12 12) u76 76) u120 120),Z1103,Z1103⟩,⟨(R Z1839 u44 44),Z5853,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2668,(R Z7038 u80 80),Z2668,Z2668⟩⟩,⟨⟨Z436,Z3875,(R Z7784 u111 111),Z436⟩,⟨Z1282,(R (R Z4871 u12 12) u76 76),Z1282,Z1282⟩,⟨(R u7 Z1996 7),Z6731,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2896 64),Z7138,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z695,Z4214,Z695,Z695⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5307 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2204,Z6823,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7270,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,(R (R Z7465 u80 80) u111 111),(R u65 Z30 65)⟩,⟨(R u84 Z1002 84),Z4590,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1736,(R (R Z5677 u100 100) u120 120),Z1736,Z1736⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6934 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3735,Z7654,Z295⟩,⟨Z1127,(R (R Z4793 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1903,Z6022,Z1903,Z1903⟩,⟨Z2719,Z7058,Z2719,Z2719⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z3992 u12 12) u76 76),(R Z7824 u111 111),(R Z489 u76 76)⟩,⟨Z1340,(R (R Z4892 u12 12) u76 76),Z1340,Z1340⟩,⟨Z2044,(R Z6749 u80 80),Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R Z7164 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),(R Z5387 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2280 108),(R Z6845 u111 111),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3359,(R Z7299 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,Z7516,(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z4655,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1766,(R Z5698 u100 100),Z1766,Z1766⟩,⟨Z2613,Z6972,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z3784,Z7699,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z4816 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6326 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),(R Z7077 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z545,(R (R Z4022 u12 12) u76 76),Z545,Z545⟩,⟨Z1378,(R Z4994 u100 100),Z1378,Z1378⟩,⟨(R u57 Z2091 57),Z6774,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),(R Z7195 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4376 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u96 Z1581 96),(R Z5447 u100 100),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2346 u125 125),Z6872,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3417,Z7337,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3644,Z7555,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z4704,Z1056,Z1056⟩,⟨Z1808,Z5770,Z1808,Z1808⟩,⟨Z2649,Z7003,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7743,(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1969,(R Z6702 u111 111),Z1969,Z1969⟩,⟨(R Z2849 u63 63),Z7108,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z647,(R (R Z4043 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z5247 u100 100),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨(R u108 Z3107 108),Z7241,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u84 Z891 84),(R Z4495 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5522 u100 100),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2423,Z6894,Z2423,Z2423⟩,⟨Z3455,Z7378,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z7445 u80 80),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z4548,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,(R Z5659 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6918,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z266,Z3691,(R Z7620 u111 111),Z266⟩,⟨Z1109,(R (R Z4773 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1873,Z5858,Z1873,Z1873⟩,⟨Z2674,Z7042,Z2674,Z2674⟩⟩,⟨⟨(R Z461 u12 12),Z3955,(R Z7800 u111 111),(R Z461 u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4876 u12 12) u76 76),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2013 71),Z6735,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z7145,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z701 u80 80),Z4224,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1476,Z5325,Z1476,Z1476⟩,⟨(R Z2212 u44 44),Z6828,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z7276,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7472 u80 80),(R u65 Z34 65)⟩,⟨(R u84 Z1006 84),Z4603,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1746,(R Z5683 u100 100),Z1746,Z1746⟩,⟨Z2587,(R Z6939 u80 80),Z2587,Z2587⟩⟩,⟨⟨(R u7 Z309 7),Z3741,Z7667,(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z4797 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z6106,Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),Z7062,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z493,(R (R Z4006 u12 12) u76 76),(R Z7846 u111 111),Z493⟩,⟨Z1347,(R (R (R Z4898 u12 12) u76 76) u120 120),Z1347,Z1347⟩,⟨(R Z2055 u8 8),Z6753,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z2963 121),Z7176,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4291,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5395,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6856,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3376,(R Z7305 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z7529,(R u65 Z66 65)⟩,⟨(R u84 Z1022 84),(R Z4663 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1771,(R Z5703 u100 100),Z1771,Z1771⟩,⟨Z2629,Z6977,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z330 71),Z3799,(R Z7709 u111 111),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z4821 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1952,Z6470,Z1952,Z1952⟩,⟨(R u126 Z2803 126),Z7088,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z620,(R (R Z4027 u12 12) u76 76),Z620,Z620⟩,⟨Z1385,(R (R Z4999 u100 100) u120 120),Z1385,Z1385⟩,⟨(R u57 Z2100 57),(R Z6783 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z7203,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4412 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5466,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u126 Z2382 126),(R Z6881 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3651,Z7581,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1073,Z4716,Z1073,Z1073⟩,⟨(R Z1816 u100 100),(R Z5783 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2656,(R Z7013 u111 111),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z398 1),Z3839,Z7749,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1974,(R Z6716 u80 80),Z1974,Z1974⟩,⟨Z2863,Z7117,Z2863,Z2863⟩⟩,⟨⟨Z652,Z4096,Z652,Z652⟩,⟨(R u84 Z1422 84),(R Z5252 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6807,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3205 126),Z7249,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z899,(R (R Z4504 u100 100) u120 120),Z899,Z899⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5526 u100 100),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2427 u63 63),Z6899,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3471,Z7386,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R (R Z7450 u80 80) u111 111),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z4567,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1717,(R Z5664 u100 100),Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6923,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z270 u8 8),Z3710,Z7636,(R Z270 u8 8)⟩,⟨Z1116,(R (R Z4778 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨Z2683,Z7047,Z2683,Z2683⟩⟩,⟨⟨Z473,(R (R Z3975 u12 12) u76 76),Z7807,Z473⟩,⟨Z1322,(R (R Z4881 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2030,Z6739,Z2030,Z2030⟩,⟨(R u57 Z2946 57),Z7150,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z705,Z4231,Z705,Z705⟩,⟨Z1487,(R Z5356 u100 100),Z1487,Z1487⟩,⟨(R u108 Z2223 108),Z6834,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3326,(R Z7284 u111 111),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z7494,(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z4615,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,(R Z5688 u100 100),Z1758,Z1758⟩,⟨Z2599,Z6952,Z2599,Z2599⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3757,(R Z7675 u111 111),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1143 7),(R (R Z4804 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1922,Z6162,Z1922,Z1922⟩,⟨Z2748,(R Z7068 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4011 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z4934 u120 120),Z1358,Z1358⟩,⟨(R Z2078 u100 100),Z6758,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7182,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z4304 u120 120),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6861,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z7320,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3610,Z7541,(R u65 Z70 65)⟩,⟨Z1032,(R Z4683 u120 120),Z1032,Z1032⟩,⟨Z1782,(R Z5729 u120 120),Z1782,Z1782⟩,⟨Z2634,Z6985,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z361 71),Z3806,Z7718,(R u71 Z361 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z4839 u12 12) u76 76) u100 100),(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨Z1957,Z6602,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z7096,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z628,(R (R Z4034 u12 12) u76 76),Z628,Z628⟩,⟨Z1389,(R Z5026 u120 120),Z1389,Z1389⟩,⟨(R u121 Z2117 121),(R Z6788 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7219,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4475 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1594 127),Z5476,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2390 126),(R Z6886 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7357,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3661,Z7592,(R (R Z189 u76 76) u100 100)⟩,⟨Z1077,(R (R Z4736 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1822,Z5803,Z1822,Z1822⟩,⟨Z2660,Z7020,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z418 65),Z3858,(R Z7756 u111 111),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z4862 u12 12) u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),Z6720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2874 u120 120),Z7123,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z663,(R Z4112 u120 120),Z663,Z663⟩,⟨(R u96 Z1433 96),Z5266,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u108 Z2166 108),Z6812,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7254 u111 111),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u84 Z904 84),Z4516,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),(R Z5530 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2464 64),Z6903,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3489,(R Z7405 u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R Z7421 u80 80),(R u1 Z7 1)⟩,⟨Z917,Z4528,Z917,Z917⟩,⟨(R u65 Z1695 65),(R Z5569 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6909,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3671,Z7607,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4745 u12 12) u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1831,Z5841,Z1831,Z1831⟩,⟨Z2665,(R Z7028 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z428 65),Z3864,Z7776,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z4868 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1992 7),Z6726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2887 64),Z7131,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z683,(R Z4208 u100 100),Z683,Z683⟩,⟨Z1461,(R Z5289 u120 120),Z1461,Z1461⟩,⟨Z2187,Z6818,Z2187,Z2187⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7266,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3545,(R Z7461 u80 80),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),(R Z4579 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1729,(R (R Z5669 u100 100) u120 120),Z1729,Z1729⟩,⟨Z2563,Z6931,Z2563,Z2563⟩⟩,⟨⟨Z290,Z3718,Z7646,Z290⟩,⟨Z1124,(R (R Z4789 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨(R u84 Z2701 84),Z7055,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z486,(R (R Z3986 u12 12) u76 76),Z7818,Z486⟩,⟨Z1336,(R (R Z4887 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2038,(R Z6745 u111 111),Z2038,Z2038⟩,⟨(R u121 Z2952 121),Z7158,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4247,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z5375,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2269 108),Z6841,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3353,(R Z7296 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7507,(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),(R Z4640 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1763,(R Z5694 u100 100),Z1763,Z1763⟩,⟨Z2610,Z6964,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z322 71),Z3780,Z7687,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z4811 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,⟨Z2761,(R Z7074 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4018 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1372,(R Z4976 u120 120),Z1372,Z1372⟩,⟨Z2083,Z6769,Z2083,Z2083⟩,⟨(R u57 Z3022 57),(R Z7192 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4358 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5428 u120 120),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6868,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3412,Z7333,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3633,Z7550,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z4699 u120 120),Z1047,Z1047⟩,⟨Z1802,(R Z5750 u120 120),Z1802,Z1802⟩,⟨Z2644,Z6995,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),Z3824,Z7735,(R u71 Z370 71)⟩,⟨(R u96 Z1210 96),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1965,(R Z6642 u111 111),Z1965,Z1965⟩,⟨Z2831,(R Z7104 u111 111),Z2831,Z2831⟩⟩,⟨⟨Z641,(R (R (R Z4040 u12 12) u76 76) u120 120),Z641,Z641⟩,⟨Z1394,(R Z5051 u120 120),Z1394,Z1394⟩,⟨(R u121 Z2126 121),Z6795,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3089 64),Z7232,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4488 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u96 Z1634 96),(R Z5503 u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2402,Z6891,Z2402,Z2402⟩,⟨Z3451,Z7372,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R Z7436 u80 80),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z4543 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5655 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R Z6914 u111 111),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3677,Z7613,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z4749 u12 12) u76 76),Z1105,Z1105⟩,⟨(R Z1843 u44 44),(R Z5854 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2669,Z7039,Z2669,Z2669⟩⟩,⟨⟨Z440,Z3881,Z7785,Z440⟩,⟨Z1288,(R (R Z4872 u12 12) u76 76),Z1288,Z1288⟩,⟨(R u7 Z1997 7),Z6732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2897,Z7139,Z2897,Z2897⟩⟩,⟨⟨Z696,Z4215,Z696,Z696⟩,⟨(R (R Z1471 u30 30) u61 61),Z5318,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2206,Z6824,Z2206,Z2206⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7272,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z7466 u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z1003 84),Z4592,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1738,(R Z5680 u100 100),Z1738,Z1738⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6936 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z296,Z3737,Z7661,Z296⟩,⟨Z1128,(R (R Z4794 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1905,Z6030,Z1905,Z1905⟩,⟨Z2735,Z7059,Z2735,Z2735⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z3995 u12 12) u76 76),Z7825,(R Z490 u76 76)⟩,⟨Z1341,(R (R Z4894 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2047,Z6750,Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z7165,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4275,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1536 126),Z5388,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6846,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3372,(R Z7300 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z7517,(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),Z4659,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1767,(R (R Z5699 u100 100) u120 120),Z1767,Z1767⟩,⟨Z2619,Z6974,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z327 71),Z3786,Z7705,(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z4817 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6342 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),(R (R Z7079 u80 80) u111 111),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z599,(R (R Z4023 u12 12) u76 76),Z599,Z599⟩,⟨Z1379,(R Z4995 u100 100),Z1379,Z1379⟩,⟨(R u57 Z2093 57),Z6777,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7196 u80 80),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z840 65),Z4399,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1582 96),(R (R Z5451 u100 100) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6873,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3418,Z7338,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R Z7558 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z4711 u120 120),Z1058,Z1058⟩,⟨(R Z1813 u100 100),(R Z5771 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2651,Z7009,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),Z3833,(R Z7745 u111 111),(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),(R (R Z4849 u12 12) u76 76),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1971,Z6713,Z1971,Z1971⟩,⟨(R Z2850 u63 63),Z7112,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z649,(R (R Z4044 u12 12) u76 76),Z649,Z649⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R Z5248 u100 100),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2145,Z6801,Z2145,Z2145⟩,⟨(R u108 Z3117 108),Z7242,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u84 Z892 84),(R Z4499 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z5523 u100 100),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R Z2424 u63 63),Z6895,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3456,Z7381,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R Z7446 u80 80),(R u65 Z19 65)⟩,⟨Z943,Z4554,Z943,Z943⟩,⟨Z1713,(R (R Z5660 u100 100) u120 120),Z1713,Z1713⟩,⟨(R u121 Z2542 121),Z6919,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z267,Z3696,Z7621,Z267⟩,⟨Z1110,(R (R Z4774 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1876,(R Z5860 u120 120),Z1876,Z1876⟩,⟨Z2677,Z7043,Z2677,Z2677⟩⟩,⟨⟨(R Z462 u12 12),(R Z3963 u120 120),Z7801,(R Z462 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4877 u12 12) u76 76),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u71 Z2016 71),Z6736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z7146,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z702 u80 80),Z4227,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1481,(R Z5337 u120 120),Z1481,Z1481⟩,⟨(R Z2213 u44 44),Z6831,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7474 u80 80),Z35⟩,⟨(R u84 Z1007 84),(R Z4610 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1755,(R (R Z5684 u100 100) u120 120),Z1755,Z1755⟩,⟨Z2590,(R Z6940 u80 80),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z314 7),Z3750,Z7668,(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨(R (R Z2743 u54 54) u61 61),Z7063,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z509,(R (R Z4007 u12 12) u76 76),(R Z7852 u111 111),Z509⟩,⟨Z1349,(R (R Z4899 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2058,Z6754,Z2058,Z2058⟩,⟨(R (R u121 Z2964 121) u125 125),Z7178,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4295,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1544 126),(R Z5400 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2295,Z6857,Z2295,Z2295⟩,⟨Z3378,Z7313,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3606,Z7533,(R u65 Z67 65)⟩,⟨Z1023,Z4668,Z1023,Z1023⟩,⟨Z1773,(R (R Z5705 u100 100) u120 120),Z1773,Z1773⟩,⟨Z2630,Z6980,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z331 71),Z3801,Z7712,(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4823 u12 12) u76 76) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1953,Z6510,Z1953,Z1953⟩,⟨(R u126 Z2806 126),Z7089,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z621,(R (R Z4028 u12 12) u76 76),Z621,Z621⟩,⟨Z1386,(R Z5000 u100 100),Z1386,Z1386⟩,⟨(R u57 Z2102 57),(R Z6785 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7204,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z849 65),Z4415,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5468,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u126 Z2384 126),Z6883,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3428,Z7347,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3653,Z7582,(R (R Z163 u8 8) u12 12)⟩,⟨Z1074,(R Z4723 u120 120),Z1074,Z1074⟩,⟨Z1817,(R Z5786 u120 120),Z1817,Z1817⟩,⟨Z2657,Z7014,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z401 1),Z3840,(R Z7751 u111 111),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R (R Z4857 u12 12) u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1975,Z6717,Z1975,Z1975⟩,⟨(R u127 Z2865 127),Z7119,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z653,Z4103,Z653,Z653⟩,⟨(R u96 (R u84 Z1425 84) 96),(R (R Z5255 u100 100) u120 120),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6808,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7250,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u84 Z901 84),(R Z4507 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,(R Z5527 u100 100),Z1659,Z1659⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,⟨Z3472,Z7387,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R Z7451 u80 80),(R u65 Z23 65)⟩,⟨Z958,Z4568,Z958,Z958⟩,⟨Z1720,(R Z5665 u100 100),Z1720,Z1720⟩,⟨(R u121 Z2550 121),Z6924,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z285,Z3712,Z7637,Z285⟩,⟨Z1118,(R (R (R Z4781 u12 12) u76 76) u120 120),Z1118,Z1118⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R Z2689 u20 20),Z7048,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z476,(R (R Z3976 u12 12) u76 76),(R Z7809 u111 111),Z476⟩,⟨Z1325,(R (R Z4883 u12 12) u76 76),Z1325,Z1325⟩,⟨Z2031,Z6740,Z2031,Z2031⟩,⟨(R u57 Z2947 57),Z7152,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u125 125),(R Z5357 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2224 108),(R Z6836 u111 111),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3331,Z7285,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7495,(R u1 Z39 1)⟩,⟨(R u84 Z1011 84),Z4624,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1759 u100 100),(R Z5689 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,Z6953,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z318 71),Z3763,Z7676,(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z4806 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1923,Z6202,Z1923,Z1923⟩,⟨Z2749,(R Z7069 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z519,(R (R Z4012 u12 12) u76 76),Z519,Z519⟩,⟨Z1359,(R Z4949 u120 120),Z1359,Z1359⟩,⟨(R (R Z2079 u100 100) u120 120),Z6759,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7185 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u32 32),Z4305,(R (R (R Z783 u8 8) u12 12) u32 32),(R (R (R Z783 u8 8) u12 12) u32 32)⟩,⟨Z1565,Z5413,Z1565,Z1565⟩,⟨(R (R Z2319 u46 46) u61 61),Z6863,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z7325,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3611,(R Z7543 u111 111),(R u65 Z71 65)⟩,⟨Z1038,(R Z4684 u120 120),Z1038,Z1038⟩,⟨Z1787,Z5736,Z1787,Z1787⟩,⟨Z2635,Z6986,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),Z3808,(R Z7720 u111 111),(R u71 Z363 71)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R (R Z4840 u12 12) u76 76) u100 100),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z1960,Z6606,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7098,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z629,(R (R Z4035 u12 12) u76 76),Z629,Z629⟩,⟨Z1390,(R Z5033 u120 120),Z1390,Z1390⟩,⟨(R u121 Z2119 121),(R (R Z6790 u80 80) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7220,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4476 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1595 127),(R Z5478 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2391 126),Z6887,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R Z7359 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z194,Z3663,(R Z7594 u111 111),Z194⟩,⟨Z1079,(R (R (R Z4739 u12 12) u76 76) u100 100),Z1079,Z1079⟩,⟨Z1824,(R Z5814 u120 120),Z1824,Z1824⟩,⟨Z2661,Z7022,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),Z3859,Z7757,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z4863 u12 12) u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z6721,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u64 Z2883 64),(R Z7125 u111 111),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4115,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),Z5270,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2173 108),Z6813,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3255 127),Z7255,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u84 Z905 84),Z4518,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1680,(R Z5539 u120 120),Z1680,Z1680⟩,⟨(R u64 Z2474 64),Z6904,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3491,(R (R Z7408 u80 80) u111 111),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36988 ok36988)
