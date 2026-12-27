import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37567 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440925) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 126453166161992) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 119861129461846) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 8781559983183671934988) (lf 14832803997) (lf 14832803997))) (node (node (lf 106507) (lf 3162443) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 954857684640038936) (lf 12282355879) (lf 12282355879)) (node (lf 56630151012419) (lf 1035953266137808996) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029808136231) (lf 8560009908611962896406) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 15906218125) (lf 6715425576528734748700) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323589) (lf 6125012661583527231496) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 7305703374689027883040) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143619768329) (lf 98965375221812) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638441930775) (lf 8412670159695316156468) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 7674755336560062316552) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7305766433879904206896) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1138823) (lf 3260715) (lf 1138823) (lf 1138823)) (node (lf 53328528777241) (lf 116555749425163) (lf 53328528777241) (lf 53328528777241)) (node (lf 860289795624386718) (lf 15033303136) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843421) (lf 7674539170375017906196) (lf 1843421) (lf 1843421))) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450121) (lf 1026922976333217816) (lf 1450121) (lf 1450121)) (node (lf 40136939708425) (lf 1103490771497566246) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 8560117995003019984918) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013707411) (lf 98965106622488) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 8560009900915381501960) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 8781532972581023940640) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85231410240267290920763402) (lf 1035927979182309430) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 7674512144379207122956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510730430) (lf 7674737348549831868472) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 3422871587) (lf 123154631360608) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 981901273039798344) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 7674638249566820237332) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 3375461) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 123151745351704) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 6493884492663606050824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 7010483408616565243930) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840614172431630340) (lf 123151744958475) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 7305676339897124077576) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 8781478932684030279718) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 14227767307) (lf 1286173) (lf 1286173)) (node (lf 1405189058262908980) (lf 12483166266) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14430134471) (lf 7674539165976971395084) (lf 14430134471) (lf 14430134471)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3244351) (lf 581639) (lf 581639)) (node (lf 1482925) (lf 136347495825419) (lf 1482925) (lf 1482925)) (node (lf 117111747289221) (lf 126451354222664) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 7674755343157132083220) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695919) (lf 3506539) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458380) (lf 1035945568885194776) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1679437) (lf 7674512142180183867400) (lf 1679437) (lf 1679437)) (node (lf 130307900334251) (lf 7453367395972985421850) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 47830836387863) (lf 11543830572) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579221) (lf 819754095744565300) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912791199888) (lf 8560117987306438590472) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147495) (lf 7674674290458467172394) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 15704612970) (lf 103914386186381) (lf 103914386186381)) (node (lf 105016045559979) (lf 917576) (lf 105016045559979) (lf 105016045559979)) (node (lf 190221619118106) (lf 6789194529629104635916) (lf 190221619118106) (lf 190221619118106)) (lf 3178773)))) (node (node (node (node (lf 155659) (lf 3244321) (lf 155659) (lf 155659)) (node (lf 4228112407) (lf 136347495497739) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 128657222615126) (lf 1564735) (lf 1564735)) (node (lf 1843419) (lf 6789077440436839301140) (lf 1843419) (lf 1843419))) (node (node (lf 1155211) (lf 3375437) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 12080021528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 1117019159479058534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 7674593214670058078230) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879587985) (lf 3539321) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 8486313007608072929308) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 7231817306008113594376) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897103) (lf 7453313356075991760928) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 31338296188949) (lf 1035926879402246196) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424633159703) (lf 963869283820683316) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 8781695088973470040072) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 7674728336952530599984) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1204363) (lf 3457325) (lf 1204363) (lf 1204363)) (node (lf 10625756950164884619280) (lf 1117010364392734806) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 15301738596) (lf 5033746499) (lf 5033746499)) (node (lf 1843361) (lf 7010483405318030360596) (lf 1843361) (lf 1843361))) (node (node (lf 112711552966797) (lf 3408215) (lf 112711552966797) (lf 112711552966797)) (node (lf 1908873) (lf 13690830872) (lf 1908873) (lf 1908873)) (node (lf 57729796874309) (lf 1103492972131467326) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 7674728322658879438870) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 102263909990424) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 954848888547246108) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 6789149491433807593480) (lf 14027448519) (lf 14027448519)) (node (lf 7584211025) (lf 8781541979780278698016) (lf 7584211025) (lf 7584211025))) (node (node (lf 85232590957989897410068490) (lf 102263910105146) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 100063074910262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540295949585891398) (lf 5903633720499123699724) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 211114286514272) (lf 8560199078488010473528) (lf 211114286514272) (lf 211114286514272)))) (node (node (node (lf 1122437) (lf 3178809) (lf 1122437) (lf 1122437)) (node (lf 1466531) (lf 125351842578443) (lf 1466531) (lf 1466531)) (node (lf 46734143692867) (lf 117655261069384) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772475619) (lf 7453313349478921994260) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187975) (lf 3506533) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 954875276826345496) (lf 102816082649251) (lf 102816082649251)) (node (lf 113813212455107) (lf 7453115184498247565320) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835916005) (lf 7674566195271317061658) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 99516339626117) (lf 126453166161944) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 8486529180390187106332) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 6789194527430081380360) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 7674728331454972461094) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 14630469643) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297269) (lf 1035930175722291258) (lf 136901614297269) (lf 136901614297269)) (node (lf 14430036119) (lf 7010483400919983849484) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 8560199085085080240196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 1876149) (lf 85766739034136) (lf 1876149) (lf 1876149)) (node (lf 954875284410613892) (lf 8486457149184428113996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307766132933) (lf 8781587009179482718228) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2214731789) (lf 3285391) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 1117012562409111576) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 5903633718300100444168) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 8560181047596826542106) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 84023517546408279848181766) (lf 918828887084204043) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856916) (lf 116560312827956) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728595) (lf 7453340364479616499720) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7453367404769078444074) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638221) (lf 1138800) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911276715) (lf 123158993305676) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569931) (lf 7305739392490930634764) (lf 14698569931) (lf 14698569931)) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 1319071) (lf 1008918473160097803) (lf 1319071) (lf 1319071)) (node (lf 1432179320012783646) (lf 125358956118106) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1794263) (lf 8559964871516177481748) (lf 1794263) (lf 1794263))) (node (node (lf 1155085) (lf 3539277) (lf 1155085) (lf 1155085)) (node (lf 1908903) (lf 1035926877187244056) (lf 1908903) (lf 1908903)) (node (lf 127008023044291) (lf 1103492968507588616) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 7674611229068567592982) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 7822239228152575868956) (lf 4228243499) (lf 4228243499)) (node (lf 8707800064226900869260) (lf 6125039683181291503624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143398363182) (lf 7305766425083811184672) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1269787) (lf 837769595577647158) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 9150422830154240180278) (lf 101717107957911) (lf 101717107957911)) (node (lf 186922681532436) (lf 6124985642184786214924) (lf 186922681532436) (lf 186922681532436)) (node (lf 1941725) (lf 8560199074089963962416) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 88521290514576) (lf 119854284357643) (lf 88521290514576) (lf 88521290514576)) (node (lf 13356277955) (lf 136354877866086) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 7674566191972782178324) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7527046286980976582794) (lf 3359067) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15637880969) (lf 15033171992) (lf 15637880969) (lf 15637880969)) (node (lf 12101532530700077023300) (lf 1103496271203270726) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454243941) (lf 8560181045397803286550) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 9060286488) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 1116978477548503068) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695947) (lf 7453232278088559411208) (lf 1695947) (lf 1695947)) (node (lf 62129454063665) (lf 8560226086891635212320) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 120407060603027) (lf 102263910432826) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 8486466144289054965814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761491) (lf 7674521151578461880332) (lf 1761491) (lf 1761491)) (node (lf 3227907) (lf 7453367415764194721854) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3309881) (lf 13221601413) (lf 13221601413)) (node (lf 15235080355) (lf 1117018061242564708) (lf 15235080355) (lf 15235080355)) (node (lf 42336097181701) (lf 119854284357704) (lf 42336097181701) (lf 42336097181701)) (node (lf 15772442787) (lf 7674701299961603538964) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302667) (lf 3457383) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 1117004865827602456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 5903624711100845686792) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355080093924) (lf 7453250302382673575962) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 810733704834072708) (lf 810733704162213916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 7453277314084833198088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 7674755353052736733222) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305586188) (lf 15033524320) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1531963) (lf 13690830920) (lf 1531963) (lf 1531963)) (node (lf 16711950549) (lf 7674566187574735667212) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 8560199086184591867974) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 981870486713761816) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 1035940071998275660) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074085041039229124) (lf 7305604289999667413014) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 15906218155) (lf 125351842578456) (lf 15906218155) (lf 15906218155)) (node (lf 1495239061920055308) (lf 6789077433839769534472) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458493610) (lf 7305658338692754096160) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 819742003734659206) (lf 1008900880973791243) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103915996995733) (lf 125356405981236) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 7453367386077380771848) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7674737340853250474026) (lf 16712130775) (lf 16712130775))) (node (node (lf 6936696433977169445004) (lf 16644137080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221098) (lf 117661971955796) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305051) (lf 7305766414088694906892) (lf 15101305051) (lf 15101305051)) (lf 3408153)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 12819095703) (lf 963886874261880843) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 136354072559706) (lf 12819325103) (lf 12819325103)) (node (lf 1761439) (lf 7010456383720266088468) (lf 1761439) (lf 1761439))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 954863182198259736) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575865442438) (lf 1103489670912180246) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127008828350631) (lf 7231952421693516349462) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3422740499) (lf 123154362793995) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 116558702215196) (lf 7449600047) (lf 7449600047)) (node (lf 1695823) (lf 7231844327605877866504) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7305793446681575456800) (lf 16040943823) (lf 16040943823))) (node (node (lf 50031738724379) (lf 100064886849590) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023663) (lf 7453367412465659838520) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 123156108132496) (lf 1035951068658057312) (lf 123156108132496) (lf 123156108132496)) (node (lf 13624729795) (lf 981896874993221704) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 7453250299084138692628) (lf 7181475939) (lf 7181475939))) (node (node (lf 385041) (lf 3490139) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 917528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 5534653800828964536328) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243913) (lf 8560226081394077073430) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 29139004465157) (lf 116557561364504) (lf 29139004465157) (lf 29139004465157)) (node (lf 1369155862660497424) (lf 8412670146501176623132) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1958095) (lf 6494019600652427411464) (lf 1958095) (lf 1958095)) (node (lf 974931) (lf 7305739406784581795878) (lf 974931) (lf 974931))) (node (node (lf 8043492070650799079562) (lf 1138760) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 66524279136309) (lf 12482838586) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761431) (lf 7010456379322219577356) (lf 1761431) (lf 1761431)) (node (lf 3350935) (lf 7674737351848366751806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 1482915) (lf 128650377510923) (lf 1482915) (lf 1482915)) (node (lf 117111747289283) (lf 1035953265466703944) (lf 117111747289283) (lf 117111747289283)) (node (lf 195720049893474) (lf 8560172037099036901396) (lf 195720049893474) (lf 195720049893474))) (node (node (lf 1433735) (lf 3359083) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 1053958868151468056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 7010429355525432049672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 7305739400187512029210) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7822230220957683957892) (lf 954848892238331932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 7231952413996934955016) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040053) (lf 7231916403891613597738) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682651) (lf 15436144742) (lf 121506840682651) (lf 121506840682651)) (node (lf 1414164371814629418) (lf 15033172040) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16644833492) (lf 7231889365801174908940) (lf 16644833492) (lf 16644833492)) (lf 3244303))) (node (node (node (lf 9740205143287027277830) (lf 3342663) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 1053928081825431576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56629748359235) (lf 9150566962934502342742) (lf 56629748359235) (lf 56629748359235)) (node (lf 65427989127207) (lf 7231844335302459260950) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5436219409) (lf 3473779) (lf 5436219409) (lf 5436219409)) (node (lf 15906250925) (lf 1117019159478976536) (lf 15906250925) (lf 15906250925)) (node (lf 130305886871749) (lf 7674521149379438624776) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 6789167519026456641568) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551422750854) (lf 1116987274916986924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058197) (lf 136351522422836) (lf 12685058197) (lf 12685058197)) (node (lf 14698586323) (lf 7453376393276635529224) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 8560226092389193351210) (lf 2023607) (lf 2023607))) (node (node (lf 8117414155484147122316) (lf 117657073008712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 855786745484361882) (lf 126458065109076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 7674737324360576057356) (lf 15101305045) (lf 15101305045)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 128649974579211) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 123159664394326) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 8560226075896518934540) (lf 14832738461) (lf 14832738461))) (node (node (lf 221195) (lf 3195211) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 1026915279751708696) (lf 15503581351) (lf 15503581351)) (node (lf 56630687883331) (lf 9150621013826612281444) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427854647335) (lf 8781370837496880168982) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486540) (lf 98966515908636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 6272586614173472079880) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 7453277327278972731424) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31338296188951) (lf 954862086377865268) (lf 31338296188951) (lf 31338296188951)) (node (lf 31339772698647) (lf 8486457135990288580660) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 8560199052099731406856) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 7453340386469849055280) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 1117009263874179083) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1597507) (lf 136354475212896) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 8559982885914686996500) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 1908913) (lf 102262098051096) (lf 1908913) (lf 1908913)) (node (lf 57729796874311) (lf 1103492970520854566) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394310) (lf 7453340372176197894166) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 98965375057944) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 128653330300956) (lf 11745452199) (lf 11745452199)) (node (lf 7449731147) (lf 8781370829800298774536) (lf 7449731147) (lf 7449731147)) (node (lf 7584211049) (lf 7453376406470775062560) (lf 7584211049) (lf 7584211049))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 128655075131446) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (node (lf 991345) (lf 8560181064089500958776) (lf 991345) (lf 991345)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 6644097059) (lf 1117015861950873696) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 116555749425224) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 8560081965106489327636) (lf 15772459235) (lf 15772459235))) (node (node (lf 647215) (lf 3391845) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 125351037042712) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 6789032397843495747592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 7231844337501482516506) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516339626131) (lf 125353386082328) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 981870488190664732) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 7453250292487068925960) (lf 62127843434569) (lf 62127843434569)) (node (lf 1666396739890462770) (lf 7453340380972290916390) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236565) (lf 14362402902) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289750364184) (lf 136351925076026) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14430134423) (lf 8559982881516640485388) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 1417349) (lf 136348770959472) (lf 1417349) (lf 1417349)) (node (lf 125907840311429) (lf 1117019159478976584) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241507) (lf 8560199058696801173524) (lf 15638241507) (lf 15638241507))) (node (node (lf 7600842271574581133446) (lf 3539307) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 164929764409356) (lf 117655261069336) (lf 164929764409356) (lf 164929764409356)) (node (lf 44535388921925) (lf 8559955857719852957704) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 8560172040397571784730) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 47832447000599) (lf 11543085067) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328549208114) (lf 102266661453876) (lf 169328549208114) (lf 169328549208114)) (node (lf 1008921229322190992) (lf 8781478916191355863048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 8560118005998136262698) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 917511) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559963) (lf 16643981384) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558295504352788506) (lf 7305703363693911605260) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195157)))) (node (node (node (node (lf 286731) (lf 3277089) (lf 286731) (lf 286731)) (node (lf 10805829787) (lf 136348770959432) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148511) (lf 14362214486) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843415) (lf 7305586274501646270484) (lf 1843415) (lf 1843415))) (node (node (lf 1269899) (lf 3440973) (lf 1269899) (lf 1269899)) (node (lf 1450151) (lf 98960878764056) (lf 1450151) (lf 1450151)) (node (lf 98531217821735768226848774) (lf 1103464381204840456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 6789167513528898502678) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 8633886960198017777692) (lf 4228259887) (lf 4228259887)) (node (lf 130305886822541) (lf 7305604282303086018568) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 7674674284960909033504) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 31337759285257) (lf 98965375549492) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 9150548929844295155764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 186922681647172) (lf 5534689831825006821388) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712016057) (lf 7453376415266868084784) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335435) (lf 3506477) (lf 1335435) (lf 1335435)) (node (lf 10625756950164750401552) (lf 1008926169741606923) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5570617411) (lf 136354743648356) (lf 5570617411) (lf 5570617411)) (node (lf 15101206689) (lf 7231844334202947633172) (lf 15101206689) (lf 15101206689))) (node (node (lf 6346382602072256233604) (lf 3424599) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 14227767320) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 1103490773510832196) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 8560172038198548529174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 1105944) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 1008892084880998428) (lf 16040452263) (lf 16040452263)) (node (lf 1712335) (lf 7010510420318724866056) (lf 1712335) (lf 1712335)) (node (lf 7584210993) (lf 7674755349754201849888) (lf 7584210993) (lf 7584210993))) (node (node (lf 87421711769747) (lf 963872583899070522) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 9150503894947532996662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540295949585891350) (lf 7231799293808627335180) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3162371) (lf 8560226100085774745656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3211577) (lf 13221568645) (lf 13221568645)) (node (lf 1859747) (lf 125353654616164) (lf 1859747) (lf 1859747)) (node (lf 46734412128323) (lf 1008926169741606984) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007363) (lf 7674674278363839266836) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 3539301) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 1008918473160097816) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206509478091) (lf 7674476113383164837896) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638257893) (lf 8560009910810986151962) (lf 15638257893) (lf 15638257893))) (node (node (lf 117108525670533) (lf 128649974185995) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 1026906484464451612) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 7010555456314998652936) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 8560172046994641551398) (lf 2023651) (lf 2023651))) (node (node (lf 1279039888305635348) (lf 14630871130) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711622839) (lf 102262098165818) (lf 16711622839) (lf 16711622839)) (node (lf 15101255893) (lf 7231844329804901122060) (lf 15101255893) (lf 15101255893)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3457347) (lf 1122313) (lf 1122313)) (node (lf 1876101) (lf 918820090991050776) (lf 1876101) (lf 1876101)) (node (lf 1026932878448541828) (lf 954875278705459276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 8781695095570539806740) (lf 15906709733) (lf 15906709733))) (node (node (lf 3288473613) (lf 3309935) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 123152819290136) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104516) (lf 6124994647185017716744) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 7674755346455666966554) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279781031942) (lf 954857684640038923) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328549208084) (lf 117659824472116) (lf 169328549208084) (lf 169328549208084)) (node (lf 5839167571) (lf 7674701293364533772296) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7674728333653995716650) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 16643981319) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 125358016593996) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698569883) (lf 7453313345080875483148) (lf 14698569883) (lf 14698569883)) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 1053954470104891403) (lf 10671579287) (lf 10671579287)) (node (lf 1432179319744348190) (lf 126458467762266) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1794255) (lf 6125012668180596998164) (lf 1794255) (lf 1794255))) (node (node (lf 42334217674757) (lf 3178833) (lf 42334217674757) (lf 42334217674757)) (node (lf 12416589991) (lf 1053941275965161496) (lf 12416589991) (lf 12416589991)) (node (lf 963883583311200390) (lf 1103509461182251016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 135805324288199) (lf 7305703369191469744150) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 3342721) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 9150404801462079504412) (lf 7449468971) (lf 7449468971)) (node (lf 8707854109071898132620) (lf 6272613635771236352008) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 7453340377673756033056) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 12214919222) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091751) (lf 12214403126) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804051) (lf 6272559594774731063308) (lf 14832804051) (lf 14832804051)) (node (lf 1941693) (lf 8781560002974881234992) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597603) (lf 3244337) (lf 1597603) (lf 1597603)) (node (lf 1008894837821505680) (lf 1117012563415990362) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 15704391786) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 8560009907512451268628) (lf 15101206689) (lf 15101206689))) (node (node (lf 7527046286980775231620) (lf 3391835) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1044936280432230536) (lf 15301640216) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532530700077023240) (lf 1103496271471706186) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66527500755045) (lf 7674755344256643710998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 9328721944) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 7822338307344378200092) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 7674593206973476683784) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 8781695102167609573408) (lf 7583965233) (lf 7583965233))) (node (node (lf 120409073885339) (lf 1116994971229945914) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 963870383332311094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 6125012663782550487052) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 7674728344649111994430) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 3326265) (lf 1220741) (lf 1220741)) (node (lf 12013887651) (lf 126453166243942) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1117012562409111624) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 7305793440084505690132) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433739) (lf 3506535) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 963886874261880856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 6124985639985762959368) (lf 129206509461699) (lf 129206509461699)) (node (lf 1925227) (lf 7305703371390492999706) (lf 1925227) (lf 1925227))) (node (node (lf 954848892909928580) (lf 10470088732) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 11543314476) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 7674638242969750470664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 8560199068592405823526) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 15301927012) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115739) (lf 14227767368) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034138836) (lf 8560009903114404757516) (lf 15034138836) (lf 15034138836)) (node (lf 3293453) (lf 8560226107782356140102) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 1008892084880637976) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 1117004865827897420) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7453178242589612261398) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3359091) (lf 5435957257) (lf 5435957257)) (node (lf 103915460059277) (lf 1117018059967332376) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 7231799291609604079624) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 7453232291282698944544) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 963857191810515078) (lf 1053936877918584843) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170901) (lf 126455917625396) (lf 12148170901) (lf 12148170901)) (node (lf 5839151171) (lf 7674728314962298044424) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7674755355251759988778) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117288054694580748428) (lf 112155286896651) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844221082) (lf 119860995244116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 7453340366678639755276) (lf 14832853205) (lf 14832853205)) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 1302679) (lf 1008922871206674443) (lf 1302679) (lf 1302679)) (node (lf 12819325087) (lf 125359358771296) (lf 12819325087) (lf 12819325087)) (node (lf 1008926177661403294) (lf 7231817312605183361044) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880999) (lf 1008906378532012056) (lf 15637880999) (lf 15637880999)) (node (lf 8486466157489704943750) (lf 1103492969447112726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 7305739397988488773654) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5570224147) (lf 136348502523915) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 119857237147676) (lf 11879702699) (lf 11879702699)) (node (lf 5436465227) (lf 7305631303900850290696) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 7453367399271520305184) (lf 16040943791) (lf 16040943791))) (node (node (lf 32437673615379) (lf 963870384875814966) (lf 32437673615379) (lf 32437673615379)) (node (lf 135802102669463) (lf 119858981978166) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804037) (lf 7231790286609372577804) (lf 14832804037) (lf 14832804037)) (node (lf 16577847487) (lf 7674728341350577111096) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 1409359877) (lf 1409359877)) (node (lf 123156108116112) (lf 1053965465221333003) (lf 123156108116112) (lf 123156108116112)) (node (lf 14161600707) (lf 1035940071326974024) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 7674611227969055965204) (lf 7181492323) (lf 7181492323))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 16643981336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50032947060803) (lf 5682227753418909384712) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755017) (lf 6125039693076896153626) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801187861) (lf 117656804573208) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 8486457122796149047324) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 6789167505832317108232) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7453313359374526644262) (lf 974899) (lf 974899))) (node (node (lf 8043618172539944263818) (lf 13691314252) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524279136281) (lf 116560715481146) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577650887) (lf 7231817308207136849932) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 7674755366246876266558) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 1876131) (lf 1117021359509012586) (lf 1876131) (lf 1876131)) (node (lf 125907840311491) (lf 125351842578504) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603338648727339076) (lf 7453376399873705295892) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 116555749425176) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 7231790284410349322248) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545428901930) (lf 7453313352777456877594) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 954862087519248516) (lf 1008892087498440732) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12550824083) (lf 100067638165556) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 7305739390291907379208) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 7305703380186586021930) (lf 2007269) (lf 2007269))) (node (node (lf 86322065875085) (lf 15435874315) (lf 86322065875085) (lf 86322065875085)) (node (lf 1414164371814629402) (lf 15301640264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (lf 3260687))) (node (node (node (lf 9731907717) (lf 3408201) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 85769423388696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834058006599) (lf 1008923971792142422) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 7305631311597431685142) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 3506547) (lf 9731940489) (lf 9731940489)) (node (lf 103915728511117) (lf 128650377510936) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 8559964864919107715080) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 7305676353091263610912) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768341) (lf 12080701492) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 954862082686779444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 7674737322161552801800) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7231952435987167510576) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615890572) (lf 123151745351691) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 128657088397396) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 8560181039900245147660) (lf 15101305037) (lf 15101305037)) (lf 3293467))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (node (lf 2080595991) (lf 7516782603) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 125358687682646) (lf 12684992669) (lf 12684992669)) (node (lf 8265136760400524181660) (lf 5682272796012252938260) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 352267) (lf 3244363) (lf 352267) (lf 352267)) (node (lf 15503646887) (lf 1116987273641295896) (lf 15503646887) (lf 15503646887)) (node (lf 56630687948871) (lf 1117018059967430756) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 7305658333195195957270) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 810733699665920028) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 6493947543058389352456) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 7231952427191074488352) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 981883683873701940) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 8634031088580233429044) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 8781559980984648679432) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484920) (lf 7305793455477668479024) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1335431) (lf 3375405) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 1026938372113596502) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 126459138850916) (lf 4765294659) (lf 4765294659)) (node (lf 15101304993) (lf 6272613642368306118676) (lf 15101304993) (lf 15101304993))) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515657) (lf 1116994970222805016) (lf 1515657) (lf 1515657)) (node (lf 44535120453641) (lf 1103492970789290026) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 7305793441184017317910) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 100064618266648) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 10469900316) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 6272640657369000624136) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 7674737335355692335136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590957989897477251082) (lf 12483354682) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 12214730806) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 8781316788803793485836) (lf 47834326425623) (lf 47834326425623)) (node (lf 991329) (lf 8781541992974418231352) (lf 991329) (lf 991329)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 1117015860944044043) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1117009263874179144) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 7231952420594004721684) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 128649974579224) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385855918090) (lf 7231754255613330292744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196226605860044900) (lf 7305631313796454940698) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 117108525670547) (lf 125351036649483) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 1008892085954936860) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 7674611221371986198536) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 7305793449980110340134) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236557) (lf 14362001419) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405189058262908952) (lf 963872580610621498) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 118211661586583) (lf 6272613637970259607564) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 8560181070686570725444) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3309887) (lf 1237127) (lf 1237127)) (node (lf 1876141) (lf 819740897712504856) (lf 1876141) (lf 1876141)) (node (lf 125908377182341) (lf 136347495825480) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681093) (lf 8781559987581718446100) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1187857) (lf 3162479) (lf 1187857) (lf 1187857)) (node (lf 164929965760524) (lf 1117010363385823256) (lf 164929965760524) (lf 164929965760524)) (node (lf 44535388921869) (lf 8781316786604770230280) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 7453376403172240179226) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84022336846697872777953286) (lf 11543863340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387139475112869908) (lf 12080185396) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123159329751184) (lf 7231979435594699227144) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147447) (lf 7453340383171314171946) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914654638229) (lf 1106032) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 116561923440716) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853195) (lf 7453277316283856453644) (lf 14832853195) (lf 14832853195)) (lf 3227925)))) (node (node (node (node (lf 548875) (lf 3293473) (lf 548875) (lf 548875)) (node (lf 10805829783) (lf 954875276826345483) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 136353804124246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843407) (lf 7453160227091591118868) (lf 1843407) (lf 1843407))) (node (node (lf 1400971) (lf 3457357) (lf 1400971) (lf 1400971)) (node (lf 1515687) (lf 963869282075574296) (lf 1515687) (lf 1515687)) (node (lf 98531217821735768159698950) (lf 1103478674856214536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 7305676347593705472022) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (node (lf 7449485359) (lf 810733702350274588) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898132676) (lf 7453178234893030866952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 8560118000500578123808) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31338296188937) (lf 1116991672695062580) (lf 31338296188937) (lf 31338296188937)) (node (lf 93696104730989123407855638) (lf 1116991671688364084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922681647124) (lf 5682263784414951669772) (lf 186922681647124) (lf 186922681647124)) (node (lf 1121531563521933496) (lf 7674737344151785357360) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597579) (lf 3522861) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 1026940568519524363) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 128658296356966) (lf 6644359235) (lf 6644359235)) (node (lf 15101305041) (lf 7305631310497920057364) (lf 15101305041) (lf 15101305041))) (node (node (lf 7526974222789667537028) (lf 3473751) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637881009) (lf 14362001432) (lf 15637881009) (lf 15637881009)) (node (lf 57729259970569) (lf 1103492972534120516) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 7453376400973216923670) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161240211) (lf 196619) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1035913683047874588) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 7231871349203642138632) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 8560199065293870940192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102815008792731) (lf 981886982408585274) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 954863184077553718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419007622332438) (lf 7305586270103599759372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 8781695115361749106744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3227961) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 1117018060974129252) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 1026940568519524424) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 8560117993903508357140) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 3359079) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 1026932871938015256) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 5534689829625983565832) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016103) (lf 7305658335394219212826) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136348821) (lf 9060614168) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 1035913683719208988) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192777) (lf 7231916385199915925512) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 7453376409769309945894) (lf 2023635) (lf 2023635))) (node (node (lf 1279039888305635340) (lf 15033491552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 1116994970222919738) (lf 16711622837) (lf 16711622837)) (node (lf 16711868629) (lf 7305631306099873546252) (lf 16711868629) (lf 16711868629)) (node (lf 3195149) (lf 8781695121958818873412) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369412741) (lf 954848888546885656) (lf 15369412741) (lf 15369412741)) (node (lf 1026937276495052932) (lf 9150548943038434689100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 5903651740395191353366) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957261) (lf 3342703) (lf 5435957261) (lf 5435957261)) (node (lf 12684992683) (lf 1035953265466703896) (lf 12684992683) (lf 12684992683)) (node (lf 1495239061920104460) (lf 6272568599774962565128) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690250) (lf 8560199061995336056858) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 100615985488019) (lf 981879282806915083) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622771) (lf 119858847760436) (lf 12416622771) (lf 12416622771)) (node (lf 6107603027) (lf 8560145008904202862600) (lf 6107603027) (lf 6107603027)) (node (lf 2040055) (lf 8560172049193664806954) (lf 2040055) (lf 2040055))) (node (node (lf 103914386137229) (lf 16644104312) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911211163) (lf 13691125836) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698504347) (lf 7674674273965792755724) (lf 14698504347) (lf 14698504347)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 112157702848523) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 128657491050586) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1794207) (lf 6272586620770541846548) (lf 1794207) (lf 1794207))) (node (node (lf 42334217805837) (lf 3244369) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 98963563118616) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 1103463281961631756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526599) (lf 7453277321781414592534) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 9059893259) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 10469572636) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 6493974564656153624584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943847) (lf 7674701306558673305632) (lf 16040943847) (lf 16040943847))) (node (node (lf 50029859676187) (lf 12214255627) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916741) (lf 6493920523659648335884) (lf 14295916741) (lf 14295916741)) (node (lf 1810621) (lf 7453340390867895566392) (lf 1810621) (lf 1810621)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123156108132508) (lf 1026943869403299936) (lf 123156108132508) (lf 123156108132508)) (node (lf 14161584323) (lf 136355146301546) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7453232284685629177876) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 3440987) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 15435874328) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 1103509465611436106) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 57731273498697) (lf 8560199059796312801302) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46731190542357) (lf 112159246352408) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 8265060165114212745244) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695943) (lf 8560036922513145774088) (lf 1695943) (lf 1695943)) (node (lf 13577312605488242360368) (lf 7453250308979743342630) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 1026920778115612726) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 6272586616372495335436) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 8560172060188781084734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 1117019160485757030) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 123152819290184) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 7453367392674450538516) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 3228009) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 1026937269984591896) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 6493920521460625080328) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 7453277323980437848090) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 954862087519248530) (lf 10469212171) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282388643) (lf 116559775957036) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461298487312) (lf 8560081958509419560968) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1728691) (lf 8781559997477323096102) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 15301640203) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 14362001480) (lf 34638576050203) (lf 34638576050203)) (node (lf 16644751572) (lf 7305658327697637818380) (lf 16644751572) (lf 16644751572)) (node (lf 3162383) (lf 8781695123058330501190) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 1026906483658555416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435608825923) (lf 9150548947436481200212) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616135) (lf 6272613643467817746454) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 1053968763756265496) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 7305586267904576503816) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 7674593220167616217120) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 963870385950048390) (lf 94565516541963) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447573) (lf 128654940913716) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586627) (lf 8560172030501967134728) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 8560199070791429079082) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615939732) (lf 116553870278667) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855787295844155546) (lf 123159530176596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 7453367388276404027404) (lf 14832853197) (lf 14832853197)) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 1564831) (lf 1035944471588290644) (lf 1564831) (lf 1564831)) (node (lf 12819292335) (lf 126458870415456) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 7305604288900155785236) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136398098442) (lf 3391829) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637733513) (lf 100063074762776) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 1103492969715548186) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 7453313350578433622038) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10134659219) (lf 85770966892568) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 5436465223) (lf 7453205256490795139080) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 7674728328156437577760) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 981884783385329718) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841255) (lf 123157516910646) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803989) (lf 7305577262904345001996) (lf 14832803989) (lf 14832803989)) (node (lf 2023615) (lf 8560172056890246201400) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 123154362925152) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 112157702848584) (lf 15235342531) (lf 15235342531)) (node (lf 6913024067) (lf 7305703368091958116372) (lf 6913024067) (lf 6913024067))) (node (node (lf 253963) (lf 3490145) (lf 253963) (lf 253963)) (node (lf 90068884532267570048622602) (lf 112155286896664) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 5903588682303826657288) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 6272613645666841002010) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 83417800140907063963435012) (lf 119855827861528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 8634031075386093895708) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 7010528434717234380808) (lf 44535523156041) (lf 44535523156041)) (node (lf 811091) (lf 7674674288259443916838) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 13690830859) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279119897) (lf 119859250413626) (lf 66524279119897) (lf 66524279119897)) (node (lf 14430036119) (lf 7305604284502109274124) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 8560199081786545356862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3162431) (lf 188423) (lf 188423)) (node (lf 15369347235) (lf 1117021358502264843) (lf 15369347235) (lf 15369347235)) (node (lf 125908377182403) (lf 1117018059967332424) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542276) (lf 7674737328758622568468) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 981902372551442456) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 7305577260705321746440) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 7453340374375221149722) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1237015) (lf 1035913685262712860) (lf 1237015) (lf 1237015)) (node (lf 6863008549520194945170) (lf 7822239241346715402292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159329751244) (lf 7453313342881852227592) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007253) (lf 7453277332776530870314) (lf 2007253) (lf 2007253))) (node (node (lf 103914386186389) (lf 15436177510) (lf 103914386186389) (lf 103914386186389)) (node (lf 1414164371814563866) (lf 15435874376) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 190221619183690) (lf 7453250294686092181516) (lf 190221619183690) (lf 190221619183690)) (lf 3293455))) (node (node (node (lf 79174032212100) (lf 3457353) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282290339) (lf 1116978477548142616) (lf 12282290339) (lf 12282290339)) (node (lf 56630151028807) (lf 1117010363386036310) (lf 56630151028807) (lf 56630151028807)) (node (lf 56631493189671) (lf 7453205264187376533526) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10805715085) (lf 3539315) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 1117021358502264856) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 8781325793804024987656) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 7453250305681208459296) (lf 15906676941) (lf 15906676941))) (node (node (lf 13745439023113) (lf 12080021515) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 98963563282484) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8560181037701221892104) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7453313364872084783152) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 125351037042699) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 14227996756) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 7674755338759085572108) (lf 15101304989) (lf 15101304989)) (lf 3326235))))) (node (node (node (node (node (lf 548869) (lf 3211553) (lf 548869) (lf 548869)) (node (lf 4228112411) (lf 9329049672) (lf 4228112411) (lf 4228112411)) (node (lf 851282596235411612) (lf 126458199326806) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15101288655) (lf 5903633724897170210836) (lf 15101288655) (lf 15101288655))) (node (node (lf 614411) (lf 3342667) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 819754091852234776) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 1053968764158951526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214755541699262988326) (lf 7453232285785140805654) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940553) (lf 3473785) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 8412526031313100505116) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 6789095448238279049224) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929895) (lf 7305739403486046912544) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143619751945) (lf 1026919680415924276) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 954862084565925940) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 8560226073697495678984) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130793) (lf 7453367408067613327408) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1597575) (lf 3440941) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652048) (lf 1035945571368353878) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 128658162139236) (lf 5033730115) (lf 5033730115)) (node (lf 1843409) (lf 6789122476433113088020) (lf 1843409) (lf 1843409))) (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (node (lf 1908921) (lf 589848) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 1103492971191943216) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 7453367393773962166294) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 12013723795) (lf 100064886702104) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 136349911810076) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 6494001586253917896712) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 8560181050895361425440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590957988797898440714) (lf 12482723851) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135801968320663) (lf 136351656640566) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 5682272791614206427148) (lf 65426780905495) (lf 65426780905495)) (node (lf 925793) (lf 7674755362948341383224) (lf 925793) (lf 925793)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 1035953267949748324) (lf 1400995) (lf 1400995)) (node (lf 42336097181763) (lf 981902372551442504) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789603) (lf 7305739396888977145876) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187979) (lf 3457381) (lf 1187979) (lf 1187979)) (node (lf 129205167038635) (lf 7516782616) (lf 129205167038635) (lf 129205167038635)) (node (lf 99740291233317385788735498) (lf 7305541231908302716936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044872) (lf 7453205266386399789082) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117110136283283) (lf 126452897726488) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 9150593952646429409308) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395977) (lf 8560054936911655288840) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 7453367402570055188518) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 14630838362) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 1008908577555415098) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 6789122472035066576908) (lf 16577650887) (lf 16577650887)) (node (lf 3293449) (lf 7674755369545411149892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 1482885) (lf 10469212184) (lf 1482885) (lf 1482885)) (node (lf 1026937276964839618) (lf 8265096220299510841420) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789637) (lf 8560226080294565445652) (lf 15369789637) (lf 15369789637))) (node (node (lf 1140957193) (lf 3244399) (lf 1140957193) (lf 1140957193)) (node (lf 11879686315) (lf 1008926169741606936) (lf 11879686315) (lf 11879686315)) (node (lf 42336231399437) (lf 5682272789415183171592) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 7674737332057157451802) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517438318590189256710) (lf 94562832187403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387139475112869908) (lf 112162266251316) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123159329734800) (lf 7305766411889671651336) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986798679) (lf 7305793452179133595690) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682645) (lf 917515) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399583387) (lf 119860458373196) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853147) (lf 7231952416195958210572) (lf 14832853147) (lf 14832853147)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 12819112095) (lf 1008918475777507404) (lf 12819112095) (lf 12819112095)) (node (lf 1432179320012849182) (lf 123159932829786) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1843359) (lf 7674521155976508391444) (lf 1843359) (lf 1843359))) (node (node (lf 1663115) (lf 3490125) (lf 1663115) (lf 1663115)) (node (lf 1368201) (lf 1026919677798285336) (lf 1368201) (lf 1368201)) (node (lf 127007486173379) (lf 1103490769484300296) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 7453250300183650320406) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 100066027552796) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 7674539163777948139528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143666798638) (lf 8781478929385495396384) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10330428900450345598996) (lf 1116991672963498036) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107957927) (lf 102266795671606) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531270608053633044) (lf 5903624713299868942348) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007277) (lf 7674755358550294872112) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 1053962166686400523) (lf 123705863938193) (lf 123705863938193)) (node (lf 97322144410151951708749891) (lf 15435956326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101304993) (lf 7453205263087864905748) (lf 15101304993) (lf 15101304993))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637815433) (lf 14630469656) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 1103509465208782916) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7674737329858134196246) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 1138712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 85769423749148) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (node (lf 7584161841) (lf 8781559994178788212768) (lf 7584161841) (lf 7584161841))) (node (node (lf 102814874558611) (lf 981886979388424203) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076626847213796245654) (lf 9150539923744552026166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949585793046) (lf 7453160222693544607756) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3195139) (lf 7305793463174249873470) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3277113) (lf 1155205) (lf 1155205)) (node (lf 12013854883) (lf 1117018059967332363) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 1035947767908483144) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 7453340371076686266388) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695889) (lf 3408231) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 112157702848536) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 5682263782215928414216) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016101) (lf 7453232287984164061210) (lf 16712016101) (lf 16712016101))) (node (node (lf 117110136283269) (lf 136348502523928) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 1116978477548830748) (lf 12148170915) (lf 12148170915)) (node (lf 53331750363153) (lf 7305703361494888349704) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 7674737338654227218470) (lf 2023603) (lf 2023603))) (node (node (lf 1279038238836817932) (lf 15033171979) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136351858475188) (lf 1116994970223247418) (lf 136351858475188) (lf 136351858475188)) (node (lf 16711950551) (lf 7453205258689818394636) (lf 16711950551) (lf 16711950551)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026919682631024772) (lf 963856087935844376) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 8412670172895966150788) (lf 8486529206778466173004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 6272586621870053474326) (lf 15906676933) (lf 15906676933))) (node (node (lf 2214731785) (lf 3457393) (lf 2214731785) (lf 2214731785)) (node (lf 11611234445) (lf 1053967664244621336) (lf 11611234445) (lf 11611234445)) (node (lf 1495237412451287052) (lf 6493929528659879837704) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690218) (lf 8781559990880253329434) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 118209782145171) (lf 1008900883591462956) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058227) (lf 123157382692916) (lf 12685058227) (lf 12685058227)) (node (lf 5704933443) (lf 7305793433487435923464) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7453376411968333201450) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 16643981323) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 136353133035596) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 8560117989505461846028) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 1302683) (lf 1117004865827602443) (lf 1302683) (lf 1302683)) (node (lf 12819325111) (lf 14630649946) (lf 12819325111) (lf 12819325111)) (node (lf 1761487) (lf 6789095454835348815892) (lf 1761487) (lf 1761487))) (node (node (lf 80999653353768227677749252) (lf 3293521) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637815463) (lf 12214255640) (lf 15637815463) (lf 15637815463)) (node (lf 1035945575395639430) (lf 1103492968776024076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 7674638250666331865110) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 117656804573195) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 112160655638556) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 6789122469836043321352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407411994831) (lf 8560145022098342395936) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029725442067) (lf 12214951990) (lf 50029725442067) (lf 50029725442067)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916693) (lf 6789068428839538032652) (lf 14295916693) (lf 14295916693)) (node (lf 134156258083004) (lf 7305793459875714990136) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505680) (lf 1026943867054456843) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 16643981424) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7674593213570546450452) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 3473755) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 15704342552) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 8781559988681230073878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801155093) (lf 116557292929048) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 918820093407363100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 8781397851398063046664) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7453277330577507614758) (lf 974947) (lf 974947))) (node (node (lf 6862900449933387776138) (lf 1105992) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 31339772813337) (lf 1116992771199991862) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761479) (lf 6789095450437302304780) (lf 1761479) (lf 1761479)) (node (lf 3326211) (lf 7453376422963449479230) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 1417379) (lf 1117019160754192486) (lf 1417379) (lf 1417379)) (node (lf 97926681079912863791333380) (lf 1117015860944044104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 7674728321559367811092) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1302663) (lf 3309929) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 1035944469373550616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 6789068426640514777096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098570) (lf 7231952423892539605018) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 954862087049461892) (lf 10470121500) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388627) (lf 11543642156) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298454544) (lf 7010591485112017682440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1108019663920054450) (lf 8560226090190170095654) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914654638235) (lf 15301959780) (lf 103914654638235) (lf 103914654638235)) (node (lf 32439015923739) (lf 14630469704) (lf 32439015923739) (lf 32439015923739)) (node (lf 16644833494) (lf 7453232280287582666764) (lf 16644833494) (lf 16644833494)) (node (lf 3211535) (lf 8781695128555888640080) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3293511) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 1035913683047514136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47833655337027) (lf 1117009263874408532) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 6789122477532624715798) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 11879686285) (lf 126451354222616) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323595) (lf 7453160220494521352200) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726117) (lf 8560036935707285307424) (lf 15906726117) (lf 15906726117))) (node (node (lf 963870386419851398) (lf 1116987273641295883) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416622741) (lf 12080513076) (lf 12416622741) (lf 12416622741)) (node (lf 14430150867) (lf 8781532959386884407304) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 8781559999676346351658) (lf 2023639) (lf 2023639))) (node (node (lf 8117414157133615939724) (lf 116557561364552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 846779546229620890) (lf 125358553464916) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 7453376395475658784780) (lf 14832853149) (lf 14832853149)) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 1053958868151468043) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 128657893703776) (lf 12819292319) (lf 12819292319)) (node (lf 193520556703776) (lf 7453178241490100633620) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 12482723864) (lf 1515697) (lf 1515697)) (node (lf 57729259987013) (lf 1103492970118201376) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 7674674279463350894614) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 85771235328024) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 125354795368476) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 7674566185375712411656) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 8560172043696106668064) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707987) (lf 1008906381149601846) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841239) (lf 125356540198966) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295802005) (lf 7453151215494289850380) (lf 14295802005) (lf 14295802005)) (node (lf 1958079) (lf 7453376419664914595896) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 123152819290123) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 1117004865827602504) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 7453277320681902964756) (lf 7181459523) (lf 7181459523))) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 90068884532267569981440010) (lf 116553870278680) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174300739) (lf 6124949611188743929864) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129454227529) (lf 6789122479731647971354) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83418980732527781374738436) (lf 123154362794008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318457409680) (lf 954848890426392604) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750412365) (lf 7231889363602151653384) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 8560118003799113007142) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 14228185172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405154423445291032) (lf 123157785346106) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 16577650839) (lf 7453178237092054122508) (lf 16577650839) (lf 16577650839)) (node (lf 3178761) (lf 8560226103384309628990) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3211583) (lf 319495) (lf 319495)) (node (lf 15369412771) (lf 136348502524016) (lf 15369412771) (lf 15369412771)) (node (lf 125908377247941) (lf 1053968763756265544) (lf 125908377247941) (lf 125908377247941)) (node (lf 195720049893444) (lf 8560181044298291658772) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (node (lf 164929965760554) (lf 1026938369496236056) (lf 164929965760554) (lf 164929965760554)) (node (lf 8634058124478159274122) (lf 7453151213295266594824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407546245291) (lf 7305793443383040573466) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 30238650343447) (lf 1116978478823964700) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 7896026217641687826484) (lf 1482805) (lf 1482805)) (node (lf 1008921229322190992) (lf 7674674271766769500168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007221) (lf 7453313361573549899818) (lf 2007221) (lf 2007221))) (node (node (lf 121506572230805) (lf 15704580202) (lf 121506572230805) (lf 121506572230805)) (node (lf 1414162721943142426) (lf 15704342600) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 190221619183642) (lf 7674611223571009454092) (lf 190221619183642) (lf 190221619183642)) (lf 3326223))) (node (node (node (lf 1138699) (lf 3490121) (lf 1138699) (lf 1138699)) (node (lf 15503515811) (lf 11543085080) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 8486529217773582450784) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391780423) (lf 7674566193072293806102) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 12684992653) (lf 136347495825432) (lf 12684992653) (lf 12684992653)) (node (lf 121510062301381) (lf 5903651732698609958920) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 6789194540624220913696) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301653) (lf 12080734260) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638441930791) (lf 7822338320538517733428) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134467) (lf 8781541966586139164680) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7674674293757002055728) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214846491) (lf 125353654517832) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 136353669906516) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 8560199054298754662412) (lf 14832804045) (lf 14832804045)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p37567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc439915f090d137e04784dea2cb019c18e80e2a2c712ac2a8515b840e020c8ad516180b6457e0038074a2bb0e1c849515b822e45661c390e6a2af0afc00781a0a2ab00e404d515381e214848a0514f8a36016c214914ea2a3016c8a7c4a5091145364498552a27f037c065913e8fbf1f7c062514b818a1f5448587bf00e945262cf85d8a28f016c0c08166a28b1b542635143a1d622528a0c4a70f67016c3d9510f8302443a844c7d50189243e844827691eb243c47a87429617025c5858816a27f18cc2b2513d8a0644ee218859f08d144e60299022a26f0f542065135a0ea01e2899c431092544c602d8078a25f06040778309212544b602d803d095a01ca849c05b217a22ec40b8275001e001484950bd80b61f1c3f790bca16342c413c486391d2218a895c117040a02141ea83870342444c85a87f6a1370054062909b0f5d44a645d8822a24f0474891512581c21592891c065043616e40b95121840e4476041911ca23f047487d487990ce21e288ec40d0342219488dc8bb0ff544663eb80c4a13b0f54062909d0341445e8768222a22b43ac3e75113822e059215cc3d50571444604282b8a21f016c077820104460594886d0b51011442e4748820970b025c59ec823161722ec3e94a93811203fc17b90da8f6b1ed444c4a7994f22a4c5c28135161529e653c8133026e2cf253ccad9027629e2459c90f1165442685a881e8fbb1f74062489d921e2272883c34506c940d640d90350669441611f90d9a1b24212881c8ff10264212880c34506c523be07e88eea1ff14b407150fd81f61ee287dc06504320e540b850e5868a439287cc0c52136207287bc90b103543d60c08070a1e708fc340827aa1e303148589084a1df23fc40950ed901243ae47f87c2a1c3017c87050e98302088a873c05d018a42cc0b550e586c609441ed48559222215285cc81d21720cda871c0472021438601d80708f9b24343e65083a1060cda86fc7d5103603140ce82bea11b1d0c84688c0a1bb040486dc04f01554326042805f047e432486cc2bb21af204486ac90d103942c68588812a1a7017c86450ad83fe071406280990faa242c3e547b98112011405547b5818a1ee43ef47ad901e205c3d687b50f7e21dc85650d18fb203123d9c0c50faa1f643d687b30f7e21cc856d0ad00e9433e47f8872a19b203c86450cb902e22ec43b50c9847e09da863c1e30461431608590c38c6608e2860c05d0072039c0c290a6a17f01740788185018a1f543ec87ad0f661efc3f590bd80e2000c0b250bb812e0cd43e690b9921a20c285bc08f0a4e038a857d0af018942d647f87eaa1671fac858c8ff0fb142be3ed869302c920d63da8834a15b001c24448ef8112078c47750ab909242a648587e6a14f01c483ac0c520ea1efa852c8e90ff1423e847880ea14708140b250a19216203a84fc90d0fe921be485886ea13b1fd484dc90d0fad425e042830701ea425a84cc05f04ea088c407890b1009425e11180c520ea20120ddc08b0375425608e81708fdb1fb44748814a127059403890918fce423e48587be8fc724343f1508d922223ca843c08d210d40960479024a1171ed440b48db921e236a844c817018a1ed43ee5087864a0b52842c23f04e9420e062882f20eb242c3ea48ef809a02aa3ddc7bb11dd06fe04581be84a341d442a424f849e09443ab50818142145a83fc199039520e64878838a0f31d7c83c507d8ece11fc2d4507b8b5e0614259507986960dea83bc2490069210e4888842a0eb244441b50738ada1632838c163071923de47b87429003200444fc905113d22c645889110ffd41be3b687a0a0db355c69d83d51a0d41ae45c88bf10b141a644d9067922222c2832c5df0e8622d448288f6a0c716a4830c89b114f2444453505f87e60fd41ac82d2a0bb0d9441f87bd8f7a228c2c6505ba0a61d5a82cc8011077241441d50578ae2177a82ac6210f2d414e01780310ca5414630180a1045e07da827c255064e0b4a826c76b02c616aa825c32505a1412619182d2a08f17fc37e845f0a19159e37c85f509a214322aec55d019e159a822c56b0b15410e00d803108d141061f983f7011a091c19282d285db091c17682d0a07714d481d503f8b921704097503d86e604840a850018872400281dc5b7202540e6047852f0872137a81bc337101e40d6485882ea0670ff41fb50318a6a086c2e4861a90bb242c42e502f819e037c119502d80d212543bd8492a057040c03e469391d21fb2345c68b0d261d5a814c7772025092e06a80db00690926124824b0ead409e034852f0925409629884dea0470ddc0a850218f16176280fc103203b0834118501b8a72038a80cc1230b0d405e2fd8512a02b14ac809c2110c354046081900f80c601f2806c11d02a5402e2fd85168477032406b8236846b08ec0658234a0131c043cb50078c5640162958564a0071db43ba86d0a003023c29784d68c6318c43cb46238c461e5a312c6250f2d3fe604784331ff13ffe2948ffd80d210c424a4ffb80c6041c03e4ff989e6149c26b4ff78a52124a7fac26d04be00d27f9c603080a1e5a7f8c6030f2d3fbe19382d49fdb09341684feb897a1b6a461c90f11853fa62fd87969fcf12f42f14fe58d3e3f7a7f1c12d03713f862bd857d00693f7e126832305113f762b885dc9fb7151c7ecc47f0961) (ReplayFast.packedGroup 6 0x1fae02f830b233a42123ecc045201d1f5e103805f070e444a223c62b202909de022806301f601f203cc4470ff23d0c7c18edd1eca35a475191a300f206040be8f131c9e03f481140798fd6045c10280f1047e020c184805f04ee393c03c91bb0fb23c4a03cc2771c9e013410280f1047e020c184805f0382078c78987e700e201e43eb803d020202847d88fbb094a12bc7db8fbd08621fce336846a8fcf081407891168faf03c403c87e70576207448687d7100e031411285190c3a15042b28fba8fcf03c4038803d1f6201e404482db015e140c7dd84a51f6e01a429a85b7223509de08b820501e208fc041830900be00ec87087bf12161eac3f3880f21be00540b382770a32108c24085a31f6e01a424d47eb822e0814078823f01060c2402f87f31e26060488181c10386393c3ecc7d921920aec339881f103a23fc48687c30fae20c40388079018a0cdc01e847d23511f660c080f1047e0c2402f808905b6013c05580b30192033c08083771f761fac47f87d9018a14747db91330b6e126e02f911b09361efc339890b219944ce019803104de411c0ac511b80e200f48998fb08fd7060402f87c30fd6204c03c914704ee12942d1867309323eda881c181022e0814041805f03461fdc3fa88ff121a1f0c3f588130fae201c0388079228e09dc0628225007a11ec3398541234d1fce07e87f302fa393c811c1e316a11fce08b820501e208fc041830900be1fcc86482bb0ce6207c40e882311fe243445d87c30fd61f5c3fd90e100e201e40b380c50346393c01b847b0a3207048118fb7004600c424a47f381fa03c4041808905b623bc727804f21c202ac3df81c112161fcc0d150f58106446a3fcc44722063cdc79a8d311d9e3a1c185808507aa081c08b9171233a1fe40d081c121ea3bcc0c0913701e2016c042830b057e436c00281011ea20a9c0388f5323031f0c39888ff10660ce287ac1c12375436e0428089057a0b6c86d47f981e2016c1ea808506161fdc3fc88ff11d21f0c41082bf057a001416d918121ea3bca8c0c05b11de460471a5171822e081c1ea8085061646dc0d081c122e2060477991bb81fa2d428b8c20701e2016c1ea830b22261f9c48587bf00b6021485e88bb104645c415f51b990ca10528dbc05b010a1fdc3fc88ff11d21fac4109113057a06040be82db1de623bc71a5103888e0c5488183871ce63a3c8d2c083040e0f5411f82bf226f2074486885f0821440e18a805f2206343476a8ed11ce603c4042823f041244bc84290931d8e204c0be88ff1c3e207c47782db0575440e18a805f0106440c103831501123d747478d43194a44bc0788efd226e424c07e8f5f02fa38e40f1804d11de02b438082350c5e18cc3cb850d06ea2e3e2cf815a96a308443148232888f111c5a88b8f1e6e3cd46988ecf1bae0c2c04283d501e200e416e82bd104622ec3e98097038207148d98ef2a20b18cc11a4b8f870e46947394b51888e44142238b510106081c5c78f371e6a375c18583d505ba0af48dac81d121a217c20a51b38c5208d25c7c2070106017c18a8b8f1aa23d7474a8de507aa08fc08b80e700720afc40f881d11fe24343d887eb10261f5c00a816b04f603148d8c4230902168c3398519235f3e2c8d6c06909352e3e18a805f01062e3c881c3d5047e40ee15f9103103d2e3e18a82070106176c7478d43225e03c477e82110c522e3c11c903b0c36042c7b785a31ee614748ad447582161592223cf431f063b747b28d691d4637cc02f8309010608fc0788205022e00e416e82bb2192207c40e88230ce623fc48688bb0f621f0c3eb88310fa6005403a80c5066e026c22384752353150c8d3cfb11f6e3ffc7dd4b51a3522d44882cecf1daa36fc768805f062a020416e910496a346a40418207234e081c041831516a23d7474a83d5047e045c88dc1a921af442c15f4b8f80be146429a853921623dbc3408f7696a30c54103808316a2446c86b8117225e3bf431482350382068c3fa890d10be104a5a8cd4319920f5416e8b8f16a246ae1fe83f4a1af0c5402f80831d1e36bc1ea908505ba435c15e51a9a3523b3c1c38e72a353020c10391a5234f3cdc79a8e871bae0c2c1ea811705ba06a415e910ba2161fe28d2c083062a0e1c74a8cf71d1e36bc07883d5047e0b7481a82bea313042c2b048659176219289bc315040e446c7478d4301e20614849511b862a017c1039189226d205e88d8816a3473d0c7c18d691d463e5418480f1030a4686102919f8706424a8ced19d1d0e0e0479d519d870e0dfc74e488790ce221a8cdc90b0fe52c2e18480eb210a0b745855199822605ec0b251978116085c8c65195841a038a87cd0f9057d3fbe0468feea327012c7fd519180be09da3edc7db018944ae02f912aa31f043429480e2a31b04348c5c52b01c546268818860a30f016c85351858e5a154a8b5c06922d5460e04290e6a30305f4038517f90de1efa8bec1c1046145ee16d8334a2f313842b051778b3e054a8bac68511ea233a8b9d10d045145162149144a2e3001403850b1a16203128b7c30f210921c64388883921a220a8b6c08d0636038a26dc08f09b545ae2de8172a2d303fc071516780b603143ea890b0f7e01d4002890ea1670314859816690e703143ea87d9121623fc3df887300e6001c243515f818a1f543ec890b11fe)) (q (ReplayFast.packedGroup 6 0x20404e42bf810a0afa263c087098d0af604282bc834f020c0d348df920a23da455c9051155211e4828846918b241446247b191fe1ec246ac8ff11a9213647f884c8fcb23fc3f248bf921642223d5c90b0f55220648588e490d3242c440485b90d2216a420c869108120b6434882c917b22fc45e48b9917e22e2457c8bf115d228e45f88a2911f22fc447487f917e21fa401c8bf100510be478842e91b323c446f48d191e22342446c8f1111921f6478887c918f23c446347b792221eda466c91111b1219e48888cc8f53219c3d448e990ce23b244cc867113122ee45d88ea91af22ec46b485191762142427c8e9109d202e474880a8f5f24343d7486d921a21b23d4c9130f511d0e47e874291e723ec3a1486b91f21d0a3dbc8f30e8510be435842e802b1edc00a47b18f6200523d7c7af00291eae3d58014a23703bc02d91d8a21b0f5410383110819437602d81ff01e2061c01d81c323b1428e02f916ea09f045c02e90a2a09707fc8e75049811a413a81ec08d209140d6046904aa057014c81e42ed811a0bb27fbc0691fed401e085900689af023c26b40b3811202ca057c089015d3f960338fe489b3023c26c44dd811e1372144c06705110b6604682d885a3023416842d3811a0b4a16ac08d05a93fb60468fec85af023416b449580d212520b8c06502e105de032817682f301940bc40ad811202b2055c089015502c604480b082eb01940ba417380ca05ca338c75b0ce116863ae85a086f71d7c1bd478d8eb21e327f1c08b1fc506e604581b8836f022c0db41bd811606f224bc069092d12660348498892701a424950278872409a7efc04b20212e160338fde9047078c8db481d8a0e1e5a409c2ff0f2d01f619690fe80f301e403e8f431f063b747b28309010608fc8e08f1301ea204c6f982dd0b7d204e7c191c11e263b748158d6903e6471472745bfa06a0aea0f9c1ff21b90316842826e80fb01e403e80c5103a3b546a88ca71e6e3d746f28083040e0c541ea823f01ce0afc40f882311fe22ec40987fb221a07cc7be87eb1e0607148e7911b1c7e0b6c2df481d861647045c28ecf1b7e3b44763808105ba08fc40e4b858616020c1038b8500be472c6a18ca51bba3bf40788039038a437485d8e3905b647640c68f5f0b7f0ddc029811d00ca05c40ba80d10b7a16d42df81570492167c13780350c8a110a8ecd11700e1472e1858065047e468c8e551d78b7a37da5c2c08306163cd46988ef31bae0f5407881c500720b745c251d5a3123dca397c72f1ee9474e66f81c71991425610680652129031603c80c51daa3cdc7ae8083040e0f5418a823f057e208c45d87fb21be3c0c8e791c51c7d473e04181150386068286fc065041a05c408890de818b01f403c80c51da23cd46a1820723823bf486e91c51c7147363278034a38b04748d2c065239543862818560a1bb03c40c381c3222e4382414c6f90f2d206e1538f748fab20f43e1c8f11051031603e8079238a01948e791a51a1a3b1c06291cd1c3d031610180f1047e017c042830b0112061c87087bf0f86242c47f87d51036202441980c5057608a4111833905b615140e090dd1dd547462de8d78a34b0c2c8d251cf861601946988ecf1de603c410383d5239238d48e6c11d2397086c0b851c9830e070c8e3c7f5044547168e08078a21b017c88651c381e243828e0c20d237f01942dc8176a37b190c37951bb8a0e18c28dbc0fd0461437e07e917d2199421637e8796a02b03f404480ad015608cc38082ff1fd101f603e8ed51e6e3d7404183d500be0c5411f82bf103e23fc40982a5210a0dfc7be47eb80ca08340b841f38106044408e81a1038e38fa03ec079202a437c3f58efd00920a947af837f00f907c60f9879503e101f6032807d152e032c0c48171023a38e28d4c81311fe444e4308412a1bf0c2c042823f0fd640ac86f8dbf1d8e0b7440ec2bb103a24344189112a1bf08fc042830b07aa0afc152881f11fe204c02f830b21be421416e91a786fe37aa8d1c111023a43348abd157038a070c6cf51579b9e071c717511b810a0f5415f882311761f4c8668003012d444e18590d8a21b0dfc84251039e12070c72450df903a2434418881f11fe204c02f830b210a0dfc78490d981ea0cd203ec06500f9435e15d882311761f4c8be8096a19b021410383d521ae068280ac30b1e6a3b3c042820707aa1fac77980f52056375c16e81c5057a208c45d87d30ff64052815c06501f6011403e47f5810a202c40388e9121a20843fa91568fd70194106817100361faa5c2cb8505791fae032902a80f301e43f58f431f063b747b28ea30612081411f90cd1e2603d413b8df3038a0a947ca838303064262866c23f01060c2402f87f91be60b7415d881f11fe204c1528f95070642123fcc04520211fae3f58ed51e6e3d7474a8083040e0f5418a823f070e46d415f47eb84ee1fe43f58ed11d1e3774075880f1dfa07148668183054a3d7a866c2070fae40ee8868222901f012480847eb8616021411f880f1ce60f5415f881f11fe204c15287eaa02b025c00181a0901f0e1c11f808500be0c2c4078dbf05ba4362407c387047e021402f830b07aa40ea3fcc30b1e6a3b3c7438dd7010a081c1ea811705ba0af441188bb0ff606840e281c71de6438c71a47b9810a03ec404881f04460aec0e082db0f71) (q (ReplayFast.packedGroup 6 0x3a1c806c395237d244e6eb91bb1e76438c698803901d60b741078307238a042c7a889131d0e04740b9900d0382025c3e790eb238201d2806c053046a172c8064913840a244c28f879f1ea9471601c82310472070404b87cf21d601c403a81851d0e18cc08e81731ea247062de84a51e9946ee6eb80eb05ba083c1838085223e0a947438d3100ba081401c91bb02163d448d981c1012e1f3c3e587d321d622fc41a80750a860cda8ddc03900ba03ac16e8307010a08c411c81c1012e1f3c3e587d321d622fc41a8075066e150c3198f5090bf07a40f587968a7b14f442f8078a27317ec11b5113a02a1e5a864c437086a1d5a80ac04f0602142c05748138602204a42fc85f1e76083c4118e35009e03f4651901503d207ac3fc8d3103161e5c811c04f060202bc37c8ab693c3013c18080af0df22bea42fc37d041e0e544118e871c6a0a9469880f102fa00ec0389091209d14f613b8d3100f2083c29e885f13c23cea7c1c50b0f2d278602780fd041e328c80a81c113c23a1c0bb860b0471278601d818b01e201c408a87c7106a1efc8cd90a9060e08140b381a30b46176c19c84470e663d4229ec2771a6203c403c820f0a7a217e4118e348a7b0ed407e820f081208c411c81c10a7a3a1c426c60b02ed14f601d8115040a05f403887bf0f8242a43f1816502ce04f41a1876b06c60e2c421883687371e2c1e740c5818a089e1808796818b03f406280ae80f301e41be884d044e3e0a1c8c1c721b5089e811884d00f20df429e90c91da23d946ee8efd040e07141c883a91ebe089c6a18039031a446a113cddd1dfa3b441cd81c501d60c241038279102a4284405882f044e1e9c485439b8ce60aa47ba86770cf63ddc7b7853722b50e466ee8efd1da207140758ca506120df41528d43007223c486e90bb1d1e38e416d806507360e4408e805306ee055c2cb82490eae2784137453d80f221348648ed12046377488980eb1eca081c041830900be203c6a180390a7a217c408908b21421f343e387dd105e01d428c83392272150c04c8f7309c246228b1c10b0abd217e7b28ddd2226350c29e8f5f007208340758ca506120df413a8279047a44e485d82db10be38e408e805302e61dfc1d58373205609bc0f281e7056619ac3cb485f81d6081c041830900be062c42f9145a0ea470a89cc20d0382071c71c811d205645140b9453d807203ac10380830612017c8b1881121161f343e387dd00ea146489c809909c214f48ea516f8c52157a8b1c30906fa09e41be916293c3191432189e10069458e01c80eb040e020c184805f10be43443ee90eb106a01d48b7833890bf00e40758309040e458c42f87bea2c7458c03a51398382071c89c8e38a36b012480751a9a35209e2889cf6507523a3c1be8207022e0a946a1803901d60c24849817d1c72444c13c8815211618a434987c702d601d42d185d30bae167c3c58f69095a3dd2889c37d0612081c08b8673054e3dd433b867b1eee3dbc29b9113216a05ac8ccc5a3093144e608e9138a193213411f8309204601e41be90c91b7e0b7415d918f903e45c687790a2a19308fc18490c9057e0aec1ea82dd1be5408e426807906fa408c7c150f38302413a811c277109a01e48798ed11a86408c77e90dd1c720df44789121a24e3a3a811c30901e24484811516f8d72206a8b1c5190ce611f47b7915b8b7a12628aad0670bb9454e2b291bb0ac1451e8e188231c71408e07e8f65040e0df4747909302fa408c71c50f3909a09dc03c837d21e6451c6b48edd1e2623c40f991519d46449c7275147847e0c241be90a31022205486a8863057e0f547638203082545163bf83aaa1e708fc184837d01fa43cc6b490a31022422c86a87c705760b6c4778e4f238605f47519133841a4472897c5bd092543ce1be90f32243083407e911d8c5208e2879c23f0612428c408908b21aa0afc15d83d505b6343473988ef01e2082485e817d1c3d436e08a89109f073e0c76a8f5d06220f5411f90cd857e432640f83b1a1de09d21d4c3a90e9e0ec2430c82f10bf2174209484d80f20df47678f431e6a3cdc1ea8311040e21346eb82dd236a0af2426cecf1e86081c79a831107aa3cdc03c837d011209dc69880f122e23a1c03290f31de61034866886110be38d442690d5009a047415f82bd047a003c16d80352242070486d80b3020243241af83771e7606341df50f39d9e45c4743820d236e43cc0f18e34a1e73b3c8b88e87041a46dc7678115040e0c441ea81c1223943360ff91c8a13303d484c45bf860e16fa864c01f226542ee04090ba96170204585490f80be243a858c05f216142b607490aca183011c8075089810e454a3d6c0610f59244e04090c092230c4486642b9810a0ae2486c0f322c5242e1858338920b021c8a248ff862a456a47ec06121e523ee100919891f301a48c748f78402451a478c201225d23b628e915091d702048aa48e5861e432203ac05b00e901c602d807080ef016c03b407380b601ca0d0c083034109d602f82748137020404d42bb810a0aea0d1c083034506a604181a88913018424440978102025a261c0870985121e0308486891b0184246448b80c2122a0d2c083034909ee02f827a84f3017c13c416b80ba05aa0b3c05d02cd05a602e816882cb01740b244c1810e1302262c087098902660408098813b) (ReplayFast.packedGroup 6 0xe7e21891ac873714f411f8085242603c41cf91fb073e484c29e807913c2033408580f1047e0c1c1cd8f1b23f2485491682dd00720aec85c881f225243ac3e980750a9223aa8fccf1b01e208fc1838085223e47e4107823f00be02146fe8daf040a045c91783d108420df4851908b0fba147c912522f857e208485281a123af07048d94f1b847e0c1c8eb8f1b05ba48bc87b82baa3af083c078823f060e48c43df922f1b3e37f401d817d00ea36bc252839523ae05da917c7bf0f9603c416e803911d6025c85c8075038e1524730439b841e03c411f8307073648bc91a87bf214243dc13a82bb06fa0b7484a91f4a46b01c4898803923ea37f408e84a523ae05ca917c20f060e48bc919d2310f7d0e6e10780f1060e48c43df8071226248bc01c911f1b5e37f48ec84af06ee0df41cd8dfea46308fc85090f7106309d415f837d106148be07891c300e200e46cf522d9bd606148938daea44b1e7c700520d895e18cc6fe51db81e208fc18388e5057642e440f86b923b5482e2e491aca30319cc8d68df6a1af03c4183808505ba00e486b4f1b9b3e062c6f549e1a41601e21cfd21301e214f402f8307010a01e4906839f13c238bc8bb8f09223e3c6c73e80cd019604041028f2b23020df4851908b244a1f72815c5db2055460688f8e7d040a08fc02f8307010a460441882bea30343549129118a2ef27847178185224e39f278dd20d00f214f4909839f13c238bc10e8f1aa05707040d14f1ba23e39f408b8205009a03c411f805f060e021478d837d2146204440a908b213e435434987dd057605ac28c82db0b4602ac0e081a30bb61e7c30d8f2f0c4e147c7954f1ba23e39f40268c9f011203c4183902b038207b40f7917705b602bc3cb90150a0e3c6c795803d054e12ac03a91811e5947a641a8338a2ef045c102823f00be0c1c04288e5057642e441090d5214a44640d091e907a20364210502b993e48aa4f0c17d031639f478488f5872a0e9610c91be873f483490980f10a7a01e447a89e11e12477c73e8219073e0404795811d009e05c41be90a321161f1c038922d007a02848bb8f1a873f3c248ef8e7d023a03c4183821900ca013c64f8089047e05c40b9837d074a0e7c8518811211643543e382bb00e244c416d803d015e3c6c28190c91e5600d425282490b663c8a4f0c05f223e39f48ec837d223e39f41028377009e03c4183808513c2033406581011e5640ac050922d0f7e489445f522d80e244c401e84af1e363cb4336859f08e140ae8e7902b05fe0fdc21049e1809e327c91581ed03de089c05789e10f2d442e0d0910b057d27864f085071e560a9c3988f2ca4570ddc02791cf015a056c18082ff245317fc3cb48f5a41a484c02780f10a7a08fc02f8307010a01e47178115238600ec3df87c10f8e428487b87ab0fc620d413a90d305760afc31e876905b60f5c914813f242e15bc8ef88f5067222a491581010e663caa915ce7d015602bc30181f50f2616ac2dc879f0de23022331c171005e09bc15986cf0cd6198c3798afca45307040c980ab117e0404913cf2b244b147c3cf8f2ea44709241375221a1d601d290bc13d242e04fa90fc5031cc148768f38796a43703c48e18071007a39528f1c17123c61bf4286866d056548663af8759079d485e880856f0f6e20da909c53d047e021490992171b9e0b7407585bea42f485c07280eb236a332290bc23f010a203c8fc8cc8a42b08fc04291f91bf9484e90682771a39484610790c2a41b483403c520f865a406a906c0fd2417083c88e5209872a2132903c67b0a3a243a902c3d12407038421052018a0e02ba8ffcfa723be3aca8fec0e5201d47ee6e791f985ba16fa8f7ccc923a647bc66f51f7902a213c1df51f59bd6477c6d751f3865a47c629b80e2a3df00fc04b51ed9e12477c73e51eb841e208a85cc30721720aea8f4c5190e12038c1968f2ea3cf013c07e82ff03d202aa8f2c2a71b05478e017812706f609ba8f0cc9b103a3aca8efc38323b3428c3f6904ea3830cb407150e183da07bc3cb50bb8cda11b27a6c8af11e520ce854904e90630f44210453d8a7a3bcc07a8079238234c485d805b01ea07fc183808510623cec0c6804f238a38d441982db23b200f47a390e1038202ac0808f511e9a44c48eec7bf0f8a1f1c45f880b106a08a42a28338a1c3063402d80f5212e088c28c880921c2476e8759130a1c3013c7a690e0a3b3016c07a8307010a01c488d87bf0f8a1f1c0e088bf101620d40558229067204042a28f5090670c1c04283350b7e20cc00291c9a1d601c28e2c1ff03864712418d1c91c6a447c7438181009a03d441882db06ee473c0e087e700e244c401e8f471e9a3d440808503015d3d3625784a51ea63d348eac59f0cda10c423647e783021f9a8e7c04d02b6054405580b3005e0404823826e90630604026805b01ea07fc1838085239e4754002803d05763d1c40f90d521d620c488c9131066e14642a190e19ea2040487051d583fe060488d51cf81ea06041bb81c102b6473c038803d0b3e3d1a8e7c30701ea472e3e38835066947260ff81c3030e471601d911aa38314f477980f504ee42ee6eb81c505ba0c1c04290bb000a16fa8ddc6fb0605244e04b8b3d057514f603c853d1bae03ac16e820f122638d40e3803f012e1f3c875880f1a6201c40c5817d1e76)))) (q (q (ReplayFast.packedGroup 6 0x111c7c74457a48214740348f8a888f03cc187805f00e21efc91888bf01b24902113c27700f2089c79a8ed11a86017c184808301e2111c71c911f1d1e081408b91eb1dfa06044238f7308ae206a436c1ed0f2d115e1bb804d103a447c74780f10612017c652902b0f7e1f0485488bf10da059c896823d002600144098101015e09bc27085030caa3da42568456a25b168c28c90a100be464433984851ede46b47ff84231ed200f43d5502b809a44c489684a71ed244f47b74847a23e3a3c7688205009a020c8118181117e1efc0389131007a12bc2528f691eea47547b744479da2102408a803b088e3bf40ff81c3030e470c3df87c123361f8c82581a3027a04fc1a283d90ada216445c85dc888f211c7b981011da204541078c9b1d1e08140be91c30f7e42a48cd81670b4618ac223902b046d211e0788ed101060c2402f88471dfa07fc0c391c30f7e22fc811c51f0f3e3dda423c0f11da2020c184805f011203f44238c9b1d1e08140be9144993703f410792090471211e91d851d00d23dba40ec10103de14140564227993604049218277076a01e42049245044e327468688471c3e013488f8e730302080440e8fc0844f326c080924501ea490c03c82272046447c8cc81812276447c02681010a76473c16d80ab015e07b40f791e0a39f08fc18382bb11ca42e440f86730cf61ae48758ead00ea3ffc01e8ea6a333447c02681ff020214ec7e082db015602bc0e081ed03de140c28391e101ea473c6564fc181ea040411f805f060e021415d88e5103e435433990eb216a446403891310a32000c01e847d0ac2140c7538fc1233223da8edc03d00e132b66568796a047408c0c3818111ea3832811c2a7009e087c080924723b60b6c05580af0a0a141c8fd81f49937408c07e924304ee01e49258c9b1a1a3bac90d8e1f223e39cc0c0924d2425486e06580cd060e061c91991c29937408c07e924b248601e464d8226a39f00f43f380709cb7039406791312436129472d84311fa316dc2494c9b81ca48ac026911f1fa2060464d8eb324a20b6c8e781ed03de494c753803d2276039406580cd060e12bc9198074a4a70ddc2cf8157005e09bc3378796a4a308fc85c873122770a9c75a4fd1a456447c02680e5238249449269253038202841538eb50fce01c4898803d094a3f2489d8fd0a4a70b6c8e7c377239d494688f91c105b601340728cb31d660ddc8e781c1014207b40f787e700e200f43cb8fc70cde09bc927c03308d548ae0ff80e50196017c18380852456493c0c381811c1a0e540bb85bd0b46396c28e84a522bd493e92682a7248d493607280cb019a0c1c25792332261492e1cd8ec6a38307fc07a823f00be0c1c04282bb11ca470440f90d50ce63acc87590b52232045c89888f70a3211f42d184991f9d48ae0f98e60a047490c13b83b500f210249229023193a34344238e1f223e39cc0c0922b03da07bc9259213854e3bb2423c23f060e061c01d91c30f7e1f0485090f70fc6013c13a90d305760afc3b482db21ca0d2405583db0382215c09e884702260e32811d245248601e4113804f054e408a8e0c307010a0aec85c881f21aa43ac88c8543226145360038486a04703d4909911f229a32d475a818106ee48ac0f681ef204601c401e8797202a3f228a6d11f03fe03d411f805f060e0214044924d03023acc257873121720b6c05784e1229a146428e851f1d5a470475b524da3b60b6c05580af0c0607b4925c0f506ee408c898912d095e32cc8898fc6a04708fc18387bf214209d41be83cf204649263ac8796a427484c923c1f31cc5484e0ff80f5043e08fc18380850112484c0c381811c1a01941ca821902ee48542de890f0cf6396a909d1db05b6484a922d243047e0c1c13b83b500f210241cd8d0d1d8e083c11c82311046070470f9209007639cc0be811323861efc3e090f70fc60afc872813ca06f0c2433b8727206e4642921c53d1d9d490610e85190a3e48fe071832d1f2548f633b867b1f2647cc7c5523b843a48ea8a6c8bf229948ee28c851f01c60cb47bb485b90b61d0a91cc02f04dd48de0a18259006947963138564844f0e6c29e8079044e033406580fb0202360407a81ff047e017c18380851e3620c63ee908b225220c2113c0790a7a0e6c8f292351922013407a81ff047e017c1838085246e360411387dd22520aec40ec2db015602bc0f681ef1039089e91b8d811922013491581ed03de48e428c8c91047e239485c86730e1236141968721044e1e5c37c80ae93c31c244f0523799220134044823f00be0c1c04292370fba22fc894889305760b6c05580af03da07bc2708797202a35c41538d830e6212a42a9523985b6207405752378a32147428f8d791b0a470610e8069238148d6026900ea45f189c2db861b092610ec2f7522d83fe207c41090d5216a429440591190346089428c85db0c3a08743cf861b1b0a168c29281671af2172467b52158a32398428f8e65043a47028f2c1ff047e0c1c8f280cd019603ec66f81c3022a442c1e8921502f633dc912c3950841485606580cd08420df41ca91d919ed47968f287d919be05ec47a8cf6a3cb08fc18391e505760b6c10f804f242702ac057860303ea1e4c8fdc403156e47e637986430ca209ba8f2c307103e43bc86987d90f3e361433b91e49e37147c4f0c79f1b09) (q (ReplayFast.packedGroup 6 0x9dc6869127047e03d404285bf05b60c2470f91c30f8a1f1c4058835067215140808eeb0f3e1cb47774545809e02ac0e087a704550e6e07a804f047e02142df82db073634342a28e1f195a033406581011dd649343f38eed00e244c401e84a51dc24754772454581ea0c2402f803b2386446c3df87c50f8e070445f880b106a02ac114833902021514775439b847e03d404285bf05b60224184805f00c603ec87e87b9038243bc84b90990446434c28c8383101a39cc41a82190672038c384832d1ddd057604e8dbf00f23b1c1078823013a36fc763853d00823b6c03c87f91a1a479c02780fd041e08fc1848e1f23861efc85090f721460aec1be838305b639cc05580af03d6478c0f58c9d0a0e487204ec53d008201e41cd809d1bd605740c181891b5e07ce8938d9e82bb37ac0ff91f50432211466481f31b3e014c0ae81c10fd521166f591f5043207fc10f804902ba07043f5915682bb03d4184805f212e088c404880d100a43bc41a90d306721c24700832d246102761cd853d008201e413b809d02ba061c0c681811cb639220aec1ff01ea08fc0428845009a057472d85bf05b632b406680cb02023dbc92687e700e244c401e84a5224e3a9c75691d51d693dbe11f83091d6604740b887eb06fa070484c4cad809a03d4184805f015602bc0e081ed03de425c111911b0a322024406803d21d643bc41a913121a60ce423e86730a863dbc281850719593dbe7e38ffd1f9d396e8938e9c971f43b4112415d908a013407a91df02ba033406581011f4e49347d487e700e244c401e84a51f3247547cf47e7861248ca0aed1df02ba211402681ff01ea2e3c7e082db015602bc0e085030fce476c7cc4b8fa3be057407a8fa723820b6c05581c10fce01c4898803d094a3e647cf89e1886216dc489c535092521160ff80f5047e0214184805f108a477c86e85bf1c1a0b6c032804f1226040473091dd1cb5244e04480ab015e070484b911b242a00f42818e54908b07cc724409d9aba02740c1818919ee449c66f409d809e07fc8ef8cf7043202740e081c319be1fae08e817102a20df41af8227a3ee428a04ec0f50612017c84b822310122034877883521a6278419c404180f2089c0208f371daa3d746f280830fd63c0c0ff80e9054a35448968039013a38fc88f913d1d290276896809c8fd73d7411f8ed5061e3794653820f054a35440738039108a38fc8d981c103ca079c3f582db00a6494c7c3913b061e12b403a87bf214248c486980d301b2033491e4845841e02740be900d1d2902761da809c8fd700e40738912813b071c08a803901ce08fc041830f00be01c43df87c1214243dc3d587e32146434c15f87690c7a0f5c90b4041844e01e429e83090fd603d40208ed11b7e08fc16e82bb103e43ac04e8e1f223e39cc1528d0d00720604038409d81ea072401f88448083010404e8ddd171e061c0c08e39223e3a3a5c7c039038a07fc88d48b3868a0f6204ec309047e027401c88b2813b07cc6cf911f06ee0a9c18480f5010607fc6d78117013a00f46fa81f31b3e06040298c971bfe2e3c0e087e7226212bc2538dfd1bee167c2948431205a124c0ab846d0b6604843338756971f014c5c7409d830208fc02f80710f7e42a485088bf0f5623dc86985190846168c2429180808301041528d42808340847b790231ede00dc11f80f5061205ec1528cc919be0b740e28041057635c489483770b3e1f4c0ab809d00621384234502b86fa1082810d0211ede408e1528cc919ee00fc88f8cdea04308fc184805f054a045c04180f519920b740e2922d05753dbe11f830911660a9466448b381ea0714422c2dd12251fae29e8309044e01e43f58ed11b7e3b1c11f82dd01d6083c15d881f225243ac3e982a51a1a00e403a88eb2172152486b810b1dd51fae29e830900be089c03c839b1bba3bf4075820f054a350c3f58845201a3a3a422c20f010608140be8e39218a377401c8f73204622fc3df8075095612bc2528f691eea3dbc02a84310b3e4084234881b88da1bf480b47eb854a350c01c820f01d6329418480710f821f343f1881b1d1e0e5488f87eb02ee38e4017801b022204a409381c7027a025c1af82db079e1dc413787570c862ada40dc03900e21efc107808300be081445f9023218a3dca29ececf0a7a3cd2113c07904ee089c79b8ed51eba354440d8f03225a40ac7c7912d01de07fc041830f047e017c1da8409228a01c43df87c12336428487b87e32146434c15f83490ed2454c74a838d223e211471f88b3022a070c09f87ab034615bc2ee5153810644f608b913ca28b0404187823f00be00dc01e8f870a0602bc16d82bb11ca207c86a867321d644647ff913108fa3e2a89ec30f047e017c03887bf2152428445f87ab02ce46c4869512d830e060471f911f1d2940ae07781ff011240ac74a8219223e38fc223c03b01de07fc041830f00e21efc22380cd246140ae08b8083205600f47c3912d0f7e44c4257913b854e3e42896c30f00be42a485088bf02ce434c28c851d0b4619cc1cf8f8aa0570c3c11f805f00e21efc85490a1117e1eac0b390d30a32147421185a32259206e76a8f5d193647ac74a8e3f02fa00ec04182051036045c187823f23b20df4815512d8ce646ba815c20f194e46dc0e081e922164814423c0fd22a5206e07e820f0112) (ReplayFast.packedGroup 6 0x422c85140c5857a0c3c02081a50c561cbc1508d69018a3472397c1c505423472315c30f047e115c1508d6907aa0e4489582bf19be33dc40f872f2129115e187823f0382115c6b483d5057e207c85a87d7203a33da22bc45705563e548ef901f1d45115e187823f07aa0afc40f90ef203e0aac76741a5857a0c3c11f808500be01043158f031d2a115c6b48cc91a3a0f5489580890fea0afc67b822510424354032861d214a44640d285190bb6086c81880e31af20c842928d8488af1f646f984571b9d3c0e31582bd047e01e46b48cc9122244ac08a8cf719be0834863472fa1de1cba315c041057a0c3c11f808500be18ac7818e951e6a35a466483d501120afc40f90d5216a44643eb851919ee019410d80e29e6b0c3c11f87d91be60f5415f881f21de0aac8d390a29e0718ac0e082bd061e08fc042805f1e0635a466483d5040e022415f881f21aa42d488c87d70a3233dc03291949e070af4187823f00823c0c6f983d5057e207c85a87d7203e36ba781c30f047e43f416d82bb103e42d4877901f05563ad4767d19d21453ad675185451f29375e10382051d4518ae0e08041101a18ac664833b1bad18ae31590c122ad18ae0e0862a9d2b081c0ff8f129baf070487e80ab1a3a01340e18cde901b0374118462b867643f215ec0411d9e01e4698880d1bae0af431580e71d2a3bcc0ff911719453a560208079101a375c15e8ecf1a620424315831f01ce00e465187c10f9a027404b4e018c6e1972651c0e7007201c2315c1c1038a3bcc08487ea857b01e4698880d1bae039c79a8ecf1e8637947678f3500f234c44068dd701ce00e40208071038a3bcc0848f43040e0f5418880e700b6020c3df919b21ee22fc15f82bd001e0b6c0d485db067e14641908f550a3e3d4431590290f41203602080ff011201e46988ecf1e6a328c4068ef301de1fe46f28f43063e380401e803b1e8e38d45498e5ba02a4382700c0ef03fe016c04180710f7e43ac854919b1c023a1c08b90f303420df41e88e3f843a1082700c0650432038c28c90d10626483c7aa4de5994e1efc0388003000a2442653c3d50622466c87b8845001e0afa406c04100f23cd4767880d194e3d0c656c31f01fe0bdc19f4ca781fe34c454981e31c6a045401d88450fee43ac02782f700e201dc05780f31ea2140c1518f47095a3d4a562c29f008121161ea82070341203602087f983822a4a3f5c20f0461115e18880c587aa0312223c31f043a46320f4c21d241d03160ff91c6813b0b6c19f407985420106020809d1efa01e40f48d51030a062c06241e99efa203c78181890306031671f91271d2901e604e8ed501063d7479b830f00be01047be80790fd635448ef8e95043207a478181ff01de03146f28039038a01c43df87c10f8a22fc3e6880b2462146404c8225019a138430e853f0abe3e3a062c0ef03fe0864041830f00be022422b81011f1e111c71f811d02e205cc1be80c521e1115e04480ef03fe08640328083061e017c22b8f8b0ff222fc3df8071226245142528f8e88af022407781ff01060c3c02f84571f1e451403887bf101a22fa22bc0ef03fe0864041830f00be111c22b8e3f0fba047484590a306fa16f40bc45bf823a05e20f4cf5d23be3a5418785bf01ca02ec07980e71f1e3794044807d1f2607a47c5868121a62064474871283d308646538529108e07a411845bf847e020c02f85bf1bca00e403887bf0f8242843e687e321460df484a8e3f022a071c3d5813f0132108c2c484e108963e1c411c05708d116fe10c8065011203f44118673241e16fc7c986811f15208e18788e521a60b6c84588ef0f8e38fc01d8070901b0c3c060914500e216fc3df86732142434a03ec21900ca01f23f5c09d101e3c0c7ae804100f21fac07280e90fb237923fcc5190a4a48fa3f5cf7d1e6e3b548ef8e9504323c0c0ff823f01060c3c024900f019e041c7c782a91f221fac9038f8a8fd716f43f3c1730062124a397c37d2145031628e85c91f150276020809d1ebe03143978d430cd706140c5866a8fcb4324236472f9ebe203c77e8189030619ae8908e388a7b006c80740c58a7a010404e8f5f1da2031477e866b0e5e350a3dcc039038a446a397c30901ea468474790dd0f7119ae3358ed11dfa03d418481ff038a088c406883506720aa4397466b84ee37722a2c383209d031604e80c501ca03ac0788ddd0fb2350a062c079041e14f4020809d1da2203c0628ddd1ebe350c18491a11d1e151400d91228a8b3d7c6a1803900e21f043f187cd0f7e428418491a11d1e151413a823d001e19ac3dcd1271c7119ae6a18039038e04f404b835f05b609bc159866b0cda401c8fc8f691ee612ac56245459a8600e403887c7106a1f043f18f5f06fa05c484a81111c72071c2a2813c818b027429e8ed10082203c06280788e1314d49054663861219dc393870c83d710bc43540c5841e0c247af8d4323423a3c0278ca5228e208c8db87bf0f821f1c71c81c103d207ac85087e3106a045401d813d06be151413a823d018916fe29a915a8a8b0d7c1be83b922f6198a1cdd0cb0915057604b813d0fca1f3a04ec53d047e027416e80eb010a16fa04ec04100f202746df8edb02ba0e6c925818d04ee34321cdc20f01fa208c70f818b0fb234320aec53d0082027476d8dbf00f205741cd82011ce6))) (q (ReplayFast.packedGroup 6 0x8fc6b48cf707aa1f5c88482be8337066c22b823f03460f5415f881f21de428c1bf910285bf08fc6b48d5d04470f541bf90cc8337066c15581a799be070c68e41a39c9e070c789419b838240741558d6919ee04f61c391d8813b027402082bd0336068c09e8e391da20a7c7af81a71bba00e403887bf2152151489041a7827a38e414f8f5f063e3b44652808901fe2a4c0f181ed03de3bf40d38071007a444c7b441a783fe020c02f87bf21d642a42a28e8f00ca0864217851921a20c5c9078f76827b0a7c7af84091da20cbc08a803b00e21efc3e0919b0f9a1f8c111813d027e0d846568ddd012e0b7c412885520ce0f640d3856d0bb9088e0e081c7152637720d1c19b013a3b4415e8041158a068c1518f7483473d947af837f040e068c71c82231bba00e403887c5109e1e0c1e24223862a0dfc17b8a9311de070477e911b044600141d8880883470c541bf91a11d1e081c041805f065e045401d80710f7e1f048cd90a1117e1f343f1827504f2146412182410cee19e47bb8321081637740e381a3012e04fc2b682df105a1d0a205c065011203fc54980e30382083488d8efc83e7423c13a419b813a01041508d42818b14dc24a409d857a010404e80c5033607cc6df8039063e0c3c03887bf2142428c14f8edb070639cc10c923083e703fc0cd8c9d053e3b6c0f9840b0f7e01c401e803b15263b8472d8e1e881707f418f82f9861e48c20f9c0ff01120c7c0f987bf00e244c401b803d05ee02bc77085031dd612bc1518eec83e70c3c042805f214222fc8518519070610bc739419b83e607fc187823f010a017c65682f9194e373c01c80710f7e428487b90d3057e19cc0cd87ab0f3e108c79786810e123c8a17cccad05f107ce205831f053e11f422580cb0ac614fc01c803b03e514fe187853e8ac70c3c8fa80390a7f48cc038444b853e0c3c18f808500be14fc3df90a1117e428c28c837d08960864217802902e1112e18791f50f72112a29fc071226200f401c8df523ea120624082a31bfd120625384af1bee37f421885bd1fed11f620582f9853e0c7c1878109041e48c43df8071007200ec8fa8c9705f2367a225ce7d23423c22217c0650432038a205c40b0f7e0c3c11f90f705760b6c07f831f067d102e0389131006e00f401d829f01fe0c7c54982f7054602bc301842f03da102c7e48cb52225102e04484af08160c3c8f091ff2342140c7cc442f9cc63954257921e8817019410c8ece818b02740628041057a102c76e8dbf007201c43df90a121460dfc14f8eda88173b7421782031d8e102c3df807100762a4c0f18e1e88170c3c11f90a121ee428c20582be885f3b742178ec701fe0c3c11f829f1db60dfc8518811102a422c86a880b0f8e0aec111807105b6070401b80aa885f03fc76e830f22ba39cc106901d0472078c70f803b00e21efc85090a306fa2132062c09d057a010406280ff021210bc7898eef23be47148a8442f9d2a0c3c11f83d508fa0afa0c9cdaf07223832062c09d057a0c3c11f808500be01040628481040e3a5429f8df3007201c43df87c1214243dc3e687e32146434c15f837d0ed20f5c0c9819b212a02643d58e4f09c2108c31e813f0b1215bc225886b1f6210bc02b846f0cf619b47de453f840e3a54187823f010a017c197809105ee23bc7278115007601c43df87c1214243dc3d587e32146434c15f82bb0c7a1da41eb8193027e15bc3db882505c9120602082bd013a0314187823f010a017c240847d057e0f541eb8df3007201c43df87c10f8a428445f87cd0fc6202c85190d30a320df43b485751c9e425478981c501320894270861d0a7e158c7dd4575a33615d223ec30f010a017c40f90d521d643bc88c80712262434c28c803d007211f43398df51ffa37da3fcc321067d120602082bd013a1fe406282f709023c4c8e28e4f009a02ac0e0830f010a017c111911b1012201401e90eb21de22fc7d8913121a6146423e86731ffa3eda24dc6f90de51206032830f047e021402f88ef1c9e045401d80710f7e428445f87ab21a6146421184811f6e172424d47f98ff237922bac115038e1eac0d18099027e18f42408575089607aa062c30f047e375c75183d51bca0afc0e0881f21d601c401c80c49baf0c3c8d08dd721260e1c777c29f1f2903165498dae813b0af402080c5013a3434082830f047e0abc7768f1b21a619dc3cf8eee9e370c7c79b409d863e027406581050212043468e8f1b1b013d0e88f8f4719be0f4408a910a9e3707fc78d87d8813b0a8404e8d1d03fe3d4c67b821900ca3d0a04ec30f063e0a847a98cf7043248c40328f5d1922027417cc219063e08e411885fd03ca1e5c17c833e813b1f2c18f809d23dd3d7618f808901c6483c29a8d851af21a047aac09d11c93d4e14f91df1ab91cbe107917d0e5d3d4632186709e8f086418f92249e870c7c767802904320c7c187823f02e20df48518f379022435479ac09d05753c0e17d833e9d9f038c28c87d8994f07fc1028e7c9063183407147f58032403a3ecc30f047e021402f88308e5f083c18f830f047e081408b910b07a210841be91d8818b0af4187823f010a017c02080c5020a03fc084810d1a1a35a468e8cc91d2a36041ea81c50fea442c15f8ca7044a000c86a87cb223214fc04c40c580820314315c2a11a19069608981650fde) (q (ReplayFast.packedGroup 6 0x59203cc30f047e016c042803b2386044c3df87c10f56428487b87e32146434c15f876907060e141c3863d21ca0f6c0a088570ade237a03bc6f723790106020807700f201f205ac0e10ac101f61508d43053e19ac7af407980ee010417b80ff01ca02ec03c806f01de03cc07380b51d8e3cac6e78089053e1fac7848185044639f4789811d063e01f421782191e5e14a40b881731e460df42d186810736428a05ac3910326069c05a8deb030a11f46d741a7832611f41b04193834e36fc0f18e1f02fa064a0d3c30f047e069c0f182bb1b5e447c84a8df306fa1cba15dc1170c6608e411a820f038224446f941e3861e08fc47781e305b60bf417d82bb08ae18aa0d3c23f08fa18cc11c8235041e07040d38e0d21b63a8a1c8ceeb1bfa102c31885630721102e659840b1d6605f473088ef03c60bf417d86250469102e775830f1936102c7dd43919f4e088c7dd40ff80ee01e424080ff1d8e061c0c08e1f224e39ca07fc48100f20bdc03b804101fe19e41c891270a56087434d831f194e15140c086270fb21e7c75b85251d5a48bc2db881c8a8b087418f810d0a8a3c241568f2d103e16dc791867b1ea9207e313852b043a1e7c79785251e4648bc40ec59d0ba50e46240804100ee0bdc1c880788fc319448e646798722087407f91270cf11a6e0c691768cf30e446538545244e06043cf867887230e4407f46958d2a1a6c3ab4391a24e0e42397c3d521990e463978e9507211cbe78981811d450e46187823f0fc103fe39780650fd603fc1c890fb0052111a1c8c72f061e08fc02f821b07211ee6339849887233a543dc809d0a320f543978627224616e430d81110bb643d207fc05f047e0c3c3f5872f11ea1cbc74a87b9013a086c28c872f00ca20740c383911e56373c28f808901fe3cbc19080e2903b146439780651cc2147c7329123064200a48b491a28fd71fac0c581871e111fae717818d1c911f861ea9137057d1ee672781871e251cbe3978e7d030e3832397c17d030238ba384c5711e9a16b233cceb30a3e3ada318ce6103163e9a2a2c31f0fb10d861b08e9d031638321b0c18502fa39220d3c11702fa2444727407985ee0c3c11f80770082120403c8d0d1a3a0d840d3453f8c021e5a1b0c29f1aba060c8938cf6834f34740ff8cdf034e06240bd853f06c1088e187823f044514fe6ae8f4319ed1206020810908f3084488e42f780ee01e469882f71de6061c0c08e35224e3a1a225c43d08761d5a17bc07700f234c45628f3b030a3a1c02082f7224e38d2224c879090d0bde084817d22663a1a15ec0850622427204ec08506220f5487c407780820274072807700f2350c07780f301ce3bf47b98ddd194a112a0d2d08f2321066e42d83d8816b0bdc4774077813a02dc05c80e5057a01040cd80ef01e6039c05a8c9d1d8e3bac6df80771c3e013447781e30a8a0bec318823480ef022401d81a5063e083c47c92311dca1efc03b84a11dc2140c319855c834b3b7409e819388fa39ca09ec387034902d604e819b01ce03cc07780b5016e02e407282bd008204f46e78dfd032611249088df2889308fc1ea82bf103e42d487787d70a7e36ba0c9cd9f022a064c6f9820f063e00ec11f805f24621efc3f0807708f247d43f581c1221604fc1e8842106fa428c40887af089212046fa4479841e0ab46ff920d0471064e11f83d512220afc0e0881f216a1f5c80e8192827b02740cd80f301de039415e8041011204f40268479063e158c64f8f2b103a151414f91ed043201f447c8f2f0cf23c8a23cc13d009a02740cd80f301de0af405c80e5008211e464f8f2b103a15144368a9288f308fc47781e305b60bf417d82bb103e42d487790a306fa425423c862b233a3ad2315c235243218c223ccfbb0fae3aca09ec041195a04f20d1d0c908d104f604e819b01e603bc15e823f016a02e402f813d1e2638bc79583d5022a00ec15f881f21d643bc3d8842300ee434c23c867305be3c8a09ec09d03360af402080e5017203cc0d1813d08fb0834861440b847e0f5423e90de827b039405c80f3034602d409e81150076102c654844b9526013c2a2885e881708fc02f83d5057e207c87590b521de1ec403b87d721a6108c23c86731d5a0b7e2948494827b393c09e8e0c834708fc7dd8e6107aa045415f8911103e070485a87d7203a3aca0cdc0410c56027415e80410336102c22582df01ca33240748d1d0e12357418f823f23be33dc0d190948e13447c3978cf68aeb055c30081f68897102c225829f1aba32440268089063e03948ef8cf7043215d468e80f71b0220742a2807d11f236146bc86798d02239416d886d015515d610c90c68ac7083c863454585fa4802205c31f047e02dc05c8cad0542337c8e98cc9022a03a48858d1d07a2083c21081a386fa45c405c80e503450aae46f88b50bb9068e40f8f34833702740cd82ab03460b7c66480e91a390b7e02391fc8347066c15e823f013a02e4020844b1ad20f5415f882110c6068c2058d5c834708fc6b483d5057e207c87781a3023a428c869837d02ea0b7c1568d8285bf19ec8e842ab8336010415e809d01720aac15082de8a7f428c1be9094855708fc05c82ab1ad2068c1ea909508fb0afc22bc37d231d112e072923488170dfc886419b857a08fc020809d01ca02e40cd82a106c335a486d8cde8347) (ReplayFast.packedGroup 6 0x159406b80c9047224c485c89b6926301a403380651eae3f4c75c8f310302249449883870d561e7c7df50b981ae032411c806900ca129c7578f25030224aa859c47f19e93fc609b8cd2917b100c7f8461fa20220fc45e861ea13b17dc3cb4e059c0a441a84cc06700ca105c1a983b29263251c498847f1275425e06d80d7019215948478239212b019403190911d3e357c0c08f0aa1230194031909119f2060c68f5091831a061473f508f929a1e9c49f507180d2019c832c6410d513d363b38f4d20f9418606d80c90ac940c62b59029205b41848265029826e343243ac7c510ea1294243800700e5408e37486eb0d45115e1018456a0430c24487501f830a467a3d6c7ad232140761fe83f2a01b084c8b54ffd862e464244ad22111293fae12584949deb3bc42528ef49f9f037c0678238967b13ec3fdc43309ad1f463bc87a08bd717ac0df409787aa0b7404b81a10006003c59e40978ff6429489487d10572001404b4fc787fe3fc259ec30716793f06102811702d53ef622087569f7717b48004fb7861e09ea7d8c20902d50e4620281f707222e0608f81be967330bc38a8c32960f3fac547c8d9116d24de3b187a50f4630843058c0a9243248449b8a75026e2ce249bc13302762b52490ca8f160e04d45c0491d923a24dc09d89209f3f01940b9802901c522c61a4819920c907362ef88b103993dce04a8f729f2b15dc3bf87569f27114c39dc6390cad1ce639c873b20b93e462298c9e9f1f1e4c3c881f703ea01340574f8b89a21452656c639195a1b5a7c3c6391182233436b4f7d8e0e18ec36b4f77880a1c0405483029ee70744400858e9edf01440594ca78c7219644dacca7119526c64d889b4834b069403a45ab9136229c2d54e6f856e058c737481b811e022401680191036143a7b4c1351a193d9632487150de93d7e20487a09ebb04c42c64dab9eba36c42718daa9ebb13942738ea89eab1dbc3c64f5381aa031c04780890dfa38627a3c1851ae5369e047808d00ee022401680190df2369a7a1c8f31d83228c2c54e178c06144a6dcce271c2e07146cb4da788da14524c1c9831b720f546d34ebd918e20f2712c34302660d926e2c34306c936d645d87dc9b4f02240458da71b7136ce31c8658930702346da8983038a071c71249839b6a02240468d93038637124acc639056e1b624a8c4bd0bb924e6047808b0be636ca491c95112b2248c09d893892b304d4099898292a3247c4a8813712b13aee3b590709cdb18e415b84bd0db938a62b6813720b938561b28e05908222922bac08900520064045857503e136ce2bc85ee9b4f36cc1c38e051cda07246d34e138d121d5a6d9c08901163aec70981c91b65372646386569b6b0224046808b1b6a3af40e48e148adf14842b74db98112022c6dc8f431c52071c6e44db99b723b0270cc5650a2537060e481c31b8126c63d189b09b7338640e48db89e87070c0e28d989e7742440b24f3780a202ba39bc7370e7a16a2129c25304aa1d5a79ac75704aa0fda797c085060e1f72796cca9080a02b2438c5210852123443884c69e57148c214868109193c8e07580f519793c6e10a83ed036d3c4e084820f01c53bce2fd84f90f2d3bbe084821101c53bb629b84989dd70c6c1738ee1848e0b42241c117040a017488c90d121ce1ebc877848304f53b7636086bd18c13b6e35b86bb0d66316a768c6390cb93b3e02b87e49d8f3984071808b07ed3ade61a8eb58f4630ca17ec2fd090d005644380149d5b1b3424a4ea3821603f46d04b3d85ba2cf274ac05302ad2cf604b8b3d22213a3e34f82889d0f081408b81a08f9f47243e74e73a22a025a732c2a71b0d398e36a870e9cc3023419280e29cb740e48008e558df21bba727c113022e363271cc12b037d38d667e86d519ed38be02e90b29c3f0b74706c23f222137fe02b80349bfb192c6fbc77d0ead37d62928675091137ce39683389bcb084c09281789bbb16dc6ebc535093132ce2978cb29b9f16dc7054dbf8696100c1bd4d85842a0fb419284209b070fb481a4d698c0602a40fd4d5d8c6e1962686c56b0b19056e43388c082ab056c00d8154996b0f241d64cb388721252656c65708e3231446e446788ce007c2384ca9820202ba653c84106c532961a683f6993f227446186570e7a162a64ec5790b41326e22f85a0992f1d443388057086a11a2128c251220d32461639032958b190c37649118106021c34d856d116a227c2c648f582961682472c6470c8a00d2436c3fd0f2d08be117822d01c5073e09d81ce90b720b4171484d858e1bba410c2c707e1207e44688b6903b0d141ef47eb848e0b4a3d5c08701021eaa3ecc087010a1cba3d5c54b09d91cbe31c86dc8d3715b42f1467980be21dc867908b21a2002c8c8466b811203f4071463d8bea17ba318c431092518ae02880ac8c4b136c26f8433201515be21484a70ac712248bf80748a8b14d410585c1034e17ac117861a89030844085918a88fb00fc02e80e908fa23ec85487ca88fb072404b445786161032217c03d01e212b403a440b8c921bb21cdc30b23721f721c8c5fd03f50d8601e84a109120bf68bf807285f717c42fd81b9003602b217bc3210a5a1c8215dc08b0c1a182407180230371088e1098125036d078e3808514834f17ac7f141938c361ddc3d040ff8702059203ec209070e))))) (q (q (q (ReplayFast.packedGroup 6 0x35f43c5867d0232245c1be8377079d245e03180690c52346c07b806519ea08044d58d6700c601a40328cf501ae008c30591130f3e1e7448b899b1afe426428f81bf21ce045c68549ab80c601a43148d1b01ee019c697806519ea036406b8023004a1024305899b0fa21de484c89ab037e342c47f83d50a3635046bc86e905b128a6304867c917b19f408c806900ca22f425584ad094228a42e585d10c4e3abc3148f250302253c49d87630f0a240445385a90ae2182449e4a298956111431380690046005c514912c917b046433e88bd125528a61bb8156941f009c00b846d0dfa11a24e6cf0b094a3c1a4a6cf19094a3c7249ac59f08da11a437e9146917b009c0118017126a167c236846902ae054c3ad86fd117924d60348065126a12947528629225124d63138ea90c52060478e46ab8c4e3e6a341c3750f2d19f6355842da1f6290c3d18a3c8857283c2a48a3c823310ac08c806900c633740328e0b0d56035c064893f030208e4716442b823201a40318cdd0236397425784ab21ae019470586291c5a0604121806300d233740328e0b0c5238b40c08e5f1c8e1e2c4a7842b0c161752215c5cb08be24ec4a187630f0a240c48088c3114e1cdc32d4243926a15244a6411b81b603248f2411981b6032408c84a5094e046c8f28e6682370464355811b20c2129406b80c900ca383c49f81812275046e08c84a1094e129403282430c4e392c3c586291c6203bc86180671c6e0194707893b122a253c23f85a50b4e11ec3c289010236090418b83151cd21e7c72842438b96189c7628e5682330464355860b13990466895806300ce334c0328ccd19ae036c3148cd10402189c67090d721e21474251849d01ee1e2c08c847f0b4a169c121842b048202040438083196e337c66785ed167910ae031806719a60c241568cd48487018c66b878b00ce334c121811b11822404336865b0f0a2932120c201121d046e12182410f6d0466031806719a601946668059122e28a4215842d062a0e1c86890e7219e004408c811b091a1a0c33e9148885b018c66c8ce488571a0418b90d1219e1234008842d0856439c1c4838522931e143db890099b31e7c66c4a35888a18d4330865714691aae06d80c900c6187452f86ab2292159467051498c3a1aac52f914900c601a430e90611af5452652f86ab22a243ec06d80c900c615948a48d73093e39928a9c49f1ae5454606d80c900c61aac52f85651abd451e011801702ae054c899c75f11791aae89982a70d5545164418810a27b0c548ae46ab8d56297c89e9145095a43ec034914920c23f0a8a2c06920c23f4a89eca5f0942129c89e90611f9544f635590fb22911aae52f80db019244f435584a70aca399a355ca5f01b6032403491448d4f1aac3a586a6a28b159472e513d854e44ca89dc2391c6144ce52f80db019244cc2b28e4aa267297c87d80690bb2167c8994e999d3206047825137a26e12b42508fa2a26f3e5c2538f9ca2674184896cfa1217712847cd4ec5804e005c85d47cf8f9e02626decdbd1d8a071c6e64dbd8392070c6de512ba1f6175a894c1811e3144860348065223f39ec0be8e2c993717fc64d51178f4a253a889c06700d2018c6978317062a35fc3cf8d6694bf153487d8a5ea21710a42604cff86ea0f3a65dccbb19a232dc0e28cce997732ec65e81c719fd32ee0e481c31975297e3d28a5ea213035c06482391c4d440e86e8d5aa1f726dc48e89cd21f315344f250f580d2018c6ad84a31ac143c6034806321e1373e1e58dcea1e3338c2518cdc8ac7004c0028562a1db01a4032806319f6128c67a50e580d2018c69084a31a35438631b8656a1bf15ac83e50dd894a12ac7cb50d780d2435c86dc4a51ca712ac72950d780d2018c866ccdd093a336a713c06500c6389a73bc2211ced432e3b6878ca18f1bfc3cb50b9914642ce09b8590a11f24fc2a6894c86c310941b049b5936a3572713ce071c4e423c66b909783063332847c06500c606247f8c17b19e1389e0328e0700c633a4668817f1a2d3826011801702a6100c0ab4e079c0e06340c081871c11381e7f88e27030a381a7f8c17d031639da4c4c27b0fda05aa4aec989117a2572799ccf902f6338278bc0d71deb032411c4dcf8ee61e3248ec91d211d35a600b80250dfa1c0413749d9880a35a248ed0970f160f2c4c9891d079a019c0318023002e25ec6e789d91e2e055c4df8ef51fe13c5e034806500c617344e189b702c642ca77ac06900c6008c00b8157137e04dc66e867b19c5373e84b83cd0eda1e2c4bd83cb13262474034806700c6008c00b86ab20e2274c77a8157137e04dc669879f1b9d3bd64f280db019201942e689c3136e15940b186bf1d71373e03280630046005c0ab89bf026e33341c38cd89263159468f492590720d9248ec9b70046005c84b83cd1262055c06b80c90eda1e2c11c83cb00ca174c85c89d9123a423c0c081871c22129c6e7491d8046005c0ab80db019201a403380651dea157c48e8e811e4e3bdc719868102fa3ccc492879f070e3c5a48ec023002e055c06b806900ca129c2568e7b1c5a3c64308817d123a140c27f81fb03e20ffc0df4ef580d2019c77a8f250cf63cc285cc0db01920194013801720e211b42b2908f2172430e0c081871c1d42e678e84ad1e6124c6064876d212e1e2c1e580db0b9a) (ReplayFast.packedGroup 6 0x1efc3e0861d21521f8c47b813f0b4616242e9407982360bac08c818701de03240348065002e07040e481c300f23abc6fc8ee7040202ac16d8a930046035c0db83d100ca01a475780671e9e3e342a091c322ba1efc7dc90f71e3638347b84079823207240e082eb030e03bc03480c900ce019400b84ab095e0f8c03c8e9b1d0a36b475880ab05b60ab474985412396470a03cc0230382035c08c82eb095612bc1f181b903920bfc03480c900ce005c03c8dd51e8a02b4285806900ce201c650879680f3080408c81130382008c17584ab095e0f8c0e181c9030e03bc01d806900b218b46f48dfb055a378c2a091c311e245743df87c107120e146f890a91e3623dc6ed808500f2336445f8573097e18fc0f54807804e005c2fa87d78b3611a2316c2ff02360bac31680c9002e02b4055870101ae008c0dc85f500d213ec49e87968c5b032400b80ad01561c0406b8023037217d428682410f2d1506034802306120c541878f811e363d6a1f1c1c30382061c07780690192019c0328059002e36f47668ed91ce23b7c77480ad040213ec77282ad010e146c76991c3061241d217fc11900d2032400b83e30c5a07042a08dbd05fe02aa33ec201146518b61758119030e0f8c30e80ef007601a4032854100e21f144058225040207fc73845418c1226aa241ca5f12b50f8e08d83e305d604640c380ef0076036406b806900ce019402c80710f7e42a48cd84831e9e3abc77388fb03863a1c3eb837d07a210847dc448385d604640c3908e87c70bac08c818700d2120c1f1908f1bf10f8e08c81c90906150410082eb030e03bc01d80d700d2019c011854314be3d3c31681b707ce0f8c7b88fb9061e4572316c06700d23d3c100818701de036406b802507fe10141688f71061e4574849902b1f71150e10080ef1465150608c806900ca3a6c7578dad14be1502241c0d70192008c00b81e1090602aa2a0c0d900d2019401281c912b60ffc20282d112de3a3416e829f1d250bee88a91c285d701a4031811901b203240328c8f19ea044c4038ccf1a3605ec1008167216a202417582fb1af618b42a080e901ea331c6a78f0319251506316861d00c601a40328cf5040205ec64782250cfa07246498cc685f71874031806900ca33d4100811302f6059c85a8809191e035c064801701ee089433e81c10392070c6638d0b015a02ac17d900885d7018c034806519ea04644038ccf1a360804089817b02ce42d440490611af603dc52f82250382072466380f700c601a40328cf50402044c0bd81670fde20d434980671a5e032402c801701560b6c2a08d4119be0bac2a685431a9e246418487da8a8303dc031806900ca33d4100811302f6059c85a88090fd243540338d2f01ae008c042830f047e38bc888854107a208940db81c31a15337e064801701560b6c033806900c634bc1758d4f061203d419b4cd583923352177c0c9002e0bbc0554cd9810a08fc3d74cd581d20262667c6291e2d1a0e01380170bf21a0a403c06300d2333c08c806519ea24ac0bd86291a3519f6031806900ca33d4100811300ce34bc06c80d700b219f41128809100e42d484f88fb00fa0df46b3842107a20f8c8258d0a8cfb01a403181c9198e035c064806900c6008c00b81c1038619f40554cd38ce21d442d04ccf8b4644aa666c06900c632c668c8d1f093a346a655ca551aea12746c34c938f2e036c06485070ac1323603480670ef61aa25c7c06500c633cc52dc49d19f129562519152949b0e1c4784a33830228a65c78070936718cc83049ad8c8219c2483c90713191ed61be90b08aab1ed42aa49ab81ae008c0df83ff0371268e452884106d5267666b8e47094a392a4c6c9370f0926160788309117e38bc3df800300e124f665884ab195524d611f890e92373af432f48bd861e434a39bc0db019214042b046838bf611a233ecd0b09070ff40db43b18842359a1bac7150f41090601380170eba1d6c23641198cfa189c08c867d117a090439b86290c42246c24e8063004e005c1d88375126a35621d8c06700c6009c00b89351a590dd628e8027002e120c00080050d060dd42cf914708d10dd649e806500c601646ba8cf31a321e5c3c5820101ee0dd41878cff21a20df41d8468380c61a0a241c06309061a0e34182a71ae91a0e2cf8a0e890724f434187970f16120c1ba493d8046005c3af898c86eb03640318023002e00941ba8e0902a2167c20283ff05a234fa341c063192624f46ba448389060ab44c244838a3a03e4241875f0d05120e11f830f010a01940318023002e055c0a8875d0b3e1e5c67981dd19fe34241be8482931b1d740ab498580c63534646893d8b3e38243cb491b848222f403181191abe1cdc73249179b02139c665473780c6009c00b84a3093e24d46b94241917a04640348063004e005c6bd8241095224d46b74241922e28a445e806300d2356c6be878b0cfa18a468d80f70232019c697806519ea035c0119113135624f448d894f146626340b1857113461de484c81bf1366342c8838345107a20dc46c8855114e1cdc83e8a55130a1c1428f87a10482102411f83d8930b01a40318d7f0f3e1c546b38a5b07aa1b6249ec7630f0a240c4808839114e16a42b8893d130a058c883899d135a1de484c49ab80c601a41bb8d5a93371cdc3424917945222f403180691ab6)) (q (ReplayFast.packedGroup 6 0x8ae126903c8283039c7398070827f1be432784cf0dd9046e122828882330144055409b8096403a03cc6811ff901660328063023601e4119805901363c5c674409b81b603242b284a500ca3c5c73f405980b208cc032811b013601e408c8067028200ec25284a7030e0e14270813f20c23a2475c8db1055a335417d8e96827f0e14120813f0a0a08aa120c0db0192159425082411f0608aa1c2c4a7094a019406d80c9004e005c2af822b0fe63ae20a0c21f00b208cc08d8079023204c406d80c900ca018c0138017028232e40e483850abe08ac67c84690906166c0fd43858232046c0328063028232e40e4821f00b208cc09882430906418467c42438c0607ea0a0c063023601946458059046601e4830822b19f204fc87c8f8308550166119811b00f2036c0648059088a12842b28b8e80b3026c1198f1700ca018c08d80790232036c06c80c900ce016401283e319d633a41218cf3070a33e42af814109c213cc65c8cf7007e0724290842919aa1f2c8cd88690982130c2ed86d31356339c08a81ff215a068418783d105b233b21c2c11b07090f8e03284a5094e41841538eb8848301941208c988467189c08d823300ca018c67c838581360a9c876424381b201940318025010a02040418ced1972339c17983e705a108ce08d806500f2129425383e31d7108ae0328b8f09421294754411b80f201a411582330942046c1c282430c5225321c2c09b00f208cc25084a5094e08ac08d8fcb0f1604640be838488f71d743ac85d888ef17fc2d04233823201e404d822b125605ec11986270c523332119c4770466175a23bc0630f1632ac29d89b308ee127c68c42338262036c06b80c908f617642bb85a10c0217fc119855f199911ee031878b20c232aa115c09b054e08aa1c4c56d0b1508ae115809b00f20464121892b02fa11ec06d80c900c60e242e58f1712610e260be847b0712018c2eb86290c4e347a23dc241004e005c2368469141e11ec3209071191a1e242ea447b80ce018c23b847b0cf634cc4d98d1088f7287409b813512b911de0318d87136634821c4c5d121f50e1688b893e848704640bd892a845704641c4817b048604641c4817b21f2245403c84a3094a019c03184e1045634d423b8309070911de03c8063094a128c04d829f1aa908ae3368119071205ec04d878b129e43e449f807909461114013801708da250c11585a70f0a240c461865e871301e404d83891e2e129415390e4871301e4252838907c70a9c04d43898c5243921c2c0f70402147402c87330aa90bfe31382ef8bb6186a176c5ed03710bae1f082ec8577080407a8e2e84e70df46c241418482050204dc09b023204c411dce270c524422115c5cb1275026e115809b00c601e408d8d5f093a356487a84a300ce34a403480650c52297c11d899f07521e7c3ce8d63075e1a043a986ad147108ee87d8a4300c6019467880671a5201a41c383891aae1e14481879f0f3a230c6b18681147228d4356422b8136018c08d8d5f21ea01e428e811900ca33c406c80d70192016468b8915040203dc87c893f04561f6c40582250382070c15d8d068457018c0338d2906120a8c6a441418e6e036c06480170a06157c79686830f2d026e03c80db019201a425284a70136039c0778141226e3eac6f78f0d0a0645ba0a0c09b01de03c40738079094a12841518f7f1ef637841158efe827f009c00b85090fad026e08c803b00e201e425384a5023200ec06d80d9019201a4033806500b200943df87c110d21f3409f91371e7e3a847d582730c66044c2af84e109e6140c7d48def0a4210a4261809b19b21b4c16d82d31ec504fe3e082ff04e60e140a08629023201e425280651d3e044c3f187cd0076009c00b82eb08d2162411d813e85d7138427d82eb1bd9050608c8079094a019474f811300ce3cf43e087e30076016401380171f4e10a466c8f611d8a19b42c4859b08d604fc0a081c106be0bbc6b48512870b26cc139c3850232019448a87bf21521f0403c84a50076019c02c8f0b1d3e3cf447d82010226059c23b847b04e61eba1c2c079094a189c49f891d222d09ce13988be85ff01e425284a10d5601e425084a520c23e6a175c0990477070411d422b8482036c0648017108e140c7964079999e01e20f5c1eb095612b47e941eb9f8612bc7e2407d81ae0324301913880f301a403c8f0700fa0a7c780407d823201a403280791cf6044c0338ef11e0e04c4175912101ae008c8e183090f7e43dc854807d1e2207ac0e0822b1b9a36f478d81b71df60f4470f422b82320bac03c80691e0e07ac0e081312242019c77891c30f8e20d418480f10192005c8bd80aa83d701a40328e7b022604c489080671de2470c3e087e30f9a03c401d813f0b1207ac792822b1e3212b41538f26845701a4013801708d2138428180991b9907ae034853b095612bc4a68ec51e4d01e608c82eb00d2019c03280ef030e046c03c82ff03d608047428eaf1d2643e48e187c5101608aa0f5c2eb0232061c077803b00d2019c03283851e9e3abc7c6811303d6470a1c2c2eb0232061c077803b21f228a217fc07905d603bc08c803b00d2019417f90f9070a19f474d438585fe43e417584af00f20464077803b0cfa01a403282ad1d610bfe03c811b05d6046403280691d5e0804089818701de00ec03881eb9466) (q (ReplayFast.packedGroup 6 0x2e3e5c78ed099cf17cc2bc8ce580ae337e02985a099b30d4c1fc4cd5999a1cea667c4531f26333676088c898f315b42b58c7899730ed4655c6af219532863ca8516993f180c8404c99917621da649c05708d9323e22a8c9e991b15b43dec7bd1191322e3b887568e5f0ad43974c838cae291652288c8871b10241c64c7786861da43db4c5986860d8a5c7cebd06d52c2e3be83ae949f1df45274a69826e29a252cc0a114b12b165018658952738548144a61809e02ca52fc43f1f7929761b28a45107d29660ab81f894ab21041b44a499192232c42088a314920da2527c2850d5129263a0858e948b228c2c84a438882194a51fc455208928ee1a98dfc94730fa43ab4a37887214bc26c4a3582762442519c7770ead28c63b786ac945f051401a4a2d8d7a1b045be4a2b89be149c28b47d7811e00d40a887d6928b251458f48f58bfe118447a4a29823e0542511d06b07bd287e50f8a218f4a1e8c6104a1f986e1e9c6114a1d8c7625ba50dcb79142f1e945b74a158062007c0ab4a1382620d92508c57f0069283e22084de941b17ec9244a098eea19043564a058b1e280e45188c893f714cc19389fa93fb1dd435649fb85b200cc26f49f5875a27ce1098125037127564818839113a0d943a0858c93671b2432089b2935b1b244d649bd8f16345a4a7c769129d26ce3b786a2935740643ab49a3806a0d6c4cfc5810ead11c631c84711f2525de2b6869b20d2162a4bac13b026e299a4b9c0dd047111c623886dc92e311fc342496f91be237436e496d88a641124b5cb6f12d31e9c5bb496789261ab24aecc1f0f4e30ca0cdc3450ece18dc0cd495b969e04ec63b494f91be23724a5c137027629ca4a2c2211565250e4d185909283093419182d8846f082c11b493f8d6226d21c8c5fd0721025e18580968fe7015c3f9493d84ce48da15ec20705790276103809c9277017c585487581e621d2498c0f91be504f6104813c8c5b1d4c316442b8a7610aa48ec4a714a9206e2fd881a923317d47c549158eba3e52482c6b31db923f618f8f1281ff082407f42b986220ae247dc0f5121523ae290890491c70c4c47e42ed842e0bb2448c03f19a9223e2fd8da691170494806488981e23c8a439c6b11ab921a61958e8e90b70404796484780ba23ea415c0e711d519f61a6867c904b1bdc56242fb842e0bea175c32505d5202e10b81a68f971b9c824473786463fb236dcf711ed612846a246838f561f2c05744ef89de1a0c37b8a490e6e020404380850df625d417186db1055201e027826e8fb3136c26c85790faf10cc2d047cb803a007c16980e109b11ebe34085088f5b020c042881c8f57033406782d300661362277c68314b21a0c277473d8a720c9c07144ef8e6e1cf4041808712ea1eac45b85e109de28c23d5c081010a1f0c17144ef81020214277885b112113be3d58a61010e020427784ed0f5a28842268a048f5b17445028547147d1eae3d28609147d1cf604380810dfe29243ec88e10db7223c277844f14091a0e4be873d0d06020c04387ab0bc228bc3d386090db51eae3418737116e22343d587af0db51cf604180870f5a178445b888d0e791eb637d897d0d060204042873d112220b43d386db0c120b8c4b6473d92fa1cdc37b8081010e13bc34187ab0db613b42a4873d0f5a1f2c3d18a228e7b1cdc34187ab0e7a1b6a3d7c6830e6e1cf43d78a1e8f5b11543d647af9406021c0408549089a13b4445889f0b2204dc4a547ad810e02044fe8549089a13b4445889f0b2204dc4a2473d8d061cdc04380810ba21cf437b87ad0f5e1f5c2a4844f09da222c462865e8faf1e8c50447af8d7e1af450447ad8f46293a39ec7a314b91b6e39b8791010e02040428a3b0df61bdc4b88a3705c6209c412882b1076419c44784ef088a113c22a8a1b0db616843eb8131148a25041de836a8db7020c04385690af2178c51546838e6e1a0c0418087010202143d787d90db63df436e870513b618d439e87ad0f4e1ca451b84ed0c12222451690670bc51eb63ba86ff0f5a1f8e364878d051a1a923d7c737010e0204470888f09da15243d186830f5e2824043808111c2223c276854909de1eac3ebc9fb0f9717444fe845513e91ebe37f89668d07021c04080850f5e1b6c47188e1105a223c34182e08f5f020404287af0e560b823d7c087010220ac447872909d91cde39b86fd13791cde4ea8081010a1cdc3d78a150df229644ba87d910b6238a3d7c70114291cde39b87cb0f5e1c044f947cb8e6e020404282e3104a23343ec89f30df2280a3d7c73712cd1eb63d189768f130d4c1d547378e6e1e2437d86f912d11e2639b86bf0f461e9c3c487011426284450b87d911ba23147c985d114191e264b9897712e21f6446e88c51f2617444b547378d7e020404282e3104e209446288cd0cbe1f6422987a30f4e1cdc37c8a5d143e174451d4737941a28442e88a168d571b3486546838e6613b233ec3fb07e118fe4398001001a0bf2316c3f307f20ff482445eb8ea61aa22b9c1812279158e3aa83ae8aab0d341fd83f28a8314cc19386e90e4114262b187ac8a0b08fc7db415980a6056225fc4551da1120e35f86b90d86320a215c4a503d50f8e5b283bd154d0e1635886bf0d7a318a0a0cc5d1db6316201cc03902810bee09685ea855b1d5c86482418c9a00d2119c4311fed) (ReplayFast.packedGroup 6 0x35e61a98d790f1143c635f8ccea1db0f345ec837b0d7e114c0988f169d1f0ffc0178e8ea1cb18e45ce8c0f180630845b78bd90ae21dac1a186bf21a71edc4608db2a15b412c30d50998c020d340a68e36a11f114c7a1508186861dac46f507590fe2322838c053247141ae1ff81f51b4e0374107905ea0d318e436c47d585c61f541b54f359e6a358a830c4cd0d05417647a84590d051fc641c87f0a09714e48374a598c06184c1ff86651ac60fdc1f9801d004a00bc19282530836038c2bc8a58a09300740178156a07b14c430d50198a66297c26f500d8d36402654786d69ffb01a48f84ff58066161a7f6c3cd06f53ef635786589f6f106483783270cf93c5e2c78a030e7538a61a183b71c513b9e78b8ee69f531ad46ae4b9597a22aa45ca8453026e0edc4a144b5919221fc25a4977836638da397c4bd08aa0e244bb88a10322236439783f69f2b0d343ac83ff079a0dec381904103be1e5a455c57111553e0e6b183f7005e3e0a455c8ab20ad3e2e22591ac9f0700cc2c382529f0311547bdc38906cb280c32f426d88aa335212fca1f04be09b41b28bf49df70d0c2b6905c86cb09b43ad85c304d23dec6078df917d22f644ae84bd173a25ac1a1844d1d1a0e2445088a5111a210427583650a923bea7bdc25f0c22174a136c26d0f4e097c5fe4edd97362db45578edd068604dc52e45ab96ca3bc45b3426d84da37e42d5426d8eb609b450f85c30f4e18445d28c0b12d640c455c426d84be37e41368f7a8b571e9c6198bed0b56305a7bdc7a718662fb460b8bfd0b573bc45f0426d87fe09b43d38df904be06cc2fb80fd1bc618440988ba517fa302c55c876b02c634342b585aa9ee312dc7be455f81be157a3f1c6410fc53dae3ba87a09ec71c14204906e9eb715fc5194f37896e11142864f2da0ce177a791c78d0ee2174a78bc8b5113e0e22789c0fd1ce701440fc4df384560e4c1f84a93826e2a4a2e1c3ff06a6105c7398de120de37cc3e585c314653c4629884d89e0711348224f018d7630ba77fc13720e53bee09b8aea9deb240c3c24ef18ada11342a384bd0b1613ac44688a09dcf15b42ef40fd83ea07e407e80ae9dcb15b47f34edf803a00cc2344edd97ae11345f34df78eb619046fb4edb86861d941c543e387c62f8a70cc4dd151137f60688dfc9aaf022404780c701aa38624d9c4930d4d1996045802b1ac5137663d8d5684bf0ffc300866508be117423284dd069a0534323825f208226cc74981ad1de9199630083ff1bf2199426ec4dd12d53b4e29884da9d9b18ec38386d896bf1d943b18b5e8ccb05342d086470af615f41368ff501923c5c3324e3787fe369c1f9820f03e9199605781fa89bb180426e86650af206cc3098e370bdd199626e846508ba117c1ff86010eb6287c3b687970cca16543ab859f0b9a38541ad89b30496404a762c3f307ea02343414ec1811602341fa4ebb818e034411c85749d270ffc34180351d1f06bc6b14e8987fe378c0d783ff1bc639cc0d681729ce3033c30d49b387fe191c0fd81f51e6e06bc06480348d070d641ad80348c8f022c04481f889bb0ffc30084dd0c8e15e449c81b30c2a18442d085ef1bc616fc6fc8a370d061e7c50f89b30aba1e9c5d28be118162ae45f68c2f08fe151c0b18eae9b5b1d943b18b988d070ffc82f83f5019a1a0c51ec23903ed191e3238a2f8b9a287a323c35f07fe175c3b690fb0c8e385451e86010b42052c0a280d50a6214d41258a2f0885191e1ff85d70eda191c26e85690ea239c43cf87e30f4e25745d28be1181636b46174d579aae2e9a6d3c1f503f203f411c4d57876e2aea63dc3b9077a2a5a515ca2b0a29290628a81010ac9191e1ff875b06a6105c3bc8de307e206b452082d30c8e094c6ab8da6948339cc07085b90c3513761ff860109ba15e449c81b30c2618442d085ef1bc604c425b8df909b200cc2208d6306821d3c7468365107a20dc4ae88d910863a245ce8a1f08121e7c63d87e31efa307226ec3ff0c0213742d08145224639cc5208e8d9d1a2e72520c60109ba168409883ff028a448c7398df906be257450f8b9d0b9a0d0c1b2883710862904747906e94831574204821d18f6186c2988a409d1f14e451ed0130c3615d410b8dfc89bb0ffc2bd857d0aee369c6fc8e7109ba087430d81790a5628f44ae4c7b98f63aec5754a3d973a29041358a3c94832ac46078be917b2300c25e854902c63aca51eca3d1482096c7f04e8d876e2ac2738c5771ce13a2682f83f51d0f0c9c3d04e85888600d2739c353082e1de46bc83b29ce31d543a683f3042e186c734c5390f413996070861a9b4f15f43aa874d07fe105c6f183f1042e08ac6d34e5187e21f2c3ab4e3788be387e21984d89c2b1d6c1ac86470ead38363648f549c171df414286410d961a92517c6010ea2191c3228a2f0b410b262d082c91fc1382635486a50a6e124a6fec0dd043a417a6fcc75b0dfa3f1a6f9c77306a60ffc1f883f3045606b40d78da69be31b343c64de386a6105c1f94de186a6105c1f84ddb806a0d641564dd58d9e432a455c8b5115641320e5c2210395373623f844f02c63a926d6c63b06863d326d3c173076536060ed83f49aff19343ab4d7984560fc26b4c5ff014e118428b4d6387ee0fcc19282d29aaf0d4c48a4d0986860edc1b14cff80aa11aa678c77b0ead)))) (q (q (ReplayFast.packedGroup 6 0x386236ec25f0b0e029c5b0859f0b2e1d7436e8c7b2212283c306879d0c4e37f236ec0a70f022d8436e8e199c320eec5ad46dd84be161c3ae85970b3e2d84053897b141e172c5af8a2d0c720ffc2fe87851206236c76381db0f3a189c1f8850f056a1b72763c3ff19aa0fca507c3ff21ee106450748d1836617ba012c25f07fe06cc1f98d6307ee41444688607004a398236ec4b70db93a4e2188496814f2d842c3825f0bfa0ffc3ae87970e06029c3aa835911ea09ba6c0c83120d212dc15a8d810a1d3a3e26e8b78906318e436b466587fe106420d83eb20a218a42ba883085931d541ff864720b9029e12f85fd0b0e1d741ff87970e0617445b089ed0cca21ac66a83f10c5218343138dfd03f6029c050850b0592038a6fec3ff07e63f9c12f85fd0eba1e5c381814b0b3e076c28784df006609ba66ac3ff04be17f43ae87970e0637f43148cd4856746d41594dfd84be0ffc2fe875d0f2e1c0c20c85970b3e1e745074cd5883221ac2fe83ff03f602843068ec6941f097c1ff866510d63f9c3ab90ed0a62283a60ac6b519112d862c3834d07fe05341bd83b51d1e199412f875d0bfa1e5c3818267221209647ca8cb88e87114c5f045878b0e1d0c75a49d18f462d5a3a1c7a3126e1d0c5d28b61171227443c24b8987762ae25b0c6c117c11ede2b6856b18011d0e12f860b1d11161e2c3874304be182c1a9834d0682097c3048c3516f22ffc31c8c1918ea13741b184dd106e1edc39c81371575271e00c81570c8d1d0e12f85cf0e86097c3048bfb182a30cc5ef84530d7e3dea3a1c9c704be0d4c1a683410c1233545b08b9508a62f543a18b9296c315b431c8dfd17122df45b0876b211d37f68788b6499ab40345b649c786a60d347f389c692e31c1c4b849c797e62da45f88bd317fa2e5c2b886bf138d161e61c8586972b2e541c44c398c16097a4e3c76b0e5d23461ff81ad1bf922b646888ac8e5f18e41a190d28b0f1cbc2c349c3a11a21ca435c3ff083606b41f9472f8eda17522c3c3ff0b0e21ac4e18bff186a1cbc5f7486b84be0ffc2fe87032491170e22a8c388b0f170c4e18c750b0e1d7c5bc8bff186a303431c8e89174e1dac1a18f4308a62f8a2c3c9c318ea3f9c12f8e8f07fe19947c1858721ee1d5c20b8419138e18d40d68fe707fe199412f8c37174e27b4606876b068644444359113118e21cc61849c787fe097c3328e8f1fce3e0c2c3875707fe097c87b8419035a19944f68b792222099c1248e9293873f9c60c45c39fce097c74783ff0cca1d642e18f830b0e43dc3ab8419138e445c66a8fed13be264c3a189c29fdb06b43ac8fe707fe199412f91112226194c00e846d21f533563ac875722423fb45bb8cd516e9448601280270ca637c402cc9b7076a016266ac56d0eb21d5c31a83ff04be43dc20c81ad03223f9c3328fed2222444c66a8b72a22f271c12f83ff0cca3a3c7f387591f06161c2e1911704be0ffc3328e8f1fce3e0c2c387570c6a43dc20c81ad17fa26fc5cb8bf122221dac1a18571222621ac5fc88c710e5445e4df8fed16d1271e12f83ff0cca3a3c7f387591f06161c2e18bf3138e3054806cb9b0e8630024e3cfe7138e3fb45b64c3988a630e266ac6b10e0e33548068445096e43b2889c25f035a0ffc3268e93014e18341178a0f048601548764c758ada15c463a5111a1921104876510980b226da87bce510f413fb63af8757035a3f9c1ff866504be3edc87b8feca1f7409487650f78ebe05243068a0f0fca43b22c3c1ad07fe1d342c38027219210fc8768e8788323a1c1f850ed8bfa439428780a1106143962ad855901c53f9e304825e951f2a3c7f3505da0ba16825d1cba306c5178636b8a8f0bc142662bd8e088483192c12050618c9a09fc3544f959fc23bc622c85a09dbb105c3bc8d78999f1ddc2eb4cb984b2099c01a49d19206230c6d9425f84be287a2d5c45508a630f212fc5ab13a2097c60d49d184be16ac455c7a7185116ae455861113a216ac60f85cd17d22fd460784bf88aa12fc52cca59119122ae4e8875904be0ffc455860120d52e8e75e8ed0915716ac4558c1e94b3228c1c448ab915616ac3ac85c316de300c5fa8743173927462d5895d1842274430885cd17ea303c2b68ba293a322ac4b585ab13a21d642e18b9d0eda10b44ae8c030e862fd452c90e4974743c45ec4743868618e42b5876b0e8621ac42088c706c632e46d94b9594063b42455c34d07fe16ac4558bf5029a3fb2455c5ab07fe22ac6078c21069a25742b690ec91570ffc0d990f68b571d6412f83ff0b5618043cb88ab0e05207e40f84ea915716ac3d3875913ca25744f4876d0b8618e45d288ab0b9a25ac60583430ed6296460b857111e622bc8268ab894b318040d9857914b217bc47a9060915742642e68ab9032206cc60588ab182d16ae7ca90fb205a1d642e185ab17462adc5ba8e29182916ae3ac85c31f2a43ec8168ccf1dba16ac5ca8ef1154e38a45c94edd97362abc5b683b71db93e566678f94a1f7333c3ac825f07fe17dc835c7030f2d40b63d38bfc9f2b097c7ca4ccf8f4e1d645fe85c3174a40b460b8ccf12d638a455c4ccf8f4e2ff48168c170ada25745f08ccf19570f34655502d8f4e180c3ac85c3174a27a40d9861118162ae4835856b026240b468650f9914e413287bc34d208143d622286350cb9) (q (ReplayFast.packedGroup 6 0x42062b884bd2102237436b4d7f8eea35fa31ec0310b0647ac31e5247811a023c03b511588aa1cea415d115105549163d18b76a4871e8c55c45d98c161762543ca87153204ec53252418eb21d742ea523f8bda404a91ec73f06c548ee31b908da11a195a91ccbff0f462ff2622cc430f46311291bc5030c5548d60798874a467091c8de4a8d951a29bc09d8ad2a4631df41d945e1897a1782917c6fb0c921bba405c3ef10163942916c6490e2a1bba915c75d080a14fa913c5b7204d48960908034922b1d741d583af04323e5448a8172a443094c1694f5f8e0a3d7a90fc7150d45487600e924ea4370134059518b8a72462a4d9c217136548663ba87150d4921ee258887b071125c635c8970a42f1e443c981f6a4271d742f98796a2bb17c42fe81b8808b01148ae5063a08a15ac8314ebf8ae22542176c6fb058e0fd41f8875302560bb43794db7a42636dc0e38ebea42b18042d05213839236da908c75f0ead483e18a8278a3ab19ec8ea47af8a4a1eba906c5390e41482e19382d89d8714a424c4dcb889e195a6ddcdbb038e070c6e54dbb9b7607247614dc79b8e367270ece1b038a38aa6e3ce2d038a38726dbcdc7038636da711ce331b4607147114ecb8392071c76548b18c6e22c2904c02f02a1481e016846aa40b094c1685201a3ea05ca8ffce67094a397a8fec5db03710cd616e8307066947ee1299034a3ef10a42908488a3eb032c06f8560a3e3149c70f51ef836e478600d91e0a3db00c400d86f90dee11aa8f5c217036d479e10d8176a12f062410f8e07212e3fc28f1c057006a11748e451e1806211aa8efc03300620d748645173840245cc0b24b4d82f6060c6cb4b2d965a1afc5a64213824a084a8eec04702ad476e08182388a7b05dc0ba80cb0a79476629784392359475633c8489001b00348e9c013121d474633a848d19321c3244ec6f71139473e268863ca39b04740ba51cb8a36154a8e4c05704dd471e09a8590a38b05346df51c38ea217bc2208f10a38314c426b51bd80ae059a762c0651d8a049401a42cd8d0219dc7d142c1859a0b0412f518581f246122e0c5c70b82094a8dcc1db0371452e02d914aa36f0e0c85151b1811a0c8c071425585aa0b4412a86ec913b190c377487b913a21ea848d0912211264e49583b71325424606b80c9047224ac21680db019227942b29091136d46be0788074a34f192442651a388a6395a848c54d212125de2fb8976a343066482b519f89423f2a8cec17d02f634828cdc7530e960eba8ccc3cd2195444e034806700ca1df48a98753076520861fe8820909b1bec4264931861a24c2089c17b022523462fb88d093f71ba44fd49198df22462857c3fb22251f8e02e90ae8737080c1cd45118ede1f8a287c5110f22143a089c201022521d6255803d00e50bf640a87c500e200148c84011830221d4252869311ee004400182fca32b01548218152a31f1dd438f87a0a1ff10043cb410b821643fa743c7a1064e3a1c1fa812b037120062b681350b1a200483f518b86423bba8c0c05100aa07c28bfc6ef0e6e1ab2890c08b0112448228ac089011e145216fccb305be14328bec16f075d45ee1d6828d076545de04591718112031c0688b5ea2df1d343a7812ea2d31df41428e08a2bb03ec05750118c8a11743384e8fa02207ea26ece8f09ba283a49dc03f1275456e34e8756a2af15b42c751538efa1aa2806c6830c02403401a4973819a25ca105c20b037d45460fd81f7023e3a528a3c05502ad44ee04581bf01ae00d2894c40303f607dc0a191289fe3381c68b8ff119ad44e61ff8924a26f21044848784a25b117c28b512b88ba15ec2d05129811600d2890c0c701a228f20b3c08f02cd26ce10e83f28dbb1b744d95117856e0f622afc0cb0abd084e1098172a2270d341bd5111842a06fa0b3c4330069044e0898166887f10fc26b50fb80ca08640948a1102f143de2d085cb0e9a1d542be8fe121db0914869c3af075608640b9508f8a6a1252835c1ab03ea08340974f8d856e0b8a7c4cd531f1212847c649cd939a345a834c581025d417678885eea01b05140d78e369fdb303c1c48bf49fcf1df474487569f2b0ebc7c1c1290ead3b1e25184af1ab5267e3bf899e9d53050c01a4ea5869e0d4401a4e8986aa0d5c01a498580be26125b0cb611b4d38662a48fd88c7f018431f4dfd8bfa4922090c12102461d5a6c0c6fb0f2d33561ab83aa96c308440fa4b5f847207c204ec23f013928b611780e3013e0e424e3c6fb080a24962fe87968993405c31284c920491cbe01489c689ef13dc3cb46dd8ef61a92332c91b06c5161e7548cf3094a3a92164cbd51726058c55340a782c63a72012c58704be00941a98341014e2d843ae85fd07fe1e5c381866518f6442416486dd120624dc66a87848dbb04c4492466584be0d4c2e5874f0bfa25ec5af8a0f145a199416487850f42167c48186270e0a236c5ba83ff1b0100962c3875d04be17f41ff906b0b0e097c2e58e89014e3ad4053825f0b0e172c01286dd19aa1e8c49b8c0b182e2e942b8872e99ab1b0435e8be08dbb161c12f85cb1d122d845ba85870dba097c2fe80a716c228b42e58b5f141e1e1448188c30e7611142d0874d11b625ec1ff8cd507e21e8415a870520d11b762c3825f0eba17f41ff906b0b0e097c2e58e89014e1b7475a4a0f8f02) (ReplayFast.packedGroup 6 0x1c2e6cd84f323e1179605b8677117a2064474870b0da61b546cf85e520711c2e393867706121c2a16ac7270cee0c2448780850106002c6c98d8d206e46441f6832505b6206416a88e90da61c32487c30900be243c3ee9083047a08fc45d82db1b261c341758d83206a1b4c1f48d628bcb07f406085e50a7628dc7518d8f03fe33da51bc52f00d21c9c33b83091cc2364c45e8819214223a43df870d0da628dc2798d9b085e225e8da8cb68bcb03046d087111b3a179444b4cf78bda363244bc4390a5e1c9c80084df09c21b4c2a986631176225a2f2cda10e22367421c80690cee03040fe807f061232542f68d8d040a362c2e485e90bca47640b9817700360df47f382790c9220648e1889909c24612678cda10ce60c240d2807f00d60cbc8b3851d0a3e36746d2806919de363c08781e91b3229346c585c9204d0696000800b034933be33982110a6a01a434f868f1b22368c184807f0e3e12040718da1020632dc257893119d7489c6cf4931810e146c8b3488b8412222c6c54711926219d4186872d0a3a20bc440871099833654186872d0a3a03e42528cc11b4633ac43bc8770f8e45846fa4ceb8cea336645d871099830c3407c84a50f5e0a446c84cbf83fa46fa652c0791b39109634084250a4a12325b3c3e1080a40d259dc3a1170a0ec44a0468d8d1a384a584c405013e07ea531caa916ce0ef45f74a579b6e36e2529c0ef21d127761fe89dc94a32ffc593813b16f1291e2038796944f180c2864a259d3206340c28e78912b03cc44a8a0b89c6472a500c215025d27e6219846c93ef0c4c73149dda06608541f849b994ee2cec09b8b089353381c7f8909719a205fc67449a1894a12746ba4999803a00cc23649978aee33c24c0c14d0806180432349658dfa25924bfc56d026a16324b2c5ff08be14524abc97f077a24ba03fc07f12931e8c4f4402192720084044802d00520064015815302ae17dc8944933897a40242ee48e7895e12b472b407f81aa00b47e8807e8ffb1c047f9407f80fe1ff4655807f04d249423fec07f0ffa1abc8cc8a568ffb01fc35789f1079a3d523fac74f0ea61a8a03fc07f13e20224014801901161fd43fe81f10bd6055a3fec0d1018e44720f5c6af094e07aa3fac0d1018e08c400c802902a202240458957098e129c4dc45eb81aa034449c85d1090f173430d407f890e01fc3578dcf14ae298c35c8a0a8aeb10142ba438b811a022c1a9903280ff031c069807f067e0e2a03fc26500fd0e2e15c838a898f36f46e3438b898e0c3c24384c7081201fc044808d0d5e27fc4f8899712fe277486583430ed20ed4132896506c620dc421838b0cf6350466382dd1a9d121e03f86af090e27c414690ca898f27c403f86af098e41bc92380d501a61c82263c6410ede1aa4146878c890f19043ba86a880ff0ae403f430f81a6034421042f78e9e17aa15cc0c70fe903b62f885ee812f0234045841719b101fe03f809701da49440bcc6af1b9d03b63578dcf14ad01fe04b82b901a600ac144808f011a01fc0768d251a62329469b8521085219d41898713148e239c8678a530d7e1222076c0d1011e00a4046867b148e295c4d080ed0b4605e4926894902c633b467b8cfd061e148421486d50e2632646fa42bd9c6a33b2076c67b148e023c0168019011a289c2e68a0108da127c35f8d3f1ae235dc187852108521b548e8407f80fe19ec927407f81a600ac14480d1005201fc52b89a101da289c0bc8ceb02c62522076c02d00321734500846d093e34b203fc0d300560a24068802900fe05c4675407f81a600ac144808f1a6210a42908089197e022c680808d1a4a018406a80d100fe045c102879f1a560c441ea84870b460af430d85db03521ff485288870fb6131c07580ed0da6349c17b8d32857b189c3148d331a2203b40e282bc890f0234692808b1a0234ac1ea8205022e121c0468d250116340469583d5005a006449986b5093e29445128d2d0b9a11b2499c08d141626644fc89a90cfa173449989811c5227da243c08f1a6210a4290808b1a0200b400c81a90fee1ff48678887090e130424f84e108d634b2652cd250daa34da4c3c59f08d922263be8ca4812f0ae44448987012e27c2652c2850d521d4c1d54991811a022c8d540e9803200ac13740978d5e432c1af8019011a00ac045809707ea0ff4137409787960a7c068802902e219cc030808f00fe022c0748ca5012e352c6a88d0519de0c4410383d50a4210a486889291322433c0b1848c812f19cc0748ca5137200b400c84a3012e1744313846d1239025e06a80d1018e022404582390aca35ac6658d0f1a3e081c0e28096994b0184063808f00fe02340458d031a8634f469c85210852081c18590d1219e12242518d451317189c80249878d5e27c486583cd130e262c35f898093ff023404583fb194922263578d0b219627fa074c0d1011203a4660888901f2431466540e981d603b40748d53218a3452685c28d14971abc503c79f0d4d27fe5288a630d7e282a1d8c7750c92487a15cc9ff13e21abc3b7878d0ede1abc1e683cb051a19cc0458d0b011a350406980d1003200ac69786a9047e22f43a9881121aa09bc16d903305720ec24ffd24f149627fc3588a0694971ad435c8a4aa4a329443588a62a49f291c500924d8d7e294a925c03300620d72924c6fd0ce1))) (q (ReplayFast.packedGroup 6 0x367c81f91d8874f03dc1d3877b0efa05da1d3c6731b4a04946c6820708120b9c6c88129024e02e40178c950eae19241cb8d93126a049c09280310a3e14946d08d9d207e3fda1cbc2d9203a0b4a173c2e7050a008c01480f7072e0c6607280f30632038a1cbc6991b3a01840928d8d05ce0e846cc8207024e04a464a83a70eae0df404180b911f236941cb8da10a3a1f744328207017200bc886840d1b260f44373920a872f04946c682e706fa0e846cc83971b2e1a646ce88f91b4a0184103816f010602e4011802901ee042c2968d8f01c6041c65b818d156a2ab4242847f226923e60308207010602e40118029005e03dc29287dd10ca20d43d98da10632038c751810d1b1e365486c845705b644341e882d11b251ece2928e99196e330425282970f6619d46d1469985ce049c0948c95074e1d5c0b780310d32125a350c6990d421d5a428c0f3063314ac6d043059dde3302173c0f7237d02e618282e706323694017885101721c541444311969a0a6465b41179b423a8c0838d8f196e0604253913081730d5c1be83191b4a0c446ce82e710a202fc05c8111192a0a2c6ca83070616364c6cc86e707420e8c1c9899f0eae362c6cb812d1b1a23e465b880f1b1e2d3408b48f9830a059434987c522620a446de4319861a36541458850862323e41888d9913121e7c6d28313061a364c7758d9486230d5c17388510062325418c83111b4a364c34f86e7133e2cea4c4c41711f3214401788691b4a0c3451c42e790a223e46d28313061a364c6ca82e70455242e29a8d9c91f314e44288305005e23e416c8d93060e28e247cc029060a008c42880310036325434188f90e4223ee34b915a91f300c4014802300361a0c428812d0f3e225e80e822b07f121762d186311b3921466c8882f862a366418b8dc6878b147c29285231b4236746cf808f11f101ae6c780e500d60f14087440f851a365a1e2c18104020df407b90bd10ca103c41781650d261f1489883c5146d20be0c082010222000c7278d7722350ac633d82b11b45198e845850481ef03dc331457389560a564f08d9a83fb489c6ce40f78ae636840fe80f381e603dc14a4663996e032c8da42a1854236522b9c0cb112e07f4077913f1b1d083e12982d883fb083c6c881fd043608741088d8b1b3215cc6c7420f841e3fea1e2c4ad094e366c6ce869f1ffd083e10783c5196e0a645a68e34878b40cc10740f581be032c2b240f181ea03c414acd8f101e32da107c20f1b2e0a6414d8294841f083c854821d1b32086c10b8d8b1c9e03fa14ac90b1b45083e0fe87bf100a20bc1078cb7101e0a546c78d9501ea08a430e829d1b460a546ca880f1b1e0f1447d8662878b037c06587310aca368219cc30d1fe5083e51b8a39041e037c06e80f1085e44c46cd84a71b3a046c34f86311b4a16f419c8d8a841f0a141478cb705160a446ca8da301e2083c3df842f2262366c25784a7078a3682107c28f196e0a2c6ca837d03fa2174854820f131236621e2cfff1b39083e1078219042a363c8108d8a822f203c6c780f5022e413c8b987ef0c3a21441e287810bad242e10d821d0422362c4858d8ea067060471ac21b1b151ee63dc8d9c90c314942918ceb1b390ce610e81fd1b320c6471a880f053a0a5414c8d8f1b4636546cb872701ea0e0443083389c6b32dc71a81811ff538d671a8ffb8422363a71ac90b146f0a446d1490b9c6a36647fd8a371b4a32dc077890b1b3a129c89887bf042e42a4810d0f31b1938d665b8d9903fa36541858e34946f32dc6cc81fd146e38d671a900986fa3fc27fdc38105270a4c6cb4e3581de38d2485cff106fa32dc0778d9903fa1a7c145828d1b2a365c85e8ab5106a21441e286b712153fce39383389fe336641468d9707022a5a51bc3190cc708746cc45e58c62366a248c06900fe038c730830506520c7c6c98d911b2a021411f8491232203c481088190bca23a425786631b421b5451b8d9e967714dc8d6456f860a15bc339811a8adf15bc51cc28b1b2915be25384290186122443c87c908e602e403f86af192a0c1c2b791311b2600dc1268b850d3a1a5c1468d97030a362c59d90fb14713f06314810e884f146c21384c29f070a5c6ca4e99852a0a746ca87111b4539e62568e63892a10c46cd4e35a17a3366432841293130c2c209449180fe19ec33b8d9d23e6369207ccda50e5a147c07c8673060a03842d184911b160174104827b1b220c8c6c98cd91e5d09ee104805d070e262486890e721de003c13d49898012002c4c44e13865233f46c84491892244ba703c305063a0c7c6c88d99047e0e1c13d87ed1f8137fe2db8d9c9beb049c7c14dc78f3e3692437c181091705c46c5416990de42a4245837d07420e4c6c58d97030a05a2245cfe5170a36743398691091636f62538da29b73003c8c8410580c60414071440f86fa0f4420b840f1b3136de1e88d77838206da6a8d0a31b25352e05d80c10a3a146c28f8d9d1b3e369404791d9231633bc6ca4d43a19237fa6a0c067192a01c401b8245007a00d48648d9a9a7b08448ed4d39824a448a69bc21b02e534c63cf8d989a5714e46d24d2781e601d22abc0f90e62155a692c4a5093a32dc7ef8d9a926b021449a4d0b9b2636146c64d0580923fea680c01300f133f63888da30e1a33de1548cb68e1b03e418b84a50f5d) (q (ReplayFast.packedGroup 6 0x363a03cc0f1002636940858d91013a362c10287f71b3a02e4088803101c20cb41938d991b260e1c1ea82e7108a06a429085db1b3e1c6c26f40138216364404e8d8b040a1fdc6ce80b90d02149400980791b2a03c418c838711fa366203cc01301c21fdc6ce810b1b221a0404e8d8b040a044407b831b063e364c6cc8e0707aa0e1c2d188e306322044079909f1b420bfc0d4401383421fdc6ce852502163644340809d1b160814041805d01721f743ef908b10f20c6420a8d95090a01e465b8013000a12340b190a6882b02746c5810b1b220c641c1829f1b2d0c663fb8d9d0a4a02746c582050172020c0858d910d0242c20d0c023005203dc18c410b804600a407b810b01e603c46d08d95063a4632085c1a1021602746c5820501061fdc6ce80b9082a3694348832306520c746c98d991b2a21141c08d9705360a646d18cb70cea4502348c4151b4a020c04e8d8b040a02e40c881a102161fdc6ce8111005e03dc144837d06ae1ecc873812f1b42168c2c284898a56189c30d4415810602746c58205017201740d0810b0fba2194017832b05120df43cf84131b31042e3fb8d9d013a362c0118029005e03dc28c85250a3a36946d0832b0216463414480e3020e01ac65b41a1832202743fb81a105221fd20d0c79f082a368c0d080f11f05068620a8da31f0602746c586731b3210546d186911b4a122402e87f71b3a149410280b901061f7445d88451b2606841e888151281068604e8d8b0106081408880b900ba446484f839b0342475c6c74845813a362c0418205022202e402e9119213e21141ea81c1073646cc6c74489813a362c1c0829b1b2d10566cc81910fee367404e8d8b004600a407b86af0fea0cac20684150a3214740718da11d46045c0838d8f0f7e32dc85490f30302402220ac09d0fee064435787f5065610343398d8b040a020c6ce805d0172008c01480f70fba1f7c45f886510f21efc4c4853901c6045c25184890852367c88684151b260f443748940931302746c5820501061fdc6ce80b90702365c14c9141196d1fd68b787f50d461d4409748fd863e0c946ca8d9301e224d247cc8611b4922561c38d3090c736647308d92888f02746c58023005203dc223810d1b3245941c38d9090a31cb46e34817807a03cc44a85531b3e13847dd47f78a6a00c47e846998d3201d23edd1af0d33001413a4411834a42c21bfc1091b1e060484942e78fee43bc11f81ff870e09d204ec03105ce3694208809d0fb6367204ec09d05ce36941958d9103fe0c9c6c9823f0172464433d8da3065a3664851837f0d170a9c6cb41ff813a0b9c6d2832b1b22017c0928d8d065a36641938d9307aa08fc1908d9501e207fc070808301720444018881121de435484f90d1057e06a429086d30d15104604e82e71b4a0cac6c883271b2608fc1908d9501e20cb46cc80e1024a363409481270172325433986951b3a104440b919085cf02741738d9506360c746c98d910d32204442886731179214634c8811013a0b9c6ca831d1b220c6c6c9823f194a0274092812701c200c481f91ac8d3304946c6809d05ce365418f8d990636364c1ea831d1b2208fc0ff80e10172044401890d5213e0afc0d486d30daa1a2e2ed84df1b3d0b9e3458d9d05ce1a646c8468b85ce36443458cb700b604946c680f103fe020c05c85250fba20d40788339146d1a2e17385c9851e3642242ccfd074b34146d04397807a398a173c86101e207fc0928d8d010602e404e80e1006203dc8978d9d0d0242c41be91be83ff027407080cd024a363409481270062008c01480f7018207fc1038d8f1b3207a440788fd0652369465b8d951b220b9c6ce870d218a3682173c0f7192a12442e48da30d1646b204ec031072e02748978d9c813b12146d28029004603dc1cb80e301ca02746cc82e71b2204946c680b90d0214941d248158da61c4a1d2c8151b1e07fc1d2481581ca203c75185279a4a1ebc65b43a5810642c41be83a4890b0274698439790a20e5a1d3d0c51b1d0e5e28c82e71b2204946c680b9072e07fc6c785390a6a14ac4078da51b3a368465b86811a4a14221cbc51905ce364402f81251b1a020c05c801b0fba434484590cf0a7236941d3852f0a4e36746d086811a02033c4768396874f04946c68083017214641738d9100be14e46d290d1219e033c00d8d9f0a6a14ac6ce8da10d02453c1cbd00f196d02761d38539090a42941d3840d024a363420482e71b2204a4093802f192a027433986951b3a10441cb8d928823081c05c8111006208fc1ea8935117a06a429088110bb6367c86a84df0da60afa1cbc715072d027601883a7081a04946c680b9040e0b9c6c88127025220542428863081200bc04e83971b260f54208409d80be325436987990eae1b9c04e8d92902b32543ed8d9d11f214846cf47db8b922cea242c031024e04a41d381251b1a081c04180b905ce364402f840d0fb6146440a8409005e32542428d9d0a42367c47c8673117a364c374839691f31c843dac6e50f321d5a242cc950d2a0312206c023005203dc07280f301c614b46d043a7804600a407b83191b4a04946c6820705ce364402f808301720e9c20690d1219e12142d185bd1b3a1a048e9848c890b103401884971b3a479c1738d910d0204946c680830172081c3da440d824e049429285231b3a) (ReplayFast.packedGroup 6 0xe920c9c52d0ac9017e2e48193061203c41548da3101e363c100805f1b3a147425191d480bf203c6c782010612017c1548da30e6203c411b827923d21f7213cc51b19d508de0438cea845302e46ce41a99b3a364467e8d2a834b0f4422b41a18a760c24078805b0ce624c40d28d9f117e33c428f8da30d1e3692079cda3054e03ca0b5c541020b021c6cf40f381e636546cb853b1b4604147518d8f020e32dc1488d9102d6064e0858d8a82d70e0c478410b8022448a082c52d23c903ce296810d23c902ee2e886d08173004407b916a816f32dc04ec0ef1b1e03cc6d080f7218901e60df8d8c80d703dc03391b11b261efc440807f01c645941958d951b4a1c9c29189f68027363c65b8181002634c405d80c100ce017689e8d908027017407b80130642463202ec01100560064016808f00fe367c6d185211b3a1a3c7f540139b1e32dc6ca80130a3203dc071805d1b221e7c0358cb703023fc202eca4d1a61004e195832d1b2229346cc4011992a00c43fb8d9d00263634095812d0022146429285211b4a367c2f687b509bd00460098d8d013a362c05c8111004600a407b810b016e05ac6d280790a72038c0088da11d46465c0838d8f1b2a32dc0c082ba802302dc0b58da500f2068408581051b221fdc6ce809d1b1602e4088805d1b1e0804008800d1c5e32dc1588b4c80bb1fdc6ce8d2502d636944078cb7013a362c05c805d021602dc0d08079022e457a0b5c0b70046004c6c6816b1b2a465c6d087f71b3a04146c886810342042c04e8d8b017200341008d8f101e149a0b5c7f71b3a04146c88681016e0684085809d1b1602e40118029001a08046c7880f090232dc3868da0816f042c0828d910fee367404e8d8b0172064c05b81a91b4a1a0413d8d99063e0c946ca8d931c2622f46d0881910f23cac2128d9f1ff2366a05bc0e1021604146c887f71b3a02746c58111016e03cc0788da11b2a111c190831b02d636946c987ef0d02198a0d4c10b020a364404e8d8b0172044419683271b32364c10483872305064e08581051b22004c6c6809d1b1602e408885ed1b3e021c0c981a91b4a0cb46cc820922b106a60c980131b1a17b46cf85db021604146c887f71b3a02746c580b90d0209ec4388d990daa0c946c9419381c2042c04e8d8b022202dc07980f11b4236542238321063605ac6d28d930fd2220c0c9410b820a36443fb8d9d01ee168c08580f301e206846d08d9501c2189c22383210636186c6d28d930d0214148a2819282171fdc6ce809d1b16168c0828d910026363405c80230052042c10082091b1e3664407879f196e36940d484811b4234943d741a98c5203340709013036208da085c1051b2206a41be810b1b321fdc6ce8229020a36440098d8d017224d46c28d9284531a046e341a9821636640d48dc682171fdc6ce809d1b1604146c8805d01720e1c08581a91b4a01e486890eb21de08a433d847f1b461a6467b4229817204148588d90835304146c887f71b3a02e434090b10fee36740828d910d021c140098d8d0062021404389db1b26367c29885ed09be1bac4fe410b820a36440098d8d0fee367401880e1021602140438d931b3e0c9c2f684df1b4a1bac34089fd13b5042e0828d91013a362c02e80b921a243bc0858da5064e3542085c7f71b3a02e43408278820b04141918d930656369404280b9063a3654078809d1b1601741948d9904121f7c4438193117e20143ee886521a242d4070811101ee042c6c781a91c5e23dc18841a98412168c30d861d0452058c2094193802636343fb8d9d0bb617b44758d9e82170414194832b01c203340098d8d01ee2d4431481b1032504160098d8d025a04ac04e8d8b017204440178c950342042c0828da511f601e4144837d21ce045e1048d30820b041408b8cb70fee36741458cc0821704140d080131b1a1fdc6ce809d1b1602e42d1810b02c20b9c6d28117196e06046c786290352367c04387b285cf02740098d8d025a04ac0178c9511f60a243cf877922f5042e08281a100263634096812b013a362c05c8111005e32540858cb7101e363c10081171b4a23ec03c828906fa1f8a08bc7f71d323672085c7f71b3a02746c585a3020a068405c8111005e045c08582010412363c6cc82e7019e18a407b823885cf1fdc6ce879f1b4a008c0148304835314c491f41178fee367425280131b1a00c407b80870002367c03985310bda135c3e4861b09c2226430e8550821701743f187df230e0df443c8007051219cc47641058342004c6c687f71b3a02746c5805d017200c4011802901ee3684240852b1b1e038c1008107196e060408285a30c4e186c2ed85ed1b3e021c2149119117e461c44187bf007a130408b8d9b09c21fcc6d14105802636343fb8d9d013a362c05c81111c5e18fc04384a11b3e366c2f68ff880f3004c6c68031005e02140438d931b3e14cc37482d9036a137a006c679001a1232009c079002636940858d91013a362c10280830fee367405c8111004600a407b8321081a06a407181050212043465b8d8f1b42060428e88950fc506a60098d2a80f302746c5810b1b2201e41c381a880f3365403c81a99b32004c6e3407980f203c40858d91013a362c102808300ba02e40d48cd90fb906a63fb8d9d013a362c011802901ee146428e80e31b42041c7518cb7149a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4340848da11b1e12ac0c08f3b00e502e603a80831b1a021c6cf80851b2600241be810b1b160824003805f196e004407b80b91d46363c0c08165221e1fbc0e08865034902e6197837d0216362c00380e5019e017c65b8c950a7612ac08780b9215205940c28d97071e0e6407887c70f9220d444c829b1b461cc42ab8553066e187427082db046a1eac39b89770dd610fc3ab40f180be05ac65b40b980be32dc3df816a80eb0df40858d8b0412001c072805f196e016c45f90d10f7e201485a807900ea05ac6cd40798216362c104800701ca017c65b805b002203dc6d08ea3021a363c6ca90f3073636346db8a5280eb042c6c5820900be32dc003837d0192031c0088c950516365485f8d97071e0e641228d4280d7042c6c58d990412001c072805f196e44f41be810b1b163664104800701ca033c02f8cb70302363c75181091b2a01ac03a8d9b0c62367425280b90002002c0f991ae80eb00f40b584ab22961efc00590a104e901ae02f8cb7000e042c6c581811b1e09c46cc820901ca004407b85a30efe23fc1d98d8d06a606fc2db805f196e001c751810b1b1603946ce84a5017217b4082400d800e039402f8cb700b6003408b8da1094a457c00080b6800f001c6ce8535000e367402f8cb700d6364403a82291b1608246cc81a101ee08146c6808b00d207a46d284911b4639846c980790f7e42848db868a80f303c403c8da1000e367402f8cb702d61792078c0071bfd01d603c8da10342001c6ce806900ea01ac6c8830900be32dc078801101ee07f46c980f91b3600f4255816b22961efc043800b2142367c13a852f06fa398413c8d9881f3001c6ce843103fa364c04680791b42001c6ce806900ea03dc10384951cc2038c2498d99064e03e2103c0791b4206840038d9d00ea01ac6c880f10a6e14bc6d28d9f0e5a021c10384970ce609ec4878d98840f01d40358d91061203c402f8cb700b606840038d9d0a5e367c04387df11d201e46d085371b4a1cb484182db01c207f46c98c950e1e1b4c2d985bb244107f603c8da10342001c6ce807500d63644184805f196e03c402d8085126a3cbc8688673117643ac0b58d9b086232cc0628d9f1b4a1b54396870e82d700f42558d2680f306840038d9d00d201d40358d910612017c65b80f100b603dc294807901e601fc07183271b2602140b590d1126a43ac339842f1ffe366a0b5c079000e3674034852901ee03cc03f80e3065a3664103888b1b1901e60038d9d0a5201a402f8cb700ea01ac6c880f101ee0a0c0b58e611b2601e43398fff1b3600f40fe888521d643bc038815f214507f60038d9d0a5201e43398495084607f46cf8da501ee01a4141816b1cc2364c36a81a122f2130a158c2011b1d01e60fe8d9f1b4a001c6ce852901ee01a4141816b1cc2364c36a806b1b2208fc0d080750612004445e881121aa220c15f83d10ac2138426285db033a01e2141c1fd1b3e021c0038d9d0a520684034807500d6364418480f101ee0a0c49a827b10c50a0e03a806b1b220c2407881fd1b3e021c02f8cb700b606840038d9d01ee19cc7ff8ec31b3600f42de90a71b1606041d3427b834201d40358d91061203c400880f704f642c20b5cd99040605aa0fec00703f906864308da50452362c06080071b3a01d4078805f13c216dc6cd81a11b42004c6778eec8343017c65b803d0182001c6ce807500d6364428d84ab1a4e367c3df81a123b108a6003822882bf0df400880f702be122a0d4c01101ee168c0b082b082d7401c6c741178d0219ec0798da4800f001c4c58da0800f11cc03a806b1b220c2402f8cb701e203dc38681a9094a14746d285090ce6001c6c9808d064e038c0328d8b022e05ac05cc05b117e43448a5915f0f7e43bc002913102c609d2003c06b1b22017c65b80750e1a3694698806b1b2208fc042851d00be32dc2528075061203c402d801101ee001c868915f21de168c13a83870561001e28e805f196e129403a806b1b220c2400880f70412362c05c8275103242843df91af000e05cc2d18448817308246c5837d197d01ae03a80b90522368c035805f196e0cac6d280f1050632cc6ce8339094e20d443b406b848a01d402f8cb701720c8c6c9832b1b4a038406980670022367c36a806b085e366c02b8035086210dc6ce86f5094e19d41418c5e852b015c23540b98172368403380f70a56038c03f8a368173019c03a80f70522368c03f80e30a6a36743888d2a80eb01d46ca40b7894a349a03ac0750546368a04ec86f1b1d01d6182807500fe03dc33b867b1b4a36741908ffc80eb01d402f8cb7013a01946c5829f1b2e06144a3409d80ea027403480671495027602f8cb700ce36440348d9d00ca02746c586af002203dc6cc9113062a082417f913d0a3a21bc1d38da080eb0aec6d2807f0d5e017c65b80f700ea0a2c6c886a7062e0b9c07180b7063e366414a80b91b1608241c3886108210a5602f8cb7095a0a5203ac075060b0a2c6c840758576369402f8cb701ee0c5c173916d1b2602dc45e90a10f7e01d46ce852505fd01d602f8cb71cf2017c65b839700e90b9e18b805f196e1464173890b05ff129c28442e780be02da15dc07f01ee0c8480d42a1886210e46cd8d9f0952282a02fc05f05410ac60b98d8a84f70df413cc387091506960d281b6846f041c0c9405f80be) (ReplayFast.packedGroup 6 0x1fc46e240f9879241e207bc44b092d0026004848301ee1b0435d8c8081ef120c642865509063052079c03305a20b5c193813e81e305842d740c58aee15ec8b440c388aa195a060c46108ed02fe28b8513017b10cc26f40b98062007c0a8409d813a04d409b8b0c813b2cfc0998b8680f32d3c0998b8c80eb01d47078e9f031633e203ac07519c20614725407582fe05f46af4073842e06fa035c75b218d017e380856080bb12f440f8ebe80b704ec7028590807b1d7c87f4037888a197a009c6c10cbd004637d82c70de5003e1ff875d0a7d003608f91b880170e1c42387ed241d00260a08905070a3192003c05102cd001626580038df2102a000c10b1b1600040048d910016000c6cc830b07020a4c6ca400380123644145800b06fa00246c8810b1b16017c65b80051b1e060400080c3000e03946ca810f061a0c1c0018da51b2636740798b850ade1abc339869d1b3e0d84811870a801700246c8810b1b16017c65b80051b1e0604000800701ca004407b800d1b2a043c18683070616000c6d28d931b323674079824d094e44c400587bf10663632006c0090609002e1f68f1b1b0606fc2fb8b08801320bc00040058002001c0848d95061636641868dc6800700041858d99060e364c1868da50612364406180bf0216362c00380e5019e031c02f8cb70022325434f8fe507260e741d18d971f1606142d18d4102d21efa000c007019200040048d9d0006004c75140038002017c0068007021e00146cf8d8f001236740858d8b196e003c6c880030f7e42a485090271966168c3398db911ed00160858d8b00be148c00240039b1e003c6c8810b1b16017c65b8181001a001c087800b000200246ce80e500e201cc0018d9b1ffe08cc33985a305fa1a4c47b400f801600040048d9d048a21a447c400d800203040858d8b000e0394066805f196e03dc0868109078a36846c78da5001a06046c8879f227a3662005c0010182042c6c5800701ca017c65b837d001636441bf800106fa002c6c8800f0a7600246ce80070192017c08780138b6e352a007c10b1b16001c02f8cb71b423a8c0868d8f11e23652006c0091b3a147c6d2869f1bb9002e0048d9d050a3772004c10b1b16001c02f851d0a4a3684751800580263692000c0051b2200040858d8b00be027465b40018216362c00482b10012003c0028d9100020174005839d001a36740038ea300be32dc6608dc6801b001c0858d8b040a363464a8ddd0a8a1a82005c0071d46002405c87c711ae003c0028d91000201746ca80cd00be32dc146811b0522365c3398da30e6212bc3c186c68013003c0028d91000201746ca810b1b16001c072805f196e016c8538037000600f43f18d9b06fa03c2000c10b1b16001c07280cd00be32dc07b8085010602f400080091b26363403883ed0f7e42a48158164800b042c6c580070192017c65b801100d606046c78ea300161efc0b58d9b000a20648778879001a02140438d932466367a006c05f196e001c0858d8b0302363c751816b1b36039402d90d1035227846ce84a5229a02da002c0070216362c02f8cb700d606046c78ea300161efc0b58d9b00ae001444981091b2a003c0c28d9701ca464413a867302be058c153800d1b46367416a8731054203146d2400580be32dc0b58d9b000e03240638011047a001401a80b708623672005c00f00be32dc0858d8b00d606046c7800701ca016c0088c952142002c45f815f040a09d48518d8d047a364c78d8d8305d60764178879680170214041800b1b263634139827480d701ac6ca800f0216362c003805f196e01d403c82011b1e3a8c05c87bf0f92428444c80f91b3a1c346e340f9800e042c6c582011b1e3a8c1028d8d001e033c06480c700be32dc0088c950a8a03e407f8d9b10a2205a07fc057086200d411e82492322171c339839e81f3001c0858d8b0402363c751805f0ae632da05cc0070216362c1008d8f1d46039402f8cb710ea44c46cd8d2513c2367203cc06b1b2a042c6c5800701ca033c02f8cb700b622fc86890a7130a1efc87780050b4644c48c8847f0f7101d60858d8b000e039402f8cb7010a020c05e8d931b1a09cc849406b801e042c6c5800701ca017c65b81091b1e0804849837d00ba02140418d0a80bb042c6c580070212363c100810d1b420394067805f196e016c45f90a70f7e000c01e91311c5e366c252885c801f042c6c5800701ca017c65b8d990412003c6ca81091b1e060402e8a39001f001c072805f196e016c0858d8b1b32082403a90d121de42d445f88050f7e01ac06780731b3602e46c88387227a42c43ed81ff00f219cc036800f016e3ec46ce85a3073d02e6035810b1b163664104805f196e016c00380e500ea22fc3df80731b3602e401b80f1848a001c06680c9018e017c65b8011051219cc01a81670862367c1488d9d2112368a05cc10b1b163664104805f196e016c00380e500ea429c04ec185081d01ce02f8cb7007a01ca03ac06b1b32042c6c580070192017c65b8011010a021c00080090016364c6cf8247237a366c03987bf215242840ff8d91051a365c0c280fe80e7001c072805f196e004407b816b00e23a8c04e406b9b32001c064801100d6364403a8085010e364c6cf824d00e646f46cd407380ea0024000837d0216362c104800701ca017c65b80b91b2a)) (q (ReplayFast.packedGroup 6 0x5e02c801721961ba200bc9e50d8e018c4bd91090d9e264c4e9806312f626dc02c80db00ce01940138023002e0e0484885cf0ba224ac0ab89bf08da04dc71390d7071e468a031c23b06f209a4495870b01920364130833f12c2274c3af89b72212016406d806900c6009c00b82b100fa11c422989bf029a254c055842d0dae061468d8d15197a127416e90951a26159431186f90fd51b5e034806500c633a42508e7a885b2794110842d0ba21b1a238c06500c6289467980d78306346203ec02704d208ec158892b0e1627944db89d30d7e09844b080d70192431411888ef00fa05342878517137e12dc37c89df004a1b5c238423b9256016411d470b93a626dc88489e501b60324034806500c6009c00b89bb0ac211ac22785491e8e161a374c9ed0f46279236bc2b71349030e31b80c28d8f1e8c4f646a18c921c544fe46578c6e1ac432b469f859e0fda34ec0551ce51a662bc8fe287df1d5c1f79204885710ac5a34425884a361c8cf8fd28d271bb43798327240910ae3d38b4e884b10ac2128d7c8d231c54288468b8dfa117c2ff8cd28d0300c4011893d0a65071e12186030f26145a0e1c1c3038e071471841c38002070c6e84679979e1afc5e6447d9e62380c23e8e66839337bc0e48f0c8ccb0254000466397c218fe3d18be28bd308041048f14887f17a4298843e8c7b25244f8461b8f4630a22f6cdb30bcb231c48345c99fc216822e3c57117e516ee3ab85858b0a160c01a45b38f462fb2240c751090106a66d581a91b5e13a475945ab8d9e373a08ac115185515ce2b98d550e5a361a2b9c7250e4e354a2b7c6270ab9158e1fe82c72375155e0da85538b0a04ba2a8c08d0e79151661d8c6908a631ba2a0c75d245114fe03180472449111e1d08292859b3eb41668f3e82bb027453d813b152904562238b7081d700fc07582dd022a071c0ae4539807603bc0c380708a670f1c6df452f8af615f465c40c388aa291406145298e9e1d4c352452781721f62141c57103320a0a292c6b50c6e372a291c405164d124620e918e8907063c35643058ae23d3202dc49100b614743058611080a0ff42418bbf181e2c746118c1d0ee217345fa856d02760c1460d86cf091b12343c643058c6e2f6435a8453060a163a241c611080a124402d851d0906306458d8c130b9a2fcc1328c1117ae18dc09d86b508a6320a241c51d09061e9c61b44838f4e120c2e68bfc8907124420283fd0f4e2c943d384828a33088440044918c161014200849116de2a241108b02892314643088401080a0ff42e68b0309222d8a05fc7950f2602fa02dc05b0917182c50f405b8a52148c292805b0c16122c09d81330a5d122e3bd848b0d9a17343c6848d17e9122e293848b220e20fc401907f044214be2e68aaa8a4f1dec29345298c160ff45df87a71781148e20083fd0a462d8a293c3b51be1148e292860b0c2210045b785cd15120884248405b8a4a1dec30886cd0b9a1e341da840107fa2ef45b68bd70a46016c5f945258c22101458d8401080a1474593815f161e2c0c5338e290b9a2c62291c2651821148689b91068a3b182c51045198c16100450d45098e2a102a282c2170375132e7658dd30386370a262c019240d130e5928b7702662ae2260c02902a112d612b8263006912465b68a8910022da2246c3b5091738148394485a48a2de2241c13b0ada41cc44d9067178206642ef4481825e090203cc07915fd115e719919d1d0111265818a67077a2c9a02dc45300b50cde19b8c1e888f0ef4559443ba3d617ba217c12b0379109e760905e85ab192416a432d84f60cb2212c4a31341108e3ae8996882b133431e433581d60cd2176c3fd05d9104e4c08eba804b195401244118a42442a207c4e3084d043608687f8881b17fc77843ed8c9248621e4c6f71ea10f160809236877317e487b43a788323a1a1d2c3571f290e8e3b78966873f255c4f8439d98f6283a1cdc3b91db50e66218843b0b410e5e0299076872717b4812438fa31218cc23b85d287031d342b1437fa2063e821b0c14b028a090218fc6370d660c7a19cc43108d50cde55b822116450cbe83a8fda865b097c194c7011f8d0c8e6e5844f09690c863b7828d20c90c7e1829044863b0c144b6431b85020a1439043198ef2378c1a9841713e90c4620c83f4861b1c04436430b9e061134450887d1fb10c2672e8e5319b90c1e20e87d0860b372445042ff8c6e1ad434242fd88aa15ac09a8f7285d70a4c5c283f085cf196475e829a85af2ddc5d283b9186d0b5638a840b0dea1bec39b42bf8ef2434a15dc795079a1e343a7837a8343167c0d042b180aa261a084c109047103fe110816301fd0a8602a859f2086055a14dc34506d10a4e1948288851708d44d44283897a2a3c36b427b8df23f1a13cc8c3107209d691e865884e70a1434e88fb049e0d72126c5ab1886113c63542458296167c74242298b72479a103c133026e2c62102c6cd02be05ac35341ff868a19920fec6b3136907ce3b388a710ce266a05ec531017907a66b984e51ae106a66d58ea6834b100c6fe41a180aa2854236418f8896124a0c5c01d005e054a0b5c3291c7d05a6066880c82c30ddc74a415f8d9a373a0a0c9b9028204d409d8a9082832b5c0998b82823707dc02681f4822f0adc766410b82462842082c11f037103fe09983b7031e) (q (ReplayFast.packedGroup 6 0x1b9e00b91e28d07005c8064167802e059a1dcc017077119fe00b8ea48cd7005c8724651802e3a2231fc017145912fe00b8682891b005c6ed4365802e1f5a156c01705590c4e00b8e608593005c335422f802e08ba071c01701c500d600b803484f7005c7f0426d91b6233a07cc0f917a506961a6876d082e32d207ccbe1058a2f845ed866301f206945b2826d034a2d9458a813b17b62a9c2e78bd52052228445288c710820dac1b483b50e7e3ef4865426d954e173c5ea83ff1bfa40a4452884104da12346848b9284db1d642fe827b17a22f7c25f860917ad06965ed875901f20fec6558aa7034a2c5409a826d08aa2f447f485cf0df22f545ef83131a1909b61b291c71629069607c85c317b632ac1fd87590bfa173c0d2827b17aa119c5e8856b08aa28fc13688a117be231c2468657059205dc5ee86cd1d55170e1a683fb1365170609d81351515162e3278f5a891b105c6f086df20dd110622a8abc8803378c1edc213075900f6380803c87ab1c44426427b861a09ec01243d3a04e1ab21d1c63911460d243b588f2870318dc3b389c281f32f8407c860905890c7e6478ef485ab0b6490583250f4105e6324917e81f32f4c33180f9177232ac5eb86af0eda2d942468137154d03e63318179177203e45f082c516ca2a9c1a2813706d220fc45190290c162f5207cc2d517ae2f6c5f0856d01f20b145a9831f162a06641c08bdf07461024837860b0e2a2f545ee876b11610e8e0cc834907b6215c44f897f154d0e061a48639056e0f7c42b860b11be1dac5ea431f869244cc2e786f917aa2f7c3b58639056e237c42b88dd07b23d8c36c40f98ada2e4c55380f9162a06644bf8f2d113503e689984030df203e45ef83139142231c6d942d597c21c043ac84011fd20b163d38bd881f33d7407c42558e82162a129c4bd195905e65e88bd717b605e425f8bd2833f15b41c49155113505e60bc8bde833b06740cf909a82f32f445e9817904a60b145ed845504aa314462786571192228c51f831e84ab2f845ed845502f2094c12a82c58eda1d6432482fb042e38e43ab425382f2094c38a86490eea1e8410e82fb222238e4018875723821e3c37642538f6a311400482c504a61154628831318c1094e1ea84550cae29643a2417982f21d1c3a687510eaa198c21f82530e2a142416a83751eca0e0437d90350896170429a83a284a72f445e9866302f215a45ed845504a60f4c6278ccd0cad094e5ed866307a63142102c02f1fe9066e1d883ed20020b520bcc1790f22066c129850920020812129cbd117a6066c5ed845504a63144630856d0c6e0e24450889b118e438435790cb1b9e0f345d48c7716f9094e0cd8bdb08aa094c3288c4e863f311c2e787a71895094e0cd83d317b5066e0bc879103361dd432487150a121e843779001043a0c944fe82850841066e3da8179188a1b440048467058a115477187b304a6066c18f4253979631940cc8b2f0f4a17f462a419b83321e9c3d18c570bfa2cc20bcc19b2002094c3ac876d0a62135c2208757068208140bc8bd0840b1c54102906e82f32f4c5eb856d17b611542e18c610c6e3d0c1c4876911422ea4463817921c1170e22a825484a7066c129864920021c544fe828507af1dd40b587a084a7066c3d98c4504a61b4400484670ada18fc5e58c6518c2316c12687610c6e3b8c7b683d721190f563d18c62863f11545e48a590cad094e3758c450da20024233856d0c7e31946308c5b049a0c7c31b8761195e312484683411465066e0cd825317a23d941ea8c4d1882314462785c30ca3195c46487a71146312c2e79045188d0f567b28bdb17a60f4e22a8be104ab15b45dc83d30f4e2f645ee85cf04a90f4e6558bdd0627296487042558d6219441a28b6484a7066c3da8f6508ce1ecc00486d1058a3114369856d08aa3db47718fc90972094c1ea83d71f6a1e7c37a8fcd0c6a193c189908d211e3f1433f83d323ed094e22a8bcd17921e9418f8bc70c162f120cdc19b06ea09543ac876d20de094c38d86df0dce0b443cb875700b60d045e88bd717b62f4c2b6845517c22f7435886518c6e42343b38bd484ab1ed40cd87b304aa0dd63ba837484ab119c00486d1058a31142b684551f6a3b8c31f825487a7326438942559796319463083d30ec248ea0cdc2b5081209543ac876d23f61bec01e85090f2e016c5eb8bdb17a615b45dc8b6517ba066c5ea425584aa1efc19282d10ca21e7c376878f0f711efe3da86fb0a121ecc2338c450da2002416284551dc606645dc4255864a09543c786fb0f731e7490247b5987e1e8c61e47b398a21d163d18c52858b31743d18c5a84ab0c94162879f04a90b1616287450f3e1bb2162c2c50f2e2d9c58a47af8ea61e7c37747ab8dd60fda39ec46519bd02ce0598f6f009a1682393c6f909a21e7c37847258eae1c4600b87e08e1b1c548d3470b802e32e22ddc01704b232e432785ba8dd3106436bc71b0f41082e10581fa8d8f1bf48054471802e0524754442d823a05ca1c7cdf502e50e0632486fb0dea1cdc51841e983d2331219fc4a11e910c7631d897085cb1d7411dc5f90f2d036e2508f2481b315ac87840c988a618dc18e407d812a0b92034c6050f2d019e3ad86f70f2d01960a6921480c717cc64e405983ea216c0f84027914218dc6e44023829a100c90a875506f5) (ReplayFast.packedGroup 6 0x411a303c1b307fe17f446886070b0a08bc08d48319186236c39d8f371061245e578831d15d9241e2bc8907086617ba3dbc32b0f41171e3db85c6921f18e4846490b88be018a2ccc59906f5241e2bc905c920b409428749018f021e8c4758c0a863f2ff418f8bec840f25d41038aaa91ff052c0a2871291fb1e8c5d245afa0a628ca0aec86902a502760ae809d15b5147628e85ae91e32d545fe8bf9022e2eea2e4c925143d139630c84e48b8317042e48b048bdb027c07145af8f4617b43d18ba505ae23c436187851202229c3d187810cc630bc55c8c0b02c611fc2d740658af6019233ec945183516663aa867c8247166409148f9876e38922bdc9810a5d116e322845a881b15ec20648f783ce16740aa42458b2e09121d3c0dd074d0c86364832091e73b04762431d8ece0c72478c7a3174a05bc1ce82d71b5a1e1448188390f4631645bb42798f4609e461448ef8d9623a2476d1f502ed120e3a6848290cb110c3a686a882df09840b744d990c6219426c485b9fd2287a3f6d0c908df015423745d988a6113c56443dd8eea216a0b7c26902dd0eee2ec85d4872b1e8c2f64037806e008a0b7c3bb06961df41e3828507560ebc10c87a30ebe0b5c0b7851d072a0e94201863518522ae45fe8c0b164a19645018f6882df0eec1a5877d078e0a141d583af043210243d187810f7e05bc1ca81730f2a0fec014811d143e27446148c3317822c943f682b7118221541ee86090332305a0b7c77d06960f1c14283af122a192c0b789e90e1517b65c48ba487771e8c16b8c29174a30cc55c83bb0bd9216e120885a91d7172c50f48e3828e1c2a44ac5650a1d21163aa840d0cf9202e4c0847108b2008a33ec34f1032030433f45558eea0fec3af867d0aaa202c3d045c78b8e2fc23dac3ff03f51d863ba87608ecb30a43598c2e8ec31c7c35246c38ec21b0a3b1c56d12a1155e1ad855688e3099c12c840308e219fc1bd46c38ec61d945d846bb812a238a1b3c13b14b90b5e42286bb0d8630bc42282d704ca0d9a3c1c7010a810b5e16b8a210d86226414387810d5e0d9c47485cb0f6a2e943c18c3317da2ae4605860d0c1209a40b184db182e0f3c25e8e9d02ee05d4093886a8f6b1abc44c836711d228842e582870d861e045d2878318662fb455c8c0b0c1a058c3048c1709b612f413483cf09863a748e68e4885af226451086c30d821d7414387810d5e30a4320826905ae0f3c4e88ba518662f0455c87750c1a172c15b87b5112a08ac0b182291d1523a6320888083d707ac48e8d6f095235ea472cec71abe129c7d048e3826a000246fc75b0dfa3fa2458c6090f9121163c0866288d3477c23443678d821b0c614428780fe1abc422875b0ef2226414386430dee0f2480884650ca21d5c12d827a850f211413288b1108a382c3cf884504d2237c03f88451c161c7c3c0851d0d5e226412d826b04f621d432085d70e3a09a48b48779050e1e4400b80b9045e189c30780e30eb60e3c14283a9054a0a7c0878091076a04c46fb834114760d9c41e87c30f4627446198f8d17810a1e320807f0d5e40443388e09050e21d246fcb650d862dda46bc21322f522fe202806a917b1d8c3b08c06917732a490b48b18f021e8c780866288b7116c92448998a3a1e042ea48978f462c9244acbd50d86302a449c89d00ee222e38c84d6910f04840a944318c8241942188e08910b1de41d982810fc521d622e88749103117c92448798af615f443bc26b04b600d2091c123228d21d632084650e811fde08e811f0fed21c625384a319c121be238853290d3414c09048658a62218e2bc85f310c310ec08f85ee90bb0e541d7485b84f61d5a42bc05103f521463ae85790ead1d063ae827b0e81213620e80e2872b0d2c1ca8173023a0dea40cc14f1031211e74f81811abd0f6e1a9878907b6225a400c5791001211630d882f8d8203e20dec11f0379207e55c83bd16ed20660a38034902f0d4c1ff8de3082e205610983b290230a1c8a945538362154a406c71f0e3a038a402c145006920063ae8ce724451f7e0a2801686331de420b87df063117162e287568ff304741d743a5874a434a1cdc8430735102e2fd803c87a70f4c20545278a4e3c423f7c349056e1fba3fbc89707651fd64f983b2834b105c0d28d390aa91fce8f080168fe306642b887e88fdf12f42b881991446178a3f6c34b04ce096413d801721ea48423f4ca8f1cd91f8e90687a08fc31be42a047df8b7635e23ebc7150fad1f7609780c100691f663ed87d920dd1f6e10e8e6508411f663cf920d01ba42b205ac0cd01690cee19d833d01c51f5e09f849307611bd62ff875d0eae40642ca850c8aa308340bb44e9819e037c11844e78aa21e82272c61701c507a638886f4835306a40f4818509ce13a427284e31bcd13a67cc84e91bd507a60f4891709c613a466444e79bda3e9c2738f9a8f93183c0df420b841607e23e3c619037d1efe0a685328f73053485740f98cc603e42e882c5858a2f823dac6a91c121ece925818e818b1d4406244838ea21d5424145c98b8229a200bc0170b91154600b85508b0b005c2c24481802e12021cbc017072d14be00b852e896b005c25a4361802e0d82122c0170489042e00b810a8483005c1204747802e42da003c017000d1d1600b8d428e83005c7f34713802e2392375c0171345)))) (q (q (ReplayFast.packedGroup 6 0x1ab6201875f13fa1d922ddc5f708061d7c30491210b7517160cd834b063e1d7c3bc86e3050a2c2c0b787150756086432486ad0b8a0e3a371c19b050e1acc3d1861b17fa305c55c8b25185e25fc45088c70e86438218cc3fb13fe0d2c3af83188d671e041ca46a391e22fea1cac609143d066e1ca851d0ebe066c1a689ff063e1acc23886a30f72294c51c46b383360fec1a6831f04b2147451089ff04ce182485782150ebe1acc2fc8147103209ec3cb83dd0e221b0e371859f12551ace0cd831f0a3a288430490af14a60d343af897b147a0e5451c419b872a066a192c7750e2a19247b583d70c16183c3568421204e0c947b2419b94421b0c0cd86b30c35066e28e819b0c351d9620186032242213a1ebc71507ad1ade3b286bd0d6e309252dd1fb0f41296630885d6863f0f1c28e8a370c360c7c1da87a317da30bc3b2898d1206230c29280f88d87172c304861b0a3a1b0c3ba87150c923dac307842102d60c943568e5b1ec90c7e1e3831f14a714743c0875f149b0fec525c9fd143d0c7e51083c70a3a0c7c1da85cb0c12000c30d86c38d8629163d18bc08d871b0c3d18ba5182e30bc3b28c0b069215c431b914880071be43ba87150006409c0bc4a3f98262fe455a897f16410c7e1e3851d0f0228fc510861b076a291428e819b8f4624dc18f86af0eca18240cd4a45876a1ace3d1851d0da62ff452286af0d661d9459c8a2d8eea28b2522c98d12063e4407c4a3f8ebe0fec50f89fd076a28dc51cca390c3528f63ba86490c1626aa51cc7a3126e1d9418f491d982e2c6c5f38bf3123a304a4fec6f91fd11a8e32787750e2a112c4fe82910d4528de153828d07d927468ff8ce2820b358c518810487ef1c44428421587ee0854082494d9576274459340db9962253425580da946303741698214945b192472a87370d4908561f8821507ed28ae2fd86f9132d288e6b68fb509563efa4e1c5010e05261e4e18afe830306044c38ce28417100c05780510415286e2ff88289423145450149f993f2405a507c75f0e89110655f844115850ac62cf82b081e71f94079846694171744158426d84da2bba39dc73b21c22bd2501c52f0b4127de32f8ed11f521afc64340f388da1d2c079424b8896092c7c549f5895a12bc7d949f395662aac55c8aa901862ad24dfcd17137e3c124f6cf211e52128469148bb8c6622ea057c351041619fc07e80af019606fa4f4c57f191501160228e8e82b718dc342815b0cb1251e3aa894690cb06fc51e484f88e2126e32780f381e6126a325c64b10c9151632f884f10e611542a2458786fe161c19f49e589aa110a4efc6cd03d5276e4b886ec93a724e44de870a93a3088461149c3976e058c63e426d95be09b457849bf89423c1a3e2c703242519fe1a6867f01e61f124dec0310be6135421d49bb985215245f547f195fa29f45728ae9154a2bcc56887f11509213e32f8d5d08aa31c23e2c7530cfe126e267849a816f0dfc19f83c110962124427888321421f1485186db0cea103c69f8f6700da02da1c1c227067e0dfc06b838315361e9c54e49b98ee21e32126c24d1372113c229854d00ea2b224dcc44f08a6319a4b0c37f01af258406b48958112023c06380d5112924f637c8d570e210efe7ea893d1b11060e19f837f044e0e0c0c183be936f129474d49b595e2114c56d49b38b3e465222bcf31094a3c9a0c0c457030e060470849459366251425084ab1f7126ce7d98d65094a3eba4abc95719f5266e2638cbb094236ec000899b038a386a4d2c9a502fa000472082dd1c7526966d88e9105ba3a5a4d1d0db1cae128472e49a1895612947c2499fa19a33824cdce2b094238b24cbc50d196607aa4c9c03108d9262e78f8d7503023aaa2ccc9810b32008a4c4c6010c06119a4c3d19d19f526165638abd0a962b024abceb909563aaa4a2cd67093a35aa33ac67515d6152456542bda04e3bb4412418d857a06140c68e7d1cea1b547414747930a34a22c3c383044f161c4ab87468307258411340d79962035c0c1874794b633d233dd02703d519de33f89448ceb151c2a68ace8ac3119c23684330df204fc018864f0de60c9c1688153215d14b629686770cf63e92296cf390cea3d020f4c5610a5a1d1c06a81e8930b3ce42528f3c8d1f409c347882492e30c9c16848338dde1bc4047871080ab015423643bf870620ca113c227077e213c3e28ca31bb212ac6ef433f867e25c24bdc031003e054a419c3bf044e212467688331a0525de0f580f890bb0d2c3be885c92e325c469949759f0e36ca4b8cd2d093a34ba19fc33f095612947a2433f867e3d3a4b3ccc51996127466344259a9a12746a741eb83d6109215ec2bd03060e0c6884961830a255c2c340d781ae161a4abc4ab09423aba075cd531a1e35140758ce0929314d431845738ae6362249ec4a51fad2396472894886ff0dfc49e90bb1abd16662cf84590b31254e22f855c92a31bf42a049499ac23eac2528fa2928f1d4c221494590320dea43dc44d10f5245e35c8aec86471524191426d922e2a0c5768aa104da045a4a0c453148a3e4a49ed0dd093a356249ac47f22e90ac602a82b10062054a498d02f08e924ae6ee844286171524185491d826a030e35880c291a31dbc1e68df084bb26f4690404f92ca117c2ff86fd225628ac027801704ba02ac067810109be) (q (ReplayFast.packedGroup 6 0x11c443863502ca2f045fe8323184105963d3816517d109360468611051e1e6450f90cb05520932191c51916490936046828f061e1e641348a1f0a0a432c357823508ce03e42ae80bb14c20c8c000899b0b7a0932191cb1b16323e0458b430f851e28bc046428f8c16023213ec7db20dd092e2c2803482a715342a48b34817722ac60d40b18de61bb438d8ee0811b02c4046875f02a602ec3b686090ba61364431837314bd054e058808d04d218242e985f300c618548f789068177287c30480b1811a1e643af80bb046a02c41a587790502092c14782692196375c359855d053a1f8c07c85d30b3e09f42238152851f02ec50f424b8f3202c41a582810ef2098405d8235011a05bc3af82690d660a4414790cb0fe226a41d087e2816302ec2e980b1239a02ec11a8799029e09a46eb855d01f2167c118900f02a725840de40b18176174c3cc8261017608d4046875f0bae09a4865876d1bae08a438180f90aba141411880b104b20a44154815323c213142cd874506de1e5a05dc08d0f321d7c134824b219602ec1a5818b85221aca05dc24b0eda14143cc826901f202ec233808d1bae1d7c1af82290c52189c187818b02ba0a2416a804d008e060e4b08182861f092c3cc86290c4e08a4282826901f202ec2338dd72196098453082910552054a125c0bb04d202343cc875f04960d2c3bc86b304fa0c3c4bd85c4861f098405d891e849705bc04682610fdd02ee130808d04d217443af870301760de411d40bb8bf209a4046816f01760d2c3bc825904ce27c43a140bb82de1fbc046c08d06e602ec06180bb0496174a17ec893086601da125c08d085e1e6413080bb06a20d2c0ba834f0e9e0a241348a61123e432c6eb82a908ce03e4314862702a502ee04683510eaa274c0468373017508c60658e7081771e6405d85d1046a02341a590cb06a205d415481e9935206f655c819b8f4e2ac20a9c9a91336161c53240bb82de0234217826104d2298400486d10e95023605d808d018718242e940bb811a02ec0a3814f07ee1db41ca40bb84d202340318579137a099c235408d8f3202ec098808d04d2054c3bc80c32196174c307842d05220eba0b2c323089e2892061c16f0185054e05d808d12f609a4237818b0f3204c40b7835f239a030c865876d1bae174c07c86290512099c15481530222189c1bf822701b6161c4b0820102ca42ac1e1408d81761e640b7875f028e053c134819b0ef20a0435682bf0056023406380d1049608c421689f121960a7407c84c503d22584497419b8176053c0a3875f03361db42cb85d10eae1c44068830f2159066e13480bb029e051c130816f0ebe27c4388825904f61d5c0b781bd2436400c004874a81e7222c37940bb8f320984369816f0ebe0d7c12c826904ce298405d837d0ef20a0436b850503361aec8658dd70d5e0a8c15482910ba603cc07c82bf0756183c01885d3081e134c4cd821f16ae302c55c8bed18520bf45fe44d396862cfc59b8f811695103e207899b16322c5c58f8f811635103e274863309ae0cfc1bf80410782212c424888305f21b6c399840f1eb1066e05d879906f61e54134819b21960a4415f802923c2280a0cdc0bb0f32098412c826904ce0dec3c98a1f0ef205bc4f8875f1356066a05dc7990176432c50f879904c202ec865891f06f61e4c134816f09a614148f389f1127102ee3cc826114c2099c134875f0d5e0aa405d8dd701e6174c07c91e70a0a18a44cd89a914d629c453a8f8114d9247e530816f0d7502ee3cc8291055209a405d8235143e1db41148505135224e41878927123e260c494493986f61e4c133825904c21d7c297812f0335134e49c84d293cb28c412f9041037216be2c085ae8f330f3450f860b0f3100066dd8e1d0001276e6068d0d17fd1ede8618f32852718a40fa428985120a4c3db49ab8bf21fca471c001197a05f46d447ef96b22c9c5d38bef181a2f0c60c87ef18691aee55d8b59164e2fbc35d8bfe8f330ddc3cc88e2930b1c1c141479984d20f34004816f079a2aec15382a5078e479c31481808e972d645938bef18322f0c0cc80951b85134e2fc874d0e961e642d086f308d6134c3fd49398bf21d343a587990b42478490e816713b524ae3078420922b1824082487b88fe21ea480cfef210e1e82478c4210fc5030e0618c3691c70f3450f46d785a240d436b40af8c8e02ba46bc5fd143d231e36f8a5a914347ec4fd87a0818730ac6188bef01862ffa3ccc01f0e961e620b7c26102dd21be0bd8cf2909f19d44c2416f84d205ba40cc7770ba91e663cc91c10dd91d964cd891e8d671de415f90530749171632989aa8b0b16144f2431f829e051c35642818ef2107414083aa83371c4401a8a5f0dda1bcc38d82d082df066c1a5831f0b8a1acc3be828502de192448a4437a422168421b86528d6717140cd834b063e1d7c35989ff07f642bc37188e28e8714bc00b921120a6283a359c19b0ef20c7c2e291c5050e0d2c3c0875f0d6623ac50f87a3148a24043078be1182e30bc592847f03761b4407b81991dd11ab63bc87110eae245413e827a87ef24e41fb45c583360d2c18f85c504b2100c3af86ad13fe21bc371c7791dba378c20b858b11ad1ab6359819b063e17142998131050e1b8c35687a30c363ad45fe8c17191a36ca371c7a30c362ff460b8f8117d9) (ReplayFast.packedGroup 6 0x8c37c875f0bfe355c18f80b701b6008c37c81250bfe355c1e6826901f2432c357834b0502098424d87730ebe05fc29782910e163b842228757075e077c31a8223239e02ec32d88c120ce05a438281e70f4e2f046058b252342305a0f3cc03183a1d9c0ad4169a07a1bc2092c023016e0f3406d834b05021744447860f0cd6187413480f92196375c130877306fa1b4c0b7835f04b2099c151829105523b842b083ab024a0cfc1bf83c11092214c17c87a90e661b6a092cf891342109206dc26100461d7c06d80eb93fa286c2e940db8046126c05b83cd04d203e43b686f90ebe036c3aa875306e21a4c047853109a22284422867f1caa174c38d86290452432c357860f01c601ec4d48ab315562ad40648aac81b71e5405b80230df209a406d80190a2a355c2e8846c81b71e5405b876d00461d7c06d85d301d6051c0a78597127a1d5a075c0b7079a174c11a82290eda432c0118269127209641548505135203ac81a872681d703e486586af20de1c145598ab5152e2ab43b4815a81b70de405b876d0046182428283cd0c521744114826901f2432c6eb825904ce0a44154870b0ac21b5c4d48111025e1d4472a871b0e321874307862701c6036c113858701ca45ca061c66b202d02de05b83fb01860f1c130834d13fe1d7c07586e308e103ae05b80c307f6099c1e38261069a1de420b8de3063204941d640c384c209a406180b707f6008c3af8a4b069a0fec3af860b04b218444f240c380461d7c06187fd016e030c134816f03ce009461540c3816e030c3af83fb01d6008a061c5d5143e079c05b834d07f6096448a826903ce099c05b89ff04b21b4400480f907f60d348208de504f61d7c0118fe902de42bc2068477054a0a7c32984970a16270c3ab80c302d20fc43cd83bf0ae61ca45ac89a5157505a63f58169064e06041df8af90e0e2bf20f3c75f0046293405bc48b016e175206bc8b1052502de01180d70c06100c3af814d130209a420688450e1602dc41485ae816f05bc01180d70f7e09a44c0814d0af6100c2068603108a1c2c83580f902ee154c05b41df82da28048bd418384b210da0b8c16308fe3a6a06bc48b072a05bc13480d706961de43af850501f2002436880f702e105fe2ff90790f2628420b8cb27186230345e18c19033211fc77440d78916035c50f41059192228c03489da81af1824134816f01ad03ae380885a81af02dc07c40c3930e322463e847f1d6102de6158abb174e30c46068bc318321da431b816308fe0d243844069964e2aec09a8bfe808b193c12f4023808a01a43cc8023215e050c098826904b20d3413089ff08e21ee4201875f10d61b8c7db8171016e173c2c5825e816f1db452f844b0ba6249430387030c9e1d5c2b480f921961abc23389f3016e030c3de854481872fc45cb8bf91b9a2f9205bcbf7182230146128beb137621ea022c0690f32008c1a6826113fe11c43af80450b1630e2022c06900461e643dc85d4804709840114041852216e41d74023808209a403484030ebe008c381879713121e6486589250aba1db448080f906be011414882a9016e07bc0f381df224e16dc0c140b784d201a4201875f00461c0c3cb8989213a3b4c492879906f60d443e380b722e211c205bcddd128d0116134806908061d7c01187030f2e180449285d28083287c3af806908062494011803784d21c0a011c26100461ddc02286d300d21e640b7875f06be030c13480370292050c08290cb0aba119c07c861701ae0df41a582810b1616ec770825905220aa489d8feb09ae02dc02040d78f3201a4134810501f2030c23380452196157401b81430292008c3af912704b20dcc14882a90b1611c47f580c701a2161c1bf823901ae249a01bc79900d209a40118777008a100c3af835f1b7e0dec3aa8753069e0d441338611006e1e4434982890f8e2284419871b020a0aec30b808f09ae1fec21c82a30552157407c837f067e46943cf84e5044e0e0c4a280e50412217c18a901f133e259c0bf867501d504160228a1e8187011401180690f32053430085cd14b200da022c60b0047011401185d2815f1e3414890d2808b01a42fe84030ebe008c3cc8609124a1bec01b8143008a0d2c15f829121961752022c0690f3217f4304875f0806249437d80370286052409886f7004647343cc80690ebe100c492846701f217548658dd705521f2431488bb12c227ca01bc40306f6099c057402380d2100c3cc91c5029a008c4c082690c020984133837b088a3c4c8f080f9008a082c3048de50ade175c86586af017600dc464887f01862fb4610854700ea2ae2061c7a7183a02365f48e19180501a60348611011a030c034408d80d21e64046826704d2096413090af042a1844082421587f609343e241058bae1824034c799011a09644ff90af04ce08ec085834d04c20fec08282150ebe162c51986770dc2182c034423b811a1e64857825904ce0d3413083fb020a08ec12682150ebe174c3b688870dc24152126c34d13fe1d7c0a3827b0e221db43ab423b8baa1d7c046834d0f32099c4ff825904f6098485783fb020a051c3888677042a175c361823a82cb2184521875682b711fc0ad408d84c21e64046830f051e287c8658617049a449c308897b092a04c4357828f046a1e64046826908ce03e42ae87770ebe02ec4f9891d12c2))) (q (ReplayFast.packedGroup 6 0x1de4175434d86a6105c410434b8426473a1a4c00d142e0ef43d287a315d50cfe1428b0a864f014c13743238ef2105c1ed431f8ef20d4c1ff841708010c66229844f17c90c3e13d875d006a1c9422c813f099e3bb44a342f98592405a175c4170f110aee017835521d905a6025846c815302a4202860313b205a40fb419384de091c8fc4169823e451a003d21d23c2001a009c00d073a003432a80130d7a0aec922401391fa49141a180130a3a1be43698193112e1e8c0b487e103fa30bc59c922d07c23daa0b4c7a302d22ff2167c57122e90b0e38a8a2c8027195400680130b650aee16b86af174a1adc62c83ed06ea20dc13884090735004e417839d01f2113c2f280128563016c20342938c1e01a43e8860d10990a3e22a858e81af1de438a828501ad09f62ed900080831c34020427386864232136cacd15aa113456142698bb21102104c6550411036e1ab80da84cf214437a419d81060672130c40d0fb909662988526848b0514122424d801a09ca11dc75d07b908c60069222844f0d6c3fb42238ef2205a10ac3e90f5d032635f80c8841714247b2878f118d082622780f883df492c52f41e987fe3b720f3c3ff1bc1077e45e8784834b0d4c40a83f283271e8c49b8a4516ee130c290418d801a062e3d1881e83071d4447f921482b304840ac417f99aa34dc1d4416f835e3c4a0b6c00d248905a609d873913aa1e120b2c6331e1905764158ca2829f0b3c1f3812f006905363fa901c8293227441282d101c21fea0a3c68d0d2a25da0a1c089018e2d7a06dc77901b50496102824e82171de406e841f0fc50416923806881d7107c42640db883e05b41d940d78c920f4a05bc701014613ec057c0690de102465f78c35097a306200ac429002a1042034c71b0e32038a032c4b700ed013e3a98480809b242c02740458bf244aa01bc63b1309008e35783c905ad003600688d1091617543af800d004627fc1a68037029e051c1ee85971afd00de006877500460d341fd89ff0ebe42bc12c8261146e0a9c1469041006e06bc38587450896297c32540378bae1d7c011800d0eea0d3413090af051a0a9c3068555031e281a011c00d11a2287c305800d11a2287c022800d006e1df41a58023050a09a40b7875f074a434c0148681185618d461b81050cb21afc07c40458c1205bc2fc8037001a1df41a58023050a0eac585821904d209843af83a521a6217421687510c6a1934324802900361e4c2d089ab088a02f43be828507562c2c10c8281018602445e18c2b0cba232c4168b591f1a30d201bc023006e011440585d4808b003401b840b00061dd430485051202479c006800302de2f0c5ac8b2715762e9c6068c19186a0664737403784c200da020c715245e3dac161892a806f00343af83250c1201042018037124901060b7800d064a1fba011ca1f004601042ea84030ebe24940a680650a1618a41214041943e098400683c70046100c3af8925064a00da011c36d0046287a01ec3d707d9008e304816f078e003451b826904c2008c55d8505007a0f1c1bb828d054e0a9400682670eea479c20686291c12060403f8480807b2ffc6158c79174e30345e18069186a0e8c4ed4023864a18243f7400d8ebe008c05b83cd001a173c01e84030c0644842388041069a27a41308044808302dc1e6800d009a0d2c3b880412195013605b83cd007a008c301800d0b9e100c8908471003e00c4019877104d21d7c07c861122660a2441486190b72377447880cd0472401480788650a1602aa01ec75f007a02dc0068771069a27fc1e68259215e099c08587570c6a013409885cf04d2432c3578611015e02ec3d3865917fa323460b40ab92c202aa057cc0f15622c745fa8c1b158a25fa026c0b70b9a003201ec0b7079a00342e6803d04d204c486586af0ee2173c3af8267110e184431a804d017619643d388c9181e2fd44519072809b2ff45e08ab9164a305c28c8c20807b02dc1e6800d0b9e08d486582a90b7207a2006c0b7001a069401e400d816e0f3401e90af04b20d3413083fb13fe09a4011875f05d63edc865876d0b86375c07c86af055216fc02690410fc61fac08f870b0e8a297c006832d0f3e08d40578ab918162c945d28c21186606340b18e76815f02bc3d38c1f03ce1c1c60e40af846a19f46138c250e0e27b2006c66b0c120034287404d807a0fec011875f01d500f605b83cd007a01341a587730a66050c057404d804600f43018403016e0f34134876d1bae03e42cc9133009a05240a182290ba618a431388b1103641440fb8471201e142c0198961051202ae2c38a96809b02dc3af8023007a180c201882904d21ff41e6859901f2375c323837b08e20d4406b87d9099a251c22280bb13ee230446488cd11461a8c4b68c030f4e302a01ec0b7079a09a401e87730f1a0d2c06d875f031500f601e85d3016e036c01e876d04d2008c3af86090c4e02ac505815d12f6013448240ab81b602dc30483cd0c4e08a41348023081618a401e80f921961abc6eb8291055226a413680ab088a114c2c38a9881571cec46088c9119a228c55b8a3f14fe2ae408b8a9e807b02dc3b680db04d2008c3af85ff0ba200f42f58125028e053c158859704b20dcc1cb816514be09f411880ab0326143a092c0230bfe09a4422852f0305036e09285d3024a02dc1e680db0696) (q (ReplayFast.packedGroup 6 0x15c414d883d106e21f4453828309650a2e2fc86fd08be237c31385171ad20cfa01bc2d9055e0ed42e883e318621ae4606847f16b211241738a630c12025460c8037057a298417f8dfa806f0ed41458c35006e2f0a17fc5f90eb61bdc3cb829105d6101a173c5f90dfa117c46f8627080e145c19182eb21fa0a4451542af85b20abc2e782fe855f0b9c15782ff804230aa157c02102be30145fb80f900422dc40108ab3184a04dc686889b114e437a0c2c92102aa03e46eb862716e22acc5fb8c25205215ac3b3847f1136397445387330b5a38f40c282af19b90b9e01082d90ba230aa125c5f30af21d6c3bc86f70c86035c12488510e7a0af41ab83530ca2092c219869285b30b6450f420b850a035c350878f0a6a082a16cc5ab004202ea14ec661030508e648b8ac283a31dcc2e682bb011a09bc8e48cde82f3180c842416782ce144a0abd05903a1050e38a817881db05140fd40e98f4e29ca015c7a70139009e05c839880430034013839f0ee6009c06a80d301a2031c0478089005a00a400c802b0116003432a83b50042173c3c6815f1fd6403c7cf85d102ae11b4074838b0522023407680f90c5212241c889610ec903a632a8027001a03a2010c3b50d56009c06880c70472035401480190116003414e81430042121c0ab429d804e031c01680290032003432a81510bd64014847900f01f211b449181da8517182c191427186ae45f20edc9a3133d04761c7905302e503c605c840c81b318040a5869d2429009e0068655076a047401380d90b9e057c86585cd01f21abc0de80f103761e9c4ae828b16dd06ee3d38bf481e32ff4617845321c2232445190b316ed0366013811d001a19541da90cb0d5e1b3407c81db0ba2036413881bb01e22fc45b5828b826e25020ddc00d004e04741da90cb0d5e1b3432a80f903b6174406c832304e206ec17f80f106321c1c18e85fb0c4e233c4188701051506ee0dd8c2c84e3302c5fe836f185d03661da85d10caa432c07c86cd0d5e0c8c006827101b20d4455540d997f22bd406c8ae08517230c46d8f930d4509c632a8a9515c62b6c57d8af7154626d43b3856b06a9076e08e83b521961b3432a80f90d5e009c191800d037a09c43d38c1d0c6e0c5c222844f17d2076c6078bbf183e300c5b78571068a1c1c3b3893483b70ed486585d30bfe1b3460e86371bae195407c83230ee60aec2bc8063183e300c18e81db119e218446d8f7084e3003408e8027076a0c8c86586cd0caa03e46058c2f0c6e09c460b82e716ed09c6006811d0ee6009c1da832321961b340de86af0caa03e46058c21185e0cbc5f6847f0ba6375c15d875904e21ff411a8b250986105411086531c5a2144029865084e3195440041db88fe1d9c08583b521961abc2bc806311ea10b40a28035099a110c2f7919b03b609c428786870a76234c43f88af20f506ee5fc8bdd180e2dcc22981371f2615ac50240f197f630b46048bdf16ea114c09b81ba811b1dcc3ac87510eaa0e92013c11d001a19541da90cb0d5e1b3407c808d0b9e1734078861101f6009c1a786571192228c3d38fec804f2ff42298c1716ee009c77f40fb851630ba078c5cf0379023632a811d01f20034078808d0ba20a741b68655001a04741da90cb05b2023414e82930ba203c43668dd701f21abc187844508a60c645f885fb0df2189c23f8517193e03ec0aa820706110db65b480c916d50c3e87082ff119242e45f8429d811a04741da85d10caa432c07c86cd0d5e2fe4229829d1ef6304a14ec609011b03c432a80f9053a02343d38c03181e0c3c4648872861f15c418743178f4e300c17fd0e1119221fc46088670ece11fc7ec872905fd0c3e457907c850706142d6408d853a04741da90cb01e20b6432a80f90d5e0a0c046844f0f4e2fa2046d0e1119221fc3d3808c853b03c408e83b521961b34145c7a718390a0e86585d30af21b343b982bb001a0a0c8e781a108c21164109830f0ca20ebc0d8829d051503c632a811d076a432c07c86cd185e302c07885d106de2ff2078c11d05b2302c1da90cb0d9a30bc32a80f90d5e1b4c61089e713c603c4222844f17da0a0c60b857120fa22a44618fa881e311fc3b3863721c2230446488a710ce21fc07882ff0d0e3f6418b851f0e1e153c6da42e7860a0d145e042d9876a047432a90cb01f21b3416c82e7156a0d460648aac85cf114c57b835115c50b6608e8ab90336174455542838ace24640809004837715ac0c4ca050cad047650f860b0baa287c2e5875d143e0ed408e83530ef2183c20b832310421f441d68213071e1f2c1fc415b8d6a056a08ec18d001a303450f811d0c1230642b88c3706da2de208ec18d181a1d7450f83b50efa0aec306849104160b643048c37031a003461a8639143e1244306860f178617e41da818907c61afc08e844915762de409982e6823b183c248866b0c1a038c117811c8313003460c8571186a18e45e18a6309b612f40c484490376066414187e90e562d6419d8ed48313306425e8bc3045e18fc5ac82b71cda3bf446e883b15762de40c4829a823b028405f81fb03ee04743e4420b850a1de406b86a10e2a1bec813848304150dbe2298350867f07b400b432f889e0cbc292411d86ae047419f436d97860d14618838118190d561a2890e86a311fc3b39062869f1e9c2298bf485d7) (ReplayFast.packedGroup 6 0x342e8843907fe27044be892d019204dc48882510c1226ba21cc4ef1bf9094612887ac886f272421ac609139d0ede00c84c08193032421a83b712d1032618b8435076e0e6c5b785cf0d9e0c3c21b8b7716e22dac2e880c916d110de18b8435076e0e6c3668b72886b10d41cd831700421b345d04435873610d418b80210d9e2e7c18b86cf061e10dc2e78021173217440648b96886f173c0108bb5176617441b78bac886b10d401083e707a510d60108b5a88630bd41fa40db8f6e036a217cf571e9212b469940f381e61bba214c6fb2455109601a8ebb02a1107e2e688ea834f069c3d0441d8c224442181c7a714f50b5616a8302882b033489244119236316208dca8702362c4409b8b00881f1e9c63f440d8a021572013c0270925102e3c9922b2365100e35886b517c11006481883906d61e8c1e343f7854e0f221f4d04507122b721f3c7a717490f963db84af095221bc66d43e380ae08c21eecb7505ae36ca1e7c00d079d0f6e1e5800d0b9a001a1ecc921089e114c1348b3302662dfa1ebc64311010ebe1a1893e8497092c1d74005800a1f5a18cc43506310f565228bc287a7008474643cd8c9a20421e3d2451719001638b8004829f12fc0a741cb8266072a0d3c41706a639440d38de287872c1c75f43c192b23d7c88b43bf9cce12ac72c43bd8c622392103c20715110ee61dc8b2d16910ee635a86b916950ece1038b02875f3c9c78f84a11a410eb603483d4829325c40a443ab8bf60c321d2c76d10310ba6174814108fe2a321d1cd1b074305ec67a414d86a60532166c52d05990e7e3a483e50f2d0e76440845f12ca060a09ac4a919b5046e09a813316b9017e0fb811b0202017a18bc3170737003415f43998ab6327a1cbc7510cce1682137c033003e09ba1cac05b00d5017e283805f19510e462ed84de871710146c040e781ce1f3a1bdc54706f50e0e2ed8ff8849348d48a18248870300340a8437d824e34da1bdc54b17c10de62ed87fa86e71db471f87a086e31d64196436d9aba3af4880436988b621da1aac76f0ef61752174c5c1157e2ca40998b7a85cf0b9c55c406185d22ad200ac061010e00521a8c31309cd0d3e4ad8b8c820b0414390434b880a05e20abc13311f208840ab4065856a01942f1433f89e615742e88466865f19b4233413b962604ec5d7431f8ea21d4c097431d8b3e451a18cc59508d9007600e920885ff0bfc18c84a70946347a18ccf25095e346a18bc3b521950c3e0068b6500422e4c1db8aa6861726b44f0832086131834307849101c50c160f2840685ff115c69042fd897e0fe2179c1fb03ee047c8ee42e99642088460e42e7964a088461042d986c2485215fc02109b9092e125849f095a346a008cc910ea6004215dd0271d863a4c28642af8f66124a14dc0cd01961082124c51b09c62432102c20504910a2e27a84f68507288c4fa8d6b09523592140cd19095e3c72138c16b20dd092e78c84a71a3107567e7916283a3006c4c9417d94be135a08ac0f50911043e7e7847481b738c468f817d1cfd02de65d81c3094a131a046cde9198612846f34039804e125a003c00702be287a003c24b000e00e42eb8779057600846eb90cb03420aa407c837f0aba045419340398ef2014c14140078bae432c154824b0bae02342e98007242a180405b841d083e432c6eb80f905d6036c8f08173021e444401c81d50c26038c58481d0807300842ae899d0e8e18040e0837d03a20a8c16d922b05e200e46618d49127634ea01cc55d133a00e40be89b700e900e62ae884f007237b2087c6011b4e10140e840db8c0204540e840c1842607c2003c5d721960aa400340b78ef205fa003c24b05d608d42eb8dd7011a1d642e98779057603e401080db0b4202dc30a80c123c210ec0db81731352299c0038a56818303c406080350ca209c41a583ae81b717fc2cd855d06fd02de2eb824b011a1d642e9877905760bac2d0810f016e204c05940b780a21de4078850b006a150406d8271080e0bcc05b410f8ba6092c2eb808d0b420bac28282351bae03e40108a57021e15748f089cd057e19f459083410c6e0a0489189a8850329c41828a6e821f0bac3bc808d0eb20aec07880c10ca200d414080db04e21be43f08407021e0ba419e833b00d214c437842838172054432887f88497175c14890ca821f1224289810f049509c61ab905a806f12dc4ba4021801a00dc01085ab073d008601b802113ad00de0068036849714c407141798eb605e20e1c1c31d92070c6e08e2082a72cac0a98b44812311f475c4037812200da0c5c77f04e104563ac87fc806f00dc1328114830b207c61b411585b200841da8c29180a04543b985d10f1a057c5fb86af184a06145f5830b01f1061601081150eb200dc3fe802105b2045460283b50ba2057c3b9878d030a30a201bc18b006e024630582d8806f0abc2d585d505b217445bc83b505b21744157875b006e1df414286cb0c8210c40628e0904d637dc1e483b914760d040988bc306d22d6461a8837056e21541ec840902fd00de1da82d90ba230dc15783e318621ae4606876708fe1de415d8b59157600dc18f8bc3068a0a2c53185490122190c37b824b0dae0a0c17e86708123174461887670c1230d40488c190c760adc2b8896e85070b6415783b50ba20f8c606824b04d619b41dc8c190262))))) (q (q (q (ReplayFast.packedGroup 6 0xb1422444d9858a271a0f7c2c503dd0f8e16283e289af0b14434417d858a05f21c5c2c507150a2e162828a840b0b1410242af858a0aba269c2c51d9d0476162811c899f0b146c04147858a051a261c2c513f9130616287ec81ef0b1407b44b3858a20a2253c2c5124908c61628230871f0b141c744a5858a3fa21f7c2c507dd083e162820e89430b1429f430d858a0c32194c2c50651063e162818e849b0b14126449b858a1d12246c2c511f5122616286ea890f0b148ef4435858a47ea216c2c524091006162885e87ef0b143f243bd858a44e20d1c2c503450486162812086970b1479a432d858a3d6a16fc2c509190ae61628fc6855b0b145194255858a0ab2127c2c5049d091e1628ef283bf0b1440941cf858a43220e2c2c50ead05be162879682a30b14196414f801a03220a4c2c510d903ce162886d04bd02365c581331681012621681730afa1682022c20d03e1008e51085f9011a0124011800d08fa0ae413b91b5008a099412d810704f6095428e86430dee111c30485cb05ca03cc0a4853d1366053a0a4c6f70c860522046c47d001a008c510804504d60232022c0b90089023616282df144217e423e851d0dee008c0068a4708fa077c28e92470c861bdc510808d0f020f3c0c6815101e608a42ab887682a3491c32186f70bf2054433685cb048e09ec0b78177029e0b920b7c0f901be47d41de4151802e018c12380f2811b008c0ef82df14c21e041e7847d001a1474510818d01f2054408f85cb0b3e0f240b782bd0c66073c04689bf038a225a16fc26508f9077e011818d001a11f43c0851d058a03c42ff845f12ca1bf407c864307920a9c135825b11de21dc00b82df02420dfc3138cce82df11f428e83c9031a03e415e82a706fd008e3c08a1f0f020f3c1fb847d0a3a491c1a5800d00461174232866d03be1b9c0a2816f080222747758ee10e6e033415944018dee190c4b8860901e5077e12d847c804711f428e924710f211f42e5851d0792008c3c0818d001a485409886cb0802077a1fbc2c50a3a18041c5434b831a11f43c0851d143e0b144b2845f073a0d2c37e80f90b960e641fb91b5057a10d41ff848389360b1a15ec68f057912062fa811488fb226400680f90c361b0451085cb1b5a1e041cd878504f2240a23dc2c519ca08c222bc2c50ff90c3e3e6830e864b1ae407c42cb864a182c105416f87fe096c300827b2256005c64d816f10ed0526079814905963b820e6c54901f10456557811508ae306208ac1cd0b9e30042e8847b02b640c45cd85ab022911ee0068b6c839b073460b43ab858a0eaa18ac315235111d65fa894b16dd11c625280f888df129c07c43ad895a03e21d0c4a101f10cf622980f8858b0b14920430f89c22242162c60b08f503e6006866301f20c3c1628b650b562a9c5c985cf0ba20d0c5ea8a9302b50b1e301845f04d6096c3ef8876834f105c3078779034d098e4e88871074102961ac869e80230ffc0528563067a098c1d68011011e0b1a1d6c0a504c6158c19e808b075902961ff8089013e029416383ad835e06b41d644698bfa1cba22bc7a3182d0dde1a88903107200841bb444f87c20dd2225d101153d0a2630684910e02183c30483090cd6028c31280c2824b0494144417182e207aa224c00d08d1111e15483c8888707dc5c081fa888300340f784de887740b45fa43a19cba33742578e5e86430c8470642499eda3de47ba82491a8d06ee1e585d1000d056e0ad8bf90376057c91c415b82b62fdc0dd8bfd0f4616ac5ff415ba47200345b481bb17fa00840ad870520de105c5dd8345127d056e5fe87a717ea2f4c2e7815b17e106ee91c8bfd0742173c0dd43a1972e174c5558bf1001a2da430485c721f220dc68442ff81b6060417f84af09460e8466e4437850a084c918427984f2491221ac62306fd0dde8808a44834b37cc0d24351850e00844c642558dfa44b20acc75b02b1020604090d084a302043d8422193522aea0e7ced91dae128468341998c1a0d42032c85520ce0664032881c82b71d9c0ad41718f160dfa08acc11022a305c5eb86bf001a2fcc5b684530cbe232446588a31082073c5cd8c59076a05c20e7c00d16da2fcc010825506c505c65eb8bf308a6432c3668c130cae232445190b3155d045608a8c170ba2073a08ac00d01922f5c08a90cb0ba217344e5822104521b346eb8c01173605c460942218caa003400341158b9a08845eb85d10796305c35f82510f1604540b18b9a822b2f5c2a691e7022a3ae2128c5d1181d08862e68c00839f1e9c57341cd8f4e303a0e5c3ff1bf905860b0837720e1055e3bd9064810f067c60c4085a4862aea041c7930a16485c0fd811f0639020604087a313cd0206496800d0192020c4b1897d010a020421b81330fa9020e128895502ae272404389ef039617340418081139e27142b881cd044224b20e5c00d12fa055c21b89c1146a2722043c9ef0ba227bc041808703961ffc83381cf0d36178c2b885cf1431073e0ab89c8839700341288083010225544be81cf1381055e0ab800d12f9055e0408437039610d40ab892c8397072c4d3835f09de27bc3ac83fd10da26542f38de2886f09444aa41cb8bb60944041843712aa00344be87ad10b2200c0e5892c84a327bc12889e70f4e273a21cc6ff13590b1e64882c706b60fd420d83ac84a3) (ReplayFast.packedGroup 6 0x2d620b6c01312f1059e0098bce829b004c5c8414180262eda08dc013164d009600980251bf230aa08cc4170fa2183c30483530ef24074189814d1fc612343f140238c4e046a009c1190026008c1a9889904b609ac04b84170ef209ec8bd81c50c86191438988f3044e1e541cb40238046226208cc8990046003408c41358af2045208cc3772489045e1a981c4817f0ffc08b40138c3602fc08c80210692004c28e4119823202fc44c84290269046600682d70a3a0d4448188c310720462031c063022904f616c81c48027136400940bf831a05b451080bf0f462f041a2910103fa2104617890906a20b2c28e40a18c1a124430786090bfa0c24117866b014102fe5108899027a0ffc32a84a70b9602fc23e413d8f020e6c09ac65500260a1c1a88903001a09e208dc51721fa0dfa08cc27507b9045e25380bf9bc2105c111822b017b1b7c3e840b7889a03e2057c35f057d02ae1e7877906a6105c30581a48143028405f8442813b00bc3f9407b8e06129a02ac6110229010e206816e80171db430485d10b9e03e4313862900aa094c04e80ab04a60154314860d0c1e189c07c85cf0ba2059c304800d0f0218746ee922712261f9c3398033005a00c421e8a1500f6432c09a84e3015e19541e486710a221e4c146879f101a1c7c141842701ca0b4c0dc81c1016e002c02180bd095a12a42178cf90bd20e1c18a40bd92ae092409e8ef70a8634d2005c0bd12ae3c7c0058f4a817b0a041018225101243ac46a85390d8a35343988d72816f060406d83e5095e12a468c40af82ce173c489800d04dd02ae055825300aa189c07c85cf001a0ed4010831704520a5c1b783d8815702ac14f90ca8157173c02a82530c4e03e41b7817080f7173c1b7405580aa1744233807b01561db402885ab089219bc0e540ab80f6015400682a10ba2410c314830103e101ee2e785d100aa410c69b89e10c52189c233807b0d9e0a94865407b81f21b3c21c40558c4e059c3b6807b019a01540558119015e405c37e8318815f02ac02a807b02ce18243b6800d017a091c37484068157015403d85d10c4e18342e781670c121db40068405015602dc80540ab819a03e43b687930df20e9c055902709be110400f8021201e05c2055c00d0eda045a02ac5d10c4e188431485cf02ce18243b6800d00aa02ac37e80af022f143c05bc205100d02be006879309fa4542055c0550c52189c07c85cf0ba218243b68a272016409c13b809d83d605c44ef80aa80ab1db42e7807b019a06642e8862710361884314860d0c1e18240068083094a072c02a805103da2cf4057809d08da121c075830706560f2c0bf409d80f603342e8862702ce18a404d89e1088a03e430485ab022a003411483210d9e0c5c17f8a89153e440441e883f11b2228c1c48adb15ae2a0408b8ad880e70c7c38940558c5200343108083039601ec06685d10c4e206c304876d1c2e1324219871b052601540be807280f71744313881b0c4218a4306860f0c121db400680e300f6028404e80830396385c264843300aa07c40398e3905f6190c0e2405580aa0c743218120813b028428781c70732285437c902480f71744313860f0c52173c0b3860909ca01ec357878b06de1b34154800d02aa03e408a811b088a074469b81b913522a2404e899d0042085405b812580a209bc236409d81f224840a0809d05d2197c46088c910fe228c25883e90e5207cc569411b801a05543b6817103b60084114811b024a161a03dd0cb062e00342e884e50c4e206c307860d01c618a42e7876d1b9e08a403d86f9054a055407c826303d604d40c78921013a29e41a086bf194e0604544407b8c4218a407c807b04c619ec286426382aa2784131407b84ee01ec4fc851689cb18a431380f90ba210144f086cf2196373c11482a5087300340aa826384c60bfc10344058dfa188431380f902ce1b1c4d690fd0d9e265a18cc057063208c21ecc1710b0e032454b43bf8a6e0aba1b7c6cd1bad0c06304821722ba22c43da81b882cf059c129c2a50552432a0b3c6270b9e059c6eb860d0c6210e42e781671bae18341b7876d031e1d4c27285d1001a124c50a802d0c6203e427186cd07561c348658135051a0a7c29487610e0a094c180860f1f82038a129c0f90ba2182408a800d1bfa05bc49083d9013a29e431786bf1316094c5ca8ac886df0ff427141678c52174400681670bfa10140ef915082cf173c2e880f9001a05540b381df0bf6099423381db13be050449083bf06de053a0b3c6090b9e1db42e8820501f2139c4ef826502cd139e30485cf0eda174410280f904ca059c0f5817101571e2c0108125045202aa0b3c46700ae07442fd870102cd13962e7876d0c1e0e3a1dcc3b901f106663078198877f17440ad4135877e239c09a8ce0877f0efc67144e38eda00346eb815f055d0c4e1fe83a6842b29bc2b8821480e707c403985d103a1073e0e78cfe842b29945378a7514ee0d0c3b5923a82fb1834837821d0c121db437b8825113a0c4c14d83e1042a28340be414f8312053c5564189801a2dac6058aad09c6056c09b818909c9138e2718c0b0ba213963d38c0289c7302c3d18c0c8313162430485c7022a226460680f91df62e640af85ab180e30146058453031113763048114858b0b142e44441858a1102092c2c50249069e16281a68893)) (q (ReplayFast.packedGroup 6 0x80a062c3ff03921b4c380860304ea03ca04fc457013e287a044c0890bd9027e0db879d083610640c981c90da600341ff85fd09ba182c30680c5037203b423480e3013e2c240fb85bf07d613043138085079e0bcc0d481a48373183431e822e81db06dc0c9841908360f3c30591e7010a003424280af0c1a17f43ce83ff0aea038c04f8b0901da07dc0a583eb039e06e412b823a8373004c00486d11d423e7410481cb02c606e20dbc32903e600342428193036e122c7b580af048e2e143d090031bae0f3c16641f989ba287a0dbc1f3056a064c00981c90c72003424287050db2238445c81b7032206cc0be81a52102083a0dbc1930026072431c81f3056a1c1436c88dd1076003424283ff07e60d040db830102de0bd40fc839b142506de31c82b50db2238445c817d034a42043b181b6841f3b940db41f38326004c0e4863907fe0fd41f8819103661d3c0f98f7704071e8438285e1034907ce1ff83f10e9e0fd40d689911cd20cea0e4c0111d6d06de0ad81ab883e053a0c9c3ff0dfe0b120bfc3a50f41059e05b859082bf1904365867082830214064808b0112080c1db8a56822309a4136410d87423c1c2a18e9a81bb335c1d08e46818b14c41a440c181823c94798846f1a3d03060608471072e3482060cd1b06fe3c9a04ec37f072e0e8a027ce671c861cb47354045822a04ac8f5401ba0961f8c06e82ee802b006c2e88953003603040af80450a560052022c10d0035005600d8015018a165430080c10ba201fc08887530c9a09041b085cd013a140c022817704c20bbc0d84045848206ac022804e8223006c00a80c50b2a1abc060876f0ba201fc354824f028204440e2414188b21572088c601006a04ac0909007013a140c0f84015803617342cd85950a56174407a833f05de005408a410d8b9a08ca00ac01b0ba203d41cc86af003603043b785d101ea1a64119855d08b21384498833f078a031429d807f200a033408390cb000a167c69c803f021a06dc0888014821b06d416f4015876a083c1468014807f19f41a782e6802b003400a8a891562187c54f401591c604346688d1d1a36344c688803f047e0052086c46f223d031600d85d108c2157203cccbb08de131a00dc05700f20304320845d00fe1abc00d877d0ca203140e2407980f210cc279846a80f3004c1a780c100fe01e48f0833904821abc0608a4f0037287c08683cf00350436357831680f300341e38013143e030403f86af088a11642808167062e04340a086491d6e2e8c5c7834500f20ae411541418e8205041a1817e821b1abc18b855b0ab2004c03f864d04fe1b740c9822b097e043421182b322d20f3a0c9c00d00260d145d181931d6d059e50f86af062e1404006801301820eac1e3844502ce0d140bfc50917463ada0bdc2ff073e04520b2c59f0441049e3a8857721310306060862712a630bc2018c288183189c192834f0aba117c207405986d63af4700401b8ba2172c2cf8633010a464c4d48059048e030400d801f02ea1df409340c18d5e174403f85cb0c66167c8c98085135201641238233018205ec009834f0bf2464c04289a90426059404e920082f7117c43a88ec80b3172c319859f2326174404289a9042608cc2fc83250806004c232845f03e6003402c835100f2391a093c5cb0c66167c8c986af0ba202144d48213046616540608127003605cc0ba82191111049e319807f006a049c0e28641002611ac1a781658a06295c0f8817e818300bc1e68174811b023418b91931ac20f040b2408d862e3eac0468d6108e23e8c2e58948811b172c18b809b02063c3400682770ba202144a48fa30392167c1238e4d06a205ec04680c11d4107261aa85d10b3e02147268627129218a47d58fa31e1a11c40bd8d611d4209dc10981c903e2046a1ecc4711f550f062e8859f010a061c72643558baa0d543c643a784220bba1ccc52b05dd03e624e80f8872f128c07c4387895603e2037c06f01f101b603680f886ff12bc07c4377895203e21b8c45101f10dbe24f80f886bf153407c435188fe03e21a7c6bf01f10d362ed86048693176c26d41bf8bb606fa08ac5ef02290cae2688114863f135408a4315899a0452189c61502290c263098114836b06d408a41b383660452183c58302290c062fb811485ff17cc08a42fb8be2045205fc60b017d04661a6811880bf1e4c02f42d9801634f216bc00b06e1017e3c8805e85a7032455c41438eea050a134c65504d10a5e4468077096e13b2011c45f0dfa03e415382650045092e3c58f06840b092c07c416d801a3adc009816d13620a041024293a18216842e94287801a0a1a0aec1811a4205746e94287890e11b2141c76d001a07bc7884281a20220f441b88d910aa0d141e0414d868a0d0c0a641338266021213dc723049109e652491570cba229439f8a54810f03e4475923908a6287c30481151d6e12f404342758e0212920d8c1b10229004e0098c2a811b004c0464263802610aa043c013010d0886009822084a7004c4a6413b802604ea124c013069d091e0098c308457004c33c42278026148a03cc01300f108960098a508447004c63a42058026263a101c01312bd07f600989ea83e7004c63e41eb8026308a0edc013186d072e0098baa8373004c63641a580262fba0c6c01318e505fe0098b4e82fb004c5d341718026) (q (ReplayFast.packedGroup 6 0xf5202ec00d090a0a9c020c041010a00341dd8017083e287c26e8275044e102c06c8141051205f2020c3bb002e107c10580030082287a01cc01700ba1be401c922d143e113c2614039801a005c01283bb0bfe004c20f82470da2002401c8637029e0e6c1dd841f06a21d9c7d185d7079e137420b87d10ae21c1434288ad0b5101761cd8017004a0eec2ff800d083e01a412386d1001200e402e83511f460f3c3bc810b06a6105c08e888480d30eec20f8069064602140068017004a287c26e8485023603640be407d801a005c01283bb01e201a450f860d09ba0e442ff87930c1e01f431486270282143423084be80fb0eec20f80690646479c1fe8793001a005c01280f10bfe01f410f82530282137430680e3072203342ad80c30a1a43f40b2407d80d2005c012807d08320f843c98eb7001a005c1dd80f1083e175c26e860d0722020488282f881030e6c77c8f090daa1e7c787407d8f261dd40068017077603c41cd85ff083e1e8473489130bae1374314862707223c1c78582670a1a0e5c344808c80d31dd41dd841f079e0d4c1428417246210dc10d87d10c5a0e3a024c01702de12cc37e8048804b009407640678656144a02ec48b029d01260b58012802f06240ed8049002e287c1328013034a0174043814e80bb3adc1328013034a137431c85711266137475b872904120172032c3511fa5012600b8a1f02e201a405f8345010a0e6c02492391526182c0a740499d6e01a405f84dd034a12f41cd82b7068a107c0a78571026e091c3ba8281002601241e14017801a0afc50f801700d20f44032860b04160102032c00d090a091c00b84dd00d20d1403e8067044e019400983850c6e13740d2814f0ece15c4104908c80cb053c2b88065106e04cc883407d80b6019e0db84ce802f00342428a1f00d20f4403e80670d5e005a033c6f70c8613741e480b10c1a0de200bc069012a440441b8855107a1eec0b881fd11ae01f40d2804900ce1bdc321924709ba07041a283d1001a073439a83330662024c2228371016e0204223825b24720b74058826b054e005c20f88b304fa06e40a281dd060a10248fa80b502e60434770906c812720dc42a883d111a1bdc32183d109e213ac16e8093096e12e425d83df104a1bcc0ce823d12e101f6034834507a201f204ac069068a0f440068407143e019c03ec013059624fc123406781e6019a03dc77906a6105c08b87d11cd218b418d881480d307e41ea806900fa027c245811b034a053c076807b017a3adc25e809503d205f43068349073602140bb80a6812b01ec1ff80aa80fb079c131406983b6027c0b883d50382046450f81a70f26122c05f8069116a22dc46287c3111a069404a807d0e6613b425e8eb701ae091c0408873002502063e18297056a0b8a034c1a507aa046420b8a1f0fa2183c04b83530042122c04a814f03fa415c7ee8ebf032206540cb84b909763adc1fc8069056a039409d82e30662209c040883b06d60d8c09c834704a104ee04a82e1104e20ec099836a82330034242817d0916036404240e38eea183440680e308321e8206cc8f9106e053c45385712099027e0f583d5013e3adc06c8119083e003424283fd143e06940a784dd05ca15c425e86ff002618e40be83430ed60aaa08cc119143d03660fc8a1f013e3adc06c86ff0026069425e8639001a182c0e58223116a24cc462889f2472445413d828e81b3027c08c800d090a0ff475b816f031a12f491c80d9039622d444f816681b3003412480d90275072e30582230bb906360c680d9039507ae00686fb07aa12141fe81b702dd079e03d809f04bd073e73482ee837306e40a141c9839211bc1cb8d5e83930f646b041b9837235642388f96837303e41c38d5a81bb037472241998ea61d3c352853705ed05fe788811481b317ec06c416b85023ada0accce11cce11bc72e405380a60e020a1cf9b1abe0e847d041378ece2872024c7050c160f440248eb70e0e091c7b5860d1c161dd4006816b055e2822024c4e109ba1c141e888250dee09f40a1824709c21c141e887071d6e209444e813702b2073402441598ef21f4421f84348093182c0a784dd04fa05f40ac839b06a202141e781631f423a6c1c191f5009105660bf83a50536066203dc07b0dee03b206cc00d090a0bec00683a5068606e400981371d6e06940ad84bd0ada056406c824682b318ec4a78f7c81b3235c11281a5023619041328a6102b203620dcc1a505f648e42b6800d11ae11540db82251d6e0d3c78b41a78232069a0dbc00d026e004c46b81a5031207ac2fc82fb044a056c22a827883131e9c0ed4137943e03ce2fc800d0c86235c1d28159023608940d2826514c203663328170817f0034242407b80f6287a047c08f0229016609b8058817b032c11681ad1f1d01ee00681db013e0ffc1de802500f6004c05f8485077a0ffc04f802500f602f400980af034a05f40ad8455069e104205ec1e7082e02f205fc09f0736172c04280bf090a06240be876b02c631641a183af106e091c421838d06e9009604f86f9004902961ff81b3026a036430083ff036603cc052880501f906a63a887530f5604520c9c3ff05820c42079c307063e0452076c3ff058903161ff84130c0206cc09a8115014a036418f8682813f031404f83ff1bc606cc0c88779082e064c00981c90c72) (ReplayFast.packedGroup 6 0x1c04051813f05a9023e00c800b0ba501e602c804d05220ea2016c0190016185c2e94021842e06fc06191fc8033004c02c800d083e0362009c007003200b404780b108d9001e009841f000e02c400940078016016400680b5000d004e00982910099004e00585d300b2062c00991230751004e00585d300b2062c17580af0126004c295856502020084053821f00f204c4006841d03e200aa049c00b0b6e174a03cc0af0016174c02c802100f216dc06e40798016174c02685b7011600348248155001601e422b832680f3119c2ae8012808301e40494013801a004c02081b8811b002404640598452016205dc35f06f62fb2053c1b9021e029a02cc08f00b101ee06688f080cf23c400486f900cd016603d800b01e6053c07d81bd083e02ec006896b02b60cf400680c900b103ce07980ff801606f2046c55d09021be4195808c81e7002c07980f987ce2e72079c00d0192168c03d800b02c601c42e98dd71d360d4460e8b7301e603fc0098b210aba03d420a810f0066180405e88f1001208dc3f0832b026a26a40ee811481e730bc1af8c1c81df04b409581c480df01d4037906480cf120403340ed82a60dec1af8b36808303241698a8906be0f4a015c02b08e900e60768041007103b66b98fcb08de3f0a073c5350eaa16c40c7404582f60112072c46701860a1a001c2830005006e00d800281c7138c00140d98376000a06bc32100050316348800281870b5c00140bf8616000a05ec373000502de1388002816b16ac00140b18bd6000a055c511000502668258002812b0f2c00140858ee6000a03ac76f000501c63b6800280df1b24001406d8f16000a01dc003002600ec3c58e66807701b4037803b1cb901be357847302b201b615280128017002c001403b99c20eb44f08e5680531e4c6504013800600a400682d300262a2400587a707a500a60018013001a00a4725806d00de00ec11a84e90b9e01c424c82e91f4100ee001803b00ea1b346ee81b900060b6403740759f3601bc7d583ad101e357a01dc06f00da00a47258fdf1abe00ec0018fdf1abe0704009804d0d9e119c270807501ce37b203ac50b080101be001800b00dd01c600185cf012901be03780291c9600340368013040d01be001806d0156000c0378f0b00da00a472580131abe01d46f68f23000603bc01d86cf00e2119c18787c080eb000c037806d1e4601b4014800d065e19b44ec812480df070403685d30b463c2c0148e4b00263e6c0378d5f028603bc2de8e9f040240ec089406f8006004c13b81c71e461b3c088406d80f601bc7d0801303560d4455a4029800600a403680751eaa01ba03ac00300da003450a8f55000601b401489b9092d01be20f8dd680db000c01486cd1bb900a6006804d00520aa40dc4029863a02140d04013801a03240578d5f005201d4036806f204e050c18e81a10026021600187870cc20482037c00d019202d4785862900da003406480b51e1600a4057807511ee174c11a8fcf0b2e074c1d3811480db000c2e7841f1e46000c00680c9016a3c2c057802900ea173c20f80b103ca3f3c50a88f702de01b47068669010901b6001841f0b9e003406480b51e163f3c057802900ea28540d08ead037100a6001800d019202d4785820d0052173c4b98fcf059237b40848f7f083e02c40e08771015e357c036806f0b6a16f40a180b708ce13840a88457013210b43e98f61106a0cd205bc003001a032405780290b7a357c36780128053000c00680c9016a3c2c10680af1abe05cc2a88029006204a41ab8773038a02dc2e882351f9e124c009829d07b502de00680c9016a3c2c31485d2816b003406480af1abe061c42391271c9502c600680c9015e357c11a81551e16061c72540af85520132055c2a91e45029e00182050d5e1e2c125825d07423c12050c0c504bd027e001800b12d5025e2e88002812b1b341aa40938996388a047cdd500050236184804881171b3c00140878a6a0bba042c495037102063d3847480fb0054498818080f71aac00140698f4e2a6c18b841080bb0174578840315ed01761a78238809b432c001404994821572020c3ad06de35ea012c02506fe0ddc1cb8d6e804b00946ba80f91af900e67e983a11b0d00ce0a8855c804b0e1c2388fc4802f06cc08a401383923e8c1bf8fa08013073c90182ee800b1b34001c00304ca003400183bb083e18f40a78485002e06940ed8005001200941ea834500663adc4778247058e1d9c1a887070c760b3c00940338c7a000c1dd8017034a002401284828013005c0d28033143e0e6c00440338776107c0a781f90ae2005c0d281db000a000c2428eb7009a2544203859700fa091c3b383510e0e18ec8ba834300f605f200bc4e1002d008e045808e8027000c1dd896508be060c09a8c9b0dfa0bfc20f8033062a23bc15d82448013000c1dd841f07ae0af42ff8022800b0eec00186af064a23a4123400380720f5405f80030012091c0068013000a06141b64005817e000c1238013068a0e6c49f4003800a000c22b80168007287c00980390776107c00b80031d6e02fc0028775015e05b4050814d02e20a041158ca6800b1dd401c83bb002e107c02e80050092003400b84850c7a287c0208289079d01261cd800d080e012202ec00d00720174203839b0eea01261dd80170bfe003424281710092)))) (q (q (ReplayFast.packedGroup 6 0x15c01180190b3e166c038801500021a2c232912b1c2a00040588683000900de20f802523ce015c00e80230182006400482ef019e00e41738037000900e62cf859b003a000400783ff202a07ea01bc057004600642cf801d083e00948f3801700ba003454484450182000406180690cf9008e004841f01ea0e62004c41f05fe005401c811523b2000401b83fd07f600a4011801d00ae01c40128229000a03c4195803d08be220413582050012053c1738061066e1e7c1a883250e0e3f5201ec01500e20bfc23d4039800200dc1fe8029002a0bfc0118057083e06d4012807102ea00141b4847a806f00a4000841f006e06d40128175007200166ee801d00ae107c2b780c10032053c17380610b3e00141a88325109e3f4a01cc01500e2000417f830d12a211ea01bc41f05fe005408a91d9000205bc014801d00ae01c40068025045200dc12c856f0dee06a40608977038a19f417380610b3e00141a08079151100de02b8951051613e44bb402985fe007400083ff014206cc0fb819306260c24044401d8002107c001801d009a18041ff80971f9e00cc24c80190b3e00a40d98b608053025c7e7841f074d007600e860100990076081801521c6026c2d040158002107c3a687550b2a025c2cb8593002a000c11a80f71c6e00cc0d6803c802b00740368014803b1d343aa841f0a6a063a00ac057083e00948f38597012e16540008019040a0274019803f05ce06040cd400980020bf43e587a0800301b4000800b003a0034022840712a2157411a8025083e08a4014807100120abc00c8015156100a6038800d004a107c0048001055e00e4014800b003a00e411a802500e2003420f800900020abc022840712a2157401b806d018100de000800b003a003401c8045080e25442ae8071004a107c00482af029e0b9c01b806106be0192022c265000100e60458000806f007400582e7004a01c4006841f00120004157832500c200a602d9064803b009400580f900160004045839d0052007420f814f02c606f2014c0bb17d20734610401d80020034012808b0016029420f807123ce00241578eaf1d7211bc0368cf880030034000809e802b015c2cf80048013009407080df08420262002c017002a0602000c06d001a0094038801d090e111400080030016107c8f38005005216542cf859b20c200dc2ae80f5002a1034279850309c21184004818102de355c08a8035153e06c420382db02ba023c33e4037800200940028029000600742cf841f23ce005c07f401d800200940058071083e0014036802912ee03d4004801d026a018c05b824d0d2e048200ec00b00da00040068025000a00a44bb855d112a17fc001820500e2107c1f6801d024e1a9c382871d0aca040423d813d03c600fc33e8037066d00a620f853501c500763a9924b1c110006005841f1bae000400e855d014e0074012800d00e202ba00ec071003a115c2ca846104610006055802500ae107c1148dd7001600340388235000213842ff801d0b2a167c014804701ea005403e840d078a13cc00480450632071416d86350072057441e8dc90cf9011e11a801701822a7c33e806105ce0d1403c4029804a002c038841f04ee464c04d80cd0196019a00ec41f1bae023400c82770051000620f8dd7004a002c00680710aba00042cf85970b3a0edc05c801d00f600642508293008e03340658a29017a002437281148003009400680710002018c057c48705290006005855d00ae08d40558025083e08a46eb80710012032c10b8001013618ac00b804100ba0852000c00b0aba08d400c8277000203b41dc8fca8157111420f8dd7011a029e036801880f7107c6eb808d003200940058071014e0bfc09a831300f60a4a053c071004a002c20f8009043a006a014c80f004a003403885ff0a1e145c01481ef0a621be41c88393026a018c0fb801d008e135c1b2408d804a002c038841f0a5603d420a808d0e4202f2052c39d0ab90276345855c802f027400b80da813b03043db809d0301001e0b08006814702fc0034095853e001a009c01306cd023e00981fe810b004c4a14079802624fa037c299000d01b6152800680b70a34003405980260d8a02bc06d000d013604b82348007001400191b2807700ec00bc017072e0dfc66e401799c611c472f40038016001c00b841f0006015c0e8800d08ce054404a899906ba3f7c03a83f700ea16c402681c480af005c80382110b6e00f68ed8018802f000c03a805703aa00f42e986011f9e0844407897705de038c81380e7002d00f600380570ba6180401e8fcf012a00340018075098a387c8f0859504220bbc08a81d7036605bc24384b50e05015e0a88fcf000601d4803880f08ae038c18c8976807b00f422b8151058500f601e85b7076100f60038fcf012a174c300838b08f200f41d380c70149013600387530ea225cc04a8003200e02f402b81468007001c1328095200e002c4078211018a02ac11a825f017e1e4437e8003009a107c2db85b102ae0064821824c809b001c055800b012a003432080750ba600241df8135022a01bc077824c8073004c2258a88805b002c0e74025812a001a00cc00700da009401c4013876a001e026808b0026001c00c81d12245004e03c800700b20214047879f005a004c075841700322664233804d001a47241518c9300b6) (q (ReplayFast.packedGroup 5 0x410c0df826504bd006630180830a2607840b740078002085c012800b001a01c42ae841509e602a402a8151004200bc0e880ef05a2190403b88f0800b000400585d3004a01c400290070aba105429585650202015400c860302a202f400380210062047c07782430f2601243728392800f000400585d3000a157400c84570c06015429585650202401c006805f03e2012450a83910792001a00cc00b000a15742958565020e225480380190036000400681550016174c2db85b9040a056c19e867d04d601cc924401b8002002c2e9800500aa00342958565020e401c0c885b7040a056c173856d0bbe22d444f80810b190066000800b08760004005800d013e00ac0424015800210ea007c00102b50016000800b0ba601b400240098002024a002c5b70031000620f8015003a001403a8097001e002400d80cb01be01b400086310926063c23b801f06fa157c0568217004e036c0e183031561000600d809701ea008c0148057000a006c000802313ba016c17b402980da00642cd800105e20522011c06d012e006c07a80190b3600a200dc0150012006c23b800500ea015c47480010bfe0c3418c401b802a002401185a1083e252400d40278012003c02b8097003a213c076818106fe32ea00dc0150046003c00d81df0165006e00a800900461684222801b001e015c20f800d012e0074000802d05b60ff403584cf23c213140b98027002e0304544884f029e19f401f83371fa63ae404886390b4e1694139402d804600a600a800500ea035c23d4027800a01d400a804b004e0952011c01b0b36008c053402780ae001403782f680470bfc04b841f010d006e02b8009000a01d404b809d002a00042ae85ff061a0f8c23b4009801e00340048a29002a16746724009800a01d42ce859f00121e4c0af8001002a0ff423d4009800a01d404b80150002008c1ad81210c920d2c3c1855d0012033c860801a8013000400a800500ea008c1ad81210c920d2c3c1841f001a003c05c859d02fe025c2ae859f004e006400490c08047003c029401b8b3e14d400c400f803a000430083ff001e07d40a2801a801f001403a8097083e000400780df005206bc011401b80ae001400680010036003c0cc806f06b2025c01983ff0296167c212848f0031003e0028075012e00a4000841f001e06bc0d6802380360fac016400f8002025c014815107fe003c300801d083e07dc17780cb083610c47c7401b800a003403a800107fe025c75d8601003a005409e859f10ae0952002c09700da0012004c0cb05dd001620f8dd700460064038841f0012000401291e7000a00dc065841b0072006c1768318800b) (ReplayFast.packedGroup 4 0x111401282290562006400d800f20d20d04003801480370004006802500e200142438003001608d40aa85d3050e05a402885b70082004200cc00b09fe010a008c001000600340aa83b30075003e006802500e2121c12d84630dfa00d406880d3248e028c47840038002001400585d3004a0034038800300aa003c8c080e504b6004430b86190b72006400d8151010605e47a9845b014600741b482ad025e190c0f688f10722105470b401d8002001400585d300aa11141a080070875006e000802500e2039445f800d054211241ff80fc8033000400585d30b7216dc0388005000601540079181088a0034301856f0542068c1a0806d002e001c5554011801600342bf8581024645dc01a400f8002002c10889731f9e0b240878005088a00940068071001e121c64988230cde180c28984b7033e10ea007c00108f2031c002844500e2030c8218edf09360d04007800787122294420800d00b2027a001c001000a002c2e98055000e000c4b981d703b205bc00880c308ce1bdc00d4011842e009403881bf23da23c2003c001042e001400585d300e2001c30b8019004206fc23383790dd2004437b80770c86325c1f74019800201c40e8864301dd001e000800b0ba600140038025001a01c400d81510032121c1c9401b8002085c002800b08ce))) (q (ReplayFast.packedGroup 3 0x174c0c880551dce0052003c0010016174c2db806d0002001c00c800b0ba6006c1968341000a009400781d1234a000c11a800d02aa111400b815b1512004c00840078016001400d800f000e003427f840d029209ba00dc001001e324c00240198002003c00280710ea6134a007c001000e002c2e9800500e2096c231845b001e13fc7a986670911003e00080250006002c003800d000a118c22d800904ca0554038800f0ea21d4c321834b0f2a3d4c1148072801f000406b800d04b6002c001823502aa174c038809500da122406080c701a2034c06a807f12460b9c082804e800f000400585d300aa00340018155000a) (q (ReplayFast.packedGroup 1 0x174c02a80010006003400585d3000a003c0038467069a0e547b7806d004a410c8d2855d046a055400480c1002e010407482e6801f000400284450016) (ReplayFast.packedGroup 0 0x2b80010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37567 : (runProg 6 (evenMask 217) (s37567,get4 s37567 0) p37567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h32 h64 h76 h82 h84 h96 h100 h108 h111 h120 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s37567 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),(R Z4496 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R (R Z5617 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z7026,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3661,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4774 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1777,(R Z5854 u120 120),Z1777,Z1777⟩,⟨Z2632,Z7200,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u82 Z1121 82),Z4937,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1962,Z6766,Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z7437,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z551,(R Z4268 u100 100),Z551,Z551⟩,⟨Z1347,Z5376,Z1347,Z1347⟩,⟨(R u121 Z2125 121),Z6869,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7698,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z771,(R Z4579 u120 120),Z771,Z771⟩,⟨(R Z1600 u96 96),(R (R (R Z5635 u32 32) u96 96) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u111 (R u108 Z2481 108) 111),Z7063,(R u111 (R u108 Z2481 108) 111),(R u111 (R u108 Z2481 108) 111)⟩⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z4820 u76 76),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1822,Z6422,Z1822,Z1822⟩,⟨Z2659,Z7255,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z421 65),(R Z3986 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z4986 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z6791,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u120 120),Z7467,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z620,Z4352,Z620,Z620⟩,⟨Z1384,(R (R Z5438 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2187,Z6896,Z2187,Z2187⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7749,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),(R Z4664 u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),(R Z5664 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z7123,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3775,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1051,(R (R Z4842 u76 76) u100 100),Z1051,Z1051⟩,⟨Z1893,Z6720,Z1893,Z1893⟩,⟨Z2680,Z7298,Z2680,Z2680⟩⟩,⟨⟨Z464,(R Z4023 u76 76),Z464,Z464⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨Z2035,Z6822,Z2035,Z2035⟩,⟨(R u57 Z2947 57),Z7596,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,(R (R Z4431 u32 32) u96 96),Z652,Z652⟩,⟨(R (R Z1416 u20 20) u32 32),(R (R (R Z5518 u32 32) u96 96) u120 120),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨(R u111 Z2226 111),Z6927,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3352,Z7797,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3609,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R u82 Z901 82) 84),(R Z4723 u120 120),(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1756,(R (R Z5699 u100 100) u120 120),Z1756,Z1756⟩,⟨Z2589,Z7158,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z332 71),Z3808,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4871 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1924,Z6743,Z1924,Z1924⟩,⟨Z2752,Z7371,Z2752,Z2752⟩⟩,⟨⟨Z500,(R (R Z4202 u32 32) u96 96),Z500,Z500⟩,⟨Z1291,(R Z5324 u120 120),Z1291,Z1291⟩,⟨(R (R Z2079 u100 100) u120 120),Z6846,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z3020 57),Z7647,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z686,(R (R Z4456 u32 32) u96 96),Z686,Z686⟩,⟨Z1475,(R (R (R (R Z5595 u32 32) u96 96) u100 100) u120 120),Z1475,Z1475⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6982,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),(R Z4507 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R (R Z5621 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7043,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3671,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R (R (R Z4786 u32 32) u76 76) u96 96),Z969,Z969⟩,⟨Z1788,(R Z5866 u120 120),Z1788,Z1788⟩,⟨Z2640,Z7222,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z368 71),Z3864,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z4947,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,Z6771,Z1968,Z1968⟩,⟨Z2831,Z7447,Z2831,Z2831⟩⟩,⟨⟨Z558,Z4294,Z558,Z558⟩,⟨Z1361,(R Z5387 u120 120),Z1361,Z1361⟩,⟨Z2136,Z6883,Z2136,Z2136⟩,⟨(R u108 Z3107 108),Z7707,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z783 u32 32),Z4614,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1672 1),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 (R u108 Z2487 108) 111),Z7073,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩⟩,⟨⟨Z293,Z3718,Z293,Z293⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1830,Z6578,Z1830,Z1830⟩,⟨Z2663,Z7267,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),(R Z3996 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z4992 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6808,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z2886 64),Z7473,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z625,(R Z4376 u100 100),Z625,Z625⟩,⟨Z1388,(R (R Z5451 u100 100) u120 120),Z1388,Z1388⟩,⟨(R (R Z2210 u44 44) u47 47),Z6902,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u64 (R (R Z3289 u32 32) u63 63) 64),Z7757,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R u64 (R (R Z3289 u32 32) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3581,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4683 u120 120),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1714,(R (R Z5677 u100 100) u120 120),Z1714,Z1714⟩,⟨(R u121 Z2544 121),Z7131,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,(R Z4849 u76 76),Z1060,Z1060⟩,⟨Z1898,Z6725,Z1898,Z1898⟩,⟨Z2694,Z7302,Z2694,Z2694⟩⟩,⟨⟨Z483,(R Z4032 u76 76),Z483,Z483⟩,⟨(R u57 Z1248 57),Z5042,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,Z6829,Z2042,Z2042⟩,⟨(R u121 Z2953 121),Z7607,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,(R (R Z4439 u32 32) u96 96),Z663,Z663⟩,⟨Z1424,(R Z5527 u100 100),Z1424,Z1424⟩,⟨(R u111 Z2233 111),Z6937,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3359,Z7806,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 (R u82 Z905 82) 84),(R (R Z4739 u76 76) u100 100),(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z1760 u100 100),Z5712,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2598,Z7166,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z336 7),Z3823,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R Z4881 u76 76),Z1104,Z1104⟩,⟨Z1937,Z6749,Z1937,Z1937⟩,⟨Z2761,Z7381,Z2761,Z2761⟩⟩,⟨⟨Z518,Z4211,Z518,Z518⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R Z5342 u32 32) u96 96),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2083,Z6850,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7661,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z692,(R (R (R Z4460 u32 32) u96 96) u120 120),Z692,Z692⟩,⟨Z1484,(R (R Z5601 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u111 Z2332 111),Z6994,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u111 (R u71 Z740 71) 111),Z4527,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5626 u32 32) u96 96),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7051,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩⟩,⟨⟨Z247,Z3679,Z247,Z247⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4794 u76 76),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1805,Z6006,Z1805,Z1805⟩,⟨Z2646,Z7233,Z2646,Z2646⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u7 Z1143 7),Z4956,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1973,Z6780,Z1973,Z1973⟩,⟨(R Z2850 u63 63),Z7454,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨Z1370,Z5429,Z1370,Z1370⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6888,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z7721,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4639 u120 120),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z7077,Z2495,Z2495⟩⟩,⟨⟨Z297,Z3733,Z297,Z297⟩,⟨(R u84 Z1016 84),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1839 u44 44),Z6634,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2667,Z7276,Z2667,Z2667⟩⟩,⟨⟨Z440,(R (R Z4002 u76 76) u100 100),Z440,Z440⟩,⟨Z1186,(R Z5000 u100 100),Z1186,Z1186⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6812,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z2897,Z7481,Z2897,Z2897⟩⟩,⟨⟨Z632,(R Z4412 u120 120),Z632,Z632⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6912,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3321,Z7770,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3586,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z4688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1725,(R (R Z5684 u100 100) u120 120),Z1725,Z1725⟩,⟨(R u121 Z2551 121),Z7140,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3789,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R Z4857 u76 76),Z1070,Z1070⟩,⟨Z1905,Z6733,Z1905,Z1905⟩,⟨(R (R Z2713 u100 100) u120 120),Z7337,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R Z487 u76 76),Z4060,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5209 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z6833,Z2052,Z2052⟩,⟨(R u121 Z2961 121),Z7618,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4444 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1447,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u108 Z2280 108),Z6941,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,Z7821,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3644,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R Z4743 u76 76),Z917,Z917⟩,⟨(R Z1764 u100 100),(R Z5744 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2607,Z7181,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u82 Z1109 82),(R (R Z4891 u76 76) u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6754,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z7416,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4227,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1320,(R (R Z5346 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u57 Z2095 57),Z6857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7668,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z699,(R (R Z4464 u32 32) u96 96),Z699,Z699⟩,⟨(R Z1495 u125 125),(R (R Z5608 u32 32) u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2377 126),Z7002,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),Z4555,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1594 127),(R (R Z5630 u32 32) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7059,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩⟩,⟨⟨Z269,Z3696,Z269,Z269⟩,⟨(R u84 Z1004 84),(R Z4803 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1816 u100 100),Z6202,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2655,Z7249,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z401 1),Z3947,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1149 7),(R (R Z4981 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1977,Z6785,Z1977,Z1977⟩,⟨(R u127 Z2865 127),Z7461,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z609,(R Z4324 u100 100),Z609,Z609⟩,⟨Z1376,(R (R Z5434 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7742,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z809 u76 76) u96 96),Z4654,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u65 Z1698 65),(R Z5655 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),Z7112,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3739,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R (R (R (R Z4835 u32 32) u76 76) u96 96) u120 120),Z1044,Z1044⟩,⟨Z1873,Z6714,Z1873,Z1873⟩,⟨Z2672,Z7285,Z2672,Z2672⟩⟩,⟨⟨Z457,(R Z4012 u76 76),Z457,Z457⟩,⟨(R (R Z1207 u20 20) u32 32),Z5015,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6818,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2940 57),Z7590,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z647,(R (R (R Z4424 u32 32) u96 96) u100 100),Z647,Z647⟩,⟨Z1398,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1398,Z1398⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6923,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3328,Z7777,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z4711 u120 120),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1743,(R Z5693 u100 100),Z1743,Z1743⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z7150,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3801,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,(R Z4864 u76 76),Z1075,Z1075⟩,⟨Z1920,Z6739,Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),Z7355,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z491,Z4084,Z491,Z491⟩,⟨(R u121 Z1279 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z6840,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7635,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z682,(R (R Z4450 u32 32) u96 96),Z682,Z682⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6974,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3651,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),(R Z4747 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1768,Z5794,Z1768,Z1768⟩,⟨Z2622,Z7194,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z344 7),Z3839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u82 Z1115 82),(R Z4896 u76 76),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1956,Z6759,Z1956,Z1956⟩,⟨(R u126 Z2806 126),Z7424,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z545,Z4248,Z545,Z545⟩,⟨(R u82 Z1331 82),(R (R Z5350 u32 32) u96 96),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u121 Z2115 121),Z6863,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7680,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z703,(R Z4480 u100 100),Z703,Z703⟩,⟨(R Z1499 u125 125),(R (R Z5612 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2386 126),Z7017,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R Z4499 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R (R Z5618 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z7029,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z4778 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1779,Z5855,Z1779,Z1779⟩,⟨Z2633,Z7201,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1126,(R (R Z4939 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1963,Z6767,Z1963,Z1963⟩,⟨(R Z2821 u120 120),Z7438,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z552,Z4276,Z552,Z552⟩,⟨Z1349,Z5377,Z1349,Z1349⟩,⟨(R u121 Z2126 121),Z6872,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3089 64),Z7699,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),Z4583,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1659,(R (R Z5636 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u111 Z2482 111),Z7066,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z4823 u76 76) u120 120),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1824,Z6426,Z1824,Z1824⟩,⟨Z2660,Z7259,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z422 65),(R Z3988 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z4987 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1993 7),Z6792,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z2883 64),Z7468,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨Z621,Z4362,Z621,Z621⟩,⟨Z1385,(R (R Z5439 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2189,Z6899,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7752,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z827 1),Z4666,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,(R (R Z5669 u100 100) u120 120),Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z7126,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3776,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1053,(R (R Z4843 u76 76) u100 100),Z1053,Z1053⟩,⟨Z1894,Z6721,Z1894,Z1894⟩,⟨Z2683,Z7299,Z2683,Z2683⟩⟩,⟨⟨Z472,(R Z4026 u76 76),Z472,Z472⟩,⟨(R u57 Z1239 57),(R Z5033 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2036,Z6823,Z2036,Z2036⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7599,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z653,(R (R Z4434 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1418 u20 20),(R (R Z5519 u32 32) u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u111 Z2228 111),Z6930,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 (R u82 Z902 82) 84),(R Z4724 u120 120),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1757,(R Z5700 u100 100),Z1757,Z1757⟩,⟨(R u82 Z2590 82),Z7161,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u71 Z333 71),Z3809,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z4873 u76 76) u120 120),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1925,Z6746,Z1925,Z1925⟩,⟨Z2755,Z7375,Z2755,Z2755⟩⟩,⟨⟨Z503,(R (R Z4203 u32 32) u96 96),Z503,Z503⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R Z5327 u32 32) u96 96),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6847,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3021 57),Z7650,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,(R (R (R Z4457 u32 32) u96 96) u120 120),Z689,Z689⟩,⟨Z1476,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1476,Z1476⟩,⟨(R (R Z2320 u46 46) u61 61),Z6985,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),(R Z4508 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1565,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1565,Z1565⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7046,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3674,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z4787 u76 76) u100 100),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1790,Z5962,Z1790,Z1790⟩,⟨Z2642,Z7228,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z369 71),Z3866,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z4948,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1969,Z6772,Z1969,Z1969⟩,⟨(R Z2847 u63 63),Z7448,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z560,(R Z4304 u120 120),Z560,Z560⟩,⟨Z1363,Z5388,Z1363,Z1363⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6884,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3117 108),Z7712,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3533,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z784 u32 32),Z4623,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u1 Z1674 1),(R (R Z5641 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 Z2489 111),Z7074,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z294,Z3719,Z294,Z294⟩,⟨(R u84 Z1013 84),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1831,Z6602,Z1831,Z1831⟩,⟨Z2664,Z7270,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3998 u32 32) u76 76) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z4995 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6809,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u64 Z2887 64),Z7474,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z626,Z4386,Z626,Z626⟩,⟨Z1389,Z5462,Z1389,Z1389⟩,⟨(R (R Z2212 u44 44) u47 47),Z6909,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3317,Z7761,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4684 u120 120),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1717,(R Z5680 u100 100),Z1717,Z1717⟩,⟨(R u121 Z2547 121),Z7132,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3783,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1062,(R Z4852 u76 76),Z1062,Z1062⟩,⟨Z1900,Z6726,Z1900,Z1900⟩,⟨(R u84 Z2696 84),Z7305,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z484,(R Z4035 u76 76),Z484,Z484⟩,⟨(R u121 Z1265 121),(R Z5044 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2044,Z6830,Z2044,Z2044⟩,⟨(R u121 Z2955 121),Z7610,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4440 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),(R (R Z5529 u100 100) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2269 108),Z6938,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3372,Z7810,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3627,Z141,Z141⟩,⟨(R u84 (R u82 Z906 82) 84),(R Z4740 u76 76),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1761 u100 100),(R Z5714 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u82 Z2599 82),Z7172,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R u7 Z337 7),Z3824,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R (R Z4886 u76 76) u120 120),Z1105,Z1105⟩,⟨(R (R Z1945 u46 46) u54 54),Z6751,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,Z7383,Z2764,Z2764⟩⟩,⟨⟨Z519,Z4215,Z519,Z519⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R Z5343 u32 32) u96 96),(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z6851,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7662,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z693,(R (R Z4461 u32 32) u96 96),Z693,Z693⟩,⟨Z1485,(R (R Z5602 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 Z2334 111),Z6995,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z4539,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5627 u32 32) u96 96),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7055,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩⟩,⟨⟨Z266,Z3689,Z266,Z266⟩,⟨(R u84 Z1001 84),(R Z4795 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1813 u100 100),Z6022,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z7241,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z3892,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z4964,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1974,Z6781,Z1974,Z1974⟩,⟨(R Z2851 u63 63),Z7455,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z602,(R (R Z4318 u32 32) u96 96),Z602,Z602⟩,⟨Z1372,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1372,Z1372⟩,⟨(R u108 Z2163 108),Z6889,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u126 Z3208 126),Z7722,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z806 u76 76),Z4642,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2498 108),Z7080,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z298,Z3735,Z298,Z298⟩,⟨(R u84 Z1021 84),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1843 u44 44),Z6654,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2668,Z7278,Z2668,Z2668⟩⟩,⟨⟨Z452,(R (R Z4004 u76 76) u100 100),Z452,Z452⟩,⟨Z1198,Z5002,Z1198,Z1198⟩,⟨(R u71 Z2019 71),Z6813,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z2898 64),Z7488,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z635,Z4414,Z635,Z635⟩,⟨Z1393,(R Z5478 u120 120),Z1393,Z1393⟩,⟨(R u108 Z2217 108),Z6919,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3322,Z7771,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3587,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u65 Z854 65),(R Z4700 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5685 u100 100),Z1726,Z1726⟩,⟨Z2556,Z7145,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z325 71),Z3791,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R Z4859 u76 76),Z1072,Z1072⟩,⟨Z1909,Z6735,Z1909,Z1909⟩,⟨Z2719,Z7346,Z2719,Z2719⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4070 u32 32) u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,Z6834,Z2053,Z2053⟩,⟨(R u121 Z2962 121),Z7621,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,(R (R Z4446 u32 32) u96 96),Z679,Z679⟩,⟨Z1459,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1459,Z1459⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6944,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3378,Z7825,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,⟨Z928,(R Z4744 u76 76),Z928,Z928⟩,⟨Z1765,(R Z5750 u120 120),Z1765,Z1765⟩,⟨Z2613,Z7182,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3833,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1110,(R Z4892 u76 76),Z1110,Z1110⟩,⟨Z1951,Z6756,Z1951,Z1951⟩,⟨(R Z2770 u125 125),Z7417,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z4239,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u82 Z1322 82),(R (R Z5347 u32 32) u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u57 Z2097 57),Z6858,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z7673,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z700,(R Z4471 u100 100),Z700,Z700⟩,⟨(R Z1496 u125 125),(R (R Z5609 u32 32) u96 96),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),Z7003,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u111 (R u71 Z749 71) 111),Z4563,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u127 Z1595 127),(R (R Z5632 u32 32) u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u111 Z2449 111),Z7060,(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z270,Z3707,Z270,Z270⟩,⟨(R u84 Z1005 84),(R Z4806 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1817,Z6210,Z1817,Z1817⟩,⟨Z2656,Z7250,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z402 1),Z3967,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R (R Z4983 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1981 7),Z6786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),Z7462,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z611,Z4334,Z611,Z611⟩,⟨Z1377,(R (R Z5435 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u108 Z2173 108),Z6893,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3255 127),Z7743,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4659,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5658 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z7113,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R (R (R Z4836 u32 32) u76 76) u96 96),Z1046,Z1046⟩,⟨Z1876,Z6715,Z1876,Z1876⟩,⟨Z2674,Z7294,Z2674,Z2674⟩⟩,⟨⟨Z459,(R Z4014 u76 76),Z459,Z459⟩,⟨(R u84 Z1209 84),Z5016,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,Z6819,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7591,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z649,(R (R Z4426 u32 32) u96 96),Z649,Z649⟩,⟨Z1404,(R (R Z5511 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u108 Z2223 108),Z6924,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,Z7782,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 (R u82 Z894 82) 84),Z4714,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1744,(R (R Z5695 u100 100) u120 120),Z1744,Z1744⟩,⟨(R (R Z2584 u18 18) u58 58),Z7152,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3803,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R (R Z4865 u76 76) u120 120),Z1076,Z1076⟩,⟨Z1921,Z6740,Z1921,Z1921⟩,⟨(R (R Z2743 u54 54) u61 61),Z7356,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z492 u76 76),Z4094,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5314 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6841,Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7636,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z683,(R (R Z4451 u32 32) u96 96),Z683,Z683⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,Z3386⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3653,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,(R (R Z4748 u76 76) u120 120),Z943,Z943⟩,⟨Z1770,(R Z5799 u120 120),Z1770,Z1770⟩,⟨Z2623,Z7195,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),Z3840,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1116,(R (R Z4898 u76 76) u120 120),Z1116,Z1116⟩,⟨Z1957,Z6762,Z1957,Z1957⟩,⟨(R u126 Z2807 126),Z7427,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z547,(R (R Z4262 u32 32) u96 96),Z547,Z547⟩,⟨Z1337,(R Z5353 u100 100),Z1337,Z1337⟩,⟨(R u121 Z2117 121),Z6864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7689,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z704,(R Z4487 u100 100),Z704,Z704⟩,⟨(R u126 Z1533 126),(R (R Z5613 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2388 126),Z7020,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R (R Z4503 u100 100) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),(R (R Z5619 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2396,Z7037,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z4782 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1782,(R Z5860 u120 120),Z1782,Z1782⟩,⟨Z2634,Z7220,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z4940 u100 100),Z1129,Z1129⟩,⟨Z1965,Z6768,Z1965,Z1965⟩,⟨Z2825,Z7445,Z2825,Z2825⟩⟩,⟨⟨Z554,Z4282,Z554,Z554⟩,⟨Z1355,Z5378,Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z6873,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7705,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3527,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,Z4600,Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2484 111),Z7070,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z4824 u76 76),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1825,Z6470,Z1825,Z1825⟩,⟨Z2661,Z7265,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z424 65),(R Z3990 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z6806,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,Z7469,Z2884,Z2884⟩⟩,⟨⟨Z623,(R (R Z4370 u32 32) u96 96),Z623,Z623⟩,⟨Z1386,(R (R (R Z5440 u32 32) u96 96) u120 120),Z1386,Z1386⟩,⟨Z2204,Z6900,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7753,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4667,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1712,(R Z5670 u100 100),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z7129,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R (R Z4845 u76 76) u100 100),Z1056,Z1056⟩,⟨Z1895,Z6723,Z1895,Z1895⟩,⟨(R Z2688 u20 20),Z7300,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z473,(R Z4027 u76 76),Z473,Z473⟩,⟨(R u57 Z1242 57),(R Z5039 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6824,Z2038,Z2038⟩,⟨(R u121 Z2951 121),Z7605,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z654,(R (R Z4435 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1419 u20 20) u32 32),(R Z5523 u100 100),(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2230,Z6934,Z2230,Z2230⟩,⟨Z3355,Z7801,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z4736 u76 76),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1758,(R (R Z5705 u100 100) u120 120),Z1758,Z1758⟩,⟨Z2592,Z7162,Z2592,Z2592⟩⟩,⟨⟨Z334,Z3818,Z334,Z334⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z4874 u76 76),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1928,Z6747,Z1928,Z1928⟩,⟨Z2757,Z7377,Z2757,Z2757⟩⟩,⟨⟨Z514,(R (R Z4204 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5340 u32 32) u96 96) u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6848,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3022 57),Z7654,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z690,(R (R (R Z4458 u32 32) u96 96) u120 120),Z690,Z690⟩,⟨Z1479,(R (R Z5598 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2323 111),Z6986,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3473,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),Z4515,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1574 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7047,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3675,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4790 u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1791,Z5986,Z1791,Z1791⟩,⟨Z2644,Z7231,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z4949 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1971,Z6773,Z1971,Z1971⟩,⟨Z2848,Z7451,Z2848,Z2848⟩⟩,⟨⟨Z563,Z4306,Z563,Z563⟩,⟨Z1364,(R Z5415 u120 120),Z1364,Z1364⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6885,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R Z3119 u128 128),Z7713,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z788,Z4627,Z788,Z788⟩,⟨(R u1 Z1675 1),(R (R Z5643 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2491 108),Z7075,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z295,Z3721,Z295,Z295⟩,⟨(R u84 Z1014 84),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1834,Z6606,Z1834,Z1834⟩,⟨Z2665,Z7272,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z4997 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6810,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7477,Z2888,Z2888⟩⟩,⟨⟨Z628,Z4390,Z628,Z628⟩,⟨Z1390,(R Z5470 u120 120),Z1390,Z1390⟩,⟨(R Z2213 u44 44),Z6910,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,Z7768,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3583,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R Z5681 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z7135,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3784,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,(R Z4853 u76 76),Z1064,Z1064⟩,⟨Z1902,Z6731,Z1902,Z1902⟩,⟨(R u84 Z2701 84),Z7325,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z485,(R (R Z4038 u76 76) u120 120),Z485,Z485⟩,⟨(R u121 Z1268 121),(R Z5048 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2047,Z6831,Z2047,Z2047⟩,⟨(R u121 Z2956 121),Z7612,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4442 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R Z5530 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2271 108),Z6939,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3373,Z7817,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨(R u82 Z910 82),(R Z4741 u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1762 u100 100),Z5723,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u82 Z2602 82),Z7173,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u7 Z338 7),Z3825,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u82 Z1107 82),(R Z4889 u76 76),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6752,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z7386,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z531,Z4223,Z531,Z531⟩,⟨(R u82 Z1316 82),(R (R Z5344 u32 32) u96 96),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u57 Z2089 57),Z6854,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7665,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z695,(R (R Z4462 u32 32) u96 96),Z695,Z695⟩,⟨Z1487,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1487,Z1487⟩,⟨(R u111 Z2336 111),Z6996,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R Z4543 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1579 u63 63),(R (R Z5628 u32 32) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7056,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩⟩,⟨⟨Z267,Z3691,Z267,Z267⟩,⟨(R u84 Z1002 84),(R (R Z4796 u76 76) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1814 u100 100),Z6030,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2651,Z7242,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z392 1),(R Z3895 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z6782,Z1975,Z1975⟩,⟨(R u127 Z2862 127),Z7456,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z603,(R (R Z4319 u32 32) u96 96),Z603,Z603⟩,⟨Z1373,(R (R Z5432 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u108 Z2164 108),Z6890,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3209 126),Z7735,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z807 u76 76) u96 96),Z4650,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1694 65),(R (R Z5648 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7101,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),Z3737,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R (R (R Z4833 u32 32) u76 76) u96 96),Z1023,Z1023⟩,⟨(R Z1844 u44 44),Z6666,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2669,Z7281,Z2669,Z2669⟩⟩,⟨⟨Z453,(R Z4006 u76 76),Z453,Z453⟩,⟨(R (R Z1203 u20 20) u32 32),Z5005,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6816,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R Z2901 u54 54),Z7572,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨Z1394,(R Z5496 u120 120),Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z6920,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3326,Z7774,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4702,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,(R (R Z5690 u100 100) u120 120),Z1729,Z1729⟩,⟨Z2560,Z7146,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z3795,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,(R Z4862 u76 76),Z1073,Z1073⟩,⟨Z1914,Z6737,Z1914,Z1914⟩,⟨Z2735,Z7347,Z2735,Z2735⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4071 u32 32) u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1276 121),(R (R Z5237 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2054,Z6837,Z2054,Z2054⟩,⟨(R u121 Z2963 121),Z7622,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,(R (R Z4447 u32 32) u96 96),Z680,Z680⟩,⟨Z1461,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6964,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3382,Z7832,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3647,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z4745 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1766,Z5759,Z1766,Z1766⟩,⟨Z2619,Z7190,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z3835,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,(R Z4894 u76 76),Z1112,Z1112⟩,⟨Z1952,Z6757,Z1952,Z1952⟩,⟨(R Z2771 u125 125),Z7418,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4243 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1326,(R (R Z5348 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u57 Z2100 57),Z6861,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7676,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z701,(R Z4475 u100 100),Z701,Z701⟩,⟨(R Z1497 u125 125),(R (R Z5610 u32 32) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),Z7010,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u111 (R u71 Z751 71) 111),Z4570,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u127 Z1597 127),(R (R Z5633 u32 32) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2454,Z7061,Z2454,Z2454⟩⟩,⟨⟨Z271,Z3708,Z271,Z271⟩,⟨(R u84 Z1006 84),(R (R Z4810 u76 76) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1819,Z6270,Z1819,Z1819⟩,⟨Z2657,Z7251,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z415 65),(R Z3974 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z4984 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1984 7),Z6787,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),Z7463,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z615,Z4338,Z615,Z615⟩,⟨Z1378,(R (R Z5436 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u108 Z2175 108),Z6894,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 (R u111 Z3256 111) 127),Z7746,(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,(R Z4662 u120 120),Z811,Z811⟩,⟨(R u65 Z1701 65),(R (R Z5660 u100 100) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2521 57),Z7121,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3762,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1047,(R (R Z4838 u76 76) u100 100),Z1047,Z1047⟩,⟨Z1879,Z6716,Z1879,Z1879⟩,⟨Z2677,Z7295,Z2677,Z2677⟩⟩,⟨⟨Z461,(R Z4018 u76 76),Z461,Z461⟩,⟨(R u84 Z1220 84),Z5017,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2031,Z6820,Z2031,Z2031⟩,⟨(R u57 Z2945 57),Z7592,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z650,(R (R Z4427 u32 32) u96 96),Z650,Z650⟩,⟨Z1410,(R (R Z5513 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u108 Z2224 108),Z6925,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,Z7785,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3606,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z897 82),Z4715,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1746,(R Z5696 u100 100),Z1746,Z1746⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z7153,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3805,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,(R Z4868 u76 76),Z1079,Z1079⟩,⟨Z1922,Z6741,Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),Z7364,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,⟨Z1282,Z5317,Z1282,Z1282⟩,⟨(R (R Z2077 u100 100) u120 120),Z6842,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7637,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z684,(R (R Z4452 u32 32) u96 96),Z684,Z684⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6976,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3656,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z945 84),(R Z4749 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1771,(R Z5814 u120 120),Z1771,Z1771⟩,⟨Z2629,Z7196,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z362 71),Z3841,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,(R Z4899 u76 76),Z1118,Z1118⟩,⟨Z1960,Z6763,Z1960,Z1960⟩,⟨(R u126 Z2815 126),Z7428,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z548,(R (R Z4263 u32 32) u96 96),Z548,Z548⟩,⟨Z1341,(R (R Z5360 u100 100) u120 120),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z6867,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7691,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z705,(R Z4491 u100 100),Z705,Z705⟩,⟨(R u126 Z1535 126),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),Z7022,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),(R (R Z4504 u100 100) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1547 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u111 Z2429 111),Z7038,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z4784 u76 76),Z958,Z958⟩,⟨Z1787,(R Z5863 u120 120),Z1787,Z1787⟩,⟨Z2637,Z7221,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z367 71),Z3862,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z4946,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,Z6769,Z1966,Z1966⟩,⟨Z2826,Z7446,Z2826,Z2826⟩⟩,⟨⟨Z557,Z4292,Z557,Z557⟩,⟨Z1358,(R Z5379 u120 120),Z1358,Z1358⟩,⟨Z2131,Z6876,Z2131,Z2131⟩,⟨(R u108 Z3105 108),Z7706,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z782 u32 32),Z4604,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1666 1),(R (R Z5639 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 (R u108 Z2485 108) 111),Z7072,(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩⟩,⟨⟨Z291,Z3716,Z291,Z291⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R (R Z4826 u32 32) u76 76) u96 96) u100 100),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1828,Z6510,Z1828,Z1828⟩,⟨Z2662,Z7266,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z427 65),(R Z3992 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R Z4989 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6807,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z7472,Z2885,Z2885⟩⟩,⟨⟨Z624,(R (R Z4371 u32 32) u96 96),Z624,Z624⟩,⟨Z1387,(R (R Z5441 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2209,Z6901,Z2209,Z2209⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7754,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4676,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1713,(R Z5672 u100 100),Z1713,Z1713⟩,⟨(R u121 Z2542 121),Z7130,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3780,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1058,(R (R (R Z4846 u76 76) u100 100) u120 120),Z1058,Z1058⟩,⟨Z1897,Z6724,Z1897,Z1897⟩,⟨(R Z2691 u20 20),Z7301,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z476,(R Z4030 u76 76),Z476,Z476⟩,⟨(R u57 Z1244 57),Z5040,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2041,Z6827,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z7606,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z657,(R (R Z4438 u32 32) u96 96),Z657,Z657⟩,⟨(R u84 Z1422 84),(R Z5525 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u111 Z2232 111),Z6936,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3357,Z7803,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 (R u82 Z904 82) 84),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R Z1759 u100 100),Z5710,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u82 Z2596 82),Z7165,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u7 Z335 7),Z3821,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1103 82),(R Z4876 u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1931,Z6748,Z1931,Z1931⟩,⟨Z2758,Z7378,Z2758,Z2758⟩⟩,⟨⟨Z515,(R Z4207 u100 100),Z515,Z515⟩,⟨(R (R Z1312 u18 18) u58 58),(R (R Z5341 u32 32) u96 96),(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6849,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3032 57),Z7660,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z691,(R (R (R Z4459 u32 32) u96 96) u120 120),Z691,Z691⟩,⟨Z1481,(R (R Z5600 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2325 111),Z6993,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z4526,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5625 u32 32) u96 96),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7048,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3677,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z4793 u76 76),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1803,Z6002,Z1803,Z1803⟩,⟨Z2645,Z7232,Z2645,Z2645⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R u7 Z1141 7),(R (R Z4953 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1972,Z6774,Z1972,Z1972⟩,⟨(R Z2849 u63 63),Z7452,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z569 u44 44),Z4308,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1369,(R (R Z5418 u32 32) u96 96),Z1369,Z1369⟩,⟨(R (R Z2161 u46 46) u58 58),Z6886,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7718,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,Z4635,Z799,Z799⟩,⟨Z1680,(R (R (R Z5644 u32 32) u96 96) u120 120),Z1680,Z1680⟩,⟨(R u108 Z2493 108),Z7076,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z296,Z3722,Z296,Z296⟩,⟨(R u84 Z1015 84),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1837,Z6622,Z1837,Z1837⟩,⟨Z2666,Z7273,Z2666,Z2666⟩⟩,⟨⟨Z436,(R (R (R Z4000 u32 32) u76 76) u96 96),Z436,Z436⟩,⟨Z1182,(R (R Z4999 u100 100) u120 120),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2896 64),Z7478,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z631,Z4391,Z631,Z631⟩,⟨Z1391,Z5471,Z1391,Z1391⟩,⟨(R (R Z2214 u44 44) u47 47),Z6911,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3319,Z7769,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3585,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u65 Z851 65),Z4687,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R Z5682 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z7139,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,(R (R Z4856 u76 76) u120 120),Z1067,Z1067⟩,⟨Z1903,Z6732,Z1903,Z1903⟩,⟨(R u84 Z2707 84),Z7326,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z486,(R Z4042 u76 76),Z486,Z486⟩,⟨(R u121 Z1270 121),(R Z5054 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2048,Z6832,Z2048,Z2048⟩,⟨(R u121 Z2957 121),Z7613,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4443 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5584 u120 120),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u108 Z2274 108),Z6940,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3375,Z7818,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3642,Z159,Z159⟩,⟨(R u82 Z915 82),(R Z4742 u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R u82 Z2605 82),Z7176,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u7 Z339 7),Z3829,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u82 Z1108 82),(R Z4890 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6753,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z7387,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z535,Z4226,Z535,Z535⟩,⟨(R u82 Z1319 82),(R (R Z5345 u32 32) u96 96),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u57 Z2091 57),Z6856,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7667,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z696,(R (R Z4463 u32 32) u96 96),Z696,Z696⟩,⟨Z1490,(R (R Z5606 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6999,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u111 (R u71 Z746 71) 111),Z4547,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u127 Z1592 127),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z7058,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩⟩,⟨⟨Z268,Z3694,Z268,Z268⟩,⟨(R u84 Z1003 84),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1815 u100 100),Z6078,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2652,Z7243,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z3939,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R (R Z4980 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1976,Z6783,Z1976,Z1976⟩,⟨Z2863,Z7459,Z2863,Z2863⟩⟩,⟨⟨Z606,(R (R Z4320 u32 32) u96 96),Z606,Z606⟩,⟨Z1375,(R (R Z5433 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u108 Z2166 108),Z6891,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7741,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R Z808 u96 96),Z4651,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),(R (R (R Z5650 u32 32) u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z7102,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3738,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R (R (R Z4834 u32 32) u76 76) u96 96),Z1032,Z1032⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨Z2671,Z7282,Z2671,Z2671⟩⟩,⟨⟨Z456,(R Z4010 u76 76),Z456,Z456⟩,⟨(R Z1205 u20 20),(R Z5009 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z6817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z7582,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z646,(R (R (R Z4422 u32 32) u96 96) u100 100),Z646,Z646⟩,⟨Z1397,(R Z5506 u120 120),Z1397,Z1397⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6922,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3327,Z7776,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3593,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z891 82) 84),Z4704,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1735,(R Z5691 u100 100),Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z7147,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3799,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,(R Z4863 u76 76),Z1074,Z1074⟩,⟨Z1919,Z6738,Z1919,Z1919⟩,⟨(R (R Z2740 u54 54) u61 61),Z7354,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4072 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2055,Z6839,Z2055,Z2055⟩,⟨(R (R u121 Z2964 121) u125 125),Z7625,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z681,(R (R Z4448 u32 32) u96 96),Z681,Z681⟩,⟨Z1464,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1464,Z1464⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6965,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3384,Z7848,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3649,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z4746 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1767,(R Z5786 u120 120),Z1767,Z1767⟩,⟨Z2620,Z7192,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),Z3837,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u82 Z1114 82),(R (R Z4895 u76 76) u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1953,Z6758,Z1953,Z1953⟩,⟨(R u126 Z2803 126),Z7421,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4247,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u82 Z1328 82),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u121 Z2112 121),Z6862,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7677,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z702,(R Z4476 u100 100),Z702,Z702⟩,⟨(R Z1498 u125 125),(R (R Z5611 u32 32) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z7016,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,Z4575,Z758,Z758⟩,⟨(R u127 Z1598 127),(R (R Z5634 u32 32) u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),Z7062,(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1821,Z6326,Z1821,Z1821⟩,⟨Z2658,Z7252,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z418 65),(R Z3976 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R Z4985 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z6788,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2869 127),Z7466,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z618,Z4342,Z618,Z618⟩,⟨Z1379,(R (R Z5437 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u108 Z2177 108),Z6895,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7748,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),(R Z4663 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),(R Z5661 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z7122,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3763,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1049,(R (R Z4839 u76 76) u100 100),Z1049,Z1049⟩,⟨Z1883,Z6718,Z1883,Z1883⟩,⟨Z2678,Z7297,Z2678,Z2678⟩⟩,⟨⟨Z462,(R Z4022 u76 76),Z462,Z462⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5018 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2032,Z6821,Z2032,Z2032⟩,⟨(R u57 Z2946 57),Z7595,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z651,(R (R Z4430 u32 32) u96 96),Z651,Z651⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z5514 u32 32) u96 96),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u108 Z2225 108),Z6926,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3351,Z7789,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3608,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z899 82),(R Z4722 u120 120),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1755,(R Z5698 u100 100),Z1755,Z1755⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z7156,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3806,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z4870 u76 76),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1923,Z6742,Z1923,Z1923⟩,⟨Z2749,Z7370,Z2749,Z2749⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨Z1288,Z5318,Z1288,Z1288⟩,⟨(R Z2078 u100 100),Z6843,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7646,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z685,(R (R Z4454 u32 32) u96 96),Z685,Z685⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6977,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3390⟩⟩,⟨⟨⟨Z194,Z3658,Z194,Z194⟩,⟨(R u84 Z947 84),(R (R (R Z4771 u32 32) u76 76) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1773,Z5838,Z1773,Z1773⟩,⟨Z2630,Z7197,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u82 Z1119 82),(R (R Z4901 u76 76) u120 120),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1961,Z6764,Z1961,Z1961⟩,⟨(R u126 Z2816 126),Z7434,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z549,(R (R Z4264 u32 32) u96 96),Z549,Z549⟩,⟨Z1346,Z5363,Z1346,Z1346⟩,⟨(R u121 Z2123 121),Z6868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7692,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4492 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),(R (R Z5615 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2391 126),Z7025,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37567 ok37567)
