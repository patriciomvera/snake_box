import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s20256 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822194192156302082076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228309015) (lf 8264979114614571089974) (lf 4228309015) (lf 4228309015)) (lf 15101305049) (lf 3514795)) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (node (lf 8486466157489704943750) (lf 8634031101774372962380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 109412288176133265261609034) (lf 954848891969896476)) (node (node (lf 981886983952629915) (lf 136353804124246) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15101206733) (lf 9150666044325327929434) (lf 15101206733) (lf 15101206733)) (lf 111830139851395718072385586) (lf 1080966172666970123)) (node (node (lf 102816082665643) (lf 8855419034664868462636) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101272277) (lf 8560262110191096102934) (lf 15101272277) (lf 15101272277)) (lf 3482023) (lf 6862999526919656341528))) (node (node (node (lf 4630814725) (lf 7822239228152575868956) (lf 4630814725) (lf 4630814725)) (node (lf 94905178115550791936065562) (lf 8855392018564662329398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15504007331) (lf 3408241)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (node (lf 120410416455883) (lf 8855491109851092566092) (lf 120410416455883) (lf 120410416455883)) (lf 7315742797) (lf 13690830859)) (node (node (lf 4228112407) (lf 128658296356966) (lf 4228112407) (lf 4228112407)) (node (lf 14430134419) (lf 747680009367633942) (lf 14430134419) (lf 14430134419)) (lf 2040053) (lf 1117009263874179083)) (node (node (lf 90673421238057828838834188) (lf 8043600170231632674868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610245066907) (lf 8781559997477323096102) (lf 122610245066907) (lf 122610245066907)) (lf 3506477) (lf 8486322012608304431128))) (node (node (node (lf 1122439) (lf 8265060165114212745244) (lf 1122439) (lf 1122439)) (node (lf 13624713411) (lf 8634085132875273601078) (lf 13624713411) (lf 13624713411)) (lf 9003074085041038983332) (lf 3506553)) (node (node (lf 47832447000599) (lf 116560715481146) (lf 47832447000599) (lf 47832447000599)) (node (lf 44535388872717) (lf 8486511196778003169364) (lf 44535388872717) (lf 44535388872717)) (lf 15906676909) (lf 819749693805658123)) (node (node (lf 11476967587) (lf 7527091331768779194412) (lf 11476967587) (lf 11476967587)) (node (lf 9003002017000365523092) (lf 7453160222693544607756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023639) (lf 1080989262411497483)) (node (node (lf 16040452267) (lf 7896161325630509187124) (lf 16040452267) (lf 16040452267)) (lf 6241820701) (lf 3227975) (lf 8043744270026546003992))) (node (node (node (lf 112161729912964) (lf 9150566931048665137180) (lf 112161729912964) (lf 112161729912964)) (node (lf 15369543875) (lf 8855392020763685584954) (lf 15369543875) (lf 15369543875)) (lf 9076870067985174806694) (lf 837753097467133963)) (node (node (lf 10268893321) (lf 131955086458956) (lf 10268893321) (lf 10268893321)) (node (lf 5436465223) (lf 8855446079352376918102) (lf 5436465223) (lf 5436465223)) (lf 13577312605488510992464) (lf 954862082686615563)) (node (node (lf 810742502000967812) (lf 7822338316140471222316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1777753) (lf 8559982887014198624278) (lf 1777753) (lf 1777753)) (lf 958557) (lf 102264782405656)) (node (node (lf 12282388643) (lf 9150566944242804670516) (lf 12282388643) (lf 12282388643)) (lf 15101321431) (lf 3359063) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 8855211860285916020764) (lf 1597573) (lf 1597573)) (node (lf 135252212596902) (lf 7896125297933001785398) (lf 135252212596902) (lf 135252212596902)) (lf 7181475939) (lf 3457381)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (node (lf 14564237449) (lf 8486484170782192386124) (lf 14564237449) (lf 14564237449)) (lf 131407546245323) (lf 1053928081825431563)) (node (node (lf 15944730714125) (lf 128657491050586) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728595) (lf 9150666047623862812768) (lf 1728595) (lf 1728595)) (lf 2007219) (lf 1053954470104891403)) (node (node (lf 129205167038635) (lf 8634103141776224976940) (lf 129205167038635) (lf 129205167038635)) (node (lf 16711950553) (lf 7453250302382673575962) (lf 16711950553) (lf 16711950553)) (lf 3326221) (lf 8043591147639215128600))) (node (node (node (lf 13221568645) (lf 8412535038512355262492) (lf 13221568645) (lf 13221568645)) (node (lf 102816283967642) (lf 8412679167994082541622) (lf 102816283967642) (lf 102816283967642)) (lf 57731139264581) (lf 3506545)) (node (node (lf 117108257235077) (lf 102266795671606) (lf 117108257235077) (lf 117108257235077)) (node (lf 129207314768067) (lf 8412679184486756958292) (lf 129207314768067) (lf 129207314768067)) (lf 7584194605) (lf 15033491552)) (node (node (lf 14966579355) (lf 136355146301546) (lf 14966579355) (lf 14966579355)) (node (lf 1744981) (lf 909811795379175450) (lf 1744981) (lf 1744981)) (lf 2023543) (lf 1117010363385823243)) (node (node (lf 15906218155) (lf 8633895980591412068404) (lf 15906218155) (lf 15906218155)) (node (lf 999920078253801626) (lf 8560262121186212380714) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277113) (lf 7822257240352062128152))) (node (node (node (lf 1188959098322862084) (lf 8855355975473992138780) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 14161600707) (lf 8634103147273783115830) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 3391869)) (node (node (lf 6715326495144419672198) (lf 125356808634426) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 114912724082885) (lf 8634103163766457532500) (lf 114912724082885) (lf 114912724082885)) (lf 62129856929895) (lf 963864884028997643)) (node (node (lf 12013854883) (lf 8264961094718503436332) (lf 12013854883) (lf 12013854883)) (node (lf 52232641372183) (lf 6272586616372495335436) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871) (lf 1117021359509012586)) (node (node (lf 1974445) (lf 8486457135990288580660) (lf 1974445) (lf 1974445)) (lf 14832853197) (lf 3391821) (lf 8634040080386325397528))) (node (node (node (lf 1433735) (lf 8855446047466539712540) (lf 1433735) (lf 1433735)) (node (lf 15369609413) (lf 9150548933142830039098) (lf 15369609413) (lf 15369609413)) (lf 66528037642343) (lf 981868290710913048)) (node (node (lf 972861642219094152) (lf 123159530176596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14966989007) (lf 8855473100950141190230) (lf 14966989007) (lf 14966989007)) (lf 16175177961) (lf 1026919677798285323)) (node (node (lf 8412526040113556504708) (lf 8855355984270085161004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66526963769431) (lf 7231871356900223533078) (lf 66526963769431) (lf 66526963769431)) (lf 1941725) (lf 119856968712216)) (node (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (lf 122610245099679) (lf 3359067) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 7822230220953321111580) (lf 1335443) (lf 1335443)) (node (lf 1107986125593821334) (lf 8633995060882726027318) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7181459523) (lf 3309929)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (node (lf 972891882010476680) (lf 8634085144969901506636) (lf 972891882010476680) (lf 972891882010476680)) (lf 131407411765419) (lf 11543085067)) (node (node (lf 85837127663780156267462668) (lf 126458870415456) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6107586627) (lf 9150666049822886068324) (lf 6107586627) (lf 6107586627)) (lf 1859795) (lf 981901273039798283)) (node (node (lf 1053937981860438178) (lf 8855473077860397006892) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1794139) (lf 8560181053094384680996) (lf 1794139) (lf 1794139)) (lf 3473693) (lf 8855247886883911794712))) (node (node (node (lf 11074183301) (lf 8412553052910864777244) (lf 11074183301) (lf 11074183301)) (node (lf 4094074925) (lf 9150548930943806783542) (lf 4094074925) (lf 4094074925)) (lf 107598678076773038304280644) (lf 3473779)) (node (node (lf 117110136348821) (lf 119858981978166) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053962173263995074) (lf 9150548947436481200212) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16175177963) (lf 15436144742)) (node (node (lf 1843359) (lf 7527082324569524437036) (lf 1843359) (lf 1843359)) (node (lf 102762974726248130400632900) (lf 6124994647185017716744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986798679) (lf 1080983764853276683)) (node (node (lf 1062944631225090188) (lf 8043618184630142189620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510321755) (lf 8781560015069509140550) (lf 6510321755) (lf 6510321755)) (lf 3506491) (lf 9150503878454858579992))) (node (node (node (lf 352267) (lf 8412670146501176623132) (lf 352267) (lf 352267)) (node (lf 1613893) (lf 8855491097756464660534) (lf 1613893) (lf 1613893)) (lf 131407277777063) (lf 3506557)) (node (node (lf 7896026205551422750854) (lf 136351925076026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 130305886871749) (lf 8855491114249139077204) (lf 130305886871749) (lf 130305886871749)) (lf 16175194319) (lf 1053936877918584843)) (node (node (lf 1351717) (lf 9150404810258172526636) (lf 1351717) (lf 1351717)) (node (lf 122610110881943) (lf 6272631652368769122316) (lf 122610110881943) (lf 122610110881943)) (lf 13872496543863466164312) (lf 6641530511643681980440)) (node (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (lf 15101304989) (lf 3539277) (lf 8412724187497681911832))) (node (node (node (lf 1695919) (lf 9150611967044938924060) (lf 1695919) (lf 1695919)) (node (lf 117111747289221) (lf 9150593969139103825978) (lf 117111747289221) (lf 117111747289221)) (lf 15638257893) (lf 1053925884748972056)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (node (lf 16040714443) (lf 8412724223781565628506) (lf 16040714443) (lf 16040714443)) (lf 958547) (lf 1116991671687872523)) (node (node (lf 88859811120685952352403462) (lf 8412670155297269645356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287332377) (lf 8560036930209727168534) (lf 53332287332377) (lf 53332287332377)) (lf 2015470) (lf 128653061865496)) (node (node (lf 33538661720085) (lf 9150620987438333214772) (lf 33538661720085) (lf 33538661720085)) (lf 14967038111) (lf 3490139) (lf 125354795368476)))) (node (node (node (node (lf 1089541) (lf 8855247889082935050268) (lf 1089541) (lf 1089541)) (node (lf 8120606745) (lf 8043735279319965663286) (lf 8120606745) (lf 8120606745)) (lf 15369789635) (lf 3457387)) (node (node (lf 83417800140907063963435012) (lf 117659824472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1044953874766004360) (lf 8855464088253328293964) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 1071985919098699946) (lf 12214919222)) (node (node (lf 10537312397) (lf 126459138850916) (lf 10537312397) (lf 10537312397)) (node (lf 14295916739) (lf 675614719150833672) (lf 14295916739) (lf 14295916739)) (lf 991349) (lf 1053958868151468043)) (node (node (lf 33538124898341) (lf 6863008549512073887796) (lf 33538124898341) (lf 33538124898341)) (node (lf 104576584816600607743361050) (lf 999890383050096678) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260711) (lf 7896026202248525037592))) (node (node (node (lf 73735) (lf 9150422815860589019164) (lf 73735) (lf 73735)) (node (lf 4765294659) (lf 8634058111277509328950) (lf 4765294659) (lf 4765294659)) (lf 9003074085041039229124) (lf 3408249)) (node (node (lf 7822230220957885309074) (lf 128655075131446) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 44535388921869) (lf 8634058127770183745620) (lf 44535388921869) (lf 44535388921869)) (lf 16175177957) (lf 16107044875)) (node (node (lf 123155906789528) (lf 8633886968994110799916) (lf 123155906789528) (lf 123155906789528)) (node (lf 117112149942421) (lf 6272559594774731063308) (lf 117112149942421) (lf 117112149942421)) (lf 16712130791) (lf 1117015861950873696)) (node (node (lf 1433771) (lf 7822338320538517733428) (lf 1433771) (lf 1433771)) (node (lf 6510321749) (lf 8560289168072744091736) (lf 6510321749) (lf 6510321749)) (lf 3547567) (lf 8412670144302153367576))) (node (node (node (lf 81000833945388945089052676) (lf 9150539909450900865052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11953868503918561476612) (lf 7896161328929044070458) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9076870068535266394278) (lf 702645106632753163)) (node (node (lf 5972893719) (lf 123158993305676) (lf 5972893719) (lf 5972893719)) (node (lf 8117504253868195217548) (lf 8412697199984778100822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911055) (lf 819754091852234763)) (node (node (lf 125906229436579) (lf 8486340038001930223660) (lf 125906229436579) (lf 125906229436579)) (node (lf 9076798002144061571222) (lf 6124994653782087483412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007723) (lf 8633778871607937433624)) (node (node (lf 12550840499) (lf 8265123228703135580212) (lf 12550840499) (lf 12550840499)) (lf 8265136760400524181660) (lf 3424597) (lf 9150620972045170425880))) (node (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 13893165251) (lf 9150666026733141884986) (lf 13893165251) (lf 13893165251)) (lf 16712016101) (lf 10470088732)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (lf 974899) (lf 1008906378532012043)) (node (node (lf 1035927981531652230) (lf 8265105209906579554348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311441764505) (lf 7453367393773962166294) (lf 119311441764505) (lf 119311441764505)) (lf 3162371) (lf 7822194189957278826520)) (node (node (lf 1098977826827436180) (lf 7527109351664846848054) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1585320401457348688) (lf 3408225) (lf 136349911810076))))) (node (node (node (node (node (lf 1106053) (lf 8412490002516081475612) (lf 1106053) (lf 1106053)) (node (lf 3691307031) (lf 8633913996089433210934) (lf 3691307031) (lf 3691307031)) (lf 1013431976714764496) (lf 3375461)) (node (node (lf 12013723795) (lf 119858310889516) (lf 12013723795) (lf 12013723795)) (node (lf 13356277897) (lf 9150539935839179931724) (lf 13356277897) (lf 13356277897)) (lf 109412288176133265261609002) (lf 954848888546885643)) (node (node (lf 981886983818403986) (lf 123159932829786) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16174948557) (lf 9150612004428334268512) (lf 16174948557) (lf 16174948557)) (lf 2023669) (lf 1116994970222805003)) (node (node (lf 129204361732267) (lf 9150566939844758159404) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711885013) (lf 8781695096670051434518) (lf 16711885013) (lf 16711885013)) (lf 3514795) (lf 7527082313574408159256))) (node (node (node (lf 9463472261) (lf 7896026204447548293148) (lf 9463472261) (lf 9463472261)) (node (lf 12550815914) (lf 9150539923744552026166) (lf 12550815914) (lf 12550815914)) (lf 15772442787) (lf 3441009)) (node (node (lf 99516339658901) (lf 128654940913716) (lf 99516339658901) (lf 99516339658901)) (node (lf 129206509478091) (lf 9150639015030982262860) (lf 129206509478091) (lf 129206509478091)) (lf 7315742765) (lf 14228185172)) (node (node (lf 1302683) (lf 131956831289446) (lf 1302683) (lf 1302683)) (node (lf 14698569923) (lf 747680009770287126) (lf 14698569923) (lf 14698569923)) (lf 2007269) (lf 1008923973335646294)) (node (node (lf 11068532865973856010252) (lf 8264961099116549947444) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 122610245001371) (lf 8560262118987189125158) (lf 122610245001371) (lf 122610245001371)) (lf 3522861) (lf 8633895965198249279512))) (node (node (node (lf 1237127) (lf 8412634117704157593628) (lf 1237127) (lf 1237127)) (node (lf 14161584323) (lf 8855446061760190873654) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 3187075)) (node (node (lf 47832446984211) (lf 117660227125306) (lf 47832446984211) (lf 47832446984211)) (node (lf 100344827939109294114947140) (lf 8634085149367948017748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906480301) (lf 837764092583575563)) (node (node (lf 12013838499) (lf 7822239236948668891180) (lf 12013838499) (lf 12013838499)) (node (lf 9003002018649834291348) (lf 7674521151578461880332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023607) (lf 1117018060974129252)) (node (node (lf 16040452263) (lf 8043735278220454035508) (lf 16040452263) (lf 16040452263)) (lf 6241755165) (lf 3195211) (lf 8265105198911463276568))) (node (node (node (lf 112161730035853) (lf 8412724189696705167388) (lf 112161730035853) (lf 112161730035853)) (node (lf 117111747289283) (lf 9150539925943575281722) (lf 117111747289283) (lf 117111747289283)) (lf 1908841) (lf 918817891967762443)) (node (node (lf 14563877015) (lf 136353133035596) (lf 14563877015) (lf 14563877015)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (lf 1657386792662171752) (lf 963869282075574283)) (node (node (lf 1026919682631049378) (lf 8265060173910305767468) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 53332287348821) (lf 6125057705276382412822) (lf 53332287348821) (lf 53332287348821)) (lf 761917) (lf 112160387203096)) (node (node (lf 12282388627) (lf 8412724202890844700724) (lf 12282388627) (lf 12282388627)) (lf 15101321423) (lf 3408215) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 9150359765465805717532) (lf 1204359) (lf 1204359)) (node (lf 135252212596886) (lf 8043699250522946633782) (lf 135252212596886) (lf 135252212596886)) (lf 7181492323) (lf 3506533)) (node (node (lf 46730922074131) (lf 128654404042796) (lf 46730922074131) (lf 46730922074131)) (node (lf 15637979273) (lf 8855419052257054507084) (lf 15637979273) (lf 15637979273)) (lf 131407546245291) (lf 1080949679992307723)) (node (node (lf 33537051025429) (lf 131956025983066) (lf 33537051025429) (lf 33537051025429)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (lf 2023651) (lf 1080976068271767563)) (node (node (lf 129205167055019) (lf 8855464070661142249516) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101272217) (lf 6272640672762163413028) (lf 15101272217) (lf 15101272217)) (lf 3277077) (lf 8264952076524132401176))) (node (node (node (lf 10000375941) (lf 9150404801462079504412) (lf 10000375941) (lf 10000375941)) (node (lf 4094124085) (lf 8486466144289054965814) (lf 4094124085) (lf 4094124085)) (lf 59930162520133) (lf 3359091)) (node (node (lf 117110136316053) (lf 112162400469046) (lf 117110136316053) (lf 117110136316053)) (node (lf 981897982156300482) (lf 8486466160781729382484) (lf 981897982156300482) (lf 981897982156300482)) (lf 7315693645) (lf 15033171979)) (node (node (lf 14966579351) (lf 136355548954736) (lf 14966579351) (lf 14966579351)) (node (lf 51132995625029) (lf 909817292937314340) (lf 51132995625029) (lf 51132995625029)) (lf 8121147495) (lf 1008926169741606923)) (node (node (lf 95119232770189) (lf 8855256909476329340980) (lf 95119232770189) (lf 95119232770189)) (node (lf 990912328639266970) (lf 1044953867785797694) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035) (lf 8043618169236979400728))) (node (node (node (lf 83572078723204) (lf 7896161312436369653788) (lf 83572078723204) (lf 83572078723204)) (node (lf 15235342531) (lf 8855464076158700388406) (lf 15235342531) (lf 15235342531)) (lf 61029808136231) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 126456320278586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 121510062301387) (lf 9150611997831264501844) (lf 121510062301387) (lf 121510062301387)) (lf 132507192090855) (lf 981879282806915083)) (node (node (lf 15235080355) (lf 8486322023603420708908) (lf 15235080355) (lf 15235080355)) (node (lf 103367511432038939215151126) (lf 7305604284502109274124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929) (lf 1117021358502264843)) (node (node (lf 16107552940) (lf 8634031088580233429044) (lf 16107552940) (lf 16107552940)) (lf 14832853149) (lf 3440973) (lf 9150548914451132366872))) (node (node (node (lf 1695879) (lf 9150593952646429409308) (lf 1695879) (lf 1695879)) (node (lf 15369674949) (lf 8412697184591615311930) (lf 15369674949) (lf 15369674949)) (lf 66528037642341) (lf 981868287690473483)) (node (node (lf 1269787) (lf 125358553464916) (lf 1269787) (lf 1269787)) (node (lf 16040730831) (lf 9150621006130030886998) (lf 16040730831) (lf 16040730831)) (lf 1085498367919587536) (lf 1053941277911760948)) (node (node (lf 1026919682631049348) (lf 9150503889449974857772) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 53332287348761) (lf 7305658333195195957270) (lf 53332287348761) (lf 53332287348761)) (lf 16376496348) (lf 123155503644696)) (node (node (lf 3557187605) (lf 9150593965840568942644) (lf 3557187605) (lf 3557187605)) (lf 14967070927) (lf 3391835) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 8043591149838238384156) (lf 1597587) (lf 1597587)) (node (lf 3691421721) (lf 8855355989767643299894) (lf 3691421721) (lf 3691421721)) (lf 7181459491) (lf 3359083)) (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1044949476048404616) (lf 8855446073854818779212) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1071986469458690250) (lf 12080021511)) (node (node (lf 10537361557) (lf 128657893703776) (lf 10537361557) (lf 10537361557)) (node (lf 6107586579) (lf 8855491124144743727206) (lf 6107586579) (lf 6107586579)) (lf 1859763) (lf 1008922873824018516)) (node (node (lf 1053944579064430763) (lf 8855491092258906521644) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 104576584825608357357961290) (lf 8560262117887677497380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490077) (lf 9150395792063801491480))) (node (node (node (lf 13221666949) (lf 8486340029205837201436) (lf 13221666949) (lf 13221666949)) (node (lf 4094074909) (lf 8265123229802647207990) (lf 4094074909) (lf 4094074909)) (lf 107598678076773038304280612) (lf 3506547)) (node (node (lf 117110136283269) (lf 123157516910646) (lf 117110136283269) (lf 117110136283269)) (node (lf 1053962173398212802) (lf 8265123246295321624660) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906726117) (lf 15435874315)) (node (node (lf 1286297) (lf 7822230229749414133804) (lf 1286297) (lf 1286297)) (node (lf 102762974726248130400632852) (lf 8559964864919107715080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798647) (lf 1117012563415990362)) (node (node (lf 3154468903) (lf 8264979113515059462196) (lf 3154468903) (lf 3154468903)) (node (lf 6241869909) (lf 8560262136579375169606) (lf 6241869909) (lf 6241869909)) (lf 3522875) (lf 7896161310237346398232))) (node (node (node (lf 614411) (lf 8486457122796149047324) (lf 614411) (lf 614411)) (node (lf 55531042021443) (lf 9150639002936354357302) (lf 55531042021443) (lf 55531042021443)) (lf 131407143526567) (lf 3539325)) (node (node (lf 1253401) (lf 116561923440716) (lf 1253401) (lf 1253401)) (node (lf 112713566560397) (lf 9150639019429028773972) (lf 112713566560397) (lf 112713566560397)) (lf 16040943847) (lf 1080958476085461003)) (node (node (lf 55528357404707) (lf 7822257251347178405932) (lf 55528357404707) (lf 55528357404707)) (node (lf 122609976631447) (lf 7453223273088327909388) (lf 122609976631447) (lf 122609976631447)) (lf 1121531563521933528) (lf 6715317487938654404632)) (node (node (lf 3959873587) (lf 8412679166894570913844) (lf 3959873587) (lf 3959873587)) (lf 14832804045) (lf 3342673) (lf 9150593950447406153752))) (node (node (node (lf 113261375897734) (lf 9150638988642703196188) (lf 113261375897734) (lf 113261375897734)) (node (lf 125908377182341) (lf 9150611983537613340730) (lf 125908377182341) (lf 125908377182341)) (lf 16175145191) (lf 1053925882802143243)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (node (lf 14966972615) (lf 8634085152666482901082) (lf 14966972615) (lf 14966972615)) (lf 1007735) (lf 954863185621057590)) (node (node (lf 819750800901554310) (lf 8634031084182186917932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 66526426865689) (lf 936831191234363414) (lf 66526426865689) (lf 66526426865689)) (lf 2015454) (lf 131951596797976)) (node (node (lf 93091568025196665124454420) (lf 8855491096656953032756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8265145767599913156766) (lf 3539291) (lf 126454307012636)))) (node (node (node (node (lf 4630585349) (lf 9150395794262824747036) (lf 4630585349) (lf 4630585349)) (node (lf 171527438237720) (lf 8265096208204882935862) (lf 171527438237720) (lf 171527438237720)) (lf 15369789603) (lf 3506539)) (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 12214255627)) (node (node (lf 14832345237) (lf 128658162139236) (lf 14832345237) (lf 14832345237)) (node (lf 14295916691) (lf 765688910721662988) (lf 14295916691) (lf 14295916691)) (lf 958565) (lf 1080980466318344203)) (node (node (lf 33538124898317) (lf 7527091336166825705524) (lf 33538124898317) (lf 33538124898317)) (node (lf 122610379350219) (lf 1044926379994890278) (lf 122610379350219) (lf 122610379350219)) (lf 3375405) (lf 8043600154838469885976))) (node (node (node (lf 188423) (lf 7822338307344378200092) (lf 188423) (lf 188423)) (node (lf 6644342851) (lf 8855419040162426601526) (lf 6644342851) (lf 6644342851)) (lf 9003074085041039229092) (lf 3424633)) (node (node (lf 7822230220957683957892) (lf 131953610063926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 59928551710789) (lf 8855419056655101018196) (lf 59928551710789) (lf 59928551710789)) (lf 16175177933) (lf 16644104312)) (node (node (lf 2617548835) (lf 8855247897879028072492) (lf 2617548835) (lf 2617548835)) (node (lf 9003002018649834406084) (lf 7453151215494289850380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130775) (lf 1117015860944044043)) (node (node (lf 1433767) (lf 8265060178308352278580) (lf 1433767) (lf 1433767)) (node (lf 6510321741) (lf 8781695132953935151192) (lf 6510321741) (lf 6510321741)) (lf 3178821) (lf 8486457120597125791768))) (node (node (node (lf 112711552966797) (lf 8043744272225569259548) (lf 112711552966797) (lf 112711552966797)) (node (lf 11953940561512599404548) (lf 8265096210403906191418) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 8781695141208057757862) (lf 10201653272)) (node (node (lf 1677893641) (lf 125358016593996) (lf 1677893641) (lf 1677893641)) (node (lf 8707800064226900869260) (lf 9150566962934502342742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911023) (lf 918833285130780683)) (node (node (lf 99517413499013) (lf 8633913990591875072044) (lf 99517413499013) (lf 99517413499013)) (node (lf 9076770979996205891734) (lf 8560262109091584475156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007707) (lf 94568200896536)) (node (node (lf 12148170915) (lf 8412697181293080428596) (lf 12148170915) (lf 12148170915)) (lf 1826911) (lf 3473749) (lf 9150638986443679940632))) (node (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (node (lf 15503777987) (lf 8043735291414593568844) (lf 15503777987) (lf 15503777987)) (lf 16712081641) (lf 774704900767711243)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (node (lf 62128917192781) (lf 9150621008329054142554) (lf 62128917192781) (lf 62128917192781)) (lf 1007715) (lf 1008908577555300363)) (node (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 15101272279) (lf 7674728322658879438870) (lf 15101272279) (lf 15101272279)) (lf 3260675) (lf 7895981166252251250712)) (node (node (lf 134152566636692) (lf 7822257256844736544822) (lf 134152566636692) (lf 134152566636692)) (lf 1585320401323098192) (lf 3440993) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 1204357) (lf 8486276978811053899804) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 8855274924974350483510) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 3391845)) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 14564335813) (lf 9150548943038434689100) (lf 14564335813) (lf 14564335813)) (lf 109412288176133265261412394) (lf 1008892084880637963)) (node (node (lf 981886983952621714) (lf 125358956118106) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16175079633) (lf 9150621011627589025888) (lf 16175079633) (lf 16175079633)) (lf 2007267) (lf 981896878013235276)) (node (node (lf 102815948431523) (lf 8634085127377715462188) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564368537) (lf 6272631660065350516762) (lf 14564368537) (lf 14564368537)) (lf 3178761) (lf 7822230218754297856024))) (node (node (node (lf 10000343173) (lf 8043600157037493141532) (lf 10000343173) (lf 10000343173)) (node (lf 12550815898) (lf 8043744286519220420662) (lf 12550815898) (lf 12550815898)) (lf 1876069) (lf 3457393)) (node (node (lf 117108525703317) (lf 131953475846196) (lf 117108525703317) (lf 117108525703317)) (node (lf 129207314784459) (lf 9150666036628746534988) (lf 129207314784459) (lf 129207314784459)) (lf 7584194661) (lf 14362402902)) (node (node (lf 1826975) (lf 136354877866086) (lf 1826975) (lf 1826975)) (node (lf 14698569875) (lf 972859990736568342) (lf 14698569875) (lf 14698569875)) (lf 2007253) (lf 1008923970718318603)) (node (node (lf 11611234469) (lf 8412535051706494795828) (lf 11611234469) (lf 11611234469)) (node (lf 999920078253867210) (lf 8781695105466144456742) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424565) (lf 8855256894083166552088))) (node (node (node (lf 1368199) (lf 8486421093999130017820) (lf 1368199) (lf 1368199)) (node (lf 15235326147) (lf 9150593966940080570422) (lf 15235326147) (lf 15235326147)) (lf 61029942616135) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 119859250413626) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100344827939109294114947084) (lf 8855446078252865290324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8855504637150434525356) (lf 918828887084204043)) (node (node (lf 15235063971) (lf 7896026213243641315372) (lf 15235063971) (lf 15235063971)) (node (lf 1761367) (lf 8559964867118130970636) (lf 1761367) (lf 1761367)) (lf 16577781975) (lf 1117018059967332363)) (node (node (lf 1433773) (lf 8265096207105371308084) (lf 1433773) (lf 1433773)) (lf 15101305051) (lf 3342667) (lf 8412679151501408124952))) (node (node (node (lf 918828892453707908) (lf 8486511165991677591580) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125908377182403) (lf 8043744288718243676218) (lf 125908377182403) (lf 125908377182403)) (lf 62129454243941) (lf 954846689523597323)) (node (node (lf 10268876937) (lf 117661971955796) (lf 10268876937) (lf 10268876937)) (node (lf 14027448523) (lf 8634103164865969160278) (lf 14027448523) (lf 14027448523)) (lf 1657386792527921232) (lf 981883683873701940)) (node (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526426882133) (lf 7305649325995941199894) (lf 66526426882133) (lf 66526426882133)) (lf 14020074998952721350716) (lf 116558433779736)) (node (node (lf 12550824099) (lf 8486511179185817124916) (lf 12550824099) (lf 12550824099)) (lf 15101321375) (lf 3424599) (lf 102265050841116)))) (node (node (node (node (lf 1335431) (lf 6715425576528734748700) (lf 1335431) (lf 1335431)) (node (lf 1107986125593821334) (lf 8265060179407863906358) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6913024067) (lf 3539301)) (node (node (lf 46731190509587) (lf 131952938975276) (lf 46731190509587) (lf 46731190509587)) (node (lf 15638143185) (lf 9150566957436944203852) (lf 15638143185) (lf 15638143185)) (lf 130307900137643) (lf 1116978477548142603)) (node (node (lf 10478164980977407000588) (lf 136354072559706) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6107603027) (lf 8855491123045232099428) (lf 6107603027) (lf 6107603027)) (lf 2023635) (lf 1117004865827602443)) (node (node (lf 129205167022243) (lf 9150611975841031946284) (lf 129205167022243) (lf 129205167022243)) (node (lf 16711884953) (lf 765702100767555620) (lf 16711884953) (lf 16711884953)) (lf 3277079) (lf 8412526029114077249560))) (node (node (node (lf 11074117765) (lf 7822257242551085383708) (lf 11074117765) (lf 11074117765)) (node (lf 4094124077) (lf 8634040096878999814198) (lf 4094124077) (lf 4094124077)) (lf 59930430971973) (lf 3391859)) (node (node (lf 99516339626117) (lf 116560447045686) (lf 99516339626117) (lf 99516339626117)) (node (lf 1053955576194228418) (lf 8634040113371674230868) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7315693613) (lf 15301927012)) (node (node (lf 1302685) (lf 6715425585324827770924) (lf 1302685) (lf 1302685)) (node (lf 46734814781461) (lf 1044949471014486096) (lf 46734814781461) (lf 46734814781461)) (lf 8121147479) (lf 1026940568519524363)) (node (node (lf 11611185293) (lf 9150404814656219037748) (lf 11611185293) (lf 11611185293)) (node (lf 999919527894007962) (lf 1071984262045827134) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440955) (lf 8412553050711841521688))) (node (node (node (lf 106507) (lf 8043735265026314502172) (lf 106507) (lf 106507)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798918) (lf 3441021)) (node (node (lf 7896026202252887867526) (lf 128655343566906) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 130306155323595) (lf 8855473099850629562452) (lf 130306155323595) (lf 130306155323595)) (lf 16175194347) (lf 1008900880973791243)) (node (node (lf 12013887651) (lf 8633895976193365557292) (lf 12013887651) (lf 12013887651)) (node (lf 119311441748119) (lf 7453178237092054122508) (lf 119311441748119) (lf 119311441748119)) (lf 8121147481) (lf 1117024657037197323)) (node (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (lf 15101305045) (lf 3457357) (lf 8412697165899917639704))) (node (node (node (lf 1433759) (lf 8634103132980131954716) (lf 1433759) (lf 1433759)) (node (lf 14295801989) (lf 8634058113476532584506) (lf 14295801989) (lf 14295801989)) (lf 1621357445551800420) (lf 1008889885857349643)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (node (lf 13893198023) (lf 9150639020528540401750) (lf 13893198023) (lf 13893198023)) (lf 974965) (lf 1116991671687872519)) (node (node (lf 56628540137507) (lf 7896161321232462676012) (lf 56628540137507) (lf 56628540137507)) (node (lf 66526426882073) (lf 7674593214670058078230) (lf 66526426882073) (lf 66526426882073)) (lf 16577847519) (lf 125354526933016)) (node (node (lf 4094074901) (lf 8634103146174271488052) (lf 4094074901) (lf 4094074901)) (lf 14967070879) (lf 3440987) (lf 119857237147676)))) (node (node (node (node (lf 1597603) (lf 8264952078723155656732) (lf 1597603) (lf 1597603)) (node (lf 8120623157) (lf 9150503894947532996662) (lf 8120623157) (lf 8120623157)) (lf 15504023779) (lf 3391851)) (node (node (lf 46731190509573) (lf 112162266251316) (lf 46731190509573) (lf 46731190509573)) (node (lf 1044953874094915720) (lf 9150593979034708475980) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1071986469458690218) (lf 12080701492)) (node (node (lf 10537361549) (lf 131956428636256) (lf 10537361549) (lf 10537361549)) (node (lf 14430150867) (lf 9150639029324633423974) (lf 14430150867) (lf 14430150867)) (lf 1728691) (lf 1008922871206674443)) (node (node (lf 1053944578930204834) (lf 9150638997438796218412) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 104576584825608357357961242) (lf 8781695104366632828964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522845) (lf 7527091320773662916632))) (node (node (node (lf 13221798021) (lf 8633913981795782049820) (lf 13221798021) (lf 13221798021)) (node (lf 4094009373) (lf 8412697182392592056374) (lf 4094009373) (lf 4094009373)) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 6641530511650192507012) (lf 125356540198966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1679437) (lf 8412697198885266473044) (lf 1679437) (lf 1679437)) (lf 15906726093) (lf 15704342539)) (node (node (lf 1843357) (lf 8043591158634331406380) (lf 1843357) (lf 1843357)) (node (lf 102762974726246480931749908) (lf 8191102041038283653128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986667575) (lf 1026943867054456843)) (node (node (lf 4228243499) (lf 8633913994989921583156) (lf 4228243499) (lf 4228243499)) (node (lf 6241869901) (lf 8560262138778398425162) (lf 6241869901) (lf 6241869901)) (lf 3244351) (lf 8043735262827291246616))) (node (node (node (lf 1155085) (lf 8634031075386093895708) (lf 1155085) (lf 1155085)) (node (lf 55531042086981) (lf 9150666024534118629430) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941351) (lf 3383707)) (node (node (lf 1677910037) (lf 117661435084876) (lf 1677910037) (lf 1677910037)) (node (lf 130306155323533) (lf 9150666041026793046100) (lf 130306155323533) (lf 130306155323533)) (lf 16040943823) (lf 1116987274648551468)) (node (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 9076798002144061571270) (lf 7969732107153134878732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905708437736) (lf 6862891440528599253016)) (node (node (lf 3691405347) (lf 8634040095779488186420) (lf 3691405347) (lf 3691405347)) (lf 14832803997) (lf 3375445) (lf 8634103130781108699160))) (node (node (node (lf 5435957257) (lf 9150666010240467468316) (lf 5435957257) (lf 5435957257)) (node (lf 8412670172895966150788) (lf 9150620990736868098106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712016103) (lf 1080947480969019403)) (node (node (lf 120407060603027) (lf 119861129461846) (lf 120407060603027) (lf 120407060603027)) (node (lf 16040714439) (lf 9150593986731289870426) (lf 16040714439) (lf 16040714439)) (lf 974947) (lf 981884783385329718)) (node (node (lf 1035923583015338118) (lf 8855392013067104190508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526963769369) (lf 999881586957074454) (lf 66526963769369) (lf 66526963769369)) (lf 1949918) (lf 136349643374616)) (node (node (lf 134152566751396) (lf 9150639001836842729524) (lf 134152566751396) (lf 134152566751396)) (lf 12986944728738600517712) (lf 3318163) (lf 128653330300956)))) (node (node (node (node (lf 4630618117) (lf 6863008536317934354460) (lf 4630618117) (lf 4630618117)) (node (lf 33539064422427) (lf 8412670160794827784246) (lf 33539064422427) (lf 33539064422427)) (lf 15772475619) (lf 3539307)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (node (lf 58829979623499) (lf 8634112166567665778764) (lf 58829979623499) (lf 58829979623499)) (lf 7584194667) (lf 12483354682)) (node (node (lf 14832345229) (lf 131956697071716) (lf 14832345229) (lf 14832345229)) (node (lf 14698602707) (lf 909804098797781004) (lf 14698602707) (lf 14698602707)) (lf 958549) (lf 1117009263874179079)) (node (node (lf 11068532865973856059428) (lf 7822239241346715402292) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 122610379350171) (lf 7453376409769309945894) (lf 122610379350171) (lf 122610379350171)) (lf 3440941) (lf 8264961083723387158552))) (node (node (node (lf 319495) (lf 7896125283639350624284) (lf 319495) (lf 319495)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (lf 9003056068993060733092) (lf 3449251)) (node (node (lf 7822230220957885309060) (lf 136351656640566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 42336231399437) (lf 9150566961834990714964) (lf 42336231399437) (lf 42336231399437)) (lf 16175177901) (lf 16643981323)) (node (node (lf 2886000675) (lf 9150395803058917769260) (lf 2886000675) (lf 2886000675)) (node (lf 9003002018649834406036) (lf 6124994649384040972300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130743) (lf 1053967664244621323)) (node (node (lf 1958063) (lf 8633995059783214399540) (lf 1958063) (lf 1958063)) (lf 6510321693) (lf 3227973) (lf 8634031073187070640152))) (node (node (node (lf 94568470126724) (lf 8265123215508996046876) (lf 94568470126724) (lf 94568470126724)) (node (lf 11953940565910645915652) (lf 8412670162993851039802) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9076843046387410583718) (lf 774702701744422923)) (node (node (lf 5972893705) (lf 126457528238156) (lf 5972893705) (lf 5972893705)) (node (lf 8707854107422429315212) (lf 8412724221582542372950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8855513644349823500462) (lf 954862082686615559)) (node (node (lf 125906229502117) (lf 8855274919476792344620) (lf 125906229502117) (lf 125906229502117)) (node (lf 9076798002144061472918) (lf 8560289130689348747284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007675) (lf 98966247473176)) (node (node (lf 12148170899) (lf 8634058110177997701172) (lf 12148170899) (lf 12148170899)) (lf 53332690034775) (lf 3490133) (lf 9150666008041444212760))) (node (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 15503909063) (lf 8265096220299510841420) (lf 15503909063) (lf 15503909063)) (lf 1117024664621465828) (lf 810733698323546123)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12396644407632502292496) (lf 8855491117547673960538) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007699) (lf 1026922976333217803)) (node (node (lf 58826892337187) (lf 8265123224305089069100) (lf 58826892337187) (lf 58826892337187)) (node (lf 16711885015) (lf 7674755344256643710998) (lf 16711885015) (lf 16711885015)) (lf 3293443) (lf 9150359763266782461976)) (node (node (lf 3691405351) (lf 7896044233139708969014) (lf 3691405351) (lf 3691405351)) (lf 15101321437) (lf 3473761) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 1335429) (lf 8633850931400998748188) (lf 1335429) (lf 1335429)) (node (lf 100617260679318) (lf 7822338321638029361206) (lf 100617260679318) (lf 100617260679318)) (lf 6913040483) (lf 3424613)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 15638143173) (lf 8265123241897275113548) (lf 15638143173) (lf 15638143173)) (lf 109412288167125515646877738) (lf 1026906483658555403)) (node (node (lf 1286173) (lf 126458467762266) (lf 1286173) (lf 1286173)) (node (lf 1080987069898670284) (lf 9150639026026098540640) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2007251) (lf 1026932871938015243)) (node (node (lf 129204227498147) (lf 9150593961442522431532) (lf 129204227498147) (lf 129204227498147)) (node (lf 136903762026649) (lf 7453223280784909303834) (lf 136903762026649) (lf 136903762026649)) (lf 3244301) (lf 7896017195049270280216))) (node (node (node (lf 11074084997) (lf 8264961085922410414108) (lf 11074084997) (lf 11074084997)) (node (lf 12550750362) (lf 8265105215404137693238) (lf 12550750362) (lf 12550750362)) (lf 59930430972003) (lf 3482023)) (node (node (lf 99516071190661) (lf 136351522422836) (lf 99516071190661) (lf 99516071190661)) (node (lf 120410416439491) (lf 8265105231896812109908) (lf 120410416439491) (lf 120410416439491)) (lf 7584194637) (lf 14630469643)) (node (node (lf 10671579287) (lf 131957099724906) (lf 10671579287) (lf 10671579287)) (node (lf 8043744303020015894674) (lf 765696607303057434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007221) (lf 1053959967663112203)) (node (node (lf 11611234445) (lf 8486322028001467220020) (lf 11611234445) (lf 11611234445)) (node (lf 999920078253867162) (lf 7969903260431649685546) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522869) (lf 9150404799263056248856))) (node (node (node (lf 1630343) (lf 8633995046589074866204) (lf 1630343) (lf 1630343)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (lf 61029942616103) (lf 3375485)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (node (lf 100344827939107644646129676) (lf 9150593983432754987092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1957999) (lf 954857684640038923)) (node (node (lf 11476983971) (lf 8043600165833586163756) (lf 11476983971) (lf 11476983971)) (node (lf 48934106488855) (lf 6125012663782550487052) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943) (lf 1080992560946429963)) (node (node (lf 1974447) (lf 8412670159695316156468) (lf 1974447) (lf 1974447)) (lf 14832853205) (lf 3375437) (lf 8486466127796380549144))) (node (node (node (lf 1302663) (lf 8634085118581622439964) (lf 1302663) (lf 1302663)) (node (lf 14295867589) (lf 8265105217603160948794) (lf 14295867589) (lf 14295867589)) (lf 66527500755045) (lf 963853888912556043)) (node (node (lf 14563877013) (lf 119860995244116) (lf 14563877013) (lf 14563877013)) (node (lf 14027448519) (lf 9150611998930776129622) (lf 14027448519) (lf 14027448519)) (lf 16175194321) (lf 1008905281637974068)) (node (node (lf 1026919682161262724) (lf 8633995055385167888428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48934106603545) (lf 8560027923010472411158) (lf 48934106603545) (lf 48934106603545)) (lf 2007277) (lf 117657945423896)) (node (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (lf 14967070935) (lf 3490135) (lf 112160655638556)))) (node (node (node (node (lf 1597575) (lf 6862999529118679597084) (lf 1597575) (lf 1597575)) (node (lf 135252212498582) (lf 8412634131997808754742) (lf 135252212498582) (lf 135252212498582)) (lf 6913024035) (lf 3457383)) (node (node (lf 29139004497941) (lf 136350985551916) (lf 29139004497941) (lf 29139004497941)) (node (lf 1044953874766020804) (lf 8412724216084984234060) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 131407411962027) (lf 11543830572)) (node (node (lf 10478164998020038606860) (lf 125359358771296) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 6107619411) (lf 9150639028225121796196) (lf 6107619411) (lf 6107619411)) (lf 2023603) (lf 963886877550231636)) (node (node (lf 837765199746654370) (lf 8634112148975479734316) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9150593986187843240088) (lf 7453250307880231714852) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3440925) (lf 8486313005409049673752))) (node (node (node (lf 13221601413) (lf 8264979100320919928860) (lf 13221601413) (lf 13221601413)) (node (lf 4094124061) (lf 8855401025763917086774) (lf 4094124061) (lf 4094124061)) (lf 57731139018789) (lf 3424627)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (node (lf 1053962173398221003) (lf 8855401042256591503444) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7315497005) (lf 15301640203)) (node (node (lf 1302681) (lf 6862999537914772619308) (lf 1302681) (lf 1302681)) (node (lf 48933972254741) (lf 1044953869060997208) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447) (lf 1053962166686400523)) (node (node (lf 15906218125) (lf 7822257255745224917044) (lf 15906218125) (lf 15906218125)) (node (lf 1810525) (lf 8560199086184591867974) (lf 1810525) (lf 1810525)) (lf 3473723) (lf 9150422813661565763608))) (node (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 8338874188302428700867) (lf 9150620988537844842550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608643239) (lf 3473789)) (node (node (lf 7896026205551489900678) (lf 131953878499386) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 121509793849541) (lf 9150621005030519259220) (lf 121509793849541) (lf 121509793849541)) (lf 16175194343) (lf 1026915279751708683)) (node (node (lf 15235113123) (lf 8855256905078282829868) (lf 15235113123) (lf 15235113123)) (node (lf 122610110881991) (lf 8781343810401557757964) (lf 122610110881991) (lf 122610110881991)) (lf 8121032793) (lf 85772107743256)) (node (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (lf 15101305037) (lf 3490125) (lf 9150566928849641881624))) (node (node (node (lf 1695903) (lf 8855464061865049227292) (lf 1695903) (lf 1695903)) (node (lf 15369543813) (lf 9150566947541339553850) (lf 15369543813) (lf 15369543813)) (lf 132506789404901) (lf 1026904284635267083)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (node (lf 14966972619) (lf 9150666042126304673878) (lf 14966972619) (lf 14966972619)) (lf 958563) (lf 1116991672695062580)) (node (node (lf 10846928735012479320070) (lf 8043735273822407524396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 66526963769429) (lf 8191102048734865047574) (lf 66526963769429) (lf 66526963769429)) (lf 16510730462) (lf 126454038577176)) (node (node (lf 3557072917) (lf 9150611980239078457396) (lf 3557072917) (lf 3557072917)) (lf 14967038159) (lf 3473755) (lf 123155772080156)))) (node (node (node (node (lf 873787397950718084) (lf 8412526031313100505116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8120623129) (lf 7896161326730020814902) (lf 8120623129) (lf 8120623129)) (lf 15772459235) (lf 3441003)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044953874766020744) (lf 8634103159368411021388) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1062978719843958954) (lf 12080021515)) (node (node (lf 14832345243) (lf 136354475212896) (lf 14832345243) (lf 14832345243)) (node (lf 14698586323) (lf 9150666053121420951658) (lf 14698586323) (lf 14698586323)) (lf 1108019663920054450) (lf 1026937269984591883)) (node (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357895706) (lf 936839987327385638) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227943) (lf 7822239225953552613400))) (node (node (node (lf 1105927) (lf 8855274910680699322396) (lf 1105927) (lf 1105927)) (node (lf 1432179319744348190) (lf 8486484158687564480566) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 107598678076773038304034852) (lf 3375481)) (node (node (lf 7822122132367603810436) (lf 126456051843126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 44535388921925) (lf 8486484175180238897236) (lf 44535388921925) (lf 44535388921925)) (lf 15906726061) (lf 16107233392)) (node (node (lf 1843353) (lf 8264952087519248678956) (lf 1843353) (lf 1843353)) (node (lf 102762974726248130400518164) (lf 8560262102494514708488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2040055) (lf 1053965465221333003)) (node (node (lf 4228243495) (lf 9150422829054728552500) (lf 4228243495) (lf 4228243495)) (node (lf 6241869853) (lf 8781695125257353756746) (lf 6241869853) (lf 6241869853)) (lf 3350935) (lf 8265096191712208519192))) (node (node (node (lf 42334217805837) (lf 8855392004271011168284) (lf 42334217805837) (lf 42334217805837)) (node (lf 55531042021381) (lf 9150503897146556252218) (lf 55531042021381) (lf 55531042021381)) (lf 9076870068535266394310) (lf 1105931)) (node (node (lf 1677910025) (lf 119860458373196) (lf 1677910025) (lf 1677910025)) (node (lf 8707854109071898132676) (lf 8265123247394833252438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040943791) (lf 1116987273641295883)) (node (node (lf 99517413499043) (lf 8412553061706957799468) (lf 99517413499043) (lf 99517413499043)) (node (lf 8191327264458147414166) (lf 7969759128750899150860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708437720) (lf 8412417942723020161048)) (node (node (lf 12282405043) (lf 9150548929844295155764) (lf 12282405043) (lf 12282405043)) (lf 14832738461) (lf 3391829) (lf 9150611964845915668504))) (node (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 12027664488512300269574) (lf 9150639005135377612858) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16175145189) (lf 1116976279532273688)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (node (lf 16040845519) (lf 8634103167064992415834) (lf 16040845519) (lf 16040845519)) (lf 974931) (lf 1008906381149601846)) (node (node (lf 1035927981061849222) (lf 9150539918246993887276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564384981) (lf 1044917583901868054) (lf 14564384981) (lf 14564384981)) (lf 16510730462) (lf 6715389545532692463640)) (node (node (lf 134152566751380) (lf 9150666023434607001652) (lf 134152566751380) (lf 134152566751380)) (lf 1585320401457348696) (lf 3375457) (lf 131951865233436)))) (node (node (node (node (lf 4630683653) (lf 7527091322972686172188) (lf 4630683653) (lf 4630683653)) (node (lf 32439015923739) (lf 8634031089679745056822) (lf 32439015923739) (lf 32439015923739)) (lf 15504007363) (lf 3285391)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (node (lf 99739700883462732043010058) (lf 8855473095452583051340) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315742821) (lf 13691314252)) (node (node (lf 990878240020267148) (lf 136354743648356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430134467) (lf 972858891627593748) (lf 14430134467) (lf 14430134467)) (lf 958517) (lf 1117009264881107028)) (node (node (lf 11068532865973856059404) (lf 7896026217641687826484) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 122610245066955) (lf 8560199068592405823526) (lf 122610245066955) (lf 122610245066955)) (lf 3457325) (lf 8412535036313332006936))) (node (node (node (lf 581639) (lf 8043699236229295472668) (lf 581639) (lf 581639)) (node (lf 13356277955) (lf 8412724203990356328502) (lf 13356277955) (lf 13356277955)) (lf 9003074083391570215076) (lf 3473785)) (node (node (lf 1237015) (lf 112162668904506) (lf 1237015) (lf 1237015)) (node (lf 59928820162629) (lf 8412724220483030745172) (lf 59928820162629) (lf 59928820162629)) (lf 15906676941) (lf 810742499986800684)) (node (node (lf 11208532131) (lf 6863008545114027376684) (lf 11208532131) (lf 11208532131)) (node (lf 9002984002601856041108) (lf 7231799293808627335180) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023655) (lf 1080989262411497479)) (node (node (lf 11745452199) (lf 9150503893848021368884) (lf 11745452199) (lf 11745452199)) (lf 6241820749) (lf 3211591) (lf 9150539907251877609496))) (node (node (node (lf 112160656171140) (lf 8412697168098940895260) (lf 112160656171140) (lf 112160656171140)) (node (lf 14295802051) (lf 8634031091878768312378) (lf 14295802051) (lf 14295802051)) (lf 9076870068535266164902) (lf 819738698689216523)) (node (node (lf 84122774184073) (lf 128656551526476) (lf 84122774184073) (lf 84122774184073)) (node (lf 8707854109071898083468) (lf 8634085150467459645526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974385) (lf 954862086109429812)) (node (node (lf 125906229436549) (lf 9150422824656682041388) (lf 125906229436549) (lf 125906229436549)) (node (lf 9076798001593970114710) (lf 8781695095570539806740) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007709) (lf 100065759117336)) (node (node (lf 12550856883) (lf 8855419039062914973748) (lf 12550856883) (lf 12550856883)) (lf 15101321435) (lf 3539285) (lf 94568469331996))) (node (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (node (lf 127008023044291) (lf 8486457149184428113996) (lf 127008023044291) (lf 127008023044291)) (lf 61030076604459) (lf 819740897712504843)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16174948559) (lf 9150639022727563657306) (lf 16174948559) (lf 16174948559)) (lf 811091) (lf 1053944574500093963)) (node (node (lf 58827831877675) (lf 8634058105779951190060) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564384921) (lf 8560226081394077073430) (lf 14564384921) (lf 14564384921)) (lf 3326211) (lf 6715425574329711493144)) (node (node (lf 4228309031) (lf 8043618185729653817398) (lf 4228309031) (lf 4228309031)) (lf 15101321433) (lf 3490145) (lf 6862963500321660567580))))))
set_option maxRecDepth 524288 in
private def p20256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e41fa4c7781ee0e9a63ac04f00a630c418685ed18e717641994c7185f6129c1624c6f815e0d02636c41b0832005a635c5d30c8d31a618b83a498cf140c2b54c658a0e15aa618c3b31861318e05881f898c314842b54c5f812e044262ec5d118b7168c0d04c5988d6154262bc381080531560c48494986f30dc2a84c5383b2088a628c1d10441313e0a08190988f014c0268c46989b014c0288c40989702c40fd4c498c76185a623c2fb058931161ee83ff188717ac2fc83f6988310242414c31861a0e622c8c04f00a601341e1810d058a17342c84c0587920eaa5fbc41d09252f3e093808101f92f261f98bbd8a8215c2062c2010189195603d8123022603f2329c16302ca076c0fb45b5896616d2080c0fd0202021c1d2465187a614942b5464f87aa15aa125c24b0492145a325c4d10add19260eb81f48c870bcc14043e18a820f842b9411d823a15aa31ec4b5092d18be26a856e8c4f12ec2b545a987a615aa03ec0b7017a01f40fa421b86ee0c540a541b3843606ca02cc2c100b1162e5f881648af7162c2bd423f847e0a02173c2e7050116662a0856e843716642d4821a8bcf12d42b542458bce1402121c2450486145a30fc0e5004a2fea2cbc64d0bfe0fd2243c5cf0c99083e01581190b2d081e103850f041d01261888c04807300e402444858ab21212241c559090d12062ac8482886b156424043978ab60e5a1c9c55b072509de28d843482df00f40b7403f807e09da0b8c03d02e1031601d80c4853f014c14f4059809a016230cc2fb177907ce28f81f2866f147419b43358a3a0cd2199c51d06650e662ad8398872b156c1ca46138ab62f22110c55d04410cc628e83308863146c21844338a3610ca2a9c5210aa5181e31e862e8bcb18f42f246018c7a181a2e4c64b0c9116e632585c88af3190c2bc45b38b7216ca2d3c5b90b4d168e2dc85a28b2b16e42ca45ff8c0217fa2f8c6010be1179e30085e68bbb18042ee45cf8c02173a2c9c6010b25184631386188c1f189c30745cd8c4e1732304c6270c1115fe32a857e8ba7195430945b78b6e174a2fac5f50c2116a630f85a88acb194c2b2464d8ca21592324c6490ac9191e32385648c67193c2b246318c9a1592280c6330a0118ae31885008aff18ac28040018afe00022bec57d000115ee2bd80008af315e400041b3807a06ca1ffc55b1861012e020804a869f0ffc1a7443b8a4610ea0fcc52703f105ce022817282ef01140bb4175808a05d20bcc04502f10cf6292833c8193010c06440cf8086033a068c04301a1033602180cc8197010c06544398a4610e2220c523088110f6291843c887f148c21f43438a4a0d0a19fc525067d0cee292833a868314941a041f78a4e07da0fdc52703f5155629085548c6b149c5fb459f8c4e167a2dac417092d165e02f805d179e04e22a9c37d0aa508de2cb86350b6a08da2a9c53b0aa5008e0118bfa987f04941ff81388503011c1404c3d899a15d22e2c5b70b8930ae0138bfa85af0c0c16b45c38252170a322c13f02c9170e17480728b17187c2c541b3836630aa2dfc5bf0c8a170a61dc1b900e530e6159800f00e518b6325862d0a0116f631a85bc98630ec418783dd0729309e0228c26835b06b461847598eb2023c04988548eb31ef404b8758986f159431c864b0c91160e2c185dc984f06ec61345eb8c9617aa31dc63d0c75175e32585d693531e8c10c89a8986b0c345ee4c3385d601ca2d5c6550b552f76280856517ba18aa30ac5010c2a180a618c02d00b930be011805c8b8318d42e04c2d924e05fc4674c2985ca01ca070c1191851012e070804a8b1b163430f85988c2b1954315416b8c9618520b1c163000e05aa615c13d02dd30a6015805c984f04fc0b9462589c616062c08624984b133c2b8414b8a4a099c1e9833a829305240a585168b07160c3204c238a4e075c0fb4c1d8aca0fe460e8648984314f42ab4c1f97e2005a2fdc3f70a3a0c2c2fd85d90665307632585f89837149418a837907aa029419e4c198a760df42abc5210aad18be31785008b1f163c2ecc63d0bb1305e29b8570982b17c430085b0982717542f4c6550bd130461ca85010bda18f431745e18caa1782607c225044e07940c845a58c7a1692606c1c700e5302e0a781c10321302629a836b01820d2a603c1bf03213016186831304b2300e00085bb0c8615e2600c4b507920a9416b4bff8aa20fd45fec63b0c7a17ea0a1c143028208a21a7c2f3069d2fee020804a86bb091c1ae434f869e2fb25fcc2ed048e0aca0fac52703e902d603c80b497ef07640fa4bf580d6005a21bc51b086e2fce2b286070c7a19325f8c143028a145a5f7c2ef05652fb609283f297d7130c2b54be98a4214dc2ab435d85da0aaa1abc35d0a1a0d5a1fec12502720ff42b542c984820b245f3c2e505550c8618f83210a2a141c0fa8be582be056400b4be387ae15aa5f0c3b50ab60a74250839317bf15942f48bdd8caa191a5edc1c103252f660a3818e97af156c250829d09092f5631c86058c9618125e9c5650b3e189c3274bd18a0e2f3e2618bcd879e15aa5e5c55b076a0a741cc4bc987620e525e3c08701fd2f16288850d08ba115c0e1817295c32f14562836515c12f161b4836f155d2f0e18c831b002d2f062518926977f0ec42ad83dd061e0e4a5dec4a707760b0a2a8c5190aa1) (ReplayFast.packedGroup 6 0x1cac38a870b81ee1c3a33fc56908060e2467b8135026e1a3433f82170cb11a9e027805307b60e5c35346ab8a1e0892353c6ab07be1a9a350c49b009e014c02884ff08161024359853f0ae215cc26384850c36173c2f88c4707321a8439a4709893618740cf851f00a601443848c4d090a33cc24184c70d6613fc67f870b07b615643198be10b9a1cb462383df0e691c2e67f83db0ab2126c260863317c217343658c4707be1b32384c49b0ab21c1e28f8c6a8d8b0e2439a825507061c520cfc5590a3e08c4026805117a6067a30ec51f0936014c028861d0966130425c84bf0e121c2c3628559046231ac5ac461d8c3a147c24d8707098612ec25a86cf0e821cf4118855918d6014c0288b59890a33cc26386b30a7e15c2350c3df0e59187624d804d00a21a845ac8b99097612d43a386d3189a05541188c5b0c392e665ac849b009a014438586c509620554118870916db06846428c4c96b312f4261870a8d432d6434884c30d412d6628f849b009a01440aa82310342168c5ac849b00a201340aa82310342166c2e98c4d0b3a1804219846308ca11ac3598b990e9612d43864b6b83be08225b4c09319ad2d6627d8564967b0ddc19d435786fe0d5a0ddc1bb02f105de09f8176966b105c259843a966307641124b2385e2070424884dc96430f9c655472387661c8a58cc2550b892b465688b19094e129454b4b1995a22c342558aa095a31274250849f153120fe4b984a915a11c8e1e083bf107d06de1e6833c82df151c20a8456827704ec0db816e8e2705040b2470f862e0e9a2e0c129017916f628b82430843108400b4147828e301a2dbc113178d16263ef87f102aa1f820a4c50b0a0a14440a48587837605d22c2c36706d60db4563445f895610c222dc45b0e260da4387445b86de0d9439142fd87660c3419842e18bae17e41fd41b5836a0fea14fc6a30cf2025c34a42598a86343a122c3b319b108e62bf863683fb102424f843282db105421d41198a4e2f8a045c45f0a16116a03ac2a50925016e261805b05bd016611e829e808b150468a401b97d20e3400d865a80730f24640401b9a122fa41c18555008a006c23c8be906fa11d435286a30d52147418586a501a6010c0208d0d0d321ab43588b190a6a302420381fd0489006e5b68555008a11e45f48361006e01d460c84750d4a1a8c18586a90772016400d86570d321ab435880391812094c0b685850bc615e42eb808b1969016618583b9066217542f08c090d3101165f4837d01a60114021804100b2343459840db894a33b202ccb3500d6019c1f98be90aaa034c143804506c22db402380430016000c03a8d1b01ae2dac5918b2116d20b8406d801b04722d6405b8119020e0f2c59e805919020b042c38589093617042de85b7007e096417e85fb077233b268dc0d3172d155629b85549a330c2c1984d178a7a083268ac04700860c541ad4b6d96da2fa259ac0450086010459a80d716dd344e29e85549a230f2c2b54d0f808a010c0ef821096db0e3429b8555051a342c1068b6d0d31343632d86a501821a62650c4c102ba32840fa4d0b9a122e5e34c865b04261a52106c0450086075c1064b73882a11725b6c04516da08041018b9696db01140218b6d03fe2dca684c0450086081a683c1df044934162a1857081ab05240b940c5824201dc06a80c4902f18cc30884348f7318442f74757902e1ee43ab809310a11ee604780970f71205e3c688170122271a681c6390c0a10c2680c3b70ab6074c0768c1099ff14fc2b74cfd8a561542161c4af058533ee18a85490a2d0b9e14a82e7053133e6204843099ef150c2b9432d89fe0cb413b42dd854a0b72677c41519dd33d60ee80a103f133ce264840b086933c6130826f002d188e30086228a7314e423a855499df11c421c4c258a66102c5ee4b7b8a7e30925a1c53708f6155259fc4070a362f7215ec537071a155a15cc2b916860adc59f42b985720af45bd4b998a7215525bacb7504062e62676c1b507ed33ae29b83890aad33a62808ce78bba0cc2672c4b90ad52f265e4857499c70e1419e4ce18a2607d266fc4c70ae13376204843299b70dc466cc30d0665335e18583670665177e2d385de99ab128c0bf8221090218442d746258c4a18ca669cc6b0901160e2c1833298e731cc3184c9f993e0cc2668c5190aa218e4667c6050b9213ec2194ccd83763322665c02f00c105360a6814f0a2d332609f8174998f04940394cc583720694661c141031d33062528cb6846f010c11b4cbf863a31da2e2c40904ed00062e28000846f011c1ab4205853a2d320dac5ff0c9905c60da813d040a08dc0b84cbd824e02040684cbb83be088a65cc8a5114e11ac44f45fb8ac60d8c2fd4cb7880e10ca65ac30b06c60cca051c0a303ed32ce12f8016996302ac0fb4caf879a15aa656c3cd067532ae18e83a6817b01ec07e40b9817a001405c4ca9862e052a653c31706753296258856a994718cc2c084e49943144c21f4c9f8bba193229dc53b0aad32761d883f699370f1c18b833c992f0f4c64b4c99893e313264bc267068132562eb8605086213fc1984c93862e0d02648c4770871323e0ec81f8991b07640fb4c8b84d60d0a644c6330c22120a643c315067932162e9859a99070e0419d4c818a4e15aa63fc417092531f61e482a5074931ee1e58c7698f3)) (q (ReplayFast.packedGroup 6 0x13c5a481ef02262ce20c9c04f009a051c164807105e20bb40c88193002a053c15880f7074e2d1c5a78b4b0a1a0e2a164c2af055a00541268c770329067e34b810d03e20cb4164819f022a01340288697021a07c419684b902c60fe45a8446182c62d420cfc697021a07c41968147033e187415a848b00e20704156824708c1122e0a3861d056a064400a82ad05e20bb4230c5590936014c02884e901161acc383840b09050cb60cf861d056a147c2b4849b00a6013426084bd0e82313430d85cf058e095438d832d046608ac230868a822b1a5c086848b022906be27f8398822b06bc35c861d09720ad4030802d00c60fe40278053022a2e1a245c697021a07c430e82b50916018c0308007001200b415680710322164435c45b78ad203dc1d382298a2a08a22c8c04f00a212e41fc81151709122e0cf861d056a147c2b4849b00a6013426084bd0e82313430d85cf058e094412a871b0b6e017c196822b08c31c0438582af05e215d20cfc61d0ad2126c029804d00a21d1c0cf84b904621cf40aa81a10b3616842f485cf058e0b14128825505f21c64230867f0b220cec18a83170915171e027805118a116de004802b19260ac2230c56918ad07c608686970c3a15a424d804f00a6013402883db03e211843a3819f09721cf40aa81a10b3616842f485cf072e0b1c397825104aa1c6418b833b0b230e141c1867288c31a5c28f810d07b607c419684610d71121e17b81c100e5118625c849b009a0144357869116da0fe635781550d210e2e22584610d650cb62ac849b098212f43a08c6b189907c61198231033e07c434584bd0cf507c630e85690936013c029804d03e21b4c25c86cf189a186c2e785f1058e0e5c12882550d961b1c18b8341014a0cec32e838304321b5a0f8c61d0ad2126c0278053009a130425e8741189a186c2e785f1058e0e5c12882550e621c6c18b8341014a0cec33a838304321d320cfc747097a1b42086c697021a07c424385cd033e013c02983db065a0e5c397838b0bfa0f6c30e82fb07f114ee17d83f4890f067c027805307b60cb41cb872f0c3a126c623838b87be19fa196c19f0c3a126c027804d0bde17cc2e68595188e19fc09a838b0d0d07c608686970c3a126c029804d00a212dc25981f1090e156c19686cb0e5a16440aa8255034214ec163432d8d2e04340f884870b9612dc30e82b500a601341d1832d00c62c722c8c1f1096612dc24d804d00a21b2c396871102aa31742db453b8b461742196c19f0c3a126c07b83df0b22311c33f41f1896e0f6c0cf8569009e014c115823107161b0c34185c70b9a17a42fe83970d9603dc0f886c7062e0eac246822683e3067c196861d03e204d433f82fb07ea0d8c1b786c90a761b5a341c19f065a12dc30e849b00a6013416385b704aa1b1a243c6970a3e126c2438697033e187424d8c470cfe04d424d86970c3a0434259804d00a60b1c0cf8c470cfe16dc09b84b7056a02e403186c10eae0954341808f0cc916de029804d093618741638251033e311c33f84b70ad2013c0288381068632b409280e1062e16dc5a6848d1691172e027805300a22ca42468b268b2317442e685a30d11122e0298727177e1cba086c697033e137c30e851f0936014c026810d0cfe311c2e585c70ba217342ec85e90b2a168c24586890b221a142ba85730a1e14fc3508225044608c408a8b23163a18ca342c569009e014c25b86850e320954618872f01ee32fc1d3872706120d8c1984591833e126c30e8c470b9a17442d186890b2a122c2fe82fb0b211a2624d86a70d1212dc37f46a78a3e157411586328d131a2411582310d851a2628f849b0c66157437f84b30d4d16462b485730a1a143c1fd822506c2044c19e448b833e147c24d838b0c6615742c8868909661a9c2ba857309161ad628782228d4f013402886fd0d8a1b0a344c04f009a1a1e08786888b23067c25b86b4871708cc1188689096e19ea164c233046219ea086c697033e18742b4849b009e014c026838b08060be40988135026e0b142e885950b221a9c08686890466043a086c053009a126c30e82f9058a17442d18595056a15a40278051096e12cc03182c901120434343867b04621b160aa81a08593013c029804d067a0d0c64d8bc705922d322c8c2b50d2e126c19480b90b2212dc03186c10126025c32c46c180a601340288b39091a2cea2c8c6890eb216421c5c19f07021a9c0f886c109660e241c586728d830e241c58745043219ba196c6850d9e12cc36841f186c2187428f849b00a6013412a82c70b96173430085d9066e0cc427e832d03e218ca353c49b009e01340288719096e12cc3638717046205540d085a10b2604d408786828ce71d2c10c86728d0b130425b873c8cff18742b4849b00a601340288737096e12cc3668735046205540d0859b0b4217a42e782c704a2095438a867f06761b141c2873b043219b233fc04f00a60c2418b83990e55067e24d861d033e014c028867f09821a14353861b0d42337c24246a787b6013c02985cf0be2311c1cb86cd07be1b2a350c5370a861b5c10a86c08d0b33dc2b986c10a6e085436b467f8e1208ac119861d0936013c029804d00a21a84241861b0b9e17c462382c7058a0be435386fb0cfe1a141cc830f0ae6150439246fb8d0e04d439a46858ad2095433f86850df6) (q (ReplayFast.packedGroup 6 0x77c2a18c5099b3339466c83d5068233ee0898c0e99b3336467d8d0d8d5615ca67dc3d51646044c1a04cf38ab6156457f4ce78ab6156451c4ce581ee303e112850f181d336e0dc819098f304a463c4cd9862a3362607cc0f044e07042b84c418a5a14bc513421183be150c620821099b314542868225025233561f982f70ae113c60ef84f10a863306111810f0a2d32fe10a82190f4532d61098a4498eb085463a4b3d862a2cf24b3c9670942128c24e896895fb1f3c60d8ada930332d457e84a3130132d624e84a912fd2a8655084a3093a265a656ccad0942128c4b54cad932a12bc55146af98361aba64fc2130f9d32261ea80a5070a0d0a641ca97087106be075817b035d31fe2918ce498f301b460746a1897e1a8263bc523097e2f8a63ac2190f3931be0ef8c508eaf32ec2a48756969f156c5a74c2f985e0a4a550cb17095226524c9c3b907622ae22dec53f0b79259e4b38aa1095e264a586c3bd0776211a2f2c5ed0bca30224b3c4a70952259a37fc5e50bd916de2db86fe93132c3425484a513112c3658684ad132531ae08980fe98bb03241af486d90da12b44034bfd846205545fe4c5b98b60ed41d88a9498b72bd41dd8a8c98a31d5c1114c4d95f20ec45814c47988e2bd41db886a988f0ec41de886093b326ec1da89d89883051c1114c37986e20541db89d8986f0ec41de88128f3f08643cf4c158a4a16a625d85a898272f542a84c0b8a3230da603c51304452ff63188a8f8b4a18040f98a8f04ed2f6610a8a0c88df12e420a846f08712f1e2a285169733127c2518802951f0944044834090872a3c1dd83bd10852a3e54783c310c52e3e1e38317006a00c41a04a7f956e0ed453f4a1994320ec450d4b898a3e28745948942909f2e241d883b7109d2e2655983bd10992e1e25685c896b30ecc5ac4b8599f2182e673860a96db0c345b4c30b15b521761e0885c96b30954344478d842e1e32214c42917b92d4e2558255108121761d983b910b92d463268bdd0bba07ac1994b4f861a21025a6c21512912d2e10a8a32969308544a34b4784aa3252594c23116512cee1d983b913b12a1e1d983bf07722a1a59cc00917f52cae07f801103212ca60aa86fc8e231c443054b278a7a0822591c50d0ae52c761dc8826963714ac4d34b19842a286a54bc513044926d628e8a2714820c2c2518c729083147464f47598a3a1d64326481798c226523afc21514911d662ee8b688eaf051c5b54473860611cc27547478a6e15ba39ec4c708691cde10a8a1c8e6b08545034731842a250a397c21512991cb610a89408e570d941b78adc8e33127c38c47278946128449847258c02118238dc71b095a12ac4b3471b931212bc54b4719894612844b247178e2e1c6441d83bb109d1c661de83c314f91c5e1df83b90782210238ac4a1093e2a6a388c5dd066d0b8617083368e171054237843a8e130b9415647078a8a115a380c24705da0ab2014c28f00520a5a37fc6b50ae51bf62ac8409093e1bee5f984328da71564204849f102d163e2c781928da306fc62486a68d9f08543f146cd842a22ea365c2190fa91b261fb8bfd0aa109c61e9827118dd1b1e28c851b13dd1b0e60a82208d8317ac63c46b98c2215da359c01102091abe3e7821314790c7e18f80168aef127c62044f18a8615da277c2151471120e2ee860a835f06bc27784f109061ee41cc41af8c8e17f42f481ae83db07b42f646a788d233f2350c26919dd1a46128843883db17640f683328d1705ac31084e08d130c346188c13066117de2f485f68d0f0dbc19b46858c0e185c2414683860611dc13482928cff146428e89ce8cf71054238843a8ce7048c039465d84d210fa30ecb070c37085452045fd8ab232222e8c49d1621172e31c85508b8f08542e2c2190ebd16de2ba85730a7e2c8a2d0c215143d166e29b85728b230da43d9448f962e1294587448d8aba15644da448b86de0d8c4eb4171845a3352090c12102e1118624f8b18889f0ecc66d42dd87920b721fcc52519f50e2e2538c46865b0f3464142c9878e1c2a02dc3d700b507c624f85c4837f127467941a188ca33020c9c3b9196906361e58cbe82d30ecc63a41498456171a0a1c4b318fd04562278148821f123c605410d837e2f62032c6970a3e126c029804d00a2043408a84b1096e12cc3698741046205540d085a30286019458e856480cb050c08a84b1021a12cc3a086970c3a0134029849b00a212dc369823102aa06842cd85ab0b8e1c042f482b5009e05a45c48b8f021e00b41ed8065072e03dc398416982860454258810d09661d0434b804d00a6126c02884b70da608c40aa81a10b3616ac2e387010b46147c0c68169165615920a1c1150962043425987410d2e013424d8051096e1b4c11881550342168c28f848d02862c6c2b24143822a1234258810d09661d0434b804d00a6126c02884b70da608c40aa81a10b3616ac2e387010bd2013c08783db072e1cc41d18b85028605a60168168821f013424d80510da608c40d085a10b3616ac2e387010b26168c28f810f0b6e1cc42ad8564821f013c026810f0d15045608686b9022a064c0268053097a12e434b81f102c62d4a0f8c4b9097a0fe20c9c10d03261ae20cfc2af055a0c5c1208340832712e434b810d03e20cb408a861d056a15a40268051033e064c230804d00a2) (ReplayFast.packedGroup 6 0xee41d88ab48fb70ee41d889c28f3709c41318d0e8f13156c2ac8af68f07305c17b859a8e4b099c64446ff818214d418783dd07fe0d2e37f834a8b771ee421a45538b762aca29bc7250c6111ee29b8c0f0ae603dc60b8c7905ee154c23a847b0efb06f426e471b8a362ca238cc7190e35179618783dd0bca0ffa39ec51b0df91cd612a8b848cbb070c06a401d99ca00721cbc4bf0cb90076398839700391cc660780ef0e5f314c3968191028218d2396c07103822f2238ec0ef05ee0fca383c6ff177d1b0617282ae8bef17642fb83328c532f7c55945fd8bd20e522fbc08903ed16ee2f685d905f915ee2ff8628890b150c017811e87eb0c3c1ee8c08872f11e42aa431184de10f200ecce500390b161dd83b913710b0e17782ac8337085450b401d803a066c4f0825d98a208a63c489a08337336400e8229139e0c344fa8c77137e0a7449e89eb0e4e34ec33f8a7d1a520b0c2f785f113ee1734308864d05f606fc16289f1033614fc66f8bd6845331dc00e8cd914fa0c4462883f504520c341b78397053a34a42f685eb0bb217e417e825104ba1214267c2fb07f512164d5821702661e421cbc783133508a64dc8c0f053a03ac11489cd05f60e5c1ba8d50872f350c6ab839687eb272c4de830d06de303c075822913e60bec36089d50a8215cc1ed83f50bee184a237c2f907b60fd2227c4150e0d0756263856e813307542bd8098862712e464843118e4e336453e8523137627144f3829d061a31446078d2901de17bc308822913d206fc4f2841508e214fc2b98571098e0bdc26d848507e605ec13e822308ba145406a42ff8126113a161cc7f04ba09bc13081171a65097625c8c7f08ee045c6414229822e31fa087c4d105fe13aa00eccd918ee043c00e8abd15ea08a41b881330f9d08a666c8a7d195a0074546851f19e6260c1188af515fe2af46288a3d04520c2c56d85410ae60f6c6764229839e147c32685ff108230941288afb08de14fc58082fb142106be0e18172803b336453e801d046225dc4c381af06e205f20d7c99512d60a741868d290bda1764199809302fb04cc3be401d99e632b428f8cd914fa19342f8801d061a06bc0be822906e20972114ccd914fa33cc00e81af02fa0c3428f8cad045105f6583837102f906be00e830d19b229f428f8cf3195a19342ee8333012606bc28f8cf3195a19342f8830d04bb34fc09987b0845319342f88d3f152906be00e8cd914fa147c6798cad0c9a17741868333012605f609987da803b336453e8cf30a3e32b432385d30c9a17c42e78425035e2b1c5118ad30e3a25dc3908a83039e0a745df8ab1099e2bcc16182c506c2007411484ff06220c4c2fe825d02fa300a114cad30c9a17c45e58be1184a03ac1ed8229159d133e17c82fb15aa12e423b84eb098e133c21a840b159d043e0878c510af11686099879a8af3085445841ed8282336a087ccd918ee29f42d0830d0e620dbc0878c510e5a07b41868d3f0e5d096e2bc85bb04b51cbe118872e821f1cc42ad851f19b229f408789610c9a08542f887350e7a0c3455983ff17960f6c6aa8a2c9273105421e47358e6a1cf60758c0e8e6b2acc1ff83db1aaa2822087c55b19b229f42918d07042232ec07580ef021e259c32685f115660f6c59184f08e631cc41188c5116991cc61aa8963061a156c28f8cd914fa19342f88d3f0e611c1e13e87068e6331445ec435598a2186a114ca9708e209f42a2845d06aa051c114470b89721c2a2d0ccd914fa24e4543873518a2168439e82310e611cf614e851f0ab619342f88bbf0c8e174c10a8a171a522ef427f873c9ab312e4220473599b2314439a4a8799b223a253eca8714f9355e1ed8d558a8215ca3c4c21702661e22694c3931a520e623c1c21702661e0a6a9c99d042e354609987849a5734ac1984d3f853a34fc5e54d2b8b9a176a579cabd14fa147c55c864d0be22a0c569829d177e2ac42a085ff14230fd41ed85728e5b08c43964961842a25364b084af094225324b0ca110946250249cc939095e12844b949399502128c4b047278e4e34ac49c4ab3861a184a2a1c061023d06be6798c5b195a2af45698977150608c414e8d07035e32ea1a9c55b0ab22bca087c54303be33dc68284d1021e0fcc1a9851694fb29f41dd83b114f529f653e83b5156525d627b884092c725d425084a312c525d654884af130906361f3818c907f20fc24e84a312e92ae62ad8559157108e628c852b081608e43534d4f842a22b26a6c2151165352e1dc83b315e934ce112822703ca34ca6a4caf5061a2b1a6a1c9c31a862702343c3b90d0d1a261d986889a8f0ec455e4d339a6634826a2c043008203a26a1c3b10d811bde10a86f68f6b08543bb47b38f660ffc3da42079a0e03bc06582069a831b9c6904c798a6e15cc60b82f718f20fca360c3ff07ba1b023c5c2170f1534fe1c98d2981d634a269ec40b0992120269dc55b0ab2277269cc52f0a5a267a1cbc3b107ea17dc1cb4d378a5e302a69ac0b103ed34b6020804700d634b2699c069032134c6697878b06da2742697c37506d21e1a696c307052534ae25789bc9a530f6c6864d2787aa0cf42868d258ae615c417b8bec9a471f3c1b58ada9a43343c00b8d1f81e6089268ecd0701e6341c10880ef019533661358cd89a37260c1ff897a9a1f07940f3801698a3)))) (q (q (ReplayFast.packedGroup 6 0x15046608bbc8c2f1b8423d802109c62bfc2048adb0e66260c67983d501321b940aa8231044a31440778cbd044628f40bd81470e5a2bcc0c88617028204cc24087cf00e6131c06085750ae22d8c179853f16ca112c57d46e588f6138c4f046e19a6a008236fc49b0ad51b7624f8bd48da714b42978a248cef0da41ba87c08c530c3c5e5461b87aa084468e8315190e0d4427844e381ee0892239c4bb08e50266256849f1329015665d814718de15241034021803a008402a8099033727cc4f1821518a228fa04cc0550042007460780eb01ee03bc04c872f18a2066a1cac4d11819066e1b783950a8215cc1ed836f12c2184c0cd439592c20e5451a8c4514510e564b0819b188a0d2e10a89d28337276c09987cc813300740108c0f01ee25843c480eb00aa14645648971156a128c4f989c7046219342f883ff15521d5c39b4055804211ec00e8b03131a2b2c587851d0772156425189f313de08c460780eb01ee2be45ef83ff1566355c57340218a3602642a0818d00420d4c02a819b181e15cc5de80eb01de0f6c1f7834b0eae0e544c2893712fa252420483b3061a14bc30d439586a60e54271461b839e30421cac1eb07662d2c59d41eb898e07ac1ca8c0d0dee1b9a271c61b13cd0e56521821513d1066e02a809900420d2c4e287571631015604c818d0042150423d8b07158e2bd46a5849f0ae62ef40cd83ef13d61d5c52282130729008604c818d0a8200841dc834b00aa0dbc2718c0f0ae61d5c07580ef07b60fbc3148613169118a61b789350d7e24b45598c0d0a5e17b449d863b18b1138e256802100aa02641a583b9031a150428d8c0f0ae61d5c5de80eb01de0f6c1f784e30462085467386290a3628e437a8b29181a11ac51d44e3981e03bc075836f0772138c309cc431565138e69d84c70dca277460689df03d711ac0244055813200841a5847b00aa24f40c689830a82303c2b98bbd01d60f6c1f78ab30bda176417f839480ab008404c8055061a11ec0c68cf306960ee42a08c0f0ae62ef407580ef07b60fbc30985ed0bde17c4300861103d50e5609981bd0cee331a0f5c4c7095a146c326823113ea1bbc4de8c0d033227dc66e846513e2136c039405588f606341a589e1046205540c68aff081212b467983b90a82146c2b98bbd07b6131c60e86310c6614dc36982f90c02167c546829b0346015413b415387de15ba024c4ad0a36138c3124021813206342a0801d03d61bb4607857301d603bc2b883db07de1d5c0108943042a24ca010c0210fb608544ea402197ae00844ce86f3143e2e2460686fe8043131c55c821513861b7437086df08d6272c28d84e30c9a1b4c4dc86fd0be20a74010815300920e52271c4e30c4218140b58cdd033226f236fc6df181a273237fc46b14411bb604c834b831a1cc20f5c099031a2ae45eb85410a3611ec4bb8ad3157a0ec40f589cf046205542b9857107b6131c31886330da63074300859f05360a7417c81f11506068c02ac25107ae015416c41eb831a2af41d88ad317ae15040cdc1d90a4e303c2b980eb0ae2314c1ed84c7198205ec18489bd0f720e5205fc4671221026605f8c0f01ee02641a98c510a3627cc0cd8c4103d62b7c4bc89d1144e2b5c24f84090462073c1d98c3483d7314404c8c0f01ee02fc4f9819b18820d4c28d836506160d2c10a8a41129228cc24f840904620ecc5ee81eb13690d2e05f8c0f01ee314404c89f30336094e4d181330f15066e1a9851b08f60074583898715c627ac6a48d4b148a066c2048231169902fe04c8c5108f62b1c50d89f3042a271204ccc51181e03bc07b80bf07720264397825306961bb410a8a2c8ddb146c10a89451652119c23585a194562dec517434b86de0ee460780f701d631141a584ad093e25fa1a5c4ef0ab208544a382310eb21682129cc51181e03dc0758253133e085c099878684a70dbc1dc8c450451026605f8c51181e03dc075847b003a041c4f980990336094c12bca31042604cc3e5425387720c2c061419b89361c64256849f07ae205a061ccf30a36030c204899515fe08c44f240c3818608c468d8bd912a1030e318864d152e17c41ff8a3c813333cc1dc851b13ae278437886ed13ea26b4245830b07ba0ffc20485351796154c1a585ed04a6095c06185d90c0e02640c940bf98a2303c07b80eb0a362f5c4f986ff017e2ae45eb851b033625bc4b9899304621eca4b7c4090a3614b41b4896f02aa08c43d98bd50762119c2358ab716f62aea3d9c64d043217c409987b292df25bc4a1830f07fe2f6654b85ec817f270c4e087db061e0f742968369069602fc1088d5293e7303c07780f70e5d1bfe60780f7157203ac23d8ab112ee27cc11889cf03b2028c68e86ff144514de28d85590a6d2f5e256849f12e527ce07580f713e62af25eac55117aa33723e1c37306ca1f0a508c6050bae33745088332979714d40608bca8dff2ac455e87bf0b0a1bfa5e5c3dd0695140629a81cf0a010d2e1a58394977f084c3e84b858afe180c66e43f38b361e0c1f94b4d952e18c23e6ca3504261f32579c1cf0a362a5c1848a8e952f073c29a8606937f0f5c4df4a87880e18b2508c08902a207e2504c2fb036926264c4849d0946127c4c549f3876227965ef83fe93ab0ee450c49bf897631824dec409090126e62ac8bf319f1258e2d1860c92c3) (ReplayFast.packedGroup 6 0x77400b41e183c2078a1a6c34d0a2d17f618e857883c7078c00b45e3838605d22d0ccf503f2076c00b457987960e92278c325074d13be2538c0a81df12dc2918d1101de148c25b8be281df062420b84b7092e125417882ab001e089c0778481838a01ca1e8c3d10ad51086210836506e61f2223dc47b06ca0dcc3bd447b92da0db43bc4421955a0db43de43f7989e314a1aac2130ee90d4e07b83aa869714340a542d382aa223a164c50f0aad09c61788c3884c7085c3b84257842a24c2103c2170ec5079e18588f483cb17f4323419b92c6068a0ccc4090a3605540e78b84828f18540d040c381de0892057c3e30ae90156186830f1561012623284c9009100863e8836d15b9007602a801d004211ec0cd8b028043015423d801d015e2c3c010836f06d20dd45648ae518361f52010c01d08f601540578b0f13e627b401081df0ebd008600e8055015e27cc4f6802108f62c3c0618ae518361b2a061c01d00aa02bc01080c309de2bda061c3d5003a11ec02a80af161e0c5c07b82c907560bbc06180b113da095c27140af8332008460d801d028e077c0ec80af00aa079a0ccc421028f07943ab81e51976051c0108d1f16d614341ea8199040d0796370801d004202bc02a81e51836079a0f2c6e1003a138c057805503ca0da413141e583ca13bc131c34b1451067e1b4819e845322d40f5c215113d079e0f3879f1349079e10a878c83cb28d410a89da833f0dd43e2418d86d22aa2057c01d00aa11ec4c689f313de08c428f84a300420f5429287430ab2303c2b580eb01ee2be462686470bd20ffc57383150a821b940cf8cfb098a1e6c1a0405588f601540ec81df015e063430e89e6833f303c2b880ef072906360cf8ce5031a0084057805503be143c1698c1b18e9067e02a81d9015e24dc672818d00420f542ac81df03ca143c28a8c0f0ae60b4c5de80ef07de07ac67d89d9068209c41318d40831b11ec05780550a2a07342ac849f081200841ea81d913d6261c0cf847b015e015439c802107aa079c0f2850f0a2a339462d8271002e098c19d837705a505f61d98a32815f01540f381e50a2a11ec0be802107aa06341b0833d06760294057822906ea097c3388d0e84531d24659418d80aa05f4010818d0452095c0ef850f05a6306c65f425787aa077c28a80f718f60eac17780c3014a32fa114c18d02fa11ec4ca82310e920154287851b19ca33cc57f83b1181e15cc16980ef07b60fbc60680db162d06660528ce2831b05f402a81d90dd600841ea850f0a1200746728c0f0ae60d4c169417d80aa077c0e6851502fa15e40c6819900420d5460d84f0833315e401083d5031a05f402a81df03b2079c0f2850f0a12145400e8c0f0ae615ac5de80ef07b60fbc2d0822903321afc12b4229876208a20ccc4c707aa102424f85590a36044c1fb8ced068217e4128860502d607c40cc8480831b06342bc45a187aa0d8468a833d067602bc659457980aa10862878ce505a50d561ea8409093e15640cf83b10af1067e28d8bfc82fb10840cf817d004201540ef81cd0a2a11ec2d0847b00421b541ea835500a916861ea8409093e156428d815504622a3c31883b10d5d10860be805503b211ec377802107aa0d562878509003a303c2b983538ad603bc1f78257981a086c262419f831a05f6204855900aa077c0e6851b08f633940cf895112f6260c29a83dd061e18b42f18c0902f9067e23d851b00aa07340ec81df0ab21024010851519ca067c1ea849f03ce07940aa8231151e095c31842d3981e15cc38e857084af0f541d88c5b0e6628f4138801704c60d040528c9e833f26b44eb853513c20f74187862d0bc6302437340c387aa0d0408f82d3033d0156061805504ae11ec1aa8b0684af095c02a80c318a204cc63a425780aa11ec01080c304ae306c3e987571969095e061805508f6261c118802109c62bd41a9852507aa1b7c571830f18a2291429a84090a36073c5ee8c5b0426095a16bc5450a2e097620f842084b312ec13382d684af1c943e942538baa0cca121c76b042e22ca061c0c300aa008469a8c5104a5053e13183408187015423d86e113d5015612180c304b20dd41b48055004208542d08c1b029e1e8a121c0c304b20dd41b4805504860ec4010852504ba095c099877a84bb146c12e425984b2015412180c30042149412b821509de16866288a2c89e308643da42598042149412b80550486030c12c8c5109de08544a242598762146c10a8b2908ce11ac62884ef0b410156061805504860e4437080210a4a095c1b082591a5d13be1d884f080ab04cc68f80550042149412b824307621b84277899f09e308940758c4489df1b840618243076208940758c45042e1e1a1fcc2170eb90d4610b879084bb153c594424384861d5c06186e104ba138c2bc425d89c6226a121c02109c6030c12183610cee09660528d2684871b84061802109c614941ea86df04ba314436984ef1692055410a8bd508ce11ac51b8b7b147508461dc88e6829f09641fc831518360f5429285491976084430d84f1029e0d44057833b04863482061c0210186149412bc3150dc907561ed81d48187314430b847b0dc2089407586ed01d6095c1d8839101320c3c06146ed935a275c2f286e782661e4a30bc02108f61b8430b84e313c21b9c3ab8a3c8dcf0d141098afc8dcb)) (q (ReplayFast.packedGroup 6 0x164257bc0910b052bce11a84a90c612b9624184308e6f1494657458d862e2e3c2c5435b812e1cda09dc54506b5031610180c50b1a04ea4eec07307d61354572856913b92b9659183a48c5f18bc03983ed0ae518be1f5862e87d30fa40784499846a015c1e18bd3034504362698bf7093212dc0864adf84d20c4a19dc3d306752b760e8822b03e50b2616481f495b712d45f14ab7956e15ca4efc4b313bd18b62ae81d30c592b5e1f3831d18f92b261b1854295730c5c15285c1068106ae20b89e7097e277c16e802d03560172427c84f07292ade42e857092bf08d4117895e825303f4081812907492ad615c8b789567001c00880b68f2315743c842b385be0f2415982d8955b11dc59a4aa98a7e15ca1aec35d17ce0a4215dc2b70576165a553c17f13e10c7e03f831e954712dc6304a9798da057421f4a9580f603fa091c07b024603fa547c4cd177901d625a80749507140c5f54a6d86de302a51cc011000a05920cdc19b086506c625b8189036128d617d84e08f6f02b43db4a25899a15c250fc1e303f1282621e851303f127de12a845e86231054238831093eb13dc27983c118e527ce20f827f08ad1f4e018802701d11f0e13e8b728f6f056c64745918782024463945858b0a16441b98375154d1e4e1778cc68b231614571858506e22ac21a6c34d0fa61efc1b187ca869b0d343e187b6869b0dbc2c841758a1a1454105411580da05d2040c5210a7a344c6108b27041604541a680808c471294232840709c2188c218410983a2127c11981550f2605fc362810903e527c624e8d3c888f099c22349ef84d60cfc2888312887f130421f49ed86ca150a142c3d5067a0a143ea4543861609541df8330813f001404f854293d312dc0c4849693cf0a9431e49e582b602cc0fc486b90d60f041de8ac693c3352c6a38ac68d67048c3598c8d00f631aa4edc1b913b5277e20b843e87470bbc1d149dd8ade142c24949db834a072a140c2f50501275e2ac89d693b300c405b40f1879603c24ebc55b0aba29b24eac5230a4e04fc0b349d3806a09d22a4c54916e9272e4d1894902aa28fa4dec3b9077a1fa24dcc26912f911061348440936b0eec504468784aa1a1a4d2c30b06ca0cca4c9c26b1679261e1e683811915261618184bb09d516ee14e84a10b760e4a4c1c4c317c525fe287851308ad25f625f843892f7156425083c30b9120be4bd882f077220b24bdc3bd0782296a37fcc130dfd21ae42c83b910d521461de83b910a125e60c4805f80be06c22ccc3e70b310a8e151849281c7038c10549778eba171c3ba49738a42149447985251a9e1494293889687470e8c5f646158c2a10c24b7c3ef0c9525b605f890e8f2707440bf82208f0704940918d0c8dcb1e0c2cd86e5182d06fe2648793037d258e292864e92a30ebc2b545c1980a17041d2419d845a067249ecc950b9505b6260815d02d924c667b8d0510bb0bdc372484f8a820fc42b948178a4a0f1c2b547db8a5a0f745ff4441897e11023eac3d506811f4657587d906ce2b3a224c4dd05ee15ca223c3d3068511162228b9f175e112c5db4445888e2e742228ba0888f11242238bb08f9f0bb448f892b08ca2492169c91f05a6229a176c2ed123a11a448c42ed88ce11ac491412b870206da093c12b019d02d6013816702c2130421c40818102049a012c0250169091e176824705011de625987788f9b0f141ef83a68f9301e406647c5838605e23e0cc3b18a51ef61ee8c9c8f73078c00b809b03ed1ed61e6830518ad1ece23584a50df7146c66884f509e61bea3d1c0ab070a0cfa3cfc67f06bd1e6e25a8c608f270adc2704791845e1722345c68b086917f61f385fc836b157411781b48f1b129c46f478b893a12844704789961e12ac551418b8316060400e477b827e05ca01fc2e3047a00fa3bcc41709291dc626684948ebf342434c470f878e1c3a3a1c7490d2a34243a186ba8e930af46854387870e2fa223ac4c3097a1d2423a8d2c8eb3143c271475787761722248c49105591a061dc83bd0d0114ee1dd853a87ff03b41ff474980d601a425b84bd09b91d0e10a86988e7309ac1894549840207fc5b740bb817603a2106c54904191cde1e083368e3f0e1438f4733839a15fa11bc37d046d1cc618585838b0615421cdc39b09251cbe25b8c548e3f09ac37e445b84d633ba1a2c34508b61c7c1b187388acf308c0b3420f8ace083a1a9c3cb06a51c9624f89bc84b30f4c12c471d90ba213a37fc49f19f10b7625a82dc87170eec1c540f5879603d237ec3c7194d1b1e28f86c685b7156461240db8a36036a16cc2db0ad20b6237bc51b170d1bce28d8cce8ddf0ed431844db8a7e136c2b846ed844e021407f44ef88d213ba150c2a107491bae2348c0a8dcf15c42b986e5837a331a369c6d303951b8620c826508711b7e1d98b4e820b048c082461b82be186a0cec17f03391b5636a8ac707762a0a36ac3b9077e2a52359c6b3031d13c645f83bf118103d607a84f08da706e40de84948d9706e40c74127824e032a35fc14103291abe1168c0a8cff049c04080c8849b093415546718a2a07da30ec51f0cfd0b0e1e5832501ea187416183aa8c3b0f2c2bc83a7055a03d45fa405580aa2da455e40f181e20e9a30dcbe503c6186a0f0c54703c2145a30dc09f03ed10ee670843a8c2f027c00b41e383b6) (q (ReplayFast.packedGroup 6 0x1141ee83db0a72148403580690086003c001800d01821d1c2aa8b43051a1374143847902ca11d4551805b023a0f2c15581e10e09002e023801f0016000c1c485570a1e04d405dc0b703ed011e00f838d008b2fa400f404198422e5a01bc3df0add007e00f86bb0cb6342401b401f82661aec0748463026e1aa402286a506d214b42a886390bae007c04484e1015614ec34a401f8d7603a423181370d52011435283690a5a154431c85d70082138400f829e8083010c02082b6808b04dc02286a30d521aec0748463008e010c1b783b9017608345728356841b0834306424d89e613f42c141a386162c5a074c6bb0e86068c12681370d521a8c1b7824d026604dc3548681008e010414b82f901d1068e03483610e8604cc09b856706fe1aa434086a30d4a19e4185852d04b6068c0e582bf82ba130421d41a38a32011c02081c90d0612e4347869f087608d4257805702a2068c24c859d0aba17dc0ec869c84b704cc33c851900060034356825b0d6e07243478165046a12b40fd863501121a742ae8c7284b711ac2a885830c7202245a58c8d0d3903a6023804300820a54074825101120b8211dc4bf079e320201bc2170d31007e09984630d52146401b86570d461a9433c89bd0a5a0c2c2a886390c82175c2ff8193068a022400f808d1846323434c869d07f61e4431682bf085608ec12d85e30d59183629786988a7708543af40bb8c1a02ea022c3790089075629d81d5146925fe2f483fe909f039c646480b861618b205dc04306fe04cc05d46038c0607e23eac0b118c614543ea47a389763202358c6b103f11dee1b980910e211bbe1ec856a868b0d1468c46b18a2a06da32ec3c7192518361bb80448c0714541a045e388e21ac22d5c49d17b9169e2ad86ee8b0f128c16d458586ca08e62ac8238872712ac1c94429885221022b3c385015635122a3c0b10ce21f52270c6a50cf21a8c1e089a488af0e346854455897a3202100c20103fe2dc2229c3cd18ad11461e68402883f2dac5cd440d893e28421cfc49d099213821a6c40d04b50d0e18b8c96867f180c30685ab0b46169c084413f87ba04fa192c22d045e202a191c52b0a5e22da160c5130a1e145422e865d12fd0a261c2824d815635146588515049a0a2215bc38501d10a2658c87b904be0b02126c1db1961070e26482b709c105ce4278bbc827f0c3c0f240df873e0bbc12640d1853a2d62063c51b0a3a2b2a05ac381079a0d0a041cbc30681012e2c2834c804f012c09f8027008230ac192832301be02d414481f70106075c0b987b900da070c4f980d0816b037c09f8027008205dc063856718da02d2191c13f0646161a05acc2301690c8e192804b027e009c02082890646187c0fb897f04f6078a191c13f00960c9414481c30ef61154191409d813a0cfa192c13f064a178c6828176864b309c2288d048647075c10542c197861e8a15cc517064a0c8c00b428b86de23c2144c02702ce105405a41e185722ad45a082c116f9012e145804a82eb0d941b788f682df01440298ba68097009c613861f027e159c1308ccd02de114c4ea8041009605d40f0416f8a8e187c1448283004e05bc56a84570c8a15a42618511083e0cf413a4ad595aa04fc013856695ab05bc20a82830871049609284028b770ed420584c90b752a4e1df836509dd1cbe4f482f10e5d206e117822b103521261dd83c30fdd108e25b8423030e1252248cad510920ef4549443585e2124215bc2bf056e10d2237cc0108de31f2353c6a7189227c201ec7f908ce1fca01dc03b007a2dc25b5c20316ed1ffe11587fe96d308543c24953846a254a5a2c057168927de4fb8b690f4e0d943cc4b6986ce0dcc51849f78f2e285c1b68a228b7f22cc45e836f115900fe02c85bf007d1c461df82550e2227da04cc099131a128c5874b6584ce2ae25b1c385088d2d3e1c28ca8969b129459f49b18ab615744d84b4b8a3612943c844e5861a160a265c2fb09c911ce265847296930dbc1224b2797e2059a590c4d317ed2bf613489de8177000c00580410175024e4cc881d012e27ea047c08f01261e02047c08f012226ba56ac3bb078621a2528c3b910291ea646d84a511c11d56584837115a9024e3d4882d01261d523d4c097011e1ea21acc31d07ce2c842a08bcf06b1177e525849f14a107ce2ef81f28253085445140a982520eaa042c0850205027604e80a9002d043620e810c95b712ac57e4ac995b62c9a0cec4a30339001600880048d8b08c4362472d80da1cb2171c3c115910166171805896330e1458c4a83879e2a0a5a3c4c3007127ce2a289f2829f0f4c0a7402581be00923b8c4b10ee12cee1e38c688247044c091496f8a8225ba277c52b09dd066625681988e6b14746744537893e1cd2161c4ab0a6d001600282c28093156402446c5895a1b12594c6771a452b261198c5e927b0eec63846df8062307a27dc40708ce0d9427d4393877609541b7893c857714641b7830d0c9a1b7c2f882bb072525d61dc897514d902961ea80a5070a322a267c3bb099d120e2038ac908ca120c4fb4b2793060072207c5150a1a15cc1d0822484b7101c207825a95cb0f6c364464b87d6192a27dcae51a310a66605855109f6340a11fc299047e0a5a58cc0a904da0cfa51ac4a714692c5e28e8c7283cb0edc07681e495fb0efc5a345918a3a) (ReplayFast.packedGroup 6 0x8bc4974673961a219a2e7c3850df916562ca8a07078620822cac3c1077e207a2c4c78507821d7a2a7c5450f8510be4288673157d0d6e42789bd11d10b1e023887883d7011c1ad898e8223018c4ea81630a3207ac10a88a30fc222542ac80570aca19345aa85950b9e10bc163829b053a226c18b83c70222326a230c0470a9e0d6e2e285590a32275431885d90c02058c023835b13220e1403187e3112222d4455815500ae2d521adc04706b616244148461103d0d6e0238891116a22ac12a835a93ab08c411a87e09323011c456498f808e22e2314c1d30c5125ee296852f14550eae44482350fe504461d5808901d604424b8c69f19351e96261865086a31e9410a83508f4b26ac10c87a487f3171410a83f892631a040fb45c58b8a224242ec4bf00711b0e1e086c2909f0f041dc87ee8733074c1cc41f3846607ca1fbc06d07ed21061e280a88fbf0f0458e47db846a08c440747d3845e08b43ef427f808e029e0fa81fb014e09fa3e3c2170ed909fe2938463058209fc0f147bb825e0ea22dac7790b6a1b9e26a82aa852f0a5c23486e68d071a0c40883bd13890a5e3dd82968f731ee4234878b124d1ee63dc8b1309422a7a3e0c23312f51a4618583650f82210420286908f8314645a847bb893a12a44c747b9893a129c54e42fd85fa0cc41df8a8a8f3730b4446479391da11a447847878f0e23941b687648f0f0d941b987668f0b234c1e187e88ebf0efc3f3407b80f608923a4c8a108d2229235bc28b08d21adc488428b8516245221ec463087a282420c841b0d011d1e03681ca8e871dbc23487728e1f0e3c11f47058dea11a437bc911077223b237ac915077223c2373cbc111190a5e58984a3132105d60ba8296804f009c21e46e58dca00a234cc69907720eec46946998d3223a2372c28109d502761358385013910e652c836914b5027623186e10872144420d809c8dbf1b7c555836d0f751b7e1b983650f8d1b0e1198097162d1aee1e2856a80fb275c23386a311ba232c490890700fa23b235cc36f11d502fe23380bf0d6f0dbc47646ad802a00240b2400d801a119c45082190edd1aa64778a5d033a25c224cc70f05de1a7a01ec54b0a32119c01e88dd09322222352c84308ce212446e46a388ce23ea1f4c31d07d11a5634a8231045621ea34fc317078e02a403d83aa8d3b0ecc1df88d6826304c41d4469987720efc46c4695912608b443b400d8a9600343b64027804e0a4a0c6c18d157d0a5e472836911d100a614b802917f501f6296807c8d0302cc340468f87861d8a2d3c97b0b4e2132342c6850f0a0db44e0468586ca0dcc3c3468387822942081c07b020518362ae860c8d03028400b467987a62d920f9c30b012e07cc199467390a20f044314671893a246a334c31f178d196e03d80b68caf0dcc57b411d861a0472306c22d0ded06de058860d036d195625d811885f30f3c17c439982fe0e62329c3dd1a0105360a681948c5f0f741878d00827f08bc09f462982fe1a121ccc29d061e03b436183988c3715041f385728c2f03b43144449889215c2301c53f00cd0c6e1a0860306360c640ad8157002d0fbe1f7807286930d2401f44dd87ca13742ba4105820a047a2ccc5fd0912166206bcb3701ae2e020f0c2a503c1184e1d887da806b00d4329460d816219c2305c06f09b9051e18581468c0f2acc0fc40af838e04c41ca80af00e517ee66a85728107213c04185e38a82019a2cec40f0b6e0e92041c1d9008e314c59881f5197a32340d287d3028206e4097809b0246005c0c882a90b39000e0018082890f000c24345c3800619ca2dec0030dcd0ae600182b8813b000c04e45a180061b7a2cec00313b915ee001862e8acf000c50f455780062a5a2a1c0030f250c7e001831e84bb000c12e42d780060b5a0b9c00302e514ee0018c2889f7000c63644f380061b92240c003090113860018c3288eb000c3e0445f80061ee21cac0030729115e001885c8877000c690442d8006186a0f1c00303c510a600185a0884f000c2de43fb800633c21f9c00318750ed600185c28753000c606438980062f92190c003064101ce0018072802f000c00b435780062f0a1a2c00317890be62618c8085c30c2c1b285f685930f7c63e4069899a01a403a42b78006143c55b429f879632942818a24851b095427d4147880e14c40a3410182020ea2143c429084e10b439a425b89863182129c3bf04aa0e4c27a84f70c16117a11bcadb0b95087e2878a24841b0f5c3cd410b87ba17ec085861283c312d4590411d8c5a10ac17e411b8a5e29b2074c1d30a5e181a03ec409053a0c3412a83b501a2150c39a85db043e1ae2035c4b1099a124c034c50b1449019e0018ab680b702241294047800624c2022c22f09dd010e1e485e6808315ec51a401f896e15aa00dc4d319fd003e00180ad0c2d003648f8219113d002e03c80ca8007007c00580030e860e241644003803e1d2400f801b07b608dc0058067000607ec16481f50c6a0e341c1851500fa195408d83a707e5002e005801f18321a92005c00b003e0e0c022400b808e007c00584570081002e00586a9003e006c1ee83db0a72011c035806900ce000c006813900b6003c021866880b7007c68b853900d601a4001800d0dea010e3a3855516860f2c26e847915460592007c04700ce04e400f86a90036))))) (q (q (q (ReplayFast.packedGroup 6 0x105429182170eca07dc0fa82e102b219a43b3414d80c611a41d5800d042e1d0c0a6809d01570e14055856919150536031800d08c611a413180791242156410b87430a321c1435b864d0bfe053448884cf11b9098e24e89210d420f9203cc39d052e01e409dc26b130e0cb421e80a106320e2203cc135026e01e42ac826280f3003403c85890d421ce41e0879280f314643188047042e1d0c3b2825904fe0b840fa81f70ece056405b831f06f609f403c813a80c7003403183ac814f085465c406380c604cc188406388860c441ce8063057e0a2405342bf801a0bb4031c44306220afc0ad8062857f0c44144839c80c7118c188839d052e15f42ac800d0e72110c48a83bd0a5e1adc3c9892308160afc20888ff0642018c0a6c26912fa110420d841902be117a031c37f001a223439c839d11c2018c02b8527010615043cd814d16ad104628c8410888704dc18841b7870206da208c30b082218c2124c8bb042e1dca043c08704920e22209c4150a4614fc1a2c517049210b40fa4249802a09241a24311801a011c18888ba852f003423184130f720a5c0ae844088271a840b689668623085c006877285af07741fd42c1826e056a145c72b10dd056e023839d02b6096413f8463082a149c0fb81f5013605641c4827b068a0a1e29f851684ff149c23182c084bb14bc457425982be0c420adc259073a149c023851908c6029c235825d123623ac2ac8631050e151413e827f08ba03a40ab815b03ee0d1404d82d6850f11ac47c82b705c109762358670814f09641ce800d0afa156414584130fee0a1c13e8463008e03a42a285190c62149c478845d014e07dc2fb815b02ae026c186825d0572242a143c00d15c215f42ac83ad0a5e110c478828711fd15f6006892688270034209891c85830b04236c27b03c5104e006849f124d104617081cd17b90a1e28c86310bb2003418582e1134a0734046809517ba0a1c20984110e821cfc23685f50af91ce63fb84690fe51cae23587f68e1f1d7c3fd822d101d1aa644e836f112d1a96419836f06ea1e5a098c6a50262286a352c36f06d2285a351c3e70f3e32aa348c2150f41170e1db8a7a84b3003438b85c304b21a84235842e873b0034301839c8d0f11ac02388b48b87096423485c307720f0443245c395820ef442945a38b4621541df88468b470f041e18a808a130dbc1b289d088a7114c10a88a488a71b344d543e5893a1e321d6c04711750e763a4804705871b3423483aa84b3096442b83bd158909661dc83c110d106361f2845282c309ac6ac413186ca289a088c463057d00360e4800c81d31424160400d801a03a44ea89ba81d302bc5bd800d022225b4074836902e61a8c47c411189721ce40b0809d0a1630fc2b940e988c62dec00682590d4a2dec02380e90586119c0c640e988c62dec0068259070a0a24088400d88c6003425c810f026203a2102c05701da0812074c463001a12e408780e901f304b41d440e988c6003425c810f0a460b7c0748c0f0ad60f6407c839d072a15d2074c5a308c6003425c810f05be1c5c0b98b7b0a9603a423184b9021e0b7c0b98523100a32040fa81f70272019c1ec8c2b02be02dc036850d0b861c3c00983ac8b47118c00684a38972227a074c69501d10f8e2ae8559119903a6023807d0a32118c1d583e3042a1c9c44c848d1146225c44986310616102c07443e3915a224443c88b9115e1564251869087571a1c02388b685bf12e4181844104d22b7c0d68419056507ae1f183a8801b00340f582c3808e1b820f5cb7b001a119c023818d8ede085c45b400d8266003205fc72b031900f62978b1a801b00f40068137056e1f0a006cb7b007a04dc006407d8a5625ea01ecb7b08c600f40e38783109e0e544c281ea807b2dec35c855d12b20b0c01e82170f760b7a01ec9590e2e1c6428c8b7b12da1ae42ae81eb075615942d18631017e25bc268803d0a1e15bc32583db00fa241446d82bb11d500f638c86b90aba07d40a8803d0d520b8447c41eb8e2e02fc0f5495996f6152c23184bb0606043c0b98959071e1c3c59c86e492b3118c25d889f821e1eea419c79d06e6286a402c51303b60774384c3fb06251b863b6821711691ae6464846711950b7e3b684670edd07ae0f582150d0e119c44f425989760c0c10d83d304ce096416f8247185d058623184b90e721b8413589ef08363564018868102c11a1e10a88a0858f0b1c402822f12b10b1e11a822d1065044638c81eb042a044443b41eb8e3207ac163446192260dbc47743fd8fc608d443c43ab8756119c44382350fe10b0e38c8717131e0b1c4c886870586118205fc0bf0d7225b21d6c70907fa0eb24eec1ad05b12766500836913f92756058854703ee26f6136825f03c508c6118822d045624b2118c93f046226624ddc04710db04cc1fc42c5858a27141df89ba87d30fa450683bf14350fa61dd83b9140d03d61f4831d01ea317239ac2550e6921460fa81fb015a078a3efc7df14360ef44104849909223641de87e68d1f1a3c3a7445d8a4e118c16081f503ee28e4018864504ba1172427c1d90c6a313c11147c383ea07dc51c89d88f0b2e644364687808e1f8a303c06d0322314a2eec1db0c0d0b0e11a85190c9a17743c280470d0e0b0c45a4785808e22aa343c04702a207ec45588b511660224343475f846a) (ReplayFast.packedGroup 6 0x124a1abc49b0ca210fa04ec09d08210aa625384a5153506be1ab81ae8027004c1e382a9015110b633f8224885310b45848aef06d61f720a9c54109aa054a1fbc55b0aba29ba0d0c1fd10e60fdc576417d82fa10a2055c551181618e430280ab03420b1a217c7550fb905f621786dd02f910fe21f84a9094e12944b2443f887e262c2578a98887f12ac2568968887b12a42568b10885b21d457787dd14aa29e4584861716010c96192895f107110a606c8c0a884f14bc1574079892201e4605407180e2072a1fec3fd1251106e24f849d1239106610b88aa81bb12fc08c40d984c61b7405540c18eea030445e40d781ae037406c8b32832b06440ca806d00e211d2088c0d70221078e0f18930838307040c7441380622fc428b85a108320592208c07d18150cde0098009016d09d631c85d70c760cdc101c2750c6104465c08ba3040604420f6c1a503d904e63a3813881830304480440d81822932201cab10182288a1fec8e3053a24321fdcaaf14c20ffc55d43f785122b4c18583f7010629da1fbc3c10aba08bc58b42bf8fea08bc46641c3812211942038710807f1b440e184c9007d04961e08559093a0afa072c56301ca170c41d40e184ce052c092844717a203821f8c3f110260ecc40843f187820edc4e143ef8fde0edc48142bf857e302a1e7c52d06d2302a1bcc827076e28ca19dc251052105f60be83b90782219a08ec5d702390c061b2823685230de418a833a81cb12842d340e186020f3c20180e101ca0f7c14882d8814f029c4b083b315e10f3657883b710c50eb628489c106d22712137c15d194207d4130826f03c50a465fc82908633055c2b340b58ab2102430a400d816a00340ab86b0841f0fec21f4125879a111c654814b04ce0c04328831908a204941078bef05b10c860ae826b064100d61328034873b08b415742658a8e099413e438984ca078a01acc4b016200d42a3437f8a560aba0dfc1bf0dfd0dee2648a3486730fc41f7403f807e1132190ccf50aae10fc28989e4831b0c140c6431d8a3e1f02129c36f04a50c461b4861282c311dc0b042e1845a1f6a002c0130009031e28c80c6829f0c640a742bb87620aea0f2c55d03c90b0e2ac8cd285830dbc4ba41b5877a06d20cdc4ad03350afe27689f4855f0ee453642ad893a1a2a0ccc55903310a9e292858c852f0f2455c4295896e25e2145c3c90b810a1e36f87d084ff0efc29b427d885a214213dc5df094a1274524427584ea08bc4a94275905a08b4400426384c608d4116883484c7256c1178806848b102418587330819021e1e48086817b1a7c156806f017a1262019c03304e906ce136825f19ea149c4de84290672109a0d7c00d065905f656183bd10a905b61d883bd10bd056e187862c827728741dc8a3e82571ff41de894882232ea40d98ba2817728641dc817c814f258455f409d842e27da043c53f04fa0c743514063961a19cc1e18a90801b09b412f868106ae04aa001c047001a0274001806302220b0c3a4406388c60274001816d0739000e1ce8063001a011c00180a7046a1ce40998249001a000c03180a7046a1ce4099804708d222dc10b87428007011c04e825904fe10540318463000604cc0fa814d03ee056411283f701360fec00b8087152a09ec12782a708e9000e023809d04b209fc23184130005009e454822d10f1000e023809d04b209fc031814d000604ec112802701f602ea013c063029a011c04e825904fe000c09d82bf044a181c54a81f68007018c0a68047013a096413f800d08c6152c00182bf035e0e3c112802701f60fec00b827b17f60a52013c04707fa085c013414d8fa61f9411a887a804f1e1c2b187670eca1da43a7810b0ed5000e12c86a1082a118c135845b087a15a40ac835700061a0413d824f004e0a9c1838c2b0525029e446846911110276006809d075a1a1c04ec09d014e04cc031800d073a0a2c1178083119d029e006854b014e0274031813308d61fc41178083119102ae0558831046a255a055c22d045e200a04ec00d008e056c124408b848a2b6203cc079106e08b44044079845e08d44ae4063813a022c031846900f2011c45b813305810276045814d013a02ac1ce408b873a011c03c826300c611a404588b684c7156445c408b808e018c03c814d08d2098c045828704b21a8428c88ad115609fc1df863107c20b844574287808e04ec2e2408b808e01e404585c4833f1e7410c89a28117011c03c806308d222dc023807901160534231816d033e15742ac8311003a280a0cfc047011601e40a686a10d4a018c23482630a3222cc4da88aa825315742ac8a02811704a403c80470b89009e20a86c1055e009c178808a82530534031846900f2011c09488b6829b011c031846b116a01e603c800d0a96029c0a68289052d00860cf802082b711ac3e3414d850e053414b813302b50a5e031846b00f21f1a143c07900c611ac10b81370ed9053603c800d05d904a6231826b12721054291812880f30e7403c814d08c609ac49c84150a46011c094c25902b209fc1ab828680f30a5c2ac8129052e0534231807902da0c841608310864300741f14311808e09642ac855b082a148c484827f0a7e0ae415fc1590bb90a5e03c814d0d421a641ce8047029a096413f806308d2098c03c82970146056a0d7c54f035e113a14bc5190c62)) (q (ReplayFast.packedGroup 6 0x12dc65782890042049c48287f1119223e445a890f0c2e1db2031c15d00c607d206bc0d7146214c452740d78a6614d457540ab91c6249447981c30ff1026e123828e813308b4277407f922e238c46887f900f30bec0da403f856e00fa031c27313bd00fe29381f7011201fc0fa8151006206b401f8063182a1e8c24483af0a8e01e40638a390d5a0594193814517e21dc429489d701360c9404c80a1015610245f98303097610cc0f8846304a2043c15940ab95da294c5838ad310e62c5453b8aff061615f2050c4dd0325026e2c6809b00061e142a886390bae17ac2e184ad09cd01e623282de80c700fc0fb81f50062054403f808900c61c5c03c871302ca05143b8871901420c9406b89008143163403e87190e2e026e00180fc80f300c463f80e507b2026c0af4063807e07dc0fa80310142331407286ad02ca05143b880bd073201fc144836d00fe07d4662803f03ee00c405080e502ca05143b8800300fa1ab405e89d70e32054406c8063181500fe0fb81f50062054403f8089020600fc03c80c70f861c4c0b287cf028a02ac192886b0712039c0a689e709da04e4323873d0ba6113a0a6c0c707ee159c31885a10c02176465b819281cf02ac192803102ca05143e7847d0e26054404480e713ce13b41c4886b018e18c430085d90342064a073c1450112149c073814c815700c40b2814508fa1c4c0a880890156279c2c6898900fa1f3c0ac855f02f905664c4807d0f9e03f60ac817c8157051404485270156039e2f3863d059e091c16580e7051d01e601f810303ee01fc044885d0e3a03f40558078829b1c7403cc32500f102ae03e80030e3a16340b6898109ca20fa01fc10303ea054403f803f090610fc38b807d0f9e05342c68cd10156247201fc10300fe1c5c0fb8089007e0c9407e807882732bb4583836315a501e62c6892b111e14dc479403f820601fc0fb808902720e4407e858d0e2e01f44b380030a32154431c863f0c76175c0b5860f0b02056413a8203082201e42c189a5058e098c27f803e82b3000c0ac416d800605341f18c0a82b315742ac824d14bd03f620b80fc8273040c03f83d91902126c25980030b1a158a081c07f051204e2055c14d015633442ae88c881fb12cc36940e582b213ea06bc58d11a223cc2ae81a2816f153c44684af11c101fe293807f03ea28e405b83df01fa1ed406b40b780fe02dc06b87b5031a07aa05bc07f016e035e09b87c2816f01fc3e7847d03ee07d401887130d5a06b40a88c270a4e0a241c0849106ae1f2430f82e70b4609441c0828903d2053408883770a3e035c347843680ff07dc0fa803102b202cc09b865b016e039403f87cc81cb07dc08181f502b202cc0d6823b066e05b415880e50972320423b830508021b92072c39912ce01f400189d7029a0394102847a82db105c259816d0a2e10d42da449989322be453980ed10e1170e04588ea86db0db41ba83690ecd0db647b836d0ed517061d887ec881b10343eb45638ac60fbc1d883bb11ad0cd666b833504aa2a12102c20506da169e1b28764840b23d43f588fd11aa0814461451f8eda0db447c44918702147a206c87115f229cc20684908b470304471888f168a1fe21ccc3250731120e479892b11c6245c492891f090624022d0caeb06c62b3a198c551181618e42ae84fd0bae0cc446043998732223a2c6c175122e24041b188f289f713ec384457d880e194a1ccc90d0ff20edc1cc42df897211dc08782de8733243449487f9120222f4468839911c515162ad855d12a9139e442888311020ffc43d448987921e8a0afc52702be12e423b8bfb0d76043c1c7823f07520fb4273857481fb0f7c35d848900de03f459187cc891315141ef84890ae915161ef8b2310810b9614782e5060d13762ea8a730bd215121fdc3fb158912460768b6080df01b403784dc879b12444b584a7132d05b66628778824f05b41e640cf824e033a2b3c3f715c62bd41878a45160a29c4581853303a62cfa020c041099d158e0a684110ab61574462454f8952129c43e45478e5a330a232c15908c906ce0d9865c891f123c24f85d08807147459284030f7d051e582814715c515164388af915ce0ffc581433596da0cd229bc4ed0952147432385d303462bac5348aa715d9147e21e80e083272b9c56581931605113e5878b11161627c42278b0e8a2f125c24984d7198503d638080f48a271ebc53a8a5714c629cc41c81c314f109de3d387af03a6144a0f8c27703e2101c58a45138f4e1ec43ec87cb0f7e14cc284c40706161cd222dc06b144a116c2858770819f033c2ba806d0c1510362068ae689db15742ac8a7689332c0c57c8ae70fae17945264491895e12a455240f187da03c223ac4d5092500ae14a802b0361017e25b805f092e125400486e681cb146460585510b461c8c31c863b01c9018e42186dd00c51196512850b0d961dc2045c9a501150e7e310839e88bf2a7c57489ed15990efe53f83b3077e2a2222ec405038110e621c836506de299a22dc4b1099a13ac365801517cd0dde2ad855d0f560db45324359878e0ddc1ac445188ce094a164c3df16460b2221ec4b517990e2621e8997094a26320d7c3d30bcd02ce05981ae84e709cc1c4444f94e605fc4c6424f8a1a142c12742a985522c44226c4a509562a92221c46b04a5070625a863d0382) (q (ReplayFast.packedGroup 6 0x223c299840b0a3a0c34314409d924624541bf88f0801b178c006408b81da088423f8c30810b253c2578a1280df0964238846d01d10156296825c807f1464312403987020382006c6030019008629f84d30ae1003601f81c90019004e204840b1231003600680130072234447987f9078208bc010403980260f8c006803f0a4e146403e800300de16342a886390c6e19042ff805509862fac01c83af010a09bc045841b0f221fc43f482450fd5022e48d87f51696249a042c8c711861ef4462405580fa000c2c685510c7e160438b807904de2b4402a813880f3233c46388cd11960dec45f406f80260f8c006803f05f201bc45488bb115a22ac3f188af01b222da037c03f05f2004c006813700f21e2c2c4806f000601f41f1826f010a04e420480e707be0f14080829b011602743f988dd0ef61dba04ec09d061623fc3b383730da102760e9878b0a3202d412a820681171fa43b2822f0139021604288c880ff0c340f340798b120f8c21082bf11be2484277892680c70c2c1b1827e8043035c2768929124a22f4468890111e624ac20581d3061614742d5400d807e0c84010800d08aa12f439b83c70512126448b813f11a100360098021007e0c84247800d05121e9448b8901123e24ac3ba851b06d601fa006c00d007d008601f81c90041011645482170ec1008601f801305120c8400687a500fa2b44022802106da212402ac0030aa218fc2c0863902d6157428c85c90f220afc3f987f7037e1f9a010cad1000601f428c88430042154431c87910fe1011614487a50006231c1b688cd1196233c45f84c9008100361c0800d016600540ed8144802700fc25b80450026015422a405f924a2404479858d0a12238a02dc8ad116622ac22888b680ab13345128c3d0a160e6a009c055007e0114009826f0a4e12dc35d8b4709050156009803f008a149c25b86bb02ea00fc00980450a4e12dc35d826f0f9e031c02a805b0fbe2d1c03e85510c7201e402f8adb00c61e4440f405f8aba017a03cca1d10422d2c510405b8a4e00fc25b895100aa01f401f8013008a09bc3e780c70aa218e403c8b470aa218e409c805b024e1e4203cc8eb11e22d2c3f4405b95b620f44228407101501560098527007e12dc02286bb105e09bc29388c900860212022c013007e0114055826f00f202842c680c7011602fc02a871d0ff20fdc11780e5045e035c1fb81d301b62c245828147080e05442bf805b03f503965188a3d148a29541ff84a517bd036e06d8aeb169a2bba06dc3f701ae08bc0e980db01da0ffc1ee85f11a02154c215864c81b72bec5a68b00817f035c02a8acf158e21645118ab10afa2af2050c1030141022e1fb871d107229bc5348a7314e2298c53c83dd06c6042c06d4079802601140ba803f00260114055826f0f9e01e4045807d0e3a02fc2e585d701ca0564081833281cb17ac0ad8b4b01c9056e28c8b4b0f22047448540bf80fa146405f85ca82b30c34185885a81cb290c51d83ff145d02fe38e80bf109a208442580e510a502fe2f58b4b07f5022e03e871d017e23ac2a886390bae022c081c089056e07da055c1c9007d01e60228013007e01e405586b9119210e438e88c1118e231446187e5119e156c252810b079d02ae0ae8afc80f3004c022803f096e149c3774045802600fc25b8527087a15ac1d7804500f2031c0e481370f9e0aa4081891f0156288c527882b14aa28544fb81c30f4d02ae06b805507ee074c0558287080e15fc30a85d511e6095419783350f6102ae1fb8277015624aa081ca6914c61ebc1b3851280f30114293803f096e15ac1d7843d002601f40e487cf00f20564073813713ee018c2ae8c0b020608bc40f41038aba08dc605822f1041039e0738137042e169c3b340e783a6157428c81270206039c46988dd0fce0c34203822f17b9039e2a882370c72074c2ae851902b62d2c426884b01ce214a0adc5d70a32117c55d80e5155d017e414822f00bd056603c8527087a072409cc55d11d624643f888f9123a236c06cc22f152501e60e4807d0a4e12dc2b583af087a01e4042c8c11196230c093828d117d01e652e8a6b10620c3432b81370f59018e25584a51425017e5238a29143a292c5498a0e808b149c01f843d02ba105c02f818702ba277c16b815d03e9004e01f84b70a4e32bc0318013039a0774144856b0f4a205c06683af010a072423e87cf008a0fdc06b82a9081a10a4468851b122e059403c8a31149e20ac187822f167d011601f82890a4e018c25b881703921f3c2b583af0f4a32bc03e80d90486056409c804482b301f409c8158827f035c45e815f1219004e01f813f062e004c0a2c9e503ea055c0f1413f807e018c29384b7195e051462383f701ae056c28d828903921e94214844d11a2245c03c8165146204fc41541658a36057c03cc861165201e4546415f8a36249448087f9080e18ba0adccb10931051601f80630a4e12dc65780d9051215ac0e487a5075e1f3c0a2824302b2011602288af1176053445540458aba19dc51b882514760114505415993fe28144fe89f9029b0bec1884145875e1e9403e8527195e090c09cc51906da154431c86370bc203f408181270f221d3c1fa87ea824f12ac3d441038aba235c3f68907008a242a07ec8c511860fd43b040e7861e2a1a072c40702b5036601f80630a4e) (ReplayFast.packedGroup 6 0x5c1c7806707961154286850f01e200cc2bc83eb090100ce12382e5048200ca00bc0b1063609b412f8319002d00d600680230796149c00f402784de0056011800d004e00541f3801b005900560138023001a005401a853f0796320409684c50c960ea201ac015001a008c1e580270a7e149c652841d09a600dc01a804b008a017c22c846311c6247c49588f30132245a022c023004e14fc2698037001a005401a804b083a149c1e58ca5008a017c22c8463087e1a6402a805a80bf134c29f856f09b6149c08680df01a9016e2ae86af0139012646788c11192231c22188be806b14fc05882a703650056013800d0a7e1054011852700de096415c801504f9009e01a8027001a008c1e58c81093602cc48b88bd11a2238c4478925123e074c299855d077608b4024802d1252017c0bf80b10cba094424289bd01d6318c11081510b5a18040f84049804e238c0598917006a003401183cb19020a7c2cc87cf08fa24ac030848301820bec0588317050a2dfa01ac027001a008c1e58c81025a02cc13284b30daa001401680c9071e012c20188bd11a223cc4478925120224a40e9822d0616161a013c00d00460f2c640849b016600d4024829f005a03b434c80e507c6009a024c035001a008c1e58c81093602cc262859913aa1f3c03e804b08fa0e3c59785510c7201f434c80e5013a183403f4035801a008c1e58c8109660f8c00680b304ca008c1e58c81096600b4074849b00fa000c02585510c7e160434c802700f100b62a085fd07ce03d2013c00300961044013822d01b22212011c00d026600d40068527005a19541eb80dd1306179c011813501da031c4f0853f1542247c46889290812223c116817f19be0b0a011c035001a149c016898307ae179c32a80dd07ee11f401180b313c2247c46888f300b6223c49580491249016e5508b1514a62bfc4ca81d30a660c341168b3e805b016c5bd800d016600b401a809f04de27541fb88d111e6247c49488e3121a0c3462d8255053a028421782fd01a2176c3088577043a2d4a050c255122e1dd41b88d2b0c31016e0068035005a027c13789d500b607243e7405b81c2016a04fc021001a00b425b896304de00d40e482a90f9e016a04ccadb0175016e06383f7117a234447188f3121a247c05f8924805b026400680b3005a00d402d4099801a00d4016809f014211c4293853f082a0262050ccad0141027e00680b3005a027c2b480b701d2289454784cd043e142c1c78493092a1cb40c78007002a00cc5fd835c816f02cc01a800d005a02da05dc5f90c42075205bc3cd07ee234447188f3122e1dd4447892b0a3a0dc411689b4813f0034059802d006a3204259805a80c332f404f80cc80b7316c1fb88d111c623cc48b8775121a223c48f8371061a08b45a9402d81620f5413280e7020a0184665802c806b0034099800d0a4e016c4c18035026a037432a83d70bce26244eb8003008a090c06c80bb0492180c05b40d98a5e085c3b2839d0eb5008e08c8527130603741eb80b10436053c223826701ce0d04082850d05aa008c149834f050215ba03fc5191192221c11685c880b7003402d813316f6003403f80b300b6275429f82430202036400186e101fa085c07c836f0ec90406121853f0096008400186e101f203f6456825308321e5207cc52f042e154407e82530ec5016e006813300fe02cc07680f9020205cc02d410188c6000c0e4845a81f3178c07c40fd8c8217fc31f858111e2075446940f9816603b403f82ed001a04cc02dc05b00fa090c10b87650ec60e4c3b6405b80b622d2076c9d5001900b601687d481cf28e467a40b3826a003204ec88710fa21fc180888080ff0034293807f0a7e1054238809980de0d1203fc26f0132000c4eb807f001a099405980e912ce039c446822d0139039e059800301cd03a625c8477021e03e2073c8a91196231c46088cf06de201467e8173014618dc2f080fc8167275c53e84df12ce02cc05bc003016e244444488ed116e08b408d40b7816e21e4442887f1106222c0e9830d06de08e205bc52b0006146411686331816184455384608167000c46688cb117e231c46280ab881602aa04cc07f001a0994137809902a602ca04cc0e9016e29f428c807d02ea039c2ae80991246244447d888911ba241c17d83dd045a165a04cc55d02ea02dc53e809901da21f4470822d0dd503b62ae80ed122a223448588ff045a0f7415d40ed8aba13bc234822d110a22040a688828133157443f88d3013223c2074c47708b5039e099804480ff1464006852707a20f8424d84b3098201f40db807f077e275c278869d01d2234a03fc00d07c206dc29383d1096612e4260849b0006275c28c80e7020203b445588d310fa237c0e9807f045a161a080c8fb111223b41b2822d082103b64eb807d0a3203a407688bb004e2a4c45740ed80fe074c080822d01d9040644688810b0a222a076c0030a32104416d836511f903a6477887f115a239c472840b053a0c3c31440e7919a232c45f88cf11822314461829d06ca1b4205fc407061a14cc0e980be81cb1ae445488c90a5e23044638393117d038638a878881b7150419c8572806700cc4e981f881b3134c5de40bf84aa185205ac7f10fde1fa412987e6816715042de40ab89920a7417d82ac814313b449288bd11a224a4479890d07fa)))) (q (q (ReplayFast.packedGroup 6 0x2420c80570c6a01241448762806f005c01b400980520022024c0b5045e0122004c09d008a094c03f8005013e1f8444b822f046a224c43b80090c06228c0228253112e114c17d88a10992188c128805e80ff00a4002809f000a01fc3f040058c060012013c897167a2262002c047004e027400b854b1092001401b804500ae12ac0e4847d08a60bec0518b2d00660c1a051c5191945012e025889880af225410a88aa804f011c00b8037004e085445587e310f222dc0aa8057080e066a013c54b000a0274022802707f2212400b8037007a2254129889701460da42f188988147302c14c855b04a20e1437e889a80370f6c00d40a1933208bc406409d808e027204fc2330d9d027609b854b001a0fe204cc3e10a961a1410a89f6811f1a443c7408596d21e5a03dc13707f1009e25684ab04ae009a03bc525035d01be279800080d7148c0214061845e079202dc3c103e50166083808e806f152c2318003006e00843e7403780d6133425881c9038e13ac29d8571187a143c1da83ed044a116a017c751045e1e02015c17f136500260c48295005e00ac004865d180e27a439782aa8063004407f402d92e2326c37e82410179006638782e104661ffa00bc047005a00640428017005a04cc2e34017805200b400c80310392026401b84c1002e148c2b583cb00f6016a018c037003213040168029002e148c4ef80ef155a0f441288077006222cc22988ab115222b4253855d04560b02018c4c10a460f444cd89a3135600c40378550806f0064260802d0a46193c04c821500521aa40148099042a00640e4852f002e154432085ff08a622742678894803300b401480170a9602640308059013a0f540b080371326029400c4037803a08c4094894d006e086404f80a10252253404d40a1877604cc3ca409f82661e7201bc99b134626ac1dd8036813b026402c854b0b7e02640168061003a00a402c823102520fa44a680170137302c037c52900cd01660168061013200a400b821500de016400e8215091a1c9c29785190aa218e402286950eae2252037c06100520264016801d042a1234393852f002e227444b8695055d01864ef826b00de026403080778a9616fa030c02d00de00a404c8aad00c20fa44ef82510966005c291856b013608c433d80768137019c08b86aa80df277c1358099042a01bc01486a880df00a404c8aad042a14bc4ef8251002e01bc2a84099826a00b2042c4c112c5020e1dd8ca280c30184042407b898219ea03cc55b0aba27fa03bc323066101be45288950062227202cc3d51326029469840318c7e160431c85b9006100b60168059115a00b402c8029002e152c03b806f08a60fe43f188b9112208cc04b8125026e16fa03bc0590052005c3858aad07f21f8c45c88ab11220c8c1198559094201e202cc02d0052005c2978217042a1d7444b807b00de114c02c836f00ed01661f28551026e016203dc02d0052085444b87e1112a2ab403d807f846a072443b407b842a00a445184a10ab2085c3ae852f002e01e61578077826e011202cc63f0b0218e402c84cb112901be014845313be09440168029002e152c037859500ee171c45688ab0fc6129c1198097026e01142df824d058101de00b8029005a2244037c52f042a225c1fc8895026e01141b785510c8217fc26740618952129c4a0403b846608ac40e402d8052005c01d826b02c2277c016804500c2017c36688ab0fc622dc45c831d05f60e7a02fc05f0089018610a805f912a229445188a107f20bec264840b0b9e0ab414e889a80b7268c4d5899b134e228c05589a080b322743f788d9063a244a025c215115d01166a6889c807709ac196850d00cd00de28c8c0b0b9214a4297899b0176268a01ac12f002900be14a802f036100c630c8a350536131c0a1402d88e224e2014c54b0001009e25584ad1281005e2318b35000500060238000801f22141dc887e800b1924000c00103b20034051800118a600040ec8005085a003405680170a82149c01381850302003c18f824b06720d7a013c0170a8200040ec85270c6a32340188141063e01ec2094017800207642938223044a003406184e301e6009c3db8185090210ec13c802d0bf600cc0e4853f010607641128023002e093c23e825f071e00a2019c2eb05d215d2016c1a907a1009e000800d004e076411184e3044a062c3594027826a0032011c3a30b6d003600081d90446008c0d2800c80330db400c40238002020c0ec8225044600340a0800500621c4c32d81950966205c09140198eea24041b58916802f09842ab400d8c6a0002002cc8d0003008c30d8603001a001401183cb0a4e2fac0068133002e00340028655004607a442e80cf0f9e11f409a802d0d7e05dc00080b1071e012c30f81108003195442e87cf08fa00ec35683cb19020ad41c8852706860e3c0258b5b004e2ea45d18b81176a05bc09e8077006600d43218bb3000200dc00c83a10b1500de08f82d5005100d65dc856f05020d245d940338a1a0e94321856d17662eac5dd844b024100b60068023000a195442e813508fa0f2c64081fb01620e3c01381f50a2a044c6024027859a0b4404d4001847a000402c4017800a008c2938042800b00340998004802b135c26a8072800b008c0068015006a00b430180b3001a008c00a8035000a009c1e5845508fa) (ReplayFast.packedGroup 6 0x1202034c9e30772271a030c00f0d320ebc12d401d95960ee458140098012007202ec8ad077222ca018c3d70a462faa005c53d183214e4018800a80b320ac04b8a228093240410a8898805f080420f402b8a7a00bc0158c20808722f41aa88a6807f05fc0ce8c850e4900f623c8d1280770d3468c4037922e0ee4479400b83ae00dc611800b02ae192201cc03911d20ecc48140398762084201bc1d7007200dc0fc8a3904123324105806d019500e60eb8649184602b43228208806f2acc005c20b04120454005403187063082017c1df0102341a015c1df01c5009e40d89b7046620e2011c30b0d85006e4f5848b139d002625a83d718ca002200cc54b0002001e4368006802f0fac150401185e60bd42ba400d87d6136467f4009854a0d4a003c54b001a001c2358453000e119c00b800308e60eaa003c54b001a001c0048215002e004403d83d3065201141b48267004d004600380990161001e0048215002e001c03386030a1e140c2858783044608941f9817b0036228c01b84530d4e2282003c009042a14bc00b80070a4a0f4c0088beb0032027c01185510c7218140b5802f062e0174451848d0dfe302c128865d05160a6c2bb80a3077a00aa017c0190141008e00380170072002410a8017059226c400880070a4a0f4c5f5809f003214bc605889b076e1f82008c0070a4a16a400b40078012085429780071146123424f80110d0600bc6054011802e004454180668023002410a80071146004424680190812127c297851b0aa21bfc605863907e202a4052816b07be18b4554832b12662a9c4e440118392002410a807b0d06001c451849f091a14bc00c8c0a800f002410a852f002e146c00886830046154431c80070136010c4d885c9005f224c11787e0800f154432085ff0c721a0c00b851b0032027404f807f05321e4415282511366001c16e40238012085400886830a5e005c0e48069003226c4605852f0a3612b42a88933125e24d408e86388023002410b8215002e0b244d883f1015e004409b802e8023026c69b8009802e01ec00480670a82018409840098012005c008852507a630540338beb00ee143c3c18c0f04460fcc66d803b00610046004807b002e10943ef80670a1e140c28585290a821e0c111822503720fcc019801b006e09ec01185510c7200ec07f80110322069c05582d904a2325201dc3c907d6167201bc1b90c4e07241e48b2a803712d400a82a2801301ec00b8059003600f429283d3007e2fac004803b006e0da45a7821b0092024c516403b802e00242a683610076146c0438079009218c42d2821b13b207445b1814b004202241848add167e05544a5400984360022043c2a512e101861b0834a807b01ec058801b80b200ec03d80170a3600f429283d317d600fc03080790092021c37d8c0b0c6613d4296801b0c120554218833b1289021e01d80170a3600dc1e78c0b0c6618c42b284f50c12167c2d285b3086209441488a2d1a72208c4a2810913f9018601e8017169e016201bc4251482268c5008827139600dc4a4403f8a4a005c1e98beb095a21e201ec03b00f61f7c0438079011e02cc01e86fb181613dc27c806100f2146c3ef803b0c9a17c42b285b3114620344cc899d134226ac045803e807b01ec043808f0fbe00ec03c86fb181613dc0308b7b007902ce03d8087011e01e43ef803b0a361bec60584f7003601860f78b170155006e27b880d133200f44d0801b00c1023e256808f01371294229408f8392252449f8943125a1ff44a38097169205cc2ea897f1289021e00b807b0fbe021c04781290076026a049c71b1289023e3ef803b096a2b5c1528b2100fa10442ae84fd0126160c4fd4087802e0f2424d856b010b140c033405980f6005c0cf805906ea02d43524059810e01ec01d801700b214941e98beb010a01e40248c0b043602ea042c01700b2067c01d8679025226a404286dd18160ef40958155101902161ac80ba80b300ec3ef805900f20212043c4a5095a0d440e480b280b31f7c01d801700b204a44d4849f181613dc29580bb016e021c04740598fbe02e401d80170a9601a456b8351071e02ec2528c0b0aba2c7c02c881c817714b469c82190f31021660584f7016e02143bf86c30ea502de10c880d0b22267204cc1370131002600489a2816b0da410d879881671ddc10c892c816302ac1b78044815722b410a8896815320641e089cc814b203c1e089ae805700ac49b40a3901e05fc3fd404389860a9402185030a0a125c0c1857a813f129404f40a1986e01fa02ec3d3062e0a9414b80a904a2004422e8430800f11bc02e8511000e070204fc4ad1275027600c87fb101e20344088815095a1574213407f8a36172437989b102aa151201dc03b014101261bc83bd0091017e1f783bd0b8101261d88824802f152c2128001002d00de19f81fc802f015c00b846b0092001401b86cc8093005c002854b197200de0e48162802f005c1e184ab000a05442a58037046608540b183f903921b343d9873d0de622e4310807b008a16fc1b48a35115e131c18a84231632059a01bc005006e08bc0b1889300ce069435a403780f60f0c255800502a20fe402282530df6225c4b983691132150418a8b19164d005e36787e080130da44cf4005808e001400b854b001a08a2002c047000a027400b807f006e)) (q (ReplayFast.packedGroup 6 0x1f41128397197a2a543e7847d17062d7c5d28bad018a2e52005c61d122e009c4688bdd19da0744005400d80de00042798003121a001c48b83db07ba15cc2a0802e8013001c002806f09e600dc000812f00e2072c0de8bc8800f01bc2798137006d000e03784f3006e04dc037800500361464279803702660004023804500be001c2f1802f00aa0da400185510c76002410a889b0fc2018443b4009916221e403087e2800701bc001846900420eaa003c5e300de13cc0e28037025e04cc000805f008a001400d8007008e00bc02a836900622aa42b985750032142c263803509c2118c020827100ae09a44ee8396800b01bc002800709e600dc02381370002071c5bd847700310016000806f09e600dc0238b7b02e601d401781c9000a15a403387bb0a1600cc26884eb0aea118c17784931252243445e88a7111e0c3c0cc8477123d00165bd84f3124a01bc01b8047026e00040dd8067025e140c1ca8bc918ce32943138575002213a417783fd08890006037807b00022fa41c6801c800301bc01b8001000a00240034005800201bc01b8009000a30f41f583ed0751002623b84a2800b01bc00081c902c60b4c4948b7b000a234401b800d001205fc447400d8aea0fac3dd4009808e1f145ed8b8b171a07fc45e400180de00dc00b861b005e00140998001001a118c0048917004e01b4468855d003e238c5a78029004a01bc494849d004600ba014c1e100d611f200fc4a700d1005e30e871f0d8d0026006846300de186c0178001008e011400d83690a5a154432085ff0012133c02b4009800201bc01b80070e3e002430d802f0a5a01141b4800d08c6005c5728574802f01bc0038037026609a40d5800d08e2007c28680170ef9007e0de8448801b007c554800d0051008e27688a711e6008c3fc402987da136c039402586c20d8c01488f2803f01bc30d802f000a00dc099800100561494021871f1952173c18b83c7005a0cf43e78007003e0b4c0b18b930096009403c8b668057012401e861d0012011c03a802f00ee16340158925004e23cc45388d100720c2c0e7855d169a247a015c02b042a154434987e11142225c4498639045e0c2c2c1855d0bae13bc316808d012a00ea024c03d0012011c03a802f0b1a22f43f188ad1122025c398403d808e00f403b88bd08d222da01ec7cf005e01dc2c68039042a1d2201cc8f3114e23443fc830b039e1574361805b094e054422088e2805f012402388ae800b01bc01b81330c3600040238067081e180c287850b037604bc1128223197a03ec1f983eb002e15d402e84d109aa276c0388005030a245c494820f0f9e11f40178a23146228540318a4c8033036c0378555006e04bc099805f008a001c19180310ae615d428584c7006a006400185510c7e0e542c08077146a26e402b403187b6150c5f682f70286006401c402b80de011c015869b042a1a5a015c02b19d61af2015c03100fe1af40378be9057a0144015807b07061992015c3b100ca2fa41b0816900561d74048867d007a1b6c1eb8c60807b2fa41b08053009e2d64374837d007a1b8c02c86d88057014c0278c310be616cc2f785cd0bda17645f483610d1209442f88169061a14742ad8521009a0bfc04b81490cc219640158ac90cbe198c5ac893d0cde19d41be83130cce10142804051857a01ec3354031809e0134037807f09e61bc40408703029216c42c980310d1a0ef41718065102e1c82018c06f0de2020438181490b5e18442e6859f009a01441e580830e8a1b1464c86d70e9600c414f870d07161d32041c06f0a4631dc688870d07760192040c06f081e186c39480810d1a03dc3ac8c7b01e2089c243857081031bc4027804d077a019440b8721012e163c171407f80de1cec44e8be9008e1be4109838d0cd901ee27980d3006d012e0388307047d00660ba807f0032011c025836900f5012e023807f009501ee44e821500f501fe00c828902e901f60f686ed044501ee03d8387148901ee144804480f30d1c1418b9080530c5c0a5802c803b00742798774803300a400c407780f224aa036c06f00ee01b203cc06f003501de03788a5008e2fa445d838d04261dca00bc3c9002d01d603e80d680db006c495406985f6020a030c55b15e50116023804480030f7c09b859b000101761f582f11675016638383f480870e0c1c28000807f01644d64001800200da01cc0030d9100762a58029003900de02383f90085007602389768037011c2294019808e0fe2009c4b708e9003e0bc853f01a9002e1d6801a80131a640058009008e00642a5813b042a00040344007808e001c114400b98ee0d6a004c0370d320ebc1ad8c61097e002400781330015003e00e889d0772225a004c00906b60834030835b137e1bd4007817f0a720ebc01c8c61097e157c2b0805d0dee004c0e984c913e214cc0b886110c5603ac18483a708ae305a004c01d00720d6c0078197007e0024036403f80de0b1200ec35b003a31dc27986d4803b00fc00e804702760af45df83b911d500fe01c835b007e0214688403f806e1a640078039032e0d6c00484b500da00fc030406d918e0ee4460403f801e055401f84c7182d018647783b91225003e023806d001d00c65f5812d0a0a005403a400f86b61a64007803100c2278400c80a680db1a64007835b075e2fac283801701e2) (q (ReplayFast.packedGroup 2 0x3c49280110aea0054494849d081616ec47187a5001601f41128397197a2a543e7847d0a9200fc5ae401180de13cc01b8009025e011c00080070bc6349429f84810006249428181c50a1a003c294850b0a1e2434017830f001a156c002806d0266311c2a1856d002624a424e84c9081616ec47187a50016) (ReplayFast.packedGroup 1 0x378047000213cc01b8133000a000c0368007188e24342ad800d001207142f1812f005e0c3c692850d0a1e140c28585290a7e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20256 : (runProg 6 (evenMask 217) (s20256,get4 s20256 0) p20256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h64 h69 h84 h94 h95 h96 h100 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s20256 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1347 28),Z5424,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u80 Z2493 80),Z3763⟩,⟨⟨(R u65 Z424 65),(R (R Z5064 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1817,Z5713,Z1817,Z1817⟩,Z2740,Z4082⟩,⟨⟨(R Z649 u69 69),(R (R Z5163 u20 20) u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u100 Z2067 100),Z5835,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2948 57),Z4411⟩,⟨⟨Z1051,Z5289,Z1051,Z1051⟩,⟨(R u100 Z2279 100),Z7288,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3335,Z4785⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4956,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1472,Z5470,Z1472,Z1472⟩,(R u121 Z2548 121),Z3827⟩,⟨⟨Z476,(R (R Z5083 u20 20) u84 84),Z476,Z476⟩,⟨Z1899,Z5747,Z1899,Z1899⟩,(R u62 Z2780 62),(R (R Z4147 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z5183 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z2125 121),Z6181,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2992 121) 126),Z4583⟩,⟨⟨Z1101,Z5319,Z1101,Z1101⟩,⟨Z2334,Z7622,Z2334,Z2334⟩,Z3533,Z4808⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z1692 65),Z5490,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2612,Z3863⟩,⟨⟨Z503,(R (R Z5105 u20 20) u84 84),Z503,Z503⟩,⟨Z1937,Z5769,Z1937,Z1937⟩,(R u126 Z2816 126),Z4195⟩,⟨⟨(R u65 Z843 65),Z5211,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2187,Z6911,Z2187,Z2187⟩,(R u127 (R u121 Z3056 121) 127),Z4683⟩,⟨⟨(R u71 Z1171 71),Z5373,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2367 62),Z3645,Z4868⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5034,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u100 Z1741 100),Z5548,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2665,Z3995⟩,⟨⟨(R u80 Z577 80),(R (R Z5145 u20 20) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u7 Z1984 7),Z5799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2899 u64 64),Z4275⟩,⟨⟨(R Z911 u84 84),Z5258,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2242,Z7186,Z2242,Z2242⟩,(R u62 Z3189 62),(R (R Z4754 u20 20) u84 84)⟩,⟨⟨(R u121 Z1276 121),Z5395,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 Z2433 127),Z3716,(R (R Z4905 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5455,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨Z440,(R (R Z5068 u20 20) u84 84),Z440,Z440⟩,⟨(R u100 Z1859 100),Z5727,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2748,Z4107⟩,⟨⟨Z657,(R (R Z5168 u20 20) u84 84),Z657,Z657⟩,⟨Z2083,Z5850,Z2083,Z2083⟩,(R u121 Z2953 121),Z4539⟩,⟨⟨Z1058,Z5299,Z1058,Z1058⟩,⟨(R u100 Z2285 100),Z7337,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3380,Z4791⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4960,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5475,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2563,Z3831⟩,⟨⟨Z481,(R (R Z5088 u20 20) u84 84),Z481,Z481⟩,⟨Z1914,Z5755,Z1914,Z1914⟩,(R u62 Z2787 62),(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5188 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2136,Z6271,Z2136,Z2136⟩,Z3018,Z4615⟩,⟨⟨(R u88 Z1106 88),Z5323,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2345 u125 125),Z7683,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3585,Z4816⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5009,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z1700 65),Z5495,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,Z3874⟩,⟨⟨Z540,(R (R Z5109 u20 20) u84 84),Z540,Z540⟩,⟨Z1951,Z5775,Z1951,Z1951⟩,Z2826,Z4219⟩,⟨⟨(R u65 Z851 65),Z5215,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2207,Z6920,Z2207,Z2207⟩,(R u121 Z3060 121),Z4714⟩,⟨⟨(R u96 (R u88 Z1223 88) 96),Z5377,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,(R u126 Z2382 126),Z3672,Z4872⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5039,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u100 Z1750 100),Z5557,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2671,Z4018⟩,⟨⟨(R Z596 u92 92),(R (R Z5150 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u71 Z2012 71),Z5808,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u88 Z2917 88),Z4291⟩,⟨⟨Z915,Z5265,Z915,Z915⟩,⟨Z2248,Z7219,Z2248,Z2248⟩,(R u126 Z3207 126),(R (R Z4760 u20 20) u84 84)⟩,⟨⟨Z1288,Z5400,Z1288,Z1288⟩,Z2440,Z3733,(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4942,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1393 u95 95),Z5460,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u57 Z2524 57),Z3799⟩,⟨⟨Z453,(R (R Z5073 u20 20) u84 84),Z453,Z453⟩,⟨(R u100 Z1866 100),Z5734,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2761,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z677,(R (R Z5173 u20 20) u84 84),Z677,Z677⟩,⟨(R u57 Z2100 57),Z5860,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2961 121),Z4559⟩,⟨⟨(R Z1072 u69 69),Z5304,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2295,Z7550,Z2295,Z2295⟩,Z3455,Z4796⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4973,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u62 Z1518 62),Z5479,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2581,Z3839⟩,⟨⟨Z485,(R (R Z5094 u20 20) u84 84),Z485,Z485⟩,⟨(R Z1922 u69 69),Z5759,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 Z2800 126),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5197,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z2157,Z6751,Z2157,Z2157⟩,(R u57 Z3032 57),Z4639⟩,⟨⟨(R Z1127 u94 94),Z5332,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u62 Z2351 62),Z7822,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3595,Z4857⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,Z2646,Z3878⟩,⟨⟨Z545,(R (R Z5113 u20 20) u84 84),Z545,Z545⟩,⟨Z1956,Z5783,Z1956,Z1956⟩,(R u127 Z2859 127),Z4239⟩,⟨⟨Z864,Z5220,Z864,Z864⟩,⟨Z2222,Z6947,Z2222,Z2222⟩,(R Z3092 u64 64),Z4735⟩,⟨⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2390 126),Z3679,Z4883⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5045,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1756,Z5570,Z1756,Z1756⟩,(R u100 Z2695 100),Z4034⟩,⟨⟨Z629,(R (R Z5154 u20 20) u84 84),Z629,Z629⟩,⟨(R u71 Z2019 71),Z5817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2936 57),Z4307⟩,⟨⟨Z943,Z5271,Z943,Z943⟩,⟨Z2255,Z7225,Z2255,Z2255⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R Z4764 u20 20) u84 84)⟩,⟨⟨Z1305,Z5410,Z1305,Z1305⟩,(R u127 Z2446 127),Z3739,(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4949,Z35,Z35⟩,⟨(R u28 Z1410 28),Z5465,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u121 Z2541 121),Z3806⟩,⟨⟨Z461,(R (R Z5079 u20 20) u84 84),Z461,Z461⟩,⟨(R u100 Z1870 100),Z5740,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z2771 u125 125),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),(R (R Z5178 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u121 Z2117 121),Z5963,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2966 57) 62),Z4575⟩,⟨⟨Z1081,Z5313,Z1081,Z1081⟩,⟨Z2320,(R Z7602 u95 95),Z2320,Z2320⟩,Z3503,Z4804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4977,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z1663 1),Z5484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2607,Z3859⟩,⟨⟨Z489,(R (R Z5098 u20 20) u84 84),Z489,Z489⟩,⟨Z1928,Z5764,Z1928,Z1928⟩,(R u126 Z2809 126),(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u80 (R Z806 u72 72) 80),Z5204,(R u80 (R Z806 u72 72) 80),(R u80 (R Z806 u72 72) 80)⟩,⟨Z2171,Z6889,Z2171,Z2171⟩,(R u121 Z3046 121),Z4666⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),Z5363,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u62 Z2360 62),Z7849,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3620,Z4862⟩⟩,⟨⟨⟨Z269,Z5019,Z269,Z269⟩,⟨(R Z1734 u36 36),Z5542,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2661,Z3975⟩,⟨⟨(R u28 Z556 28),(R (R Z5141 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1972,Z5790,Z1972,Z1972⟩,(R u127 Z2868 127),Z4255⟩,⟨⟨Z899,Z5230,Z899,Z899⟩,⟨Z2238,Z7040,Z2238,Z2238⟩,(R u62 (R u57 Z3129 57) 62),Z4747⟩,⟨⟨(R u121 Z1268 121),Z5390,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2396,Z3710,Z4896⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5058 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1792 100),Z5584,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u100 Z2706 100),(R (R Z4050 u20 20) u84 84)⟩,⟨⟨Z641,(R (R Z5159 u20 20) u84 84),Z641,Z641⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,(R u57 Z2941 57),Z4343⟩,⟨⟨(R Z968 u84 84),Z5278,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2272,Z7266,Z2272,Z2272⟩,Z3317,Z4774⟩,⟨⟨(R Z1339 u94 94),Z5420,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2478 u16 16) u64 64),Z3759,(R (R Z4919 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4931,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1349 28),Z5427,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2501 u128 128),Z3775⟩,⟨⟨(R u65 Z427 65),(R (R Z5065 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u100 Z1848 100),Z5715,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2741,Z4083⟩,⟨⟨(R Z650 u69 69),(R (R Z5165 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u100 Z2068 100),Z5841,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2949 121),Z4415⟩,⟨⟨Z1053,Z5290,Z1053,Z1053⟩,⟨(R u100 Z2282 100),Z7292,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3337,Z4788⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4957,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5471,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u121 Z2551 121),Z3828⟩,⟨⟨Z478,(R (R Z5084 u20 20) u84 84),Z478,Z478⟩,⟨Z1900,Z5748,Z1900,Z1900⟩,(R u62 Z2781 62),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5184 u20 20) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u121 Z2126 121),Z6183,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z2996 121) 126),Z4594⟩,⟨⟨(R Z1102 u24 24),Z5320,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2336,Z7628,Z2336,Z2336⟩,Z3534,Z4809⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z1694 65),Z5491,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z3866⟩,⟨⟨Z509,(R (R Z5106 u20 20) u84 84),Z509,Z509⟩,⟨Z1945,Z5770,Z1945,Z1945⟩,(R u126 Z2818 126),Z4199⟩,⟨⟨(R u65 Z845 65),Z5212,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2188,Z6912,Z2188,Z2188⟩,(R u127 (R u121 Z3057 121) 127),Z4686⟩,⟨⟨(R u71 Z1174 71),Z5374,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2368 62),Z3663,Z4869⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5036,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1743,Z5549,Z1743,Z1743⟩,Z2666,Z4007⟩,⟨⟨(R u80 Z579 80),(R (R Z5146 u20 20) u84 84),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2900 u24 24) u64 64),Z4279⟩,⟨⟨(R Z912 u84 84),Z5261,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2243,Z7202,Z2243,Z2243⟩,(R u62 Z3193 62),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),Z5397,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u127 Z2435 127),Z3718,(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4935,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5456,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u57 Z2518 57),Z3782⟩,⟨⟨Z444,(R (R Z5069 u20 20) u84 84),Z444,Z444⟩,⟨(R u100 Z1860 100),Z5729,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2749,Z4111⟩,⟨⟨Z658,(R (R Z5169 u20 20) u84 84),Z658,Z658⟩,⟨(R u57 Z2086 57),Z5855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2955 121),Z4543⟩,⟨⟨Z1064,Z5300,Z1064,Z1064⟩,⟨(R u100 Z2286 100),Z7489,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3417,Z4792⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4964,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 Z1507 62),Z5476,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2566,Z3833⟩,⟨⟨Z482,(R (R Z5091 u20 20) u84 84),Z482,Z482⟩,⟨(R Z1919 u69 69),Z5756,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u62 Z2789 62),(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5190 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2141,Z6379,Z2141,Z2141⟩,(R u57 Z3020 57),Z4623⟩,⟨⟨Z1108,Z5324,Z1108,Z1108⟩,⟨(R Z2346 u125 125),(R Z7792 u95 95),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589,Z4818⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5012,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u65 Z1701 65),Z5496,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2632,Z3875⟩,⟨⟨Z541,(R (R Z5110 u20 20) u84 84),Z541,Z541⟩,⟨Z1952,Z5777,Z1952,Z1952⟩,Z2852,Z4223⟩,⟨⟨(R u65 Z853 65),Z5217,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2212,Z6925,Z2212,Z2212⟩,Z3071,Z4715⟩,⟨⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),Z5378,(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,(R u126 Z2384 126),Z3674,Z4874⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5040,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u100 Z1752 100),Z5560,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2677,Z4019⟩,⟨⟨Z599,(R (R Z5151 u20 20) u84 84),Z599,Z599⟩,⟨(R u71 Z2013 71),Z5809,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2925 u128 128),Z4298⟩,⟨⟨(R Z916 u84 84),Z5266,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2249,Z7220,Z2249,Z2249⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u28 Z1291 28),Z5401,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u127 Z2441 127),Z3735,(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4944,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1397 28),Z5461,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u57 Z2525 57),Z3801⟩,⟨⟨Z456,(R (R Z5074 u20 20) u84 84),Z456,Z456⟩,⟨(R u100 Z1867 100),Z5735,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R Z2766 u125 125),(R (R Z4125 u20 20) u84 84)⟩,⟨⟨(R u80 Z679 80),(R (R Z5174 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u57 Z2102 57),Z5863,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2962 121),Z4562⟩,⟨⟨(R Z1073 u69 69),Z5307,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2316,Z7562,Z2316,Z2316⟩,Z3456,Z4797⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4974,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1519 62),Z5481,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2582,Z3840⟩,⟨⟨Z486,(R (R Z5095 u20 20) u84 84),Z486,Z486⟩,⟨(R Z1923 u69 69),Z5761,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2803 126),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z5198,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z2159,Z6762,Z2159,Z2159⟩,(R u57 Z3033 57),Z4642⟩,⟨⟨(R u7 Z1141 7),Z5333,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2354 62),Z7828,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3596,Z4859⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5016,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1720,Z5504,Z1720,Z1720⟩,Z2652,Z3879⟩,⟨⟨Z546,(R (R Z5138 u20 20) u84 84),Z546,Z546⟩,⟨Z1957,Z5784,Z1957,Z1957⟩,(R u127 Z2862 127),Z4243⟩,⟨⟨Z871,Z5225,Z871,Z871⟩,⟨Z2228,Z6953,Z2228,Z2228⟩,(R Z3118 u128 128),Z4736⟩,⟨⟨(R u57 Z1248 57),Z5384,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2391 126),Z3696,Z4887⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),Z5052,(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨Z1758,Z5575,Z1758,Z1758⟩,(R u100 Z2698 100),Z4035⟩,⟨⟨Z631,(R (R Z5155 u20 20) u84 84),Z631,Z631⟩,⟨(R u71 Z2021 71),Z5819,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2938 57),Z4330⟩,⟨⟨(R Z964 u84 84),Z5273,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2258,(R Z7260 u95 95),Z2258,Z2258⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R Z4765 u20 20) u84 84)⟩,⟨⟨Z1313,Z5412,Z1313,Z1313⟩,Z2449,Z3741,(R (R Z4916 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4950,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5466,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,(R u121 Z2542 121),Z3808⟩,⟨⟨Z469,(R (R Z5080 u20 20) u84 84),Z469,Z469⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,Z2772,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨(R u80 Z691 80),(R (R Z5179 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u121 Z2119 121),Z6055,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2970 57) 62),Z4579⟩,⟨⟨Z1084,Z5316,Z1084,Z1084⟩,⟨Z2323,(R Z7603 u95 95),Z2323,Z2323⟩,Z3527,Z4805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5002,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z1669 1),Z5485,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2608,Z3860⟩,⟨⟨Z491,(R (R Z5099 u20 20) u84 84),Z491,Z491⟩,⟨Z1930,Z5765,Z1930,Z1930⟩,(R u126 Z2812 126),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z5205,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2183,Z6895,Z2183,Z2183⟩,(R u121 Z3047 121),Z4667⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),Z5366,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u62 Z2362 62),Z7851,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3632,Z4863⟩⟩,⟨⟨⟨Z293,Z5021,Z293,Z293⟩,⟨(R Z1735 u36 36),Z5544,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2662,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u28 Z560 28),(R (R Z5142 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1973,Z5794,Z1973,Z1973⟩,(R u127 Z2869 127),Z4271⟩,⟨⟨Z907,Z5231,Z907,Z907⟩,⟨Z2239,Z7168,Z2239,Z2239⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u121 Z1270 121),Z5391,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2401,Z3712,Z4899⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5059 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1794 100),Z5709,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u100 Z2709 100),Z4055⟩,⟨⟨Z644,(R (R Z5160 u20 20) u84 84),Z644,Z644⟩,⟨Z2044,Z5830,Z2044,Z2044⟩,(R u57 Z2942 57),Z4395⟩,⟨⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R u100 Z2273 100),Z7267,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3323,Z4775⟩,⟨⟨(R (R Z1340 u92 92) u94 94),Z5421,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R Z2480 u16 16) u64 64),Z3760,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4932,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,Z5428,Z1358,Z1358⟩,Z2507,Z3776⟩,⟨⟨(R u65 Z430 65),(R (R Z5066 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u100 Z1855 100),Z5723,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2743,Z4095⟩,⟨⟨(R Z651 u69 69),(R (R Z5166 u20 20) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u100 Z2073 100),Z5845,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2951 121),Z4522⟩,⟨⟨Z1054,Z5294,Z1054,Z1054⟩,⟨(R u100 Z2283 100),Z7308,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3351,Z4789⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4958,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5473,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,Z2560,Z3829⟩,⟨⟨Z479,(R (R Z5085 u20 20) u84 84),Z479,Z479⟩,⟨Z1905,Z5750,Z1905,Z1905⟩,(R u62 Z2783 62),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5185 u20 20) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u121 Z2128 121),Z6217,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2997 121) 126),Z4595⟩,⟨⟨(R u88 Z1103 88),Z5321,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R Z2342 u125 125),Z7632,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3566,Z4810⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z1695 65),Z5492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2619,Z3868⟩,⟨⟨Z514,(R (R Z5107 u20 20) u84 84),Z514,Z514⟩,⟨Z1948,Z5771,Z1948,Z1948⟩,Z2821,Z4211⟩,⟨⟨(R u65 Z847 65),Z5213,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2189,Z6915,Z2189,Z2189⟩,(R u121 Z3058 121),Z4687⟩,⟨⟨(R u96 (R u88 Z1210 88) 96),Z5375,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,(R u126 Z2377 126),Z3670,Z4870⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5037,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1746,Z5551,Z1746,Z1746⟩,Z2667,Z4011⟩,⟨⟨(R u80 Z583 80),(R (R Z5148 u20 20) u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u71 Z2007 71),Z5803,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2904 u24 24) u64 64),Z4282⟩,⟨⟨(R Z913 u84 84),Z5262,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2245,Z7208,Z2245,Z2245⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u121 Z1279 121),Z5398,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 Z2437 127),Z3719,(R (R Z4907 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4937,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1391 u92 92),Z5457,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2521 57),Z3783⟩,⟨⟨Z447,(R (R Z5070 u20 20) u84 84),Z447,Z447⟩,⟨(R u100 Z1861 100),Z5730,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2755,Z4115⟩,⟨⟨(R Z674 u16 16),(R (R Z5170 u20 20) u84 84),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u57 Z2089 57),Z5857,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2956 121),Z4547⟩,⟨⟨Z1067,Z5301,Z1067,Z1067⟩,⟨(R u100 Z2288 100),(R Z7503 u95 95),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3427,Z4793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4969,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 Z1509 62),Z5477,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2572,Z3835⟩,⟨⟨Z483,(R (R Z5092 u20 20) u84 84),Z483,Z483⟩,⟨(R Z1920 u69 69),Z5757,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 Z2790 62),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5193,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z2145,Z6683,Z2145,Z2145⟩,(R u57 Z3021 57),Z4627⟩,⟨⟨(R u88 Z1114 88),Z5325,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2347 u125 125),(R Z7796 u95 95),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3593,Z4820⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5013,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2634,Z3876⟩,⟨⟨Z543,(R (R Z5111 u20 20) u84 84),Z543,Z543⟩,⟨Z1953,Z5780,Z1953,Z1953⟩,(R u127 Z2853 127),Z4227⟩,⟨⟨(R u65 Z854 65),Z5218,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2219,Z6926,Z2219,Z2219⟩,(R u28 Z3081 28),Z4723⟩,⟨⟨Z1235,Z5379,Z1235,Z1235⟩,(R u126 Z2386 126),Z3675,Z4877⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5043,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u100 Z1753 100),Z5562,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2689 u20 20) u36 36),Z4023⟩,⟨⟨Z609,(R (R Z5152 u20 20) u84 84),Z609,Z609⟩,⟨(R u71 Z2016 71),Z5812,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2933 57),Z4305⟩,⟨⟨Z932,Z5268,Z932,Z932⟩,⟨Z2252,Z7222,Z2252,Z2252⟩,(R u127 Z3254 127),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u28 Z1300 28),Z5404,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u127 Z2443 127),Z3737,(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4945,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1398 28),Z5462,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u121 Z2535 121),Z3803⟩,⟨⟨Z458,(R (R Z5077 u20 20) u84 84),Z458,Z458⟩,⟨(R u100 Z1868 100),Z5736,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2767 u125 125),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u80 Z680 80),(R (R Z5175 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u121 Z2112 121),Z5864,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2963 121),Z4563⟩,⟨⟨(R Z1074 u69 69),Z5308,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2318,Z7566,Z2318,Z2318⟩,Z3458,Z4802⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4975,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1520 62),Z5482,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2585,Z3854⟩,⟨⟨Z487,(R (R Z5096 u20 20) u84 84),Z487,Z487⟩,⟨Z1924,Z5762,Z1924,Z1924⟩,(R u126 Z2806 126),(R (R Z4175 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5200,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z2161,Z6815,Z2161,Z2161⟩,(R u57 Z3034 57),Z4651⟩,⟨⟨(R u7 Z1143 7),Z5336,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2356 62),Z7838,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3609,Z4860⟩⟩,⟨⟨⟨Z247,Z5017,Z247,Z247⟩,⟨Z1729,Z5506,Z1729,Z1729⟩,Z2657,Z3881⟩,⟨⟨(R u28 Z549 28),(R (R Z5139 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1966,Z5786,Z1966,Z1966⟩,(R u127 Z2865 127),Z4246⟩,⟨⟨Z882,Z5227,Z882,Z882⟩,⟨Z2236,Z6955,Z2236,Z2236⟩,(R (R Z3119 u92 92) u128 128),Z4737⟩,⟨⟨(R u57 Z1250 57),Z5386,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u126 Z2393 126),Z3707,Z4890⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5054,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1763,Z5579,Z1763,Z1763⟩,(R u100 Z2700 100),Z4039⟩,⟨⟨Z632,(R (R Z5157 u20 20) u84 84),Z632,Z632⟩,⟨(R u71 Z2022 71),Z5821,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2939 57),Z4338⟩,⟨⟨(R Z966 u84 84),Z5274,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2261,(R Z7262 u95 95),Z2261,Z2261⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R (R Z1336 u92 92) u94 94),Z5413,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2475 u64 64),Z3756,(R (R Z4917 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4952,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1455,Z5467,Z1455,Z1455⟩,(R u121 Z2544 121),Z3809⟩,⟨⟨Z470,(R (R Z5081 u20 20) u84 84),Z470,Z470⟩,⟨Z1879,Z5743,Z1879,Z1879⟩,(R u62 Z2774 62),(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R u80 Z693 80),(R (R Z5180 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u121 Z2121 121),Z6079,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2971 57) 62),Z4581⟩,⟨⟨(R Z1098 u24 24),Z5317,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2325,Z7612,Z2325,Z2325⟩,Z3530,Z4806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5003,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2610,Z3861⟩,⟨⟨Z492,(R (R Z5100 u20 20) u84 84),Z492,Z492⟩,⟨Z1931,Z5766,Z1931,Z1931⟩,(R u126 Z2813 126),(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z5206,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2185,Z6904,Z2185,Z2185⟩,(R u121 Z3048 121),Z4679⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),Z5369,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,(R u62 Z2364 62),Z3635,Z4864⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5029,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1736 u36 36),Z5545,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2663,Z3983⟩,⟨⟨(R u28 Z566 28),(R (R Z5143 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1975,Z5796,Z1975,Z1975⟩,Z2874,Z4273⟩,⟨⟨Z908,Z5232,Z908,Z908⟩,⟨Z2240,Z7170,Z2240,Z2240⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R u121 Z1271 121),Z5393,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2402,Z3713,Z4901⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5062 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1799 100),Z5710,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2714 u84 84),Z4059⟩,⟨⟨(R Z646 u69 69),(R (R Z5161 u20 20) u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z2052 u36 36),Z5832,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2943 57),Z4399⟩,⟨⟨Z1030,Z5285,Z1030,Z1030⟩,⟨(R u100 Z2276 100),Z7278,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3325,Z4782⟩,⟨⟨(R u28 Z1343 28),Z5422,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u80 Z2484 80),Z3761,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4933,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5454,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨(R u65 Z431 65),(R (R Z5067 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1858 100),Z5725,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2744,Z4099⟩,⟨⟨Z652,(R (R Z5167 u20 20) u84 84),Z652,Z652⟩,⟨(R Z2080 u72 72),Z5848,(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R u121 Z2952 121),Z4531⟩,⟨⟨Z1056,Z5296,Z1056,Z1056⟩,⟨Z2284,Z7314,Z2284,Z2284⟩,Z3375,Z4790⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4959,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5474,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2561,Z3830⟩,⟨⟨Z480,(R (R Z5086 u20 20) u84 84),Z480,Z480⟩,⟨Z1908,Z5754,Z1908,Z1908⟩,(R u62 Z2786 62),(R (R Z4159 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R Z5187 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2131,Z6247,Z2131,Z2131⟩,(R u126 (R u121 Z2998 121) 126),Z4607⟩,⟨⟨(R u88 Z1105 88),Z5322,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2344 u125 125),Z7674,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3570,Z4811⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2620,Z3873⟩,⟨⟨Z522,(R (R Z5108 u20 20) u84 84),Z522,Z522⟩,⟨Z1949,Z5772,Z1949,Z1949⟩,Z2825,Z4215⟩,⟨⟨(R u65 Z849 65),Z5214,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2198,Z6919,Z2198,Z2198⟩,(R u121 Z3059 121),Z4711⟩,⟨⟨(R u96 (R u88 Z1217 88) 96),Z5376,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,(R u126 Z2380 126),Z3671,Z4871⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5038,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u100 Z1749 100),Z5552,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2668,Z4015⟩,⟨⟨(R u80 Z585 80),(R (R Z5149 u20 20) u84 84),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u71 Z2010 71),Z5805,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u88 Z2914 88),Z4286⟩,⟨⟨(R Z914 u84 84),Z5264,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2246,Z7213,Z2246,Z2246⟩,(R u126 Z3204 126),(R (R Z4759 u20 20) u84 84)⟩,⟨⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 Z2439 127),Z3722,(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4938,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5458,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u57 Z2522 57),Z3789⟩,⟨⟨Z452,(R (R Z5071 u20 20) u84 84),Z452,Z452⟩,⟨(R u100 Z1865 100),Z5732,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2758,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R Z676 u16 16),(R (R Z5172 u20 20) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u57 Z2095 57),Z5858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2957 121),Z4554⟩,⟨⟨(R Z1070 u69 69),Z5303,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2291,Z7506,Z2291,Z2291⟩,Z3454,Z4794⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4972,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 Z1510 62),Z5478,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2576,Z3837⟩,⟨⟨Z484,(R (R Z5093 u20 20) u84 84),Z484,Z484⟩,⟨(R Z1921 u69 69),Z5758,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 Z2792 62),(R (R Z4167 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z5194,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z2151,Z6695,Z2151,Z2151⟩,(R u57 Z3022 57),Z4635⟩,⟨⟨(R u88 Z1118 88),Z5330,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2348,Z7821,Z2348,Z2348⟩,Z3594,Z4824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,Z2643,Z3877⟩,⟨⟨Z544,(R (R Z5112 u20 20) u84 84),Z544,Z544⟩,⟨Z1955,Z5781,Z1955,Z1955⟩,(R u127 Z2856 127),Z4231⟩,⟨⟨(R u65 Z856 65),Z5219,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2220,Z6931,Z2220,Z2220⟩,(R u28 Z3091 28),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2388 126),Z3677,Z4881⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5044,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u100 Z1754 100),Z5564,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2693,Z4027⟩,⟨⟨Z628,(R (R Z5153 u20 20) u84 84),Z628,Z628⟩,⟨(R u71 Z2018 71),Z5814,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2935 57),Z4306⟩,⟨⟨(R Z938 u20 20),Z5269,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2254,Z7224,Z2254,Z2254⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u28 Z1302 28),Z5406,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u127 Z2444 127),Z3738,(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z1404 28),Z5464,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u121 Z2538 121),Z3805⟩,⟨⟨Z459,(R (R Z5078 u20 20) u84 84),Z459,Z459⟩,⟨(R u100 Z1869 100),Z5739,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R Z2770 u125 125),(R (R Z4127 u20 20) u84 84)⟩,⟨⟨(R u80 Z682 80),(R (R Z5176 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u121 Z2115 121),Z5869,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u121 Z2964 121) u125 125),Z4567⟩,⟨⟨Z1076,Z5310,Z1076,Z1076⟩,⟨Z2319,(R Z7600 u95 95),Z2319,Z2319⟩,Z3501,Z4803⟩⟩,⟨⟨⟨Z88,Z4976,Z88,Z88⟩,⟨(R (R Z1578 u32 32) u63 63),Z5483,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2586,Z3858⟩,⟨⟨Z488,(R (R Z5097 u20 20) u84 84),Z488,Z488⟩,⟨Z1925,Z5763,Z1925,Z1925⟩,(R u126 Z2807 126),(R (R Z4178 u20 20) u84 84)⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z5201,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z2162,Z6879,Z2162,Z2162⟩,(R u127 (R u121 Z3045 121) 127),Z4659⟩,⟨⟨(R u7 Z1146 7),Z5338,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2358 62),Z7842,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3613,Z4861⟩⟩,⟨⟨⟨Z267,Z5018,Z267,Z267⟩,⟨Z1732,Z5540,Z1732,Z1732⟩,Z2660,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u28 Z554 28),(R (R Z5140 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1971,Z5789,Z1971,Z1971⟩,(R u127 Z2866 127),Z4247⟩,⟨⟨Z895,Z5229,Z895,Z895⟩,⟨Z2237,Z6978,Z2237,Z2237⟩,(R (R Z3120 u92 92) u128 128),Z4745⟩,⟨⟨(R u121 Z1265 121),Z5388,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2394 126),Z3708,Z4892⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5057 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1787 u36 36),Z5582,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u100 Z2704 100),Z4042⟩,⟨⟨Z635,(R (R Z5158 u20 20) u84 84),Z635,Z635⟩,⟨(R u71 Z2023 71),Z5824,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2940 57),Z4342⟩,⟨⟨(R Z967 u84 84),Z5275,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2270 100),(R Z7263 u95 95),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127),Z4769⟩,⟨⟨(R (R Z1337 u92 92) u94 94),Z5415,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2477 u16 16) u64 64),Z3758,(R (R Z4918 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1464,Z5469,Z1464,Z1464⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨Z472,(R (R Z5082 u20 20) u84 84),Z472,Z472⟩,⟨Z1893,Z5744,Z1893,Z1893⟩,(R u62 Z2777 62),(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),(R (R Z5181 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u121 Z2123 121),Z6155,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2972 57) 62),Z4582⟩,⟨⟨(R Z1100 u24 24),Z5318,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2332,Z7621,Z2332,Z2332⟩,Z3531,Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z1689 65),Z5488,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2611,Z3862⟩,⟨⟨Z493,(R (R Z5104 u20 20) u84 84),Z493,Z493⟩,⟨Z1936,Z5768,Z1936,Z1936⟩,(R u126 Z2815 126),Z4190⟩,⟨⟨(R u65 Z840 65),Z5208,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2186,Z6909,Z2186,Z2186⟩,(R u127 (R u121 Z3055 121) 127),Z4681⟩,⟨⟨(R u71 Z1167 71),Z5371,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2365 62),Z3644,Z4866⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5030,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u100 Z1740 100),Z5547,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2664,Z3991⟩,⟨⟨Z574,(R (R Z5144 u20 20) u84 84),Z574,Z574⟩,⟨Z1976,Z5798,Z1976,Z1976⟩,Z2878,Z4274⟩,⟨⟨Z910,Z5233,Z910,Z910⟩,⟨Z2241,Z7172,Z2241,Z2241⟩,(R u62 Z3182 62),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R u121 Z1274 121),Z5394,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u127 Z2430 127),Z3715,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5063 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1805,Z5712,Z1805,Z1805⟩,Z2735,Z4063⟩,⟨⟨(R Z647 u69 69),(R (R Z5162 u20 20) u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u100 Z2062 100),Z5833,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z2945 57),Z4407⟩,⟨⟨Z1032,Z5288,Z1032,Z1032⟩,⟨(R u100 Z2277 100),Z7285,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3327,Z4784⟩,⟨⟨(R u28 Z1346 28),Z5423,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u80 Z2487 80),Z3762,Z4923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20256 ok20256)
