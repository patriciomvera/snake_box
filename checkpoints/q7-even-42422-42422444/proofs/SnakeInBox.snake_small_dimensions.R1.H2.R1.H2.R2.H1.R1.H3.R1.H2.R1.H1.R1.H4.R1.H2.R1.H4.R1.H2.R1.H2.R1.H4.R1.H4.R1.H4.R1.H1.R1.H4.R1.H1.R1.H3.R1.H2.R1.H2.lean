import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s19253 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785693971841068) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 126452293828710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 891820483057057824) (lf 5436465223) (lf 5436465223)) (lf 2007221)) (node (node (lf 1400971) (lf 9150566944242804670516) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 1103512761730449446) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8781650092559614853200) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 5704491029) (lf 9150566950839874437184) (lf 5704491029) (lf 5704491029)) (node (lf 1548461) (lf 7305649318299359805448) (lf 1548461) (lf 1548461)) (lf 69825364451415) (lf 3490139)) (node (node (lf 990895282651873420) (lf 8265123246295321624660) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217821732469624815622) (lf 792714904183635988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16711999689) (lf 109960223391816))) (node (node (node (lf 1335435) (lf 8634085127377715462188) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 1103489669972656136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 7010591501604692099110) (lf 16040714439) (lf 16040714439)) (lf 16577781943)) (node (node (lf 7527046280383705464964) (lf 7527136373262611120182) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424759956) (lf 134702523154488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108003719927611542) (lf 3162411)) (node (node (lf 3691241495) (lf 105561572900928) (lf 3691241495) (lf 3691241495)) (node (lf 864796144030826654) (lf 8781478916191355863048) (lf 864796144030826654) (lf 864796144030826654)) (lf 53332690018385) (lf 3441003)) (node (node (lf 999903581552459926) (lf 1117009263874408532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 891795194289324054) (lf 48933166948361) (lf 48933166948361)) (lf 1071986469458690218) (lf 136348770959472))) (node (node (node (lf 9463472261) (lf 819754096684089396) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 1103483073708097556) (lf 4228243499) (lf 4228243499)) (node (lf 123709085524113) (lf 7305793455477668479024) (lf 123709085524113) (lf 123709085524113)) (lf 14093884494345342271550)) (node (node (lf 1433759) (lf 963870383332311094) (lf 1433759) (lf 1433759)) (node (lf 9076653868811560468630) (lf 6051162634893771505672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120901717) (lf 3359031)) (node (node (lf 3825393673) (lf 981894678385999944) (lf 3825393673) (lf 3825393673)) (node (lf 13624713411) (lf 666609716570521612) (lf 13624713411) (lf 13624713411)) (lf 15772475619) (lf 3219847)) (node (node (lf 99517413499043) (lf 117656200806486) (lf 99517413499043) (lf 99517413499043)) (node (lf 99739700883462732043010058) (lf 7305739397988488773654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411994831) (lf 9150395794262824747036))) (node (node (node (lf 1122439) (lf 900818889976905780) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 1103489671851704356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 1071957873766629432) (lf 14698569923) (lf 14698569923)) (lf 3350935)) (node (node (lf 14026940557) (lf 1053942376819408950) (lf 14026940557) (lf 14026940557)) (node (lf 12953526453) (lf 7305586267904576503816) (lf 12953526453) (lf 12953526453)) (lf 999920078253801626) (lf 3244369)) (node (node (lf 10537361555) (lf 9150548943038434689100) (lf 10537361555) (lf 10537361555)) (node (lf 117111747289283) (lf 765688908372852748) (lf 117111747289283) (lf 117111747289283)) (lf 61029808365607) (lf 100064618856502)) (node (node (lf 15503646887) (lf 9150612004428334268512) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104516) (lf 1071939182068957206) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 679987) (lf 1026906484464451612)))) (node (node (node (node (lf 548899) (lf 8043681230626878980140) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 1117021358905032810) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 122052099637280) (lf 6375989323) (lf 6375989323)) (lf 8121147479)) (node (node (lf 80999653353768227677749252) (lf 9150593965840568942644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 1103512761998884906) (lf 1466531) (lf 1466531)) (lf 48934106488855) (lf 3326235)) (node (node (lf 117108525670547) (lf 9150593972437638709312) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 7305658325498614562824) (lf 12953559197) (lf 12953559197)) (lf 123710025195727) (lf 3514795)) (node (node (lf 2214846491) (lf 981901275455766612) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 828743701202665492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876169) (lf 1117009264881107028))) (node (node (node (lf 1597603) (lf 1035922480751755308) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 134699301928968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 7674674288259443916838) (lf 62127843418185) (lf 62127843418185)) (lf 1693419988264353848)) (node (node (lf 81605370723245044590002182) (lf 864791191529979958) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638441930791) (lf 1103490773510832196) (lf 34638441930791) (lf 34638441930791)) (lf 66526426882133) (lf 3457325)) (node (node (lf 819742003734659206) (lf 8265096218100487585864) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421873) (lf 882780299661443080) (lf 106115691421873) (lf 106115691421873)) (lf 123710025212113) (lf 3482023)) (node (node (lf 2885984291) (lf 981902374027870294) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 6125057705276382412822) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093) (lf 136348502573176))) (node (node (node (lf 10000375941) (lf 7896071253637961613364) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 1103483073842315286) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229187940496) (lf 7305766438277950718008) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040449)) (node (node (lf 1187857) (lf 981884781841825846) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 666607513789169672) (lf 66524279136309) (lf 66524279136309)) (lf 8120901705) (lf 3162439)) (node (node (lf 3825475605) (lf 1026930673720262728) (lf 3825475605) (lf 3825475605)) (node (lf 14161600707) (lf 6493929530858903093260) (lf 14161600707) (lf 14161600707)) (lf 15772442787) (lf 1116978478823964700)) (node (node (lf 15369347237) (lf 1008926170815397978) (lf 15369347237) (lf 15369347237)) (node (lf 129207314784459) (lf 8781478923887937257494) (lf 129207314784459) (lf 129207314784459)) (lf 131407344681134) (lf 864776897878818844))) (node (node (node (lf 1122313) (lf 918833288486420532) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 134701180977188) (lf 12953460911) (lf 12953460911)) (node (lf 48933972369477) (lf 891820484265033796) (lf 48933972369477) (lf 48933972369477)) (lf 3227913)) (node (node (lf 1204243) (lf 8043681241621995257920) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780468) (lf 738665108095631368) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14832853197) (lf 3391829)) (node (node (lf 1286173) (lf 1008918475173527628) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 882782498684698636) (lf 117111478853765) (lf 117111478853765)) (lf 16040911075) (lf 1008911876090232843)) (node (node (lf 1450151) (lf 1053965465624068192) (lf 1450151) (lf 1450151)) (node (lf 114912724082829) (lf 765702099425329184) (lf 114912724082829) (lf 114912724082829)) (lf 2007251) (lf 1116978477548830748)))) (node (node (node (node (lf 1204357) (lf 918828889500385324) (lf 1204357) (lf 1204357)) (node (lf 15771984035) (lf 1103464381204840456) (lf 15771984035) (lf 15771984035)) (node (lf 14027448523) (lf 792723700276658212) (lf 14027448523) (lf 14027448523)) (lf 8523800631)) (node (node (lf 95118293082253) (lf 1035926877858742324) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387139475112869908) (lf 1103496269726875696) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 122609976631447) (lf 3277089)) (node (node (lf 117110136283269) (lf 1026926276613275712) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 7305703361494888349704) (lf 1564735) (lf 1564735)) (lf 122610245099727) (lf 3457381)) (node (node (lf 4228112407) (lf 9150593983432754987092) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 7674737328758622568468) (lf 44535120453701) (lf 44535120453701)) (lf 61030076604459) (lf 117656804900950))) (node (node (node (lf 1409359877) (lf 7084369478396991160372) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 1103489670241091596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298487312) (lf 7305766428382346068006) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007261)) (node (node (lf 1433745) (lf 918834387058524214) (lf 1433745) (lf 1433745)) (node (lf 93696104730989123407855638) (lf 1103496271203270726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288983) (lf 3244337)) (node (node (lf 7896026205551422750854) (lf 8043744296414825070664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115624304816) (lf 8191246156226359771144) (lf 106115624304816) (lf 106115624304816)) (lf 15101313232) (lf 3506547)) (node (node (lf 15235113123) (lf 1008923971792142422) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 6272640665065582018582) (lf 13490512009) (lf 13490512009)) (lf 15906480301) (lf 7822194192156302082076))) (node (node (node (lf 13221666949) (lf 864790092018352180) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 134701314785312) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 8781532985775163473976) (lf 6107619411) (lf 6107619411)) (lf 925793)) (node (node (lf 5435957261) (lf 9150593966940080570422) (lf 5435957261) (lf 5435957261)) (node (lf 4362543157) (lf 7674512142180183867400) (lf 4362543157) (lf 4362543157)) (lf 1558297154224275482) (lf 3342663)) (node (node (lf 3825475593) (lf 1035937873914544200) (lf 3825475593) (lf 3825475593)) (node (lf 8338874188302428700867) (lf 828739301008474124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603336999258325028) (lf 94567060602924)) (node (node (lf 125905692565637) (lf 8634112174264247173210) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 882787996242837526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849) (lf 8412670146501176623132))) (node (node (node (lf 13490069641) (lf 954862084565925940) (lf 13490069641) (lf 13490069641)) (node (lf 12953460881) (lf 1103483074916057126) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 8191291225207982391364) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195149)) (node (node (lf 12013707411) (lf 9150503900445091135552) (lf 12013707411) (lf 12013707411)) (node (lf 12013887643) (lf 855758700152094728) (lf 12013887643) (lf 12013887643)) (lf 15101304989) (lf 3539285)) (node (node (lf 18143888187405) (lf 1117004865827897420) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 675621313871790100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 1116998269764829248)) (node (node (lf 1450149) (lf 123153758945376) (lf 1450149) (lf 1450149)) (node (lf 130306155323589) (lf 828753594659684384) (lf 130306155323589) (lf 130306155323589)) (lf 2023603) (lf 810742498443296812)))) (node (node (node (node (lf 1204359) (lf 954857687458938924) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1103475376321282056) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 891802892078989348) (lf 13893198023) (lf 13893198023)) (lf 16712130791)) (node (node (lf 112710479093893) (lf 1053941277307781172) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916265447573) (lf 1103489673193881656) (lf 103916265447573) (lf 103916265447573)) (lf 135804653068439) (lf 3162407)) (node (node (lf 954862087049461892) (lf 1053947873438023744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575583) (lf 7305739390291907379208) (lf 12953575583) (lf 12953575583)) (lf 1008928926708908190) (lf 3408231)) (node (node (lf 14966579355) (lf 1026937271729553492) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 738672804677025814) (lf 44535120453641) (lf 44535120453641)) (lf 1630361895557480490) (lf 126452897808486))) (node (node (node (lf 2483134469) (lf 8264961099116549947444) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 134700106776596) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 8191291208715307974694) (lf 123709085573321) (lf 123709085573321)) (lf 1810621)) (node (node (lf 1695883) (lf 9150539923744552026166) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 134705073340504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66526963769429) (lf 3424565)) (node (node (lf 5972877333) (lf 963880279876485192) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 999873890375893000) (lf 4765294659) (lf 4765294659)) (lf 7181492323) (lf 3449251)) (node (node (lf 10773132750418740527108) (lf 1035945569556414550) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027399305) (lf 6494019608349008805910) (lf 14027399305) (lf 14027399305)) (lf 69826572574827) (lf 7379508363183486566428))) (node (node (node (lf 73735) (lf 8043681235024925491252) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 134704133701664) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 936849883469054008) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 5436088337) (lf 1035927977370370102) (lf 5436088337) (lf 5436088337)) (node (lf 12416639157) (lf 6493929528659879837704) (lf 12416639157) (lf 12416639157)) (lf 122610245066907) (lf 3391821)) (node (node (lf 1269787) (lf 109959619412040) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 76971719786508) (lf 55531042054213) (lf 55531042054213)) (lf 15369543845) (lf 954863185621057590)) (node (node (lf 10847144907794593103878) (lf 1117012562409291866) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 8781541974282720559126) (lf 1679437) (lf 1679437)) (lf 974931) (lf 954848891365916700))) (node (node (node (lf 352267) (lf 963869283820683316) (lf 352267) (lf 352267)) (node (lf 3557187619) (lf 1103492970520854566) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653364884) (lf 999907975236354118) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162383)) (node (node (lf 14161207443) (lf 8486466149786613104704) (lf 14161207443) (lf 14161207443)) (node (lf 103366039781530) (lf 74772696530952) (lf 103366039781530) (lf 103366039781530)) (lf 1826911) (lf 3359067)) (node (node (lf 121506572230805) (lf 8634040113371674230868) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630151028807) (lf 81369766297620) (lf 56630151028807) (lf 56630151028807)) (lf 9076870067985174806694) (lf 954873081225707592)) (node (node (lf 1450121) (lf 125352782200932) (lf 1450121) (lf 1450121)) (node (lf 8707854109071898132620) (lf 855785088431357984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1108019663920054450) (lf 819749698637578284))))) (node (node (node (node (node (lf 286725) (lf 9150449846254446313516) (lf 286725) (lf 286725)) (node (lf 10994736873683535806474) (lf 1117019159881777254) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6376005711) (lf 107758045659168) (lf 6376005711) (lf 6376005711)) (lf 2023543)) (node (node (lf 1663115) (lf 981883683269722164) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 1103483075184492586) (lf 1499315) (lf 1499315)) (lf 48934106587159) (lf 3326223)) (node (node (lf 5704687637) (lf 981890280339488832) (lf 5704687637) (lf 5704687637)) (node (lf 1548445) (lf 7674584199774221926408) (lf 1548445) (lf 1548445)) (lf 105784551419033653416149022) (lf 3162463)) (node (node (lf 8117414155484147122316) (lf 8634058127770183745620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023060679) (lf 7231952420594004721684) (lf 127008023060679) (lf 127008023060679)) (lf 2040039) (lf 109960223506504))) (node (node (node (lf 1597579) (lf 1008900882047959084) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1103490769484300296) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 7231952430489609371686) (lf 16040845519) (lf 16040845519)) (lf 16577650871)) (node (node (lf 7527046286980976582794) (lf 7822284278442500816950) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857884217955877012) (lf 1103503966845255736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568553853078) (lf 3195179)) (node (node (lf 5838921751) (lf 1116998269160849472) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 855758701897170952) (lf 1581121) (lf 1581121)) (lf 53332690018337) (lf 3457387)) (node (node (lf 6510092321) (lf 116556689178708) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852041) (lf 82469277925398) (lf 48933703852041) (lf 48933703852041)) (lf 1062978719843958954) (lf 9060728944))) (node (node (node (lf 10000343173) (lf 7379562419573154644020) (lf 10000343173) (lf 10000343173)) (node (lf 4228243495) (lf 1103496267847827476) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322191048) (lf 882802289893998640) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1040505)) (node (node (lf 1695903) (lf 9150548930943806783542) (lf 1695903) (lf 1695903)) (node (lf 1515577) (lf 7305541231908302716936) (lf 1515577) (lf 1515577)) (lf 66526963769417) (lf 3350935)) (node (node (lf 5972877321) (lf 1008916275210747976) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 6051207673089068548108) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 3416479)) (node (node (lf 125905692565667) (lf 1117010363788755030) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 7674674279463350894614) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407344877774) (lf 810733703289798684))) (node (node (node (lf 1237127) (lf 7822338320538517733428) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 1103490771363348516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 8781650079365475319864) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 11879456905) (lf 1116992771199991862) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184565) (lf 675614716802023432) (lf 136902151184565) (lf 136902151184565)) (lf 990912328639266970) (lf 3260753)) (node (node (lf 120407060603027) (lf 9150566957436944203852) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 792710506137124876) (lf 125908377182403) (lf 125908377182403)) (lf 61029808136231) (lf 100064887291958)) (node (node (lf 127005875298467) (lf 1026943868799320160) (lf 127005875298467) (lf 127005875298467)) (node (lf 1495239061920104460) (lf 828746997589868570) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1666396739890462770) (lf 1026906485403975708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814490990870572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 136347898544240) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 130849266401312) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 81000833945388945089052676) (lf 1008905281033994292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 1103483075587145776) (lf 1466515) (lf 1466515)) (lf 52232641372183) (lf 3440925)) (node (node (lf 99516339626117) (lf 1008911878103760960) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 747672310840082440) (lf 12685058221) (lf 12685058221)) (lf 123710025195679) (lf 3375461)) (node (node (lf 2214846487) (lf 8486511196778003169364) (lf 2214846487) (lf 2214846487)) (node (lf 8486466154191170060422) (lf 8781478922788425629716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2040009) (lf 1008923973335646294))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641852972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 1103503963624030216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 828753596807315494) (lf 62128917192777) (lf 62128917192777)) (lf 16712130745)) (node (node (lf 1187979) (lf 864791192469504054) (lf 1187979) (lf 1187979)) (node (lf 34638441930775) (lf 1103496271069052996) (lf 34638441930775) (lf 34638441930775)) (lf 5973401685) (lf 3522861)) (node (node (lf 963857191810515078) (lf 954873079682203720) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691389105) (lf 8191237149027105013768) (lf 106115691389105) (lf 106115691389105)) (lf 123709958095056) (lf 3359091)) (node (node (lf 2886000675) (lf 9150566962934502342742) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 6272631657866327261206) (lf 13490512069) (lf 13490512069)) (lf 15906726061) (lf 136347898544139))) (node (node (node (lf 11074117765) (lf 8265006135112823734324) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 1103496267982045206) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 7305793459875714990136) (lf 1728595) (lf 1728595)) (lf 991345)) (node (node (lf 1140957193) (lf 981884782781349942) (lf 1140957193) (lf 1140957193)) (node (lf 4362543159) (lf 6789068426640514777096) (lf 4362543159) (lf 4362543159)) (lf 1794139) (lf 3211591)) (node (node (lf 5972959253) (lf 9150611991234194735176) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 675616915825278988) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 85771236130844)) (node (node (lf 12148056197) (lf 1008926171754922074) (lf 12148056197) (lf 12148056197)) (node (lf 120410416439491) (lf 7305766419586253045782) (lf 120410416439491) (lf 120410416439491)) (lf 131407076245678) (lf 7822320292945868685340))) (node (node (node (lf 9740205138888510980100) (lf 8265096207105371308084) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 1103503965503078436) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 8191246189211708604484) (lf 48933972254741) (lf 48933972254741)) (lf 3293449)) (node (node (lf 1812127763) (lf 900825486107148352) (lf 1812127763) (lf 1812127763)) (node (lf 12819259563) (lf 765686706262507528) (lf 12819259563) (lf 12819259563)) (lf 14832853149) (lf 3424597)) (node (node (lf 18143888236565) (lf 1026932872743518284) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 675621310113693716) (lf 125908377247941) (lf 125908377247941)) (lf 15504007367) (lf 1035933476472012864)) (node (node (lf 1515687) (lf 9150639026026098540640) (lf 1515687) (lf 1515687)) (node (lf 112713566560397) (lf 792723697592205344) (lf 112713566560397) (lf 112713566560397)) (lf 2007219) (lf 85770363600924)))) (node (node (node (node (lf 1335429) (lf 918828890439909420) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 134699301470216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 7674674287159932289060) (lf 14027448519) (lf 14027448519)) (lf 7986798679)) (node (node (lf 112710479126669) (lf 9150620987438333214772) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363446580124630417428) (lf 134701986283568) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 118211661586583) (lf 3326241)) (node (node (lf 810733704834072708) (lf 1035933474928508992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 69823350956087) (lf 792708307113869320) (lf 69823350956087) (lf 69823350956087)) (lf 122610245099679) (lf 3506533)) (node (node (lf 6375858207) (lf 1008922873220038740) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 891794095985967124) (lf 48933166964805) (lf 48933166964805)) (lf 1630363545429098570) (lf 1117015861950873696))) (node (node (node (lf 2483101701) (lf 7527091336166825705524) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 1103490769752735756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298454544) (lf 882796792335859750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007229)) (node (node (lf 1695889) (lf 9150503894947532996662) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 134703462678598) (lf 101717107957911) (lf 101717107957911)) (lf 5973401673) (lf 3309873)) (node (node (lf 2214780949) (lf 8265105225299742343240) (lf 2214780949) (lf 2214780949)) (node (lf 106115624272048) (lf 909801897425715208) (lf 106115624272048) (lf 106115624272048)) (lf 15101296848) (lf 3252619)) (node (node (lf 8338730055520019054755) (lf 1008923972731666518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 6789149499130388987926) (lf 14027399365) (lf 14027399365)) (lf 1067481769849749676) (lf 8486276978811053899804))) (node (node (node (lf 13221798021) (lf 9150449850652492824628) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 134701985955872) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 7674737348549831868472) (lf 14430150867) (lf 14430150867)) (lf 925761)) (node (node (lf 3288473609) (lf 1008906380545622070) (lf 3288473609) (lf 3288473609)) (node (lf 66524816023605) (lf 666607517547266056) (lf 66524816023605) (lf 66524816023605)) (lf 1558297154224209946) (lf 3490121)) (node (node (lf 5972959241) (lf 1053952271484534856) (lf 5972959241) (lf 5972959241)) (node (lf 1613893) (lf 882782497342226444) (lf 1613893) (lf 1613893)) (lf 195719848296484) (lf 98965107114036)) (node (node (lf 8412526040113556504708) (lf 1053962167089184858) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 7674737329858134196246) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7583965233) (lf 8486457122796149047324))) (node (node (node (lf 900799099506311300) (lf 9150539922645040398388) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 1103486373450989606) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 999906875724726340) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3244301)) (node (node (lf 14161191059) (lf 954868681635692608) (lf 14161191059) (lf 14161191059)) (node (lf 104466222563498) (lf 882780298318970888) (lf 104466222563498) (lf 104466222563498)) (lf 14832804045) (lf 3408215)) (node (node (lf 1279038238836817932) (lf 112158642667596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 6789095454835348815892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781959) (lf 105562176995392)) (node (node (lf 1515685) (lf 1117015861346893920) (lf 1515685) (lf 1515685)) (node (lf 114912724033677) (lf 91265370996768) (lf 114912724033677) (lf 114912724033677)) (lf 1859795) (lf 9150395803058917769260)))) (node (node (node (node (lf 1335431) (lf 963864885774172204) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1103478674856214536) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 936838888352776228) (lf 14966972619) (lf 14966972619)) (lf 16712130775)) (node (node (lf 112711552966797) (lf 1116991671688364084) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1103490772705525816) (lf 101716973625493) (lf 101716973625493)) (lf 1108007568553951430) (lf 3211559)) (node (node (lf 7822230220957683957892) (lf 9150639008433912496192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691372703) (lf 7674674271766769500168) (lf 106115691372703) (lf 106115691372703)) (lf 1008928926440472734) (lf 3457383)) (node (node (lf 12819095703) (lf 1035944470044786772) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 792716001010778134) (lf 48933166964745) (lf 48933166964745)) (lf 130307900137643) (lf 126452897923174))) (node (node (node (lf 4630618117) (lf 8412535051706494795828) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 1103472078591655956) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 792726998811541546) (lf 123709085556937) (lf 123709085556937)) (lf 134156258083004)) (node (node (lf 1302663) (lf 954863185017077814) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 134706147213400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510288981) (lf 3473717)) (node (node (lf 2214780937) (lf 8265123239698251857992) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 1071931485487562760) (lf 5033730115) (lf 5033730115)) (lf 15504023779) (lf 3473785)) (node (node (lf 10773348923200854310916) (lf 1035945570495938646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 936859236700815496) (lf 7305703369191469744150) (lf 936859236700815496) (lf 936859236700815496)) (lf 69826572574823) (lf 8412526031313100505116))) (node (node (node (lf 188423) (lf 8265042163909842763828) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 16442392608) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 8191291218610912624696) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 5436219409) (lf 9150620988537844842550) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 6789077433839769534472) (lf 12953526455) (lf 12953526455)) (lf 122610245001371) (lf 3440973)) (node (node (lf 85232590831888008332066826) (lf 1117002667207360584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 6789140486433576091660) (lf 55531042086981) (lf 55531042086981)) (lf 130307497435301) (lf 1008906381149601846)) (node (node (lf 10847144912192639614982) (lf 119855224062042) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 936831191771381782) (lf 44535388921925) (lf 44535388921925)) (lf 974899) (lf 963856089681149980))) (node (node (node (lf 614411) (lf 963869284760207412) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 1103496269055787046) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1071965570348023878) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211535)) (node (node (lf 14161240211) (lf 963875880890449984) (lf 14161240211) (lf 14161240211)) (node (lf 104465551409306) (lf 1071931485487104008) (lf 104465551409306) (lf 104465551409306)) (lf 53332690034775) (lf 3391835)) (node (node (lf 121506572230797) (lf 963886876006727764) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687899719) (lf 738671708655091732) (lf 56630687899719) (lf 56630687899719)) (lf 16711999717) (lf 963880280480464968)) (node (node (lf 1515657) (lf 1117018060370149476) (lf 1515657) (lf 1515657)) (node (lf 8707854107422429315212) (lf 891813885987192864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2040053) (lf 7379562415175108132908))))) (node (node (node (node (node (lf 548869) (lf 864785694911365164) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 1117021358502314090) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449747535) (lf 108857557303328) (lf 7449747535) (lf 7449747535)) (lf 8523817079)) (node (node (lf 1155085) (lf 8634085131775761973300) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1103496269324222506) (lf 12282388643) (lf 12282388643)) (lf 52232775721031) (lf 3162395)) (node (node (lf 46732801187861) (lf 8634085138372831739968) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 738665111585325064) (lf 12953559221) (lf 12953559221)) (lf 105785658228184424664121374) (lf 3277151)) (node (node (lf 990895282651824268) (lf 981901274516242516) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 127008023044291) (lf 7305739396888977145876) (lf 127008023044291) (lf 127008023044291)) (lf 1892553) (lf 963886877550231636))) (node (node (node (lf 1335443) (lf 9150593961442522431532) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 1103492968507588616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 7305739406784581795878) (lf 1712209) (lf 1712209)) (lf 1117028512710705334)) (node (node (lf 7527046286980775231620) (lf 8265006136212335362102) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 1103512762938409016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332287348821) (lf 3244331)) (node (node (lf 47832447049751) (lf 918844282663174216) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356162593) (lf 7305793433487435923464) (lf 35738356162593) (lf 35738356162593)) (lf 53332689952801) (lf 3285391)) (node (node (lf 87046201075363972919820304) (lf 1117009264277127252) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12101460473106039095364) (lf 999881586956828694) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1071985919098699946) (lf 8456634379))) (node (node (node (lf 11074084997) (lf 7527136372163099492404) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 134700107235348) (lf 7449468967) (lf 7449468967)) (node (lf 941365585509941392) (lf 891809489148756016) (lf 941365585509941392) (lf 941365585509941392)) (lf 1040497)) (node (node (lf 1695919) (lf 963870384271835190) (lf 1695919) (lf 1695919)) (node (lf 35737953558581) (lf 630578720528236552) (lf 35737953558581) (lf 35737953558581)) (lf 6510288969) (lf 3547567)) (node (node (lf 5973155863) (lf 9150593976835685220424) (lf 5973155863) (lf 5973155863)) (node (lf 15235326147) (lf 6124994649384040972300) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 3359103)) (node (node (lf 12148121765) (lf 8486511200076538052698) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 828744800714293270) (lf 120410416455883) (lf 120410416455883)) (lf 131407344877742) (lf 819740901605031964))) (node (node (node (lf 1368199) (lf 918833287546896436) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333678096) (lf 1103492970386636836) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8043744303020015894674) (lf 936853182003937342) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178761)) (node (node (lf 14026940553) (lf 100064014762038) (lf 14026940553) (lf 14026940553)) (node (lf 16711622837) (lf 8191029983444245594120) (lf 16711622837) (lf 16711622837)) (lf 15101305051) (lf 3342673)) (node (node (lf 14698127515) (lf 8634085144969901506636) (lf 14698127515) (lf 14698127515)) (node (lf 117111747322053) (lf 7674674273965792755724) (lf 117111747322053) (lf 117111747322053)) (lf 13208400242012121219142) (lf 900825487650652224)) (node (node (lf 8486322024707295297670) (lf 1035951067114553440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 6789149501329412243482) (lf 114912724082885) (lf 114912724082885)) (lf 2023669) (lf 1035913683719208988)))) (node (node (node (node (lf 1106053) (lf 9150485875051465343020) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1103458883646619656) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 6789149506826970382372) (lf 6375989319) (lf 6375989319)) (lf 8523800679)) (node (node (lf 81000834017446539126980612) (lf 1026919678603984948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1103489672657010736) (lf 1482805) (lf 1482805)) (lf 103367511432038939215151126) (lf 3490077)) (node (node (lf 117108525670533) (lf 1026926275673751616) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 765686709349597192) (lf 12685058205) (lf 12685058205)) (lf 123710025162959) (lf 3391845)) (node (node (lf 4228128799) (lf 8634085149367948017748) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489772093574) (lf 7305793440084505690132) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136354878750920) (lf 1035945571099918422))) (node (node (node (lf 1089541) (lf 94566456623148) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 1103512759717183496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 8191183122324250886182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 136905708437688)) (node (node (lf 1187975) (lf 900819988549009462) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 134703328460868) (lf 31339772698647) (lf 31339772698647)) (lf 53332287348809) (lf 3178801)) (node (node (lf 963870385950048390) (lf 9150539933640156676168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 869299194305118384) (lf 7674737322161552801800) (lf 869299194305118384) (lf 869299194305118384)) (lf 15101313244) (lf 3391859)) (node (node (lf 11476967587) (lf 981902374967394390) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 6493992586751244533782) (lf 110514274869385) (lf 110514274869385)) (lf 15906676941) (lf 136348771008632))) (node (node (node (lf 13221601413) (lf 8412580087702768582708) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 134700241453078) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 7674728341350577111096) (lf 5839167571) (lf 5839167571)) (lf 991329)) (node (node (lf 2214731789) (lf 8634085132875273601078) (lf 2214731789) (lf 2214731789)) (node (lf 66524816023607) (lf 7231790284410349322248) (lf 66524816023607) (lf 66524816023607)) (lf 52232909840411) (lf 3227975)) (node (node (lf 3825377289) (lf 1026930674659786824) (lf 3825377289) (lf 3825377289)) (node (lf 14161633475) (lf 6789095450437302304780) (lf 14161633475) (lf 14161633475)) (lf 195719848542276) (lf 864785695515344940)) (node (node (lf 15369412773) (lf 1026940569324912730) (lf 15369412773) (lf 15369412773)) (node (lf 129207314800843) (lf 855766398478565398) (lf 129207314800843) (lf 129207314800843)) (lf 7584211025) (lf 900805694897848348))) (node (node (node (lf 9731907717) (lf 8412670159695316156468) (lf 9731907717) (lf 9731907717)) (node (lf 11879686289) (lf 1103512761596231716) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 909834882774548548) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326217)) (node (node (lf 10134659219) (lf 900825487046672448) (lf 10134659219) (lf 10134659219)) (node (lf 12819259547) (lf 792708304429383688) (lf 12819259547) (lf 12819259547)) (lf 15101305045) (lf 3473749)) (node (node (lf 18143888236557) (lf 1026932873683042380) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172896167502018) (lf 6789077440436839301140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577847527) (lf 105562176880704)) (node (node (lf 1368201) (lf 1053965466563592288) (lf 1368201) (lf 1368201)) (node (lf 130305886871693) (lf 90165859352608) (lf 130305886871693) (lf 130305886871693)) (lf 2023651) (lf 1116978477951549468)))) (node (node (node (node (lf 1597573) (lf 954857686519414828) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1103472077786349576) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 828752497295687716) (lf 14966989007) (lf 14966989007)) (lf 7986798647)) (node (node (lf 112711552868493) (lf 1035926878798266420) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387137825643986964) (lf 1103512762401538096) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 135804653068487) (lf 3195173)) (node (node (lf 954848892909928580) (lf 9150620994035402981440) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575607) (lf 7010591485112017682440) (lf 12953575607) (lf 12953575607)) (lf 1008928926708973774) (lf 3539301)) (node (node (lf 10671579287) (lf 1026937270790029396) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 936830092259754004) (lf 40136939708425) (lf 40136939708425)) (lf 1630363545429098538) (lf 123154363039840))) (node (node (node (lf 4630585349) (lf 7822239241346715402292) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1103496267310956556) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 891803991590617126) (lf 114912858317001) (lf 114912858317001)) (lf 1941725)) (node (node (lf 1302667) (lf 918834387998048310) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 134703731114058) (lf 105015777091735) (lf 105015777091735)) (lf 8120901719) (lf 3375413)) (node (node (lf 1543675913) (lf 963880278936961096) (lf 1543675913) (lf 1543675913)) (node (lf 106115490054320) (lf 936823495189987336) (lf 106115490054320) (lf 106115490054320)) (lf 6913040483) (lf 3375481)) (node (node (lf 1351717) (lf 1026938370301657174) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 7305658333195195957270) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 774704905331245084))) (node (node (node (lf 7231862348606289805445) (lf 864790092957876276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 134702522892320) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 891813887195267128) (lf 14698586323) (lf 14698586323)) (lf 794689)) (node (node (lf 5435957257) (lf 1026920778115612726) (lf 5435957257) (lf 5435957257)) (node (lf 8120639541) (lf 675614713043927048) (lf 8120639541) (lf 8120639541)) (lf 1558295504352788506) (lf 3162443)) (node (node (lf 5973155873) (lf 1053952272424058952) (lf 5973155873) (lf 5973155873)) (node (lf 46734412161093) (lf 891789696731185164) (lf 46734412161093) (lf 46734412161093)) (lf 15369789637) (lf 864791193073483830)) (node (node (lf 1368103) (lf 9150639022727563657306) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 891795195497594902) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1657386792661942320) (lf 954848890426392604))) (node (node (node (lf 106507) (lf 954862085505450036) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1103489671985922086) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 936857580050448454) (lf 121510330671253) (lf 121510330671253)) (lf 3293453)) (node (node (lf 10403111059) (lf 9150539929242110165056) (lf 10403111059) (lf 10403111059)) (node (lf 104466222563482) (lf 891787497707929608) (lf 104466222563482) (lf 104466222563482)) (lf 14832803997) (lf 3424599)) (node (node (lf 1279039888305586188) (lf 1117004866230616140) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172895966150788) (lf 828743699054985236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 105561572507659)) (node (node (lf 1351817) (lf 1035953267077333092) (lf 1351817) (lf 1351817)) (node (lf 130306155323533) (lf 792726996127137824) (lf 130306155323533) (lf 130306155323533)) (lf 1859763) (lf 819749697698054188)))) (node (node (node (node (lf 1597575) (lf 8265123224305089069100) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1103483072902791176) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 6789167522324991524902) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 6346382602072256233604) (lf 98964503134260) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915996881045) (lf 1103492971728814136) (lf 103915996881045) (lf 103915996881045)) (lf 999917328870719638) (lf 3227943)) (node (node (lf 954862087519248516) (lf 1053947874377547840) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292335) (lf 828737104132898824) (lf 12819292335) (lf 12819292335)) (lf 1004422578034032798) (lf 3359083)) (node (node (lf 14966579351) (lf 1035944470984310868) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 828744798566613014) (lf 48933703852101) (lf 48933703852101)) (lf 131407411765419) (lf 136348502524016))) (node (node (node (lf 4630683653) (lf 8486322028001467220020) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 1103473178103300116) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 882798991359115306) (lf 114912724066449) (lf 114912724066449)) (lf 8523735103)) (node (node (lf 1433735) (lf 8412679167994082541622) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 5460866824533992112136) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66526426865737) (lf 3506485)) (node (node (lf 3825475607) (lf 8634058121173113978952) (lf 3825475607) (lf 3825475607)) (node (lf 5033746499) (lf 666609712812425228) (lf 5033746499) (lf 5033746499)) (lf 15772459235) (lf 3539321)) (node (node (lf 11611185315) (lf 9150639020528540401750) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 792716003695263766) (lf 1663051) (lf 1663051)) (lf 69826438324327) (lf 8486313007608072929308))) (node (node (node (lf 319495) (lf 900818889037381684) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 1103473179177041956) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134467) (lf 8781587028970692018232) (lf 14430134467) (lf 14430134467)) (lf 3227907)) (node (node (lf 9731940489) (lf 1035927978309894198) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 7010438362724686807048) (lf 136902151184567) (lf 136902151184567)) (lf 999920078253867210) (lf 3178833)) (node (node (lf 10671595675) (lf 954875278705459276) (lf 10671595675) (lf 10671595675)) (node (lf 97926090784102505085681668) (lf 738667310608580620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9003074083391570215076) (lf 1035927978913873974)) (node (node (lf 12282290339) (lf 1117012562812010586) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 8191291199919214952470) (lf 44535388921869) (lf 44535388921869)) (lf 811091) (lf 1008892086894460956))) (node (node (node (lf 1155211) (lf 8265123228703135580212) (lf 1155211) (lf 1155211)) (node (lf 1482931) (lf 134701315194918) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 999913472794493008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244303)) (node (node (lf 1220629) (lf 963875881829974080) (lf 1220629) (lf 1220629)) (node (lf 1581245) (lf 6125057697579801018376) (lf 1581245) (lf 1581245)) (lf 69825498701915) (lf 3440987)) (node (node (lf 103914386137229) (lf 9150548947436481200212) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 6789149498030877360148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504023753) (lf 1008916274136809479)) (node (node (lf 828759099600830600) (lf 9150639029324633423974) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8707854109071898083468) (lf 101160975794208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007269) (lf 7896071249239915102252))))) (node (node (node (node (node (lf 548871) (lf 7822320301741961707564) (lf 548871) (lf 548871)) (node (lf 11745468587) (lf 128651317084266) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 114355115524128) (lf 5302214727) (lf 5302214727)) (lf 8121147495)) (node (node (lf 42334217805837) (lf 1008905280094470196) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 134701583630378) (lf 12282388627) (lf 12282388627)) (lf 52232775720983) (lf 3277083)) (node (node (lf 99516339626131) (lf 1008911877164236864) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559213) (lf 6789149491433807593480) (lf 12953559213) (lf 12953559213)) (lf 123710025195735) (lf 3318163)) (node (node (lf 1302559) (lf 9150566961834990714964) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 7674674278363839266836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2040037) (lf 1008922873824018516))) (node (node (node (lf 1597587) (lf 1008900882987483180) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1103496267042521096) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 7453313359374526644262) (lf 53331750395977) (lf 53331750395977)) (lf 2039929)) (node (node (lf 647215) (lf 8486367065097252634678) (lf 647215) (lf 647215)) (node (lf 1499191) (lf 134702925807678) (lf 1499191) (lf 1499191)) (lf 48934106603593) (lf 3309867)) (node (node (lf 118209782145171) (lf 7896161336625625464904) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362477601) (lf 7674728314962298044424) (lf 4362477601) (lf 4362477601)) (lf 53332287299617) (lf 3408241)) (node (node (lf 2617548835) (lf 8634058128869695373398) (lf 2617548835) (lf 2617548835)) (node (lf 12101460469257547055112) (lf 1071939182068498454) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 15906726117) (lf 9329164400))) (node (node (node (lf 13221568645) (lf 7822284277342989189172) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 1103473178237517846) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1071953475720118320) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1040481)) (node (node (lf 7600842271574581133446) (lf 8265123229802647207990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3825655861) (lf 5534689829625983565832) (lf 3825655861) (lf 3825655861)) (lf 8120967257) (lf 3227973)) (node (node (lf 2214764553) (lf 1008916276150272072) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 6272568601973985820684) (lf 13624729795) (lf 13624729795)) (lf 15772442819) (lf 3383707)) (node (node (lf 11611185285) (lf 8634085152666482901082) (lf 11611185285) (lf 11611185285)) (node (lf 129206509478091) (lf 8191183113528157863958) (lf 129206509478091) (lf 129206509478091)) (lf 1076488969238724782) (lf 819740902544556060))) (node (node (node (lf 1630343) (lf 9150503893848021368884) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 1103496268921569316) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 7674737355146901635140) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 14027202705) (lf 1116992771602710582) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 8781325793804024987656) (lf 16711688377) (lf 16711688377)) (lf 14832853205) (lf 3375445)) (node (node (lf 8043492070650799079562) (lf 1008918474234003532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 828739303156154380) (lf 125908377215173) (lf 125908377215173)) (lf 13208400238163494748198) (lf 963875882433953856)) (node (node (lf 1368229) (lf 1035951068054077536) (lf 1368229) (lf 1368229)) (node (lf 130306155323595) (lf 747687700647411744) (lf 130306155323595) (lf 130306155323595)) (lf 2007267) (lf 1053928082228723740)))) (node (node (node (node (lf 1138821) (lf 900814491930394668) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 1103463281693196296) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 765702102512386084) (lf 7449731143) (lf 7449731143)) (lf 8523800663)) (node (node (lf 81000834017453136398098442) (lf 1026919679543509044) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1387139475112869924) (lf 1103490772168654896) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 122609976631495) (lf 3178785)) (node (node (lf 117110136348821) (lf 9150611986836148224064) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 7231916385199915925512) (lf 12684992669) (lf 12684992669)) (lf 123710025162911) (lf 3424613)) (node (node (lf 6375612447) (lf 1008922872280514644) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 882786896731209748) (lf 1646665) (lf 1646665)) (lf 1925227) (lf 117656804786262))) (node (node (node (lf 872488965) (lf 1116987274044571692) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 1103473177566429196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 8781478932684030279718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007277)) (node (node (lf 1302673) (lf 900819989488533558) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 1103512763743715396) (lf 34638307581975) (lf 34638307581975)) (lf 66526963769431) (lf 3211569)) (node (node (lf 963870386419851398) (lf 954873080621727816) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115624304824) (lf 891787498916200456) (lf 106115624304824) (lf 106115624304824)) (lf 123709958095056) (lf 3424627)) (node (node (lf 11476983971) (lf 8634085150467459645526) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 738672808166719510) (lf 14027399367) (lf 14027399367)) (lf 15906676909) (lf 6641602571436743295004))) (node (node (node (lf 11074183301) (lf 8486367063997741006900) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 134701180551200) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 882806687940509752) (lf 6107603027) (lf 6107603027)) (lf 991297)) (node (node (lf 3288473613) (lf 1008906379606097974) (lf 3288473613) (lf 3288473613)) (node (lf 8120639543) (lf 7305577260705321746440) (lf 8120639543) (lf 8120639543)) (lf 1558297154224275530) (lf 3293511)) (node (node (lf 5972860937) (lf 8634112164368642523208) (lf 5972860937) (lf 5972860937)) (node (lf 15235375299) (lf 765688905285763084) (lf 15235375299) (lf 15235375299)) (lf 195719848542244) (lf 963864887317676076)) (node (node (lf 99517413499013) (lf 1026940570264436826) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314768067) (lf 7305793441184017317910) (lf 129207314768067) (lf 129207314768067)) (lf 7584210993) (lf 7822338307344378200092))) (node (node (node (lf 13490004101) (lf 8486457135990288580660) (lf 13490004101) (lf 13490004101)) (node (lf 106114751766673) (lf 1103478676869480486) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522515988) (lf 936856480538820676) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178765)) (node (node (lf 10403094675) (lf 918839884616663104) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 828737101985218568) (lf 12819194011) (lf 12819194011)) (lf 15101305037) (lf 3490133)) (node (node (lf 15944730714125) (lf 9150639015030982262860) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 7305586274501646270484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911047) (lf 105560632983563)) (node (node (lf 11879620745) (lf 1117015860944175200) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301381) (lf 765703198936973344) (lf 121510062301381) (lf 121510062301381)) (lf 2023635) (lf 7822230229749414133804)))) (node (node (node (node (lf 1138823) (lf 9150539918246993887276) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 1103473177297993736) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 7674737337554715590692) (lf 16040730831) (lf 16040730831)) (lf 7986667575)) (node (node (lf 95118293049477) (lf 1053941276368257076) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387139475112755220) (lf 1103486374658949176) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 122609976533143) (lf 3227941)) (node (node (lf 954862087519248530) (lf 1035933475868033088) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575599) (lf 7231952413996934955016) (lf 12953575599) (lf 12953575599)) (lf 1008928926708973726) (lf 3359079)) (node (node (lf 12819095707) (lf 9150611997831264501844) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 999880487445659668) (lf 48933703852103) (lf 48933703852103)) (lf 1630363545428901930) (lf 125353386180708))) (node (node (node (lf 1409392645) (lf 8043600170231632674868) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 134699570364428) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 936839987864404006) (lf 123709085573325) (lf 123709085573325)) (lf 1941693)) (node (node (lf 1433739) (lf 954863184077553718) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 134704133767248) (lf 105015642841239) (lf 105015642841239)) (lf 53332287332425) (lf 3391797)) (node (node (lf 3825393685) (lf 9150548940839411433544) (lf 3825393685) (lf 3825393685)) (node (lf 1597507) (lf 8191291192222633558024) (lf 1597507) (lf 1597507)) (lf 7181475939) (lf 3408249)) (node (node (lf 55528894341157) (lf 1026938371241181270) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 747680007421476886) (lf 13490495625) (lf 13490495625)) (lf 62129856929895) (lf 774704906270769180))) (node (node (node (lf 1105927) (lf 7822320306140008218676) (lf 1105927) (lf 1105927)) (node (lf 16040583343) (lf 134703328296992) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 8191246182614638837816) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 3288604689) (lf 1026920779055136822) (lf 3288604689) (lf 3288604689)) (node (lf 106115288719541) (lf 6051207670890045292552) (lf 106115288719541) (lf 106115288719541)) (lf 122610245066955) (lf 3195211)) (node (node (lf 5973155849) (lf 1117002666804641864) (lf 5973155849) (lf 5973155849)) (node (lf 55530505183301) (lf 909804095509102604) (lf 55530505183301) (lf 55530505183301)) (lf 15906676933) (lf 900819990092513334)) (node (node (lf 10846928735012479320070) (lf 1053962168028708954) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 8191246163922941165590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974947) (lf 9150539909450900865052))) (node (node (node (lf 221195) (lf 8043744285419708792884) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1103490771497566246) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 8191291226307494019142) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326221)) (node (node (lf 12013723795) (lf 954868682575216704) (lf 12013723795) (lf 12013723795)) (node (lf 104466222497946) (lf 936823494652723208) (lf 104466222497946) (lf 104466222497946)) (lf 14832738461) (lf 3490135)) (node (node (lf 86322065875085) (lf 8265105231896812109908) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167501956) (lf 891794094777696276) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 131407143526599) (lf 105562445430848)) (node (node (lf 1515697) (lf 1117018059967430756) (lf 1515697) (lf 1515697)) (node (lf 8707854109071898132676) (lf 96762929217568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1728691) (lf 9150404810258172526636)))) (node (node (node (node (lf 1204363) (lf 9150566939844758159404) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 1103486371437723656) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 6789194543922755797030) (lf 14966972615) (lf 14966972615)) (lf 16577781975)) (node (node (lf 7526974222789667537028) (lf 1116991672091082804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759972) (lf 1103496270263746616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108007568553951382) (lf 3309863)) (node (node (lf 1237015) (lf 1116998268758130752) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 8191183105831576469512) (lf 12819292319) (lf 12819292319)) (lf 1843297) (lf 3391851)) (node (node (lf 14966841503) (lf 9150639019429028773972) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 855766396733489174) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458690250) (lf 136347495825419))) (node (node (node (lf 4630814725) (lf 819754095744565300) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 1103478675661520916) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 7674674293757002055728) (lf 123709085556881) (lf 123709085556881)) (lf 69826438225983)) (node (node (lf 1695879) (lf 8486466144289054965814) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651826838) (lf 630578716770140168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973385289) (lf 3522869)) (node (node (lf 5972959255) (lf 981894677446475848) (lf 5972959255) (lf 5972959255)) (node (lf 13356277955) (lf 6789068428839538032652) (lf 13356277955) (lf 13356277955)) (lf 15369789603) (lf 3187075)) (node (node (lf 12148056227) (lf 1117010363386036310) (lf 12148056227) (lf 12148056227)) (node (lf 58829979623499) (lf 7010591492808599076886) (lf 58829979623499) (lf 58829979623499)) (lf 69826438291503) (lf 810733702350274588))) (node (node (node (lf 581639) (lf 9150485879449511854132) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 1103483074781839396) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 999900278654959672) (lf 14430134419) (lf 14430134419)) (lf 3318163)) (node (node (lf 11879456909) (lf 1053942375879884854) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 7231799291609604079624) (lf 16711622839) (lf 16711622839)) (lf 999920078253867162) (lf 3211601)) (node (node (lf 120407194837147) (lf 9150539935839179931724) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853827) (lf 6789149493632830849036) (lf 117111478853827) (lf 117111478853827)) (lf 1892455) (lf 100064618741814)) (node (node (lf 12282355879) (lf 1026943867859796064) (lf 12282355879) (lf 12282355879)) (node (lf 44535388872717) (lf 999881586957287446) (lf 44535388872717) (lf 44535388872717)) (lf 811059) (lf 8486529180390187106332))) (node (node (node (lf 1269899) (lf 981883682330198068) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 1103503965637296166) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653250196) (lf 1071971067906162768) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260687)) (node (node (lf 3557007381) (lf 981890279399964736) (lf 3557007381) (lf 3557007381)) (node (lf 1548469) (lf 6272631650169745866760) (lf 1548469) (lf 1548469)) (lf 69825498701911) (lf 3473755)) (node (node (lf 990895282651873428) (lf 963886876946251860) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217785703672605851654) (lf 747678907909849108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892581) (lf 1008916276754251848)) (node (node (lf 1400875) (lf 1117019159479058534) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 104459510726688) (lf 5436465227) (lf 5436465227)) (lf 2007253) (lf 8043645201829859950636))))))
set_option maxRecDepth 524288 in
private def p19253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x350e37e84ce8d531aa410f4d4184f60a7a69fc4030da934f60ce81289a7716a42d14d3786420c0c69b4d398a6a154269bc28305f134d618c80c69a6709240cf8d0c9937067c64d4d31822a0474078829e9a5f172c2e485410b450d9622983649a5b149c2164d2b86720df2694c42319f1326e12b8c9a9a4f107c1c34d258abe33e2691c3df0115348627984789a3f11343a34d1d88260e1a687c02906e133fe2fd863a99f700940e94cf984ae172a66bc4f30c7533460358cd719a133ae2108ce5867e0e22651c6010bf60ba23a3c65d0d691d0e0cd822d81da04a2114c22d0c6e08a23a0c33f07560dca39fc6dd08591ce612b83208def1bdc2f14733867e0dca398c0890cea056a397c2630ca60982352c6a500d50d0e1a283430bf1089611382248e531b0435a42bf819e00e410e872885730ae42f882be8e5733ac1bf472980ea339234fc0750d3d1c960338ca28cb3017c32c4723880633e2367c23b19f50f0e0338d0e840708fc367406b80b201aa0ebc05d03ad023603a808c840301e4101415b80f2080203bc07702b50e0602f838086ff017c1bf408980ea022203dc07b07850df602f837c83b701740ed43c180f60f02045c0750115023e03a808e840b01e4102470f8e721cba37ac7390de91c2639c870e8db31d0c36c400b8e66002a34bc7330d2d1b5639f8cfe8caf1cfc32b46c58e7e1b5235fc6c50d7d1aae36286aa8e031c2438046f78e121bda377c7090ddd1b4e38486d28d1b1c24346471d8e521c8a38dc7290e351c4639487108cbb1d1c32e47178e8e1c72372c7470e2d1b0e36186e48e0b1c9438246918e4a1a4232dc7410cb51a563a086948bc71cc42f1465d8e56178a005c65d0015196e32d800a8caf195c0054cd180ba3342663c61b198d0936040824c87a3020c1e840a580fa0292050c07d01410a8e30082a287a7020c1e941e580ca0792109c081042511e62ff84788713019c1c4412980c604a2097c063025d04c6031813080e70184039409f80fa027a04ec07d0139028e03e80a2825b018c096412b80c604aa2aec5fd0ab911fe2ff847e88f717fc23d44778bfe11da23ec5ff08f90a8630082a0854b1804152429f8c020a7a316c5fb0c5903ee03f80fa82cf01fc0b3438b80ce0e2a1c6c06707190e1e0338386993f180464f4c9d868e3272641c06519050896112863a8a8f151c0154d1b8b5218ea68cc6bb0d531ca43544d178476035c19282609a2b146428d8d1388b6138a688c63906591a1639f868499cf009c1ba43b5808e0ed20ecc05d03b119fe0308ce6815319fc0544d0f81ce104c0634d0d81ce342e20a80c68d3f1a7c0464d0984d2031a217c5d1085d341e36486648e5b1594396871899a308fc66846d78e821b5a682c081048e031a1eac08307a9340e20a851c8d4b19a43524d0184ae1722341c683015119e605486790e7e19940354c978a4a325a67fc67901511cb63a1872d0bc533f633486b099f70c941324cf98a4a10ca363c7330d8d33de076891a8da31b0c368469f8d3e02a233dc67b0151325e0548433192e19e267ac64313f11c1e22884fb09a11a9e37286c30ced19d635387070ce933ce322891c8cbf197c37246fb8e861bea678c3af08891a0634080a88dd31d0c3744cef8ca6281a676c64b140d33a63278a0899bb03f40bf4cd58846146248dc06303360ad409446a18e7e1a8234ec7330d3919a639986688fbf246c321891c8ce31d0433847b38bc6335438546cf80f201740d58ce904021a6c351c7410d451a7e33c873f0cdd1a66067821d04c519863d987bd036e1f7a32fc0a90cc21a0a32cc6990d3e196432f86650d9e337233ec67d0151337666e806a8d9b1ccc3664ceb8d3e1c1c3674ce983560762673c3b900e533960448ce384c2338633887410d5d337e0418411018d1ace32f86b299bb00141bf46878e4a1a1a66dc3a906e1335e66b869899b31cfc34c46c98e7e1b2266bc73f0cc933563a3872a99a7197c34f471f8e861c7a668c1ab03ad333e0f88334999733246654ccd8c8a20ba665c82f0c8a20aa664c6430c9620b21b2c5ff06ca13cc23b4cc78bfe18b2662c309196d1ade3a186b6998718742fd82dd0c591b063a386c09983113c2374cbf82460ac2397c72f0bc51bae39c86ea997b1b9c37cc7470df1198e37a84cf0cc61bf265dc2e7065d32e617a82f70512084a345c2910d161ae639c86b8996f13dc049c093030132d630b84b11967048c2464449861218ea126c24d0425110e22180b3089132c6253844d08d932be008802706dd32b617a82f9010206b4127821289470d1c25143d7810610641a383d6995718041708305053d1ab613186990e7e1ab2654c30105f1329e183863a994b019c1c4861f070d328e1c48ca18ad615cc2fc4c9f85fe09f414f40b9817202fc0154c9d80ce10641c34c9b8846031a381c73f0e05326620a8446992f1cfc36e424b8496172a251c08308320f4224ec4a30bde127264ac5290c75145e04183411929145628b80c30a290ed603080e5076a01ca64ac3e508220f42649c4f7061e18ea648c4f70c75165e1df85968e1b1d0c3864c8f8bd216c4646c4ef0c75322e1df84d4991310e422080c68e8b1d1c3a240fb81f6059a643cc87131e12a44d84c87895e12e44bd4c8588ae11640154c83835e09340f24427895a109c1d2c37b0749) (ReplayFast.packedGroup 6 0x18c5638ac9027e2b4a39ac6290cba1cd2568cad3072e2b4228fc51f180d324600c800d023204543008c90980f19346034c0980c62fca603c0bb0c8e1ea25d2c61f1749301635b829697af13cc6bb4ba18b62329a5bbcbc502762ff20bec17d01392c7e09d8b708f1b019c0318ba1026a2dda3c3c33d07811dee0db8552801300240018d5a8ecb14d42a6475b8cca1b241be41a38b5e18ea0a2c10308e502ee3c3875b028a068c58f82e705be02ea0d1c06700c22ce41cc8c78817702ec2c5806700c6018400e800d0b06161c5ee875d15c62cbc57c839103462ca409182af06e62c8c7198739180e1e323aec06700c60e643abcbd5027630120a2c58b0f0e018c0308019001a051417382e505be1d943ab8ba318122be409181350eba1dec5bc8ba502311e1e2c587870c362f5a719c61b17491dfe3bf84a5096e1dea3bfc77f094e1e2a718c747051d33f61488de50a9930e66c08d8e980f019c0308b3b0ac62cba131ccfd04c51d6e3ad875d017e02b403180610b16111c3c38b3517e72f6c09d8c068f0f2f5c5d2878697bf2ebc582813b17d92f76032806300c22c2c5db813b17e52f5e5eb878b098a1dea5ebc4b109661dfa5d2c06700c62b9622984a08f0f1e1c25f84bb0efd1e1e3c384c50ef11d7605f80bb0c36146a3adc75d00c62f7c3ad8ae5027630223aec75b17ba1d74572806300ce2f5c1cd8ba50b161d923aec2e70eb92f763ad814315cb019c031806116722b942448b308eb7018c033849d0eb51d763168b1f017e02b430c861d0b16111c61c8bdd0eb92c7e05f80bb163d051605f80bb00c605147188e3302862c7c5e34e339c6202fc05d8b1f18bd38c60a280bf0176018c0a0815717be2c7e6de851a828b02fc05d806300c236f428d8b39163e05145724d939b26018c0308af91c5f2b540a28aee9b27018c0308d93163a04fc56d4d9380c601840aa813d15c53206565813d158d2dd60998ada96db00640068115061a04620a6c14d02a204ec0a38b6c829b05345ba814116d5053609a814d173930e62af80bf017a02b40338065088e172c61c8c770ac632025eec06500c62f723adc7910c8e1e2a3aac30f1b25068e3ad81a30ea91d963bf81a30ec932461868c909c5b0bf41984e2b80ce018c0308bc1163204ec5fd4c5b80ca018c13d82bc97bb30e462d82ad17b938a605f80ad088d196632c81d89c4f17cc2fb81b29c4b0c0417a4e2386720e4c1be4e21834e387e12281d89c3b04640898e1b89ea11da053c37f014e076270cc04101ba01ca05cc0b90711108621083889c2f0fac70ac34107a1384e04e80a11c230c0c648434f869e17e2707c0ad01560d04028802a89b313a41e284d89b2b0bf46ca4e0d8d7e21b639e86288fa321b407f81030fa121b63dd810110d9382e17e863a9c13114c31185f89c0f187416f862c9c0b0d6423986ed0de21c4435f85510bbe0a4a701c3591c0314dc2a64dcd8bb2176c6e64dff89e214ba6fec3570a9937ee2db85390b2537e618785b1013608ba673c01119cd37de02680a49beb14dc2a78d819b021c526f9c0fd08dd37c60918bc7174a05445724def8bde18b23d3c6430f4d37b621d85329bd7178c6f4c6ef08d92dce5ba8b7302da2cfa6f3c54f1bcb1c4435d4de384ee03fc1484de184ee0a426dfc3091b7d377e2768d769bbb0c441984ddb8a6e153a6ecc3bf0b25375e1df84ce9bab12ec6604cbf8c2e32fa6e9c44d095611ba6e8c3bf0b31373e22784bb020637362378dcb8522372635f86f09b8f11542714dc589f213422b4c5690bf1370e388854c8e97190c3a547a78c961e9a6bac6011ae9344e041807f1a251ca639482b09b830c241974dbf80fa01fc27881808eef193c32187768c7318e419a4dbd8c3618b26ddc5f903620be232bc05d034e195a6dcc243032619f26dbc5230a4e2cda0dcc1a70371088e02480df044602826dacc4f073e31626d9cb87073e2e0a6d8c4210719011602280729b5f192c32189589b5b12546d686450c92247a6d6ca0b0ca6248a24ac64b0c86193c490434b88ba12541a585f89b4f018c6d34d6b88b635aa6d5c5370aa136a66cf80c700fe0be26d3c06709392ea60d48ba89b4b13341e04da387460e7c5e84da1809e04622c8c59100f5367e040824f018d092612483209b3b150c31085f88b9302cc05885c882b708dc0d4821702b5366e2e882649b33065407a81309b2f107c1c6437788320dda6cac31505060bca6c9c4f7013606126c8c3351a6614ca6c7c5350a9d363622684a508dd362e372870a9b1313c4296411d89da11da08bc11d0022045a6c3c24f0641361622a847686ef0d1c1c4436d86da00541bb4d8381c202826c0c6bf051d35fe273845508f135f613e82f89af71ba4386854d0bba11b26bcc45308f535de22984789aeb0c1431d4d73860a0a826b8c36b0ab935be29e859e9adb13ac6b5c16509bd35a6180863a9acf043c1514d65841a16826b1c1ad04253586135832c9abf14dc2cc44d5889e13526aec4e909c5356e1bf8d079a0e01aa6acc5410b3d355e27881849aab0e541cd8c429aa7010404f44d98a22116c26e40fb89b203ea6a8c0b3016233e42a085c89a4f06540944731867e125c693423f847e06ac3984d4f806601aa2a3c5490a8d353627a863a9a970d2c1a485f89a930c3414f4d4788260e226a2c45308ed)) (q (ReplayFast.packedGroup 6 0x13ac6b5479581ea349a3c9c5a71add03ee0cc80fa8013158c004478d82ca13823c5c4df0bee0be23bac6450ca61dd23c2c1650d2d1dfe14182ba8ee3040c6e9476b86a604723b3c7090a9d0e0619c83808ebb03840514659842e345a2e3c41d04a216742e34009801219623abc423033e14623a9c35b1b551d4627684788e9f1d3c4a885b712a91d3e2dd85b9129d1d360d3824303ad1abe06e8d52822b010c07681148d2f115426f45458a8a00aa33fc33f1a39197e19d83db078110862b78420849b039433f41af835e09322e2c41b09b614622e1c0f512350ace07682b3025114a62e180c50b89148e106822a8917013404e4299808e0edc039417d8ac6387a00cc063053205f400c848b0736147e0a38ba28917018c0308ae308cb052c56a443189ee06121f7c391166d0f9e227846c857f136c0b3429d88ca17e214cc019026a006409c8061003204cc57c41b9843a069c11c82bf05320c8c33986970d3a06e40eb828d054e0ba214cc21d011105f600c829901fa1e340be42998032051c0be40cd82e203320d5c0790356196a066c0cd011509ce2d88d68831713d46bb417d80320184033806315c204cc57a40bf843a023205ec65f086102b60d381d680cb16ec2b2405780ae2c641d08c4a80af0e6c1c98b16803302f41c7801d0032003402b84ef09e213b41b780ad022a0192056c019001a04540338061015a2b3c1d08b8c815b0e6c1c98acc80cb019c0308ad317260e545c74057871e38a405e805709f2369c03380bf0a6202b4032817d0eba31d20bec38f00ce018c3bf83a10746319c5e98475090e1e12056c4f90a62369c1c78061015a1dfc1cd8397090a0e4c3c28475164d02b603180ad07322fca05ec05709f205f40c58273017a14ac05640bd84e613e46d38061072e121429580bd0f1509ce033806109f2369c0318b2d165e2b8429084870a561e2a0c5c06700c6062c13983a302862f4a139c06700c61d5a0c5c39b073230220becd5b00ae048627c852c817f019c05f8c0716e102fe033806115a22b3a05ec52315ed02b627c8da700c6018457c8b3515c61494245878a80cb13e46d3806700c6018457a8b2f1b6e2b84243878a80af0e3c5b7851f0d5e0fbc1cc83950736019402b80ad03ee3162056c38f07320e541cd8065031602f40568019001a02fc3ca863b024209cc18483050225048600c800d06160c3c08940bf83ee313a032c75118e614a463740578a3e14cc35783ef07360e540318057180604ec5e8405796de147c35783ef073601940318057178a2ef40f98baf060205f45a5821d05fa1d3202bc6af07de0e6c02b813b17ed015e35783ef07362f7435783ef0ece02fc1f9821500ad02fe35783ef0ece0e6c5b7817d017e048414e829916ce087460a429d801a006c14e81d285330e3c00e800d06e62e9435783ef072a2dbc14c8b090e9e0dec1f3825f0ed6160c325877087cf1d4c3cb8379836e0a5c6f2855282432dbc1b58b6c817f0e3c05f80ad088a015e1cd83d900ae04ec5ac40578472034c1cd806300ae00bc04686730d3a2ddc09d81f317da069c1bc812103ad01961c783950736062c032853283172e44556406587360e541c780bf017a02b4032806300ae006c31d879517a230cc6aa83e701a608e4601844518da062c1ec85b10b520fd4203821316d21e4c61e43ef96de147c357838f00ce0fbc56f83a107462b0c6334adf80ce0e3c63a839f158631a21f7c6af00c6019c3ab83ef1c551e5605f80ad07e211121f7c6af0742019c1f78c0100ce018c09d8bce8f2700bc3ca43ef815a0e3c05f84450a3e2dbc35783ef0a522e441f8863b15be2c24579830f0f260dac5d284b30e9d2bce5b7829915e51dc63ce825f0ee12c2614c8019001a338a56fc06700c607dc0a18bba87df0e3c0338c7907420e8c63583ef18ed1abe28f8b6f071e019c03086af15be2cbc596839d15862c9256fc061071e2b7c59a839115862ca256fc061071e0e5c1c98b2715871d442994793803a00343c94751803a003423a84ef06dd1abe6c987510ecd1a5634a86ae8ecf02b41c780bf08891d4628f8b6f16720e3c033806500c6018402b83d90ea207cc71b8767165e2b8c5858af9160a2ca40c5803f03ee2c4c06b8ac3192a0de4562830102f90de611c81a7043a0de20bec0ad001a05f21bcc69f011a0de4339869d03b12b0e0328061161608e40338b2f07b202f402b801b07ce16c42d483f51666084c56284071c691d9e5b7851f16721d4471b81f307b214a405e806700ca018400d8adf16122bd458081f7162208e406b8e390c7616c42d483f504262b0c3b38c9106461d3271cc29906062bce00c800d02252b7e031806107262b7c09f8af29c6f019c0308a2914460e4c5104e358ece1a7a719c30f03a5338e1848112992300e4671808c8ea32dbc1c78b9107e2147c59c8019001a325414c830302251d363a886530e991d9e10c821d15fd1d3e3c7876704be1d3a5d2cba51c6616325c8c01d001a17fc2fe837296730e3c033806116722cc41cb8393166e2cac1f7c52d003a00341f7847506dd1e5610c869e87cf02fc05683e708891e4e1b9836f0b5a324228fc51f01761e4c321879496e32e441d18b9296df01840338b71159e018c5b781431725356e1c78e28980f0e6c1cc8b9496e3301c1cd806316e204ec5bc4c0780c2) (q (ReplayFast.packedGroup 6 0x31c0db8767062e1c847244707920e0b743838de89107220c4d688cb1312390613b82c710d537a63288647121630244e089a3105a23940db82770a6e185c2268e788e0f241c16e830304fa0b8c6ad8cb5053e0a840ac8165036a03f419a851503de19443238c090e0e276a6d3cde51b55350e2808d428deb1bd42684bdd97ba36aa63bcde90ea52716181827d021e0b8c1504981852231dc24648c78bf639a427587058b66382a281c0a90e0a140a43ec87d118e26040db8277058e30e42c089c4930321f4463893b130206dc16381031b4d1dfe1418e410efd374e1ac84bf1c3d350e3878d42932726cc4c98e771ba5394618180251ca1222e4c989b30ee2222a73cc65d0e16376a6f5c37b17a92e961ac8dea90bf2e9442f89f0978f048c5e3470f84ee185c3874df182b205fa6eac6d30e253666181827d05c6333c14f4cb59b3204b4012828b1c7d1bde37b8cb49b1b013c67d47079baa13ec38386fd0dd636346f888ba9bab25fc6ea8e778dda1c446ed4e7589ea351268cc4fd09fe26a22cac5370b2908860db82211a320a5a6ddcdbb1c7d39ce0db877b04421aac38a44e189d6059418184e09abb05941818d5d1ada0f14468851a9c8b13ac0b2830304fa138601088a31c8a1384738c3ed030139be1738cc69cdb06dc6fa46f58dea12326e7c277058e373a6e3c4f502ca371a735c2c71b6706dc6b744d5877e0d6c1f384d50dda056438e8db305f139a62c38c3c8a33127c250841f0a31272e4e586451391356e13e82e31ab5399e0bf81811ccb012408c4927898a12c44934e639b060602730c4bf095624ca72fc0b30a353976262892c9b0f03e40964d5b995a0a7a561c6f909a120663228818928b01340c148a385f2361c17a486b8206356a42fc5b713cd212e20d83d29073113c645478985a6228a3bcc84b059a20e23acc7790eb20b243c4485b897612fc4a244c38986217c44484b710e5130e42d8ac30986215a42dc85b097a21aa468c0b51c8920d64398847059a20d2452c8a511a1005e03f80171ca9396e00d81b3041e031a010c07f004238fa72cc6050c16181c46e4e579a4e0c540ae812b0571395617a82f70102393a729c07f01020bda728c1611c7d393e144828b0055242603f807d0305234646882c51211393612382129c970b1c4664e498b3207fc17b453f8bfa0a2429f85f89b6b07fc6da4e4782b2322a452c2c905a62292722c0c1033e32e26c0c5fd0b5a3842160c61d05060c0c17982f5035e05740b082c098ef1adc3794c7185ce2f1a37ac6f50df9176e2ed8d80966f31c463b8395166d2cce07f8b329b0b139c6c242c182560b021b5c36b08ed390e2ef82949c8306bc1794e3f85f20bd412782129c7b17d4179468b84ee03fc163868b02e538ee02883709c730d4c23b47f7858a1fda71bc61f0bf138d66b58daa9c570bf4063821306320bca714c44f1c09387e6f48e009c131134702c3591c0637a66f487129b9711344d549e38c9a278a6dcc05306e536de1ad8d7a9a4707846914db582b20bda6d9c1ff1abd369e25f8e049b37372c2394cef99de1c4a16ec2831b2a0c5430e82dd035e0aea6c9c5390b7a24823bcc0190ef135be13b828e9ad7379414b4d698a6e379a6adcdcb0ee10d3e1a6834e9aab14e42de8592959b193456647dd8c9a1f726a9c9fb0c8e2782693c2fd05060c5417a4d238c421dfa68ecde5052933ce0e4822a99df1bbc2394acf959e191c32689a499db0d6c2a64ce991e219244ba4ce38d6e2cca65ec41107a510661a3841907a512a625489ae97e70c1c5f94cb181860c8264ac2db05713246077811292033244324864312013246481864f13b931ce63686450c862682636c9a30c96269256fcadf0c8a191c4c74adf934619444c948f791ee192456f48f791ee193c4d24c3d982a27ce4f986450c8627ba4f9cc1513e2192c4f94c158c8e19443268a0a93d327a4604c6470ca2281a485c90b180f221c322888a9217191c328889c8fbf1f7c3248ce88cab1954326864f0c86242a32acc070c9219544f94c079246191c484485390a61934327884a90a7222432a88529807009c00a81189803193c48c4bf384d608ca5eec6ef0e252f4e39b86b70dd20a445e8c5e108dd2f3e65e8470977736cc5654ba58b7216f44f24b91980a1cda5c6c02b0516117c2fc44d5889e135465e846c96ef36d458e4b718a0237c25b7c5fb1b592db6682833091e72db447b864511e52db6324865313452b8643a864510e124861bd8564920f241c329865515c1241e49086470c8a241a490c9210ca2242a5b4c35919612d9e5b3864919dd2d9e679891896730b0c3164b338592378258bc6b905211ea63d486450c8628123d4cced14111e763ce86450c961ea23cec7a30c861e72585cb0b0c8a194c42a4b0b913a19244284b098c86192c44e4af7913e191444d4af595a21914325889e95e7278c32289de95c327c4324890693d327b432289e8929712dc25c894a95bf190c47a4ad1913a190c44d426d84da08ca567c9910c86264a3eec6430fb92b36321888a958712dc25c885e80cb1834032495581b6366a4a8c05d1b71148e2d58522817f00e405f41ab80ba06aa4a7c5ff1c111c8e0688d228d9f036439140d781ae1b3a3c6c4eb0f191e1627387848cbf0ffc32f45c583321712066c03701991ce60cf87388f2f) (ReplayFast.packedGroup 6 0x257c4c383bf063e109447b83d5125a0d5c1f086db0e1236ac0da81b7195621ca1eac4390b660f5455a863a835f141c3cb402182f200843d48dad035e02ec639859908761bae1f3844f1c0a15aa354c82b036e226a2ccc31f017515ae4ad864512ad0f9e39089dc81272f741f340219ca20c0c01080bb09e233fc0498d99103a14b4299815d0a1a10fc1fa84310232004c0068e2b062e2db4179409381260b7e16f8dbc86971ffc71487fa81272d9c47980930176186c18184f119fe17ec2468ded0a5a14cc27c870f07ea228c218815901fa1e541a5844b0ad6387c23783590dce2b0c404456b81fa387c23783590dda1b9c38886f91bb613440db88588a23202c2dc880e891b0b946de434b8bf212841a5856b1a8d0b0640c881482f30b0442f87df02f21bfc24689bd12de28244ea844d06b6140423686e70df213440ac887c891b0c0c441848d10fa056428884d506b6207c4d586a9110114464b1896110ce1c1c28084d10dfa1bac3b8448d817613c41818599091a13541ad89ab089a11b437687110a221d4a246c96312c222cc280848c9107277426a89748dff02ec1608303110905e6160885f0fbe25f44d2899f12be21f40ac8165130e1c1c28083bf19161bfc38e8d5f03fe36540bc88b890fb02ec278830310f91f7e18188f7110624043ef84d519d12216278816510fb38fc009887c91070c0c0b28e3f00260c0c05d84f102ca21f6731853290bf02ec181883b89e216cc67f46a9889a06dc63b42c185821aa2387c30302ba2342354c7a91b5a1bcc41d87070d5219144df46a98a6e02ec27883030c1e140463986451056217c57a81b70e1e238c6ca8d27062a07fc0ac833109a2096435486fe8e1f1c3c13b86fd0bc61344377815919ba11ba42fc0bb09e20c0c2cc848d11c520ee3bf87218c8a2762379c0bb09e2270c4d2844d1c0a37b44ad448d889a185c0918179091a0564379817f0dd237ca270c60f0c22230a18fc4f10a650c76181816509c20bd418e831f0e410b0605d82c109962074413c15d104713c46c4851d086e14ca40ec0bb060613c467f818107ea14ca3c6ce0512b1186632986451c0a23b216ec4f11bd90b0605d84f105821dfc16e86030c3237b43c6893d134e275c4c189d313a20d641bd85350b7635ec38c85648f1b20743c68645135a38244a0478d9352382449f42dd85ba1e32410c0b30a391e3640e8821119226a43c68e4110fd2086322878d110520764c2864513111e36171862c8eff0c0c0b282f5062e0c6439042c18efe0b0418e831f0e421d9a3bfc0bb060613c467f84e10ecf1cd43a3c6490ca6276a39ac9030c8a23fa390c303004202ec0b28e3f196e006c06383c50a121e32383c44f08a225f2382c43f086e031a37bc4f508f1176e16a82cf107515166d3828e8a8706dc68e8daa8a27176c2a7432d8a8615120d8c60b0659024e04981b08a2306d465540938606059422d879709d60bd471f84e30a26144418e801b00520f4c0498da883630c0c0b286f70f2d06be181802102ca32b471f82f9035e06c237bc513114506c6181816505f206c401482f5063213ac3cb845b0a22138c72d8cc507a502ee05d89f3017630522ccc27d1ca20c0c2cc46f588ba36722cccd95062a0b5c0d7877f0c46395a26cc6a708590cb613b82c90e6905e630b86f4817702ec7348af3017639a4323865113f102ee48380bb1cde241c05d89c50dee0b741818767196a14540bc89af110a233472589c713da048c2808c7082f302ec3b3890705ba271437b85371216272c19681b709b211440bc88d30b031914467417984ee0b1c0bc8e3089b31c1c4d9432d904e191441141798c22185c4d940bb8dee241c16e8d990176231c0bc8821131a259444288cd1c96271c0db844f06b609dc081828f1b9211c20bcc9071b3202ec46386f705ba0cb456f890b089e040c26c864512ce208c467835b036e0b1c71a40bb93d2241c0bc8d990dee0b7429b80bb065a2b7c485844f020613643228823119e06dc30882770e8e0a5226cc82711a6374c0db82c704ee251c61c858113cd0cb643e881c81770c0c27b89071b32186c2fd81650f2e116c68984d9198a36ec56f890b09f2144c68a8275020602ec1de80c7062e0bdc0ff82470b320cb439082c3162d05e648382dd0dee217c0bc88c7180e27a456f89cb0a6e113c382864512ce26c446783bf1a851c1629b89b3104e234c4b48617036e09dc3d9875282f3217c48385fb1cd20c0c13e82e31ab60a840bc87048deb048c37a485f8dee241c16e89e915be14dc42f89cb089e264c485888b0de21bbc35f8b710c8a208c73588ce96e326cc469861704ee178a4c9c6f70606217c4e5851513d2241c16e827d05c632d414f82a1036a03f419a899303de19144d88b71119d217e18189e90dee241c0b28d5d1ab633142f785f30bee008417a8cad05f238fc18c81ff035e396c1e2878d083e108c2bc885f0b2a1c84375888b92162b7c44587710e0f19144d846f7920e1c1c73789070e0e271416e87670ded30262258e388def1944323890b1812270447289db0a6e185c27d845104ee1bda3b3c907118e11546ae4707920e0b743838d990ece1944323890b134623946e789da91970d6c1ac89248ecf241c6cc86510c8e0c0c0b284eb118e1e5c68984d9198a144c68a890b18121e8c41683bd0a6e)))) (q (q (ReplayFast.packedGroup 6 0x3592403c23d12a920162778dec8fff16b46b845238602148a05fc0cf017d024e27580928e0f0bfc38341b9819606e2395c5630e5605f23fdc4ed0a650a7e0218072838b0c2c0e2829e8fbf01f404183fa8f2f01fc04184e28f1b049c250841f093d1dfe3bf88ab0592215228cc5f10a31005e181807f010202d405b8d37002d1e2e4738923058a227a3c4c0dd01411de645287788eff0b341698840863b0c7441a448d891a190c01047718612355a3b3c185030203bc6d0475980a2046213dc27b1b391d4e0a68aef16ea2b2a391c07f01020be228fc0830a3d1c860cf82f482c7058c61d8b63043630420b1c163042e08745b0416396ba0864607409382c6024a0cac19502551c2601d87228e0f09f415041839356060c4de451f868200aa09ac13516f22c7c56941358266147c5714133826604d457c434d869a0f4237fc0af1041107e20f83888de7212c27144d58e0e372c4c3415f82be137a05cc33f017103e607c85f88503041c015427f84fe0a040154285850a135225bc80d104a12dc40b44e181860e2226ac2870055118e26084c712510f9e094849c8787216c72e899086df13d4642802b021211e2160c5f7057509d625d892684df01441b7811904f60d0a133c4f119fd092e07880f30bf1091e2d5863a845f0a1c15d417b81220602049c46309bd0076187853d0b5608342d0801d01260594275878b05ee095c0cf8d368127360429e85ab041a16842d1841d07a20d040e4855c803b16ac0bd801d0bfa0264106853d0b56168c2d0841d01260c3c04d84f71bf208c4125857d0ab2111c1fe417b8bfa13ac705401d841a14f42d585a30b42107404185fd07a20074106830f0b56024c0d782f702ba031c133822f02f618ea0d7c3171a6902662d584f1194d024e187809104de08ba010c093097e0082049c97f096624ba010c4ab1271006e04984d50042024c00d862701321ea405d84f10a5a0f9c313870f0a6610ec21b843f0de636fc18181af097a2b843ac8705062e0cbc12382c304ea39b416041af817613c4296870f0a6610dc21f8dbf060606bc19882470bee17ac2f88e1107ea06043ca84a104d20f0a123c33105e6091c2708d0487cf02ec278852d0a66189c05d8dbf06060b8419a832f0f3a34ca0d7c43b062e190c3c187048037024c04c801b08de1ea200dc0bb09e2024c2968099035e14cc38784f9087610dc21f86f3060611bc00d85eb18e638441f383f5089e06046ab856b02b203f41ac8599979e134200dc0bb035e0c0c00d8c7302b20f9c227856b09a21bf43848e0288df0b9c6de4099817613c4296870f0a6610dc21f83030a3a059423781810bd602641fa8e128127024c7038dac891b1bfc25f84ab126d0c763c48627059220d2090c4c10992201a049cdad0126048432486451001048641686531009024e246831d16ce02ec6de82c3035e2c2c0db8e6d1bb6178438586f90ece09d405d85fb09e2024c0ac812109a10c762468b67063a09d42f8862d058639b4585431d81760c0c2788cff0bf6024c18e882680370bd471f801b05f112362468dad0176166421b827d0c0213c41818cff1c8a024c296870182ba147237fc97d096624b2246c48d1b59008605d84f1060600842ff863b0b661bcc0104663859e21021a5c61708a20efc280866306951bce05d84f10bfe0c0c31d85330a5a0fc4387847708aa114c41146eb894234f424d46db8a6e37f2302c6050c12270230cc1b70fe9178e302860b11c915163258c008037006c6cf4511816202bc1904093817613c418188a311a2024a218c33f0715060e1df89608043060c01083e18c4e1ea21a5c501069506c639b862883070084325864307c2060c26a88e4830700843138c730c96190c05d84f1060610c42fb85eb04fa18ec44e85b30362060c22789da886300843138c730c96190c1f0851108de227421889da8a2300843138c730c96190c05d83e109e235d42d9877f13b6113c6f6878c889b113c22689a889c3006c10944d586060c5416d832e88df05943bf887c8863113c0d8c53703610fb613b8e6c87c31254010434b88a232ca049c3ed0301008601080930bd602ec278830307c20d2c63987a9017606bc2788ded0dd50fb6278863b07ea37fa1a5c2830bd609d42fb80bb09e20c0c31d8c7303061ea405d84f1060614dc37984e10e421c1c32e85e30dce1c0423780fd086205fc1fa81591b8a37fa0c1c30302ca39c4271409381760c0c2788cff0b66060c6de809305ce2d9a049c0bb1b7a06bc13e82e70be209d42c588f316160fb4227809283070c0c1a58b670606060c1a5c81d05da32ea16ec64510c1060e05d828304fa17c413a88f303060b74227858b09aa024e049834b0c3219244164093889e06dc04983590c320f564ac864911d50b761ea82dd07db0fb43a3834a87db06dc1f68359167215121f6c9410c9223a21eac2dd07a9060e18184f119fe09f42f882750bee059427183bd07da060c07e862d0586162c36d8b0b0a221aec14845118a6e1c4438e8e030a22164a36dcb0b036e35a414944d5889e14dc26a887910ba20fc30b8ba489ab194c702884287ab14dc43b883710b2113430b87b31c0505e62db89208043008442f87a9017605e4010885f035e0f5418188830e421354322897087c316cc31d43d582f2008442f80bb035e0c0c2788817133e) (ReplayFast.packedGroup 6 0x59428e8623050609ec3178d510bf2123c5a88257033e2d7403f873902ca05841778303030a108c28e8757169a09ec141862f0dea232443e80c90c4612040b4849108a614cc41380e7088209bc49f858f03c600ac016804f03c2157c15382bd0b0606a404481b907fa2d143f7820283732d4c55f8b57104a2d52044c08903b506a610081b9035108065a783fd168d06e60ed820102762fbc0dc8bf484032bac09f8b0c83532bfc607815317d1022604481a9047e086449b8bea83532bf409d8be68113086c0d480890cea08020edc085011219cc337869d0d42076c11f8ba90401076e5d581db17610ff609d813f1589078e0f18e2710de0af213dc257033e2d445ae81650eae1ce4211851d060606141778161050601fc49f8541129e168c13d870507fa014428f81e3036621bc3118283057a124408c86010ad109ee1a683d104f6300a5aec30303012d4627584f10ead2d360cf82570846326c6cf807f1a6e24846df84eb19a916462058590810b02143f78bab043a2ee256ccd4b070d229614d804f1b42045c01280ef049613c40c0853b1c6521be14d8da08ea71d4c08080ff10dd20961ca8824881310246d2475b95b210043ad4889830201240bf48259a0e20920b3c0ef02cd1de63bc88888463168c118841d1c2d2226452888882bf142c0af4b498bca2e825a1c5ab041a0c041184b418706127259fc027002a044a3eac7d50202040c3df47d58faa03fc4384b3d89f627024e4c9c91a32276a0d1c5fd03452cbe231839f165d2cd62a0853d0b19278649e89e096530c346b3451b833e146a58fc5ab041a168a58bc3c91a7504460e7811105452c0e18185ff1a992be620181930da92bde184833095e7036469f459186761642577c5290b9610742d143c7878e16a46ac49e9806a0e7c4f44adb8b0636b256cc39913d12b5e29e855c88430cfc2104ad5888a13bc22342139c4a084a4f9c18f13e52b0e00a8072957b0e446954aab855e1d320aacb4115562af459e815503f62cfa555cb4102a62cf234ac0d50cf104c60cd813083771a540dd40f981ee03e24f9c403192d27b60ce812a93d3035403545698ada15a2210c3ab0841118e2318b29073231ba231c391072a2cd21e1c3c30992118a0b7c16f16e527864f08af917fa05045d149e19c5e050c0ab8b9c93af050c0a7815316d51ef618087bc8fdf1fbc10d821716911fbe5a1821917591ec650d8325143d1ebe3f787b102061eba3f7c0ff02021fba0afc4eb02bd1f5e2008527072e10ca1bac05306e9046e024811a8fa701343eb47bd9952065c17947538fa6040c3de414d820604043e1414981ca0a7a09bc14d0ea60524564813715a9275629c8dd893a7114c71b49d1821e0c3427a8908939716c4649472997f204ec5df46d18c2e048c39446838da21a0a4e3c2fd05ed2716040807f05fe35f24d7c3771a8e0fe21e2c3c50a12137204fc20d0602148c11880df013d233e326864b119d26b631885328af315e42c649ab8c8622724d4c0d501a62a420edc1a703b5269e2ef828e932f265c08189a687d30fa407084110889269e2fd860109822bda4cbc5fb0bfe31ca3d9c7b30a99264e0db8c38932317ec61e48f587420e8c55548b9834e20d611c81d8863b0c7441a88b9058a23d24c4c6310a59252e31884c3833e14b225bc6010bf617fc26185fd096e06dc4cb894b13c11f5e2fe85ff0e651f064fb864513f511ae3eb81030f8100f601e846a930f0b9c6b049858bfe0c3c6a64983849600aa4bec209195125be581839b182d25a60098d0e86d713cc1b5472183321c8222dc45b0699259e29281a490bf18d431b81808f1313d442f404180821e224b2cddf09da257e0288476927f108c680416f92be24fc0b78be28e5f0874067869d0d621cba4b1c0491b0503ce07780f309bd258627a847c8cab10ec32a495f82e224fa160c5ef0581002620780088197032c0354683831a0364341495588260e3249fcb5102d62d3249ec93d127e04fc09e8b1c927f24f456d815515c524f60a9815102762f122adc55b1c1524de49b815302762ef249bc93d15b1208e49b8153104524f609f8b12926f2c1409f8ad68e97009408947498e961d22496c643124f192c3f54923876614ca490c3090301245620d8e149203377c276819d08f2116409548ff89da14b247bc4cb02cd23a627685ff1c15236e19e840706fd234605780c30889231e00888c6919b067409741498292053464048c98b521722463c02706e1230e17e832e91431054222489385fa0cd2156c3e508890aae1558c25055e3122155c2ad055630c20cac58b1c3103d607a81949117010c08c4885872e34b2425c3411095220e076812c908b0bf426f84e308360d040d78e549067211445082d31065211616682c9108922060828de08a27175c289426381a6098c035487d88360f4213dc60104f521de2d48cfe90bf321423b431b86360cca16bc30505ad216e22f84a085af0b5c6a0485991b62454162889290870c0c17a85eb05ee020470885a90b6232e2217c0db085d19e602c8678906f1034711482b88021224711482781ca01840cf8d0a904b101c19e837c88d70ce41c9846b06b91a5e2738696904704ec5d7482181a601aa40fc30305e91cae20781a70e5520762ce83d2903313d422442d98c460b6462d480d9012083471e48098b56)) (q (ReplayFast.packedGroup 6 0x143c47f49839bbe253c1c2827a9303045c0aa49778c4e31ca224c4f108910aae13582aa898f1304263898e92db21942b483bf10fd1e7619a832f0a5a1e74299478d884614aa1b7c6230f190d7e1af836e92cb139431d40a191120284490495f815e397a4aec5ff0bf1256e26e86310bf1255e4af8478929f1a841b887ee928b14746ff4941833e031a49dc7990a650f3618a88c28797192c67a43c58a1213741e28dff07960f3465e4933862a0b6c6914823911e0b4c488480d8602203227ec68109fa14044994819861e026c27b81808cdf191c4a1456b9b5e15aa2e6cdbf0cde362223ecbcd164604ec5ff430b84ee30e2151c5ff1031073e5e485cd17850706185847d0546116422b81cf038200aa3c1c8230f062fb40a18b988f07208c57446178c2e0b1c3c14929821e1c1a3c0c93717ed0fd60cb87811bfe0fd442f453f84e224a200cc0190a7d06f600c81bc8cdf0064337432d80320cb2498c01919bd24a600c8d088f1300643c44845803221120d7c019035d0dbe00c836e84ff006413f470580321c12142c0190509246e00c8e4e9207006472a48f18032367a3cec0191a651e6e00c8d0c818f0064063479980323222015c01900551e4600c8c848f1f09cc100801a8f0323446ff41b19b6e06c2052c0f71235012e0528df70096076a3b6c5470bf11d86145827d0225151e00c854686c30d8415942818032042c140412b81da04aa07cc0f9025505e629c817886bb0ce41ae472b86721caa3afcc551856158c630429384ee0a4a155c30906690a8e3b682a280cf17dc23c40638b56168200cc79d0b161d7c00c879d19860aac3b040198f3a1e0400c82c300ce018c6de878f0966048c3c885831bd61e623c8c06700c619142c18deb0f351e3e3c786450f2115061ac85350a81006600c879c8f07048c13b89808033162c00c87818f0219143c147a395da2e6c0a18bf68ee7336433288208edb17dc23e475f8eda19243b686530f450aae322875e80cb14d41bd854d1b160192154c2ab17960aa45da476d8ee619143b648cb80a225122bcc1e70af1232627a847e8a7f17f429f8b8c9167190c4f148a58c660cd23d6c63f18c9135e3218956869b135c20d834c8f4f1a9c32287a18f4e1e82353c7a70f5902361ff83dd085a1a9c046489b8c86192c4b948998c922702219c4050ba210ca44bc307066921d664389ef137e12944d044ff93be26d427f89f8903b050c605441d883a207227dc4fd09f624e2439c5ff19ad219e17e82f280c3018402189828f8b19143e247e98fda19143f4448b937e19144e143458b1636b216cc34505b10fe61ad8cef19d90fde1fc848b07ed20de29a8dfc8fff0dac2f987fe8d3302fc670869890670cfc20f43d1883a0f42413c13f158d1f6603e8228829b05343ec80ff10e9205600f81128e83014c2ac8740902336f46d641bd837a071c01547ef88a604723ebc747120511ae235810101fe21ca25dc9ef09762682121c83310ce23c416288b28483090c1208c1c8f17193432589b08f0f394c65c477f81b21f5a3abc5ff13a51ce61838986885f1014217401b8a96006a394c4070f0d1bd62778b488ddb100455e4111861604421e2c4e50789032e01780ca8dcf121441b40178046005a350c45312c904e6276847e826704e40994017801e005a340c931128213fc49d467f993a19fc1fc44d189de14ca0c8c05b03221a02156c4110559118e268846307360e5c1c98b2689a3134435083a1073a2cb2350cc6707462c92268c4d118d119d619f8cda884f3754213419d833a331a2b4c569112d15062a08b688cdf13c41848d911b81171607e8df08b33078464a45698c8a22622a0cdc30dd9147e29a856489a32cbc63a44918b5e0c1c1358cf2874b10ac1d2445b88b6214444d82cd107d116e22d88a905a6238a22dc2c50592247a1a2c34513fe16f450243458b7216ec4fe42e38efe1e2a16cca03141616dc50442bd8e522c52128c5a30b3e09442e5427584ea398449484b312ed0ace2798476810b02143f78b4684f7128407686ea842308440d9426f8606059471f423f9ad6363a10dcbf1176604ec5834203832e0c820cec4531aee11dc0288371004e0d1419f849b0942067409482b3129d08062d48e1083b7169c56b41b9836e1c3435b8e430a9d058e0db870d0d6e05864d3854e801b058c317816104ae067c5a88b5d00fe108c00682010e0a26b2006c1630c5e05845a68b51001a0c240c2825716ba108c0ed81b9040317141778d2e83b7059437f41b98bfe18bc30082570846141c1778d2f18060f420b1c161169a067c5a88b5d001a0c240c280fd02b20c4421185b509f20bbc0b282ed0a3a1d5c6948e0b0c3e23246a885f913a6112c22d853301ce110419a893f163e169c0b181b90c8a25344cc896d0402273a0dcc0fd0c8a160c32589dd12b625d40dc89a482c703f40ed816312d625244ca89cd04030d542cc416382c6078e465892b06ae25720b1c2c30c8603f40b1881513420b8c1bc887082c7187c07e81e31022249445284bf02c5078e23886ed0dce1c443a28ced0bae19020edc9db12b225cc4fc89a3037313441ab8bce8353189c61e41618f3a160c694408982ca1472006c19f16a22d742118739060605940b081850a3a188c044800d00c6019c57282d9023102266948b4d0e72108c0cf8b5116ba) (q (ReplayFast.packedGroup 6 0x16bc5f984910afe09ac3578c830b120d4408b829108860f0c32587d515a62e545bf8b8116f6035401981a7047206ec132429186a212540e585af17e61abc135857f0922320c2c481fd05860c1c02285fd12ca192c3ea82e50bc618a439b86b70dd20ddc6f0829117a222da1bbc871198221fa1a8c495039606a42d785fd157d072e2c481ca8687190c1a187eb11ca1cdc0828ce28593011458441cb8592072c15e432f92ee12f42b542c9839601143258643134625cc3f588e5113a25641aa82770592253a0e5c1cb0b12189c264856a8397189c61e80450c96178c1a181cb0b1215fc19743438c8618a447282c911390cbe19789cd0bc61cdc39d871b06861f6c3f587cd0fca364c3f343438d6e189c3218af5108a2392197c5e30c4e190c66487a911362bd44ed87eb11ca021c16483bf0c521cdc36c83e3084a1fea175c2d50cc5072e0d480c58b4e12542fe81cb0b4e14f42c480c503b615fc1758caf102e030c28681c507cd0bae4e68342818b189c61e86270b12169c0ed84950bfa03140e5857f06861232062c4950b4e17f406281cb85fa2592062c57f0b12076c1a88caf092a189c31285a70a7a17f440b81cb018a0bf450282eb06ee0b0c197437783b60d4c1a8857f070618a439b86e908990d4624a85a70bfa13b470543438b4e13b41b1853d102e0d0c3c9851710fa14aa1a1c4170f190bfe32584c9096a24d2118c64d0c96233c1648886813f0c041068230809b027c0268b4282fb069c397817c85e71fc43da8b330fe90a0632184c105010b9626484c112550af6321829d8992130449742818c96268a0d8c64318e613040d8426f8502229a0d8c64b134606c444d4267896a27020d9c5f903661e42101c75d0a650806254898c828326f44f584a5133d01160228e070281079638284d08397072c2ae41cd86f615920e5c3430539065e17c819702cd011602282e50281050e0a18153027e2b720a1caf102862e7a0afc15f018d065e179819705f107161bb8ceb0b3d06fe06281e48293270c09188e6827b0ae45ef821d0f01042e0238072820f0f54322806d8ca623b2022c2ff09fa09f464f81bf00da0b8457581c509e20114656820304de057406282bd1b59011613e870700da2bb41708aeb138a042c2788601079e041c0e5814904ce0804022813d0a222b6c1fa84451289072e64f81cd158e36f42c6410780da1c1c0838c9f039627142a3810b158e09f457581cd125213c4300831105e611840a482670402166c1a88d9712aa14ba1a8c36d06a1052664f81cd158e1632022c045029226b21a8cdef06a111861708810879f05942758461079e138a56dc0c51961159629a85651b16153a4d2c0b10166172a4d0c1f508c516e64d085b913492b1e1708ada9317262c4ce406d80da13f6170834480db2b1c022806d15e607d427e4af395d62b1c02280e50ff52bbe329864912b12b1e13e870715da278215ecdbd158d0546453858c82830b846d6413d857a05040a8813d15b905065cf814115e12bb63ca874305e92bae170890695d3166c17c498b8c8e262a152c58b18790116022807300860a92571cae3093d2286299852d01cf039c45048179c2a0942090c121097e205a571c0c304590fd60cf83f487fb2f6c6d18ae285732d2c1fe8b5883b338840ec8239188d03d6693831501ea0ae2562c5a915892b5e4bc88e2958f14742964ac589e60fea55fc4ed194d2af6135833482af055c61581431765055e0ab8141176d0c16322897a85c30c1455e82e106692af617081f1193d282661a8c33072230da502caef0b410fbe59583ef166127f65828c1b07323062340c05106e513f669882a4889b189c325844d18e513ee27e868109f6251a4f7c4150a59278e32289749393069c3978834936319444d949058ca2234a280c9050a01260e4d88647138125e632288e6917f22fc62749678c8a22ba307c60f1b2514064d889f10a022722482cd19167a272245fcb1d072a315245ec4550de60d04271409d813a10fc29948b38a6e1534604865c8de71154379869688d311a4700475b86721d6a453c61f08a6260a442c10102061ee2109c21305f51e3e22582b286930e2c1a48476886713dc3c7417b860e05ea06dc0db086520f606c883c8c27036430948599166354a422c2c71bc51cbe11c872e846308c42d047978f2e21120cec61b03391d6e1cc875a904b00d44124245831e2bca04fc5ab013d00261228008907b10044424613831e259a166c2cd10b105e6309817884db193448240958b62025413647998e0a14ba150c027070a0a82304c4f10ee203bc490450f9b120c7c287850d08821e640d7826915ed0c363ca830c897304b444184590ea111b64e0845113b51136226846c88bb182430588bc883312e425789788707181c45f42d3889e375a166c2d305920b3442742d3914e0b4c41e430d88321272140c61f0706114c13d8d768217042c0e581bf05010a8622e86ea84ff234c25c88ba82170c346a482a5021609fa140c30d050209fc15049df833e066c24e420384fa0bfc64f89df040632b24efc27d05fe327c6b182f293a7013c01545518bba15424e7c1b7010e2d6a45fc6090c1622fa4e6c50711fd253e0828d9a90e7377c59f894e8a7716c443940198a76187c22986a10fde0d8c00c49ad8dfe14ba4d3c64311c9263e16a883e930f) (ReplayFast.packedGroup 6 0xc561c6838b01662b0a02bc057117d0a9607689e083d3105c2e541df8b4e0cba07ac1df05b603d20efc2a5079a0c540ef81e905b60c6c688893a854b0a941e643cf925a1fa20e9c0250022074a1e6ccc3126616321e2c7d5029a16ec3a943c3966e0fbc1cc839f18d506f60de82288773243c324882313f50dce2d785fd194d0dbe4db864513690d7e4f189708687169c224432f8a7a281217fc64310450bae32287da85230a4416183cc85cb0c1c55e42d78c8a26c2151c4f5021a232c4b041cd836e0732148cdad0c3a2ce2140c357084e20da118cd2106e211ea100cc9d0cfe0fea04bc09706dd071e007802306e61f7a037c0810fb1015604b81c700de0da4086805482bf0d7c3c4409b81360c3c27b875502be06020ddc49503630114006415188320802006c27f02a20d0c0064151846200360a8827f0bfe10cc006415f81de1d620a8c1a904fe003427b8151013616c4184876717e50546006827f0c4e054418f843b065d054658481510e6e058c66441518c8618a430582ff0ff100363138c3d04fe00341358af702a206c40dd88fe82a309fc006826b03620b5c18f827f15ee0c5c0af83190a96189c20a81510a39057e278816502f6057a073c445063d028667b85c302fd00362a5800d0b6609fc15181b0801b09fc6df8309001a143c0d882a311fe0a4418f86ff08721c04050400d84fe039c13f8dbf09e20c2457b831903620a8c14080b305221fec07087710c12248408682ef0a8e0b5c28e800d0fde24542d242d79b1209fa148cd7f02ca0f3c6e3810d12362ba2140c27f15ee0c5c18c8dbf0c4e06bc05082ef063e105c4988b350b4906660cc852c82bf11540af427f808a190c1758495008a189c61e828104fe17fc14885b1157d0a4658482910c86192c47283ed105909fe16b82910c4e0ee4567864304fe0b943ee43b9959a0b5e4bb8b090522190c493864305020b5c172c2770c1614dc44082e50d761ad438884690cb909fe3e3827f05ca22ea148c29107c20a0427985ff0b52382a17fc1b70a250a460d4864b0bc60a04402829085af22ec2368805115d0b3e362873e8503011444d84950c860bac14042bd809e33ec08942818c862c240d482cf045e06d431383c484230a24108426f86b611c2117c495035209bc16b822f05aa2c22117c2810579078616d81e10b3208bc4f6428184de0a74140826f05b60b5c2308b090c86192c44d8cc9139e1faa140c26f05b60b5c08b8643029a0a045c442bd818a0f2a137c0c5057a0ee4137804505fe192c2ed845d07c626d435f84b510d909be276826e85ff0ee4167c64b008a0b3c25482ff0c86144217fc04513550b3e4d582cf0c860bfc41686bb0d7e06dc388873d09490ee6022856507850af632582bd008a03141dc84a91356190c4fc851189da178c17f8a0711ca1aec35a82770e2222ca1dcc281008a15941dc42cf859e263a1f1c7e1111a211446a43b9808a396431487370d6e190c32582ff913a1fac59988e4857b0af4179c0450ac90af61e184ed057a0bcc29984ed0766351413342bd857a0f0c17984ed0a6613b41dc83b317fa351425c893c85e70314313858c857b0af4062804503f60bfc17983e304cf190c325826687c713b43138d770fde03f41a9864b0c862bd4664837913f106ee276819f0a66248c21c8d4503750bce17f8e590c521cdc35b846109da248c6a286430972144417983e305710bfe14082fe87870314140804505ff06c41e142f38c960bca15ec0c5008a0af417f45658c860baa2abc47912ae11dc463811284231524108452f89ce22f2295c4e70de50d8622b836081b303644f9450f9b7e143a17fc5111cb218a439b870d0c8614ac0b182fe8a5721a444a883710c10bfe41482ff101d144672c86290e6e1adc321851085ff20dc40942bd857a21cc17f43c38c860f0c4cc43e382c60f8a288c7e3111e211446b446d897a0b92185c1b706150f16639828d06b6154c38a86bf08d9057e6df84f1078a057a27ec2ef10bd06c6313864b0bc606c2254c5ff0b562afa252c5530a9e0d4c2eb87ef04ce18a2236c14d052d11863ae87fa889b37943bd43f586b6154a1f3c68306f90f8e3e1808710d10f0e3f182e5111d034625e8c72811b0344046438393de14ca062c0c509290dde27a8dbf1275039e18f80e71b110dbe27a810d03090286278830901410d4632186270c962bd463982e50fd50d2e2298d7712ae2cfc1b78112853b09ac16d8896818b031406ac2db0799031602280c50462035414e80c486870b0c2e6429d8586173424a40c5818a192c4d340c58c4e30f406a85fd09e20d4406a834b018a12546c4831f082a0d0c6df83770e1e14742878643053a155c3f74377869603546c485070b120bfa1a5c0d509e217f41a583518b5e329c24a434b8c960ddc06a8351018a12546df83090c1618a439b871f008a0d2c32186fb0d6e13c450389db12e6378407e8ddf02fe11b4723434b92da21fc432889d0ad235541a58891003221e21a8c0d5018a182c31487370df61ba427883770c961254184862712ee190c3d4889b06a2276a1bbc0c501aa12541a180bb09e20c240b2885f1112360c18f43519072171466043438bfa1122172c1051b9a2f4c31442918c96189c639856b15ea12f41a141cb81c608ca0ddcd850a39035624a8323008a152c31381cb042a))))) (q (q (q (ReplayFast.packedGroup 6 0xf400285f10bee02ac023807709420cfc48d4077800a17c42fb82b701ee125c375405397e2308422e8b07008e30ac22e8b0701c6307c11d808d16be01d4240800500b611b461480af0156052c09f8b7d1766125c1168c25050a017c19b83e6807b2c1c0a98bf0800b2fc40658c2b00a6016c2368c29019202bc06e8b5f17e2149c01e8c2307be00140b4817102da2df45f282bf02ce309c26583ff059e197a002c0dd16be11b4614803d18460f7c0028c2518562fc40718c1f00a6016c38486770d8610bc617813f076204d424b8bb2807b00146128053016629c419f83ad07d9001606e8b5f00ea2fc40718c1f1856014c2368c29019202ac538803d1846011c00283d907ba309c1a0834d1096245418984cb17ca05b40c480a900ee03a4075876d176612644f640a98802017c29386890d0e1a1436180a90d1e1dfc12e81a4800b11b4614840117e203745af8c2b00a6016c057883d0dc21b7c36686d70ce203345be8071000a0df4240848902562eca038c0dd16be2fc40668b7d019202bc045807102d205b4265807b82ce2f9201ecbf101ba2d7c02d846d185203241ef803b107a1b8436f86cd0d8e19c4415835d007a022c5d9846716fa05a408a4071819202bc066808b0e52128a029c46d185230b402985211855014e6168053184a02345af8bf1017a01d402f846d1852100c02d80c90166063c03882450cf61b7422e86a3085a2c1c1ec83dd07be038c6138c23183e011c1db837080e302f42368c290806117458380e3183e08ec11b8c21183a01ec36f86d70ce201c4613833d07ba102423e407188da30a406480b10b3a036405f8c0d1ac608541778071011d03661ec83df083a0d04611407b80b611b461480c914e210b41ec83dd00f6309a05ecc2f070e01d402f846d1852016c11e85d101b22fc203dc41d0b8e15b41a7405388da30a461680bd00a6309c1a380f316be037406f8b07183e08f411b807b185e3074370841d0cd20fac10c40f381e619dc361807b070d03ce61680bd00a6309c1a380ab08ca2c1c0718c1f17e208f411b8c2f183a10742ce83d907ae02fc06684e9181a2df407981ad13a501c60b68be480a711b4614840300e21b8436f86690dae19c40298387983e038c23440cb88ba2c1a029c05b08da30a4538823b047a08dc6108c2f183a0e1c5af83dd017e30340d683db1846014c0658b0707a611245f843db8cbe133423e43d3816602ac19f83ad00560e24652857704950e1e06e8b07185e11b46148421043327a4611407180b611b461480c9085a0f741ed8b5f1846037c60f823d00e102f60038b5f011b0374234407b80b611b461480db08dd001e0038bf080e31084617400780ea11b46148c2d0806016c05880bd09020e1c362824500b200040038b0701c6307c0388c2707ba023403d8215043a08642c78c0d1ac63072038c059160e01c464e438780b611b461480c90dba10b41ef83dd1846309c64e8c2b075a054c58340bd985a063c03a846d1852100c02d80c9017a1b5428186dd099610b41ec83dd07a502f602d846d00b22c1c03885310ef9016e2368c29016629c41c78c2b07460e741cb8b071846309407180dd067e108460f8b5f17e20e1c61785d10a4e120411e84b5185a123c0c78725017a124c02d8bb2896b11b46148c2b072e30941ce8c23071e2fc439884a5827e2eca251cb7d057e309a247c46d185230ac1ce8c2307462c1c0238397184a0cfc055891a817b11b4614840300ea032405e850307b20f7426583d38946309a1b8c341083a0f4c1b88c1d0b1e15640ad8c0c88fb0bbc5f244718842309215fc16902da2f9407782be88df30bc2b789a488db0394234cb0708cb2fc422ec153185511260668b7c88672fc4583821b028e08b45be4427910a1f2c07f88568383112c27184d4821f13d408781c0868717f41a143fd93fe191450142ad87ca145c156896906da231c7078d7e84ab14a412a8c8314090f5630a860d11cd0c76148831c8627136c43e42e1882a25020edc38f062a10c41c58955004e04b41fe401380261d2a006c8e3001a2352083c6350f3902ee0868790813f041c04f804d05c20b7204fc04d05220b1c4b3404d92b2135c4ac866f013e1f3457788eb05c2217470388ad04ee013421388450d6a1b0465f846f0831027e1ea82e70b9901362c3894912b217ec70388ad062623ac17e804d013e076c05d84331075076e04f89530b0e25244ac8e07115a0c4c47582e110ba013440581b704ee18443e681db089224ac07f8537036e0a542a186b506a61e3c32e4449820a35a414a409f92b2381c456831311d60bf404f81db10ee13bc33741db8f9a013440589591c0e22b418988eb05c2217417e83110b0e25244928087058e03fc3458db50441027e04f85fb0b0e25244ac8e07115a0c4c47584330622191c4a188a115ed027e4ac84f10cdd01364ac8e07115a0c4c47583110e7100762d7853d003a08340ed809f162e0132213c291058e22b220cc9390c8a24d20e8c9fd12de0e8c1cb8b00838707440e1802a87f7246c17d40ad847202b21f7c55f1391066e0cd812a87db0e242b98725091e2b62166c29105990f8e0db8d38863717f418d43e19106278209ac56f1b6104ce09a89d707c204cc23243e193ae209c5644143828611f21e6c7fd0ca6206a197c9490c8a253218dc5ad1919) (ReplayFast.packedGroup 6 0xf84080c2c7171101de31685ef051a17346de802109da1d444ab8113003e0bf43ce40698b0e36f466188c500ae0d4c03288d70a6a153438986d30b1622bc03488d3095a0e92034c0651986235c29a805706a6153438586e50c5a180c6de88c50b1622bc1bd856703aa147c2da817911c217b438986d30ec601a403b82ad0b3e0bf4083406980ca36f466188c506f601a425983a680ef330c46b810105fa01da080c1b5036e07f413587f880ef330c4578dbd0b0610c466781d080af019431685ef1b7a330c02b8645118a161c46b80770b1622ba03bc07711a604742a088ba80ef0a0445a8541056622ea02bc6510b160b1c02b406383f201da02bc5831b7a0224031810100ae25546d88b7716420e8462841018c5a17bc0328587007a180c6de832f083214d432282770259018e0448cc30b0618b42f680650b0e09dc146803d0c0617bc6de85bb00c600042b08101083204b64a3811d125e347c6f04101807a18b42f785831b7a015c1c58955004e005470e8bba80c716ec2da8c830202015c197874f00c6264c407410187160e3401481be811307e444940778c7211da032c0650b0601dc04440658c5a17bc0328751023a014408084ed0a6609344f040658b0604b44cd812d00ca160c6de8cc31372390446c412d80ca160c6de8cc30c8a26ec46e8e41133904066de8cc3097102264f3864513c90196022806480ef191c03b40658b06022201ec03d0c5a17c407e8d730b060194044c08911290196032803d0c5a17c407e8d730b061d4c2e6810313150226322889080cb03f431685ef007a160c3a8806513ce01de3288a0080cb03f431685ef007a160c3a886450c8e279201ecdbd007a01dc31680fd0bde01943a882d713050196182897e807b01dc07e803d0c5a17c46b985ef15c21d44485403d80ee03f431685ef00ca00f46908ade807b03f46618dbd0b0618b42f7803d00ee162c2c3806515be35fc23d8431118e04b404480ff86f60b1c2598c548113145404f84fb178d01962c3858b0c5a17c407e8d730bde17343a880890faa109c3e880ff00ca0532044c0fd0c5a17bc3a885cd0b0e162c2f88d730c06160c37a83c5084e1f440e687ae80ef040c03b862d0be203f46b98dbd10f6162c2c388610a82223a03bc10300ee02242e6862d0be203f46b9858b0b0e04043df87b90f760d6403240778112173403b81051b7a0baa03bc62d0be203f46b98dbd00ed0226081862d0be203f46b9890a807b05a4661816d007a022408287c4811305ac0b48cc3011105b60b585cd15be040c01e416b8c5a17bc07e8cc30ea205a43238580807b330c31685f101fa35cc01e81698c5a17c407e8d73198621042f788e502d21f1c08288bb0ea224120b4c62d0be203f46b98cc3108217bc37b81031175059e4dd864911f1056e3c584af0c86192c4f8415791b20dec460415188a609ea0a5cafb103a2e9a0a0c3df0d3104d66ed8568821f2744087412b808a0ba2090c7ff018903fe3e8835706b21f3c07f88628237014459f81131c7615541254115882633c204bc30f012d03e6148824281e70a4417140ed8b820f1a04ec1a703b10126024809c81d70e3c09040e380661dcc05640df8c8a013206ec29103621de206cc2c30551033625f89948197040c1fc40c984ee1b446f040bd860e091a055c4ef04e502a60d78494811f0c64716408d808a2bd2045c045107d022632288b680f301e4471407b88d6260203cc29112f101de322887880eb067c044401d83920072038c2fd040e0c5c17b405b8522116a029c04901de05dc089404781a6056c01986a48087194c472403d8c8a20fa01dc151028100de30383d4800f13b41b6400180022fc2002c4c70975000601e800116fa052c615400188ba2c1c000829901da11745838043008a044c44584f51cea066c09682c108ed0006002800116be037405782830865000601d8c2d17e211b461485250806016c0648075008e10b436f86dd0dc619c434880070c26022c0008039005e09146068b0703de307c12d808e800f00dc5be8bf1000e02bc0b4816d00f5011e2368c2907be014c611403788da30a401d8c2d17e21494201805b019200dc0b880471846014c26c808a80a7001c2368c2901660f641ee8e15184d001e265800700a62f940388b5f02da2fc2038c03b000a132c029869717ca001c0b48bf102d62df4078827d0235014e00280af0506014c5af80dd0865014e002800702d20bc460e807905da3084120803b185a064c0298b0717e205c45be80430ec1014e2368c29007630b4201805b005e1a52003cbf1000a02bc0038c2100a600f2023c3df09b21c22003c03b185a11b4614804716be001c3098325183e038c0654007807630b40c7846d1852149403a840300b6032434786930e061b0c282842d0c7e0f7461785c9184e167412080070daa017c612404788da30a401d8c2d000a032405780dd01be2c1c60f8bf100b21494023805318420ccc192823b0c261a3c57c85310ed1014e07b82b70251011e06e821a807730ac5f8803b000a17d42f880af14e204fc07c8bb28077011c5f8803b184a125c01ec4a5185500ee01e8c2301ba2d7c01d846d18520f7c24086ed0d961b5c3388070808f120401e8c2308da30a45838047184a00d43ad4047892e055a01ec46d185200f4202840108e230ba01ecc2b00a6)) (q (ReplayFast.packedGroup 6 0x13441085850cca199c55086c90dce2a8c69482bb152e06e42e38a8319a206ac15780e91a7a29220dccaa1143a0e5401a80df1516034c54e8407104a05b42408187091204bc52441af8bfa17ec2ff8601033a06b6011831d06b2195402641a581be22920cec0df0c660cd407cc5fd0bf617fc3008023063a0d6c07c40dd8bfa17ec1d780dc833700d40198a60832f2ac41cd8ab6832b0e7451440f383760f2a02dc6010bf6016c32280f2832718040104191932e28ea0c7c5fb0c021fcc3fb880281bf037c5b7418b8bd618cc39140df8bd618cc39185fb03ee30f431886330f3901b650b8a230ac628b2026c04d01be01b4034856a8313033c10e8260830312f456f41798b4e07c42ae416782ce01a41fe8643137505062b18c56820312543138c3d0c960a44080860504ce18a2080c2db0c86192c08084c10b9a268c6ef86a102821fba080c2910c86192c3148045161205e44d18ddf0d421fbc2e6810082f3040c6e6407980f206420b8c079048905b603c867882af01e432b414d80f2254209fc0790cb5044e03c867c801701e400541118846146a086c9370f4504260d883ca820f191407a40fb82221e4207ac9db01ea192c4ee40f580d21f5a078c6330662328a06ec56f0b1902e6437829b1b19029608380f4807721d42db803a811f0c24060831902ba023c0bf81811086088c4e3409f829604fc0a98ae6812f192c56886051c1a0a5a03cc0790c86192c3d24079812e01e43ba87a4812f192403c876f0eea01e6034879f0c8a1eaa039c6451225019622c845508ae05a404b802a80af189c022864d01b900f63ca80a4801f003c40a402185860084163808d121636f416582910b16161c2c1809f00ae00f4426884909660dec09180650a82211a032c4b903b62f5201ec021058e00f202bc021058e02342c182c305960194427402180f201cc02b82d1052222ac161802080af0b0c16882910c8a015c454407980e60b54148807880e701cc01ec2c3007a0232039c2911062194c0454071867e38ea011c2ff0771007e00f84f5060205fc2298e1b021201c4180801f054613d4083807302f61e5c0118903029a1d0c18c8dbf0a321c8a011c4531c360424011833f0dd617c457680b9093a143461e40738602005c0a6833f0dd617c440f89df114501c627a8070803f13d4038801f00fe062c0868109065a041c3ab807f021a187c150891a803f39d400f858d031603c4084810d020e1e5403f801f060216bc1b181c300e62782078c18b02ee041c180812b04d62bdc0f9806280e30c0429d801f0346067200fc5850b160d1400f84a91879007e0ab8d77008a03ec1b48071022603bc07881070b160d1400f81b106a60d94180852f032e07fc16c816d0e2e16543d4416d83620ff4385876482af162c0ab40718b1605b461e401f81f60d9c2c5885901f60d1402283691bbe13b4296898702da044c066801f00e224ea0b6c0fb07660c7a07dc3450fde03ea0b4c0290b5615240b4416b810204b20b4c20b0259055e2768c3c829b00ac48d897c820f0a740834141808a04060808112825b16841e885a2825316ac4c240739c32072c0394127851e242a056c0d304721ab4056410785be36b2080c107024e0402083c045022e11d41438045022e17fc1a581270c46216c22f8ca08203188c1d5885a81ff232470d8e27017503ee0348c3c81ef290431d40cd81f6255c6488478817306bc17a4089889a36ca034c2e70079005603480cd118e25a400a4077811201da034c4530dd6128407b8068802b005405c406988be009c00880691af1029617e82f9014a0bda066c4531af21284419849e81132cfc08b8389083e114c571401580220054270812880ef054408b406992ba15541184063846613f4114403d808a015c0108cc3007a1914420403d998636f42c1803d00ca008402b858b05ba018c322887a80c7048c0344057808a018c0108065007a160c6de8cc3107e048c02b806986f612cc0ed8bd511062e4a031c0211b7a011443c40578b160132010c06900ae0a3431685ef0b0636f42c5804d0042047423d82b31b0a386c03184430a02145459f838b0785008602b858b0b0e01a4146803d1b7a330c044827500ee00842e68117019a0b1c5c140cd809a03341ac84b30609022602b858b009a161c034828d007a330c04485cd022e2e2409682c711a9022602b858b009a161c034828d007a18b42f785831b7a330c0448107020213fc07f812d97122e3c1ac82c7116d041e2c5804d12be365c64c89a108c607e40f68195053e2e045048155171e2e545bd82390281040601e862d0bde2e5c07fcd6d022d0226026828d0a0214545cb8c5f18060b1c1c5815718f101de46084ab116d01a603b806900ae01942c18dbd0b16161c218832f01fe26d203bc06900ae330c2c388d480d30d4c02b8065007a18b430185831b7a330c191806911ca0b943fa81b9036e1dec38c87150d7e0a5413c877b0e2a1aac0db88c10a6a162c0268157039a183c2b385bf03ae1a6c34e86a30d620814739821f019e0992034c2c704ee019429a8353007a33f202bc6450b1601a402b8065007a160c6de8cc3086201dc044810101fe26ca080ccc31b7a00f4034805700ee022421582c7098a316408083b507c1022620c809f128e048c2588bc51106040203bc08900ee36f4034803d1986) (q (ReplayFast.packedGroup 6 0x24028800b01be2a444d485fd0c6617ec317858d03d6079c1c78a9f14ce353c148866b19061acc542822b046e085c13083230045002e0f581e701be014401c85fd0bf616341c7805b1906002c02b8a8b14be2a0c01d8047154a163c294405781be18cc317822b00120cd4011c5fd0bf61804011818f04fe0c7c02b400b83ce00e402d805d1906037c2f385fb0c5e09542d0800a80bb037c452849480b717ec06a8dac807300e4028c1eb0326287201cc0090c0215d42c281eb009a00e43008399007f008454d403b806617ec30085d115a208f42fe8263104206dc33689f70d86193406d403980422a7a005c2d9152a29b410b8a888013002402884391321002601d8051071e002c004803914d20ecc1d78aad014e00fc53e81eb03262a8201fc03301be2a4c41086650d922acc19c866901a601642f285e90472038c3958157054e2aec0748d291572126c2068131022634ac0928a4c807300ec028800b0012017c03683b3007e02741c780950cca1b2466c8079071e037c01c8a8f14de2a3419c805c80730e3c45c803914ea0ce446d83810dce0dfc53c848114fe103c041805b1501027601d81eb02a6064c52a40959042033a03cc38f14c6298419c88db07021b9c1bf8a65090229ac207808300b629b2036c3af00a1017e4c880090016014401d83b3007e34941c784411312067c478818b05c208d4054862f0bce168406f86330456157c2fd82d9152a29b45448217199a098a01dc05100160ebc03c805f0abe33e42fd8051075e01e402f855f07662884514800b0c62179c2f285ff0c5e17a4516806d04a607ac50e8291033a320c21d843d0fbe1684170849b007501e65118a290bce17942f585fb0c5e17a42088417082a10d421c8a250b3e28ac24d895b02b612140c1405f80a20ebc1d9800900160e3c06f86330bf618042c28cf9145a03e40f58a1d066a0b32028c00b0012037c31885fd0bf601342c6855f00a2286c5148a1500be28841c98a23082615bc2ba8a2d142e22e404a89c90d36283436b807d01c20fa42228a2507b2164450c824f05c214b202fca151452037c50d86310bfa18cc2ff862f06da0fcc1ec81c70466283408880bf086e10fc339894b0d3a031c45c8253142d01462fe85fb001216342af804d00be01e453483a114c20374028819080f317f42fd800901be16342af805f0aea15bc0058079013a03743e98051132e05b451f409d809a002c2fe85fb001216342af805f0ade15d403c83a10bce18bc0a7813f07d2167c0a640798826016406f8a93157629f4069823d013a272434d869d146e1b5c07083e90fa6111455a8aad07b216442058a870226061c478405f809a037c2fe85ff0c0201e4075805e8303067c190403981be2a3c45c8a768017002c2c28038819f037c0cd40a7871e157c06f8a2915262acc1d9803301a62ab403583390cca1b2466c837f081e2aec2b88a7d00bb069c053403980ba002c2af800901be17f42ff8601009a01e401c8a2900bf2a4c5598395155a0db41f98a3700422a844e481eb14f900e6026800901be17f42ff80eb1436287c511823b00be0e4c510836d07ca0fcc1ec8a25141a101c01c80cf043a1a7c0c68a1281d7013406f85fd0c6617ec2ff862f07420e6c5548a8f06da0fcc1198a33043a03aa03cca1514c60e6c534405d801217f42ff83af009a017450a8a690742298419f86810321017600585fd075e01342ba856f0826157c2ff807900ba11141b680e10302053e06f8a1b07422a3202ec04d01be17f42ff805d14360e84546833f0d02053c51f405d801601342af86310bfa17fc317805d04020e144cb816d0d02060609f83a1142e2724506416d947a27240aa413f94ea2724518405d801201341f487d3007e017453a83a1142d017631785e70b3e157c2ff860100ba069c41a869b029a2884512833b027e03a44cb8e65141d05362fd85ff07422abc26484bf022b16e44cf407981be002c1d7856f0aea157c5148a93154e2aec53e805901a608ec71089c90d361a746698a370dae03841f487d3022a2ad455683d90676102c1e0814d022601e42658ab9030e293424b8d02812b037c3198447088602540708111152629f44e48a36822301342ff8181096d002e0058989132103e65108a23142a1cac50b400b8356037c2fe86330bf616341988655001200fc2fe85fb0b1a0e3c1d781a502da037c3198331035e06b40888a211426287c5118a1501f21ec402f8339143a07ac50b81a703121ac434e800b0e9a2aac07482a71a7a28420c4c23b1a2e062410a8963141904460888153149d04462fe85fb0b1a0e3c06f86330662054c52b80f914aa07ac528811101c505b65348a29154e2acc52d80d304760634035816d0cd6103c20386b315762ad432c85c7150d06be4cb8a29028e296a0d6ca39141e054c52241a581be286c549819b82a6294a088c2a7194500fe0cd8a21007e285202dc63104ae067c49d8110801307cc00481a500b506ae2fe85fb0766163206ec5fd0bfe0ea4399400980122a6450e85ff07661d040268a9b07362a82004c5fd0bf617fc30081a5001206b407c4009943a03740f3800100120ebc02683a11541002606f8a8b01a62a942fe85e70bca17ec2bc8a9b071e002206ec0dd034a06ba06ec0df03ce03742f285eb151628740008a9b01a600d411c83950672) (ReplayFast.packedGroup 6 0x2b5a03dc03100f502a601883fc814f00c41af40a580620702050c0310d51027e0188148813b00c416c409b806226fa04bc03112e1024e018882e812300c45054075806225d2037c031138501ae01888e680cb00c444f405f8062238a02ac0310fd9006e018801b1b021f02027c031091500d6018857f05b100ce22a800880631254019803101aa00d2018c589006100ce321897700620b2402786270c9636b406a803311ca178c0da8d6f0d7e1cf4260862880671624019405189de014a018c0310795013e14882f2806300c414881ba806301443138075012601ac2f985f708ae11540dd81010e6e1c3435b8055045e06d42a9854f06a6177c018805f0b56025c096808101f61e44027828f0272214a02fc1bb02021cdc386807500aa08bc0da854f0bbe1adc022805e806301140dd81010e6e1c3403a8055045e06d42a785df0d6e024c02880310952049a018c1bb02021cdc386807500aa08bc0da803080bf0a3c09a40558376040439b870d012601ac03a8051061e13d4032809f00aa154c1a9810f026a301407e8909013a089c0c2405580a206ec2a581b500de1ddc0da809b014206ec08087370e3e1c34049806b08aa00242fb85f30bde024402885370db6374402681ff00aa1e440ee805e814301ac049805100ea01942a2409f80a22614049409d80d617dc0498b2900a201d403281bb02021cdc3868ddb0aa604d41a98c050c9e03f409c826d013706ec028854b0149019622a84570be616ac0b58064812f36140b4406b80a2152c04b81bb00de024c03a8097045e13d4028830f02021cdc386806b012615140d4876b1c01025e0da809700a2024c09481b5012609fc08087370e1a154c1a9811d04fe040439b870d0a9e177c35b8045024d025e02281bb02021cdc38680318d6e00c2037c26b00de0292049c1bb12ee040439b870d00ea0144313849501220fd40da822f003e30f2048c89b00eb189c6d6805100ae06a2031c30909ee0172028c0511991018626e800880a312540d8829102021cdc0b182c88063058409a402986aa013200fc4f106e601846df84f1001a09ac57b8051003e00c447f8055033e0c7c1c1815f0882340c4788025005235fc2958177037900c604d8051003e13c41358af7008a018c0bd8075012600c2031c00d01cd014618484f104d62bdc022800d012e0144031809101ce026e2788382812f0a7408482ab05ce0c24278826b012e2bdc6c48061014224fc2c282d90133052c04f8be102762cea04bc1fb05550256253804c81270c0c0b284eb01261e1473340578b6213bc02b408f836e0a5a041c46307760132028c30f00a21d9a003c4d1000e14ca03cc00f03ca000a036c8fb0c8a23f2001c003023501ae001824680c3000c04c405f800606ca02ec0031a35016e001806080b3000c4e540578006329a029c0031c1501460018224808f01a4483403b800602f201cc045004100d60d48495000613b407980330ab600cc0da82f3008a189c0d481390fde03f41338096806703cc0198d81018900ce079812105e60114026862701a20d42018cd89063e023c681402f88520132016c3590099008e0db823e80131d1c0048734801b000c0554009820e0022005c35b0aa209ba004c06913b2190c07a4003801a07ec0014005873a0132001c003001200140d2800b0ba6051c52c400b805a07cc01680030012001401181a50016174c06f86310c6617fc3008a7b14b2290c533811701c60a9c07880a10276292a016c02d0cd61acc33280090016069401180050006037c0fe804d0b0a064c54f85d1154a000411c89a900b217f42f285eb0c0200bc52a826102e2085455181d31a520aec69e813b149100b60048023000a037c0c989a90c6218cc2ff862f0c0201ac016803101ee0a9408c402f84ba097c33586b30cca2a7c52a85d102e2345c5528aa31a522a5a001c003001b037c4528b6e800717ec3008ad101be002400289a90046069400585fd0c6617fc161802f047200cc19182db0662099400683110d6209dc334869d1a9e01ac0018031006a20d414986150d6a1b04158813b149e28e452b8c03022e02e404d837480670694004800b0046001401782c30bf6180456885ff19460a9c0718033064e247c479810102062e42019c1f3149d00be06f89a914f62944019802f00d619ac35980d714e6328c15a813b148d00ce528804d01be18cc1918331005e01ac335866d0d661b0c40386cf150229fc2c28d28805f17f42ff8601005a00c401a802f006628f453a8a2f14ba046408b8053017220646734005801200e401d8a0f0bfe180408b85fb14520c7c002403f8206268a01dc997145100e600481a50ba6289a011c1a5001600242fe85fb071e008c5138a170072288401f8a150b1a157c4e48a0d0fa600ea01fc38f0bfa17fc0118039144200245138db9067e00ee5118397145100e60048023032a289a011c009004600e447a8ab680730024011838f032e17f42ff836d0012002c53d81a50c6218bc19f87d31b7226bc51a83ef14cd008e1c781a5001617f42ff839f0732008c53a8a7706da1f4c3a0842107b228bc52e8a81047a174434c402387320e8c1cf802303e62ab42ff86010e8200fa011c1a507460e3c2fe85fb0b1a29a42af839907460e7c1c788b90d3619c455685fd0bfe0db41ec80bf15661f4c51b400b8072)))) (q (q (ReplayFast.packedGroup 6 0x42013c01100d213b44834025808e0042001c3010005007e01980df06d60ab4159400389da000c08e8033191e008a001c4ed0346011400f84ed0a76000c06780238a662344005401f89da17bc29d8556803b130c005401b812a039c62a401581ba0942004c015001230f400ac01b0b16160c00a401b8b0e186c00d858b02a2007c00e8070803f162c022861b003639d42c18076803b114c159801b0c3605442c5801d093e08b4061858319c900761b0801b0c3605442c58583083d00565eb8d790b0e186c00a801b85be00460048c3c8017002c2964009801236b2005c38301c50026017801f00d2002400e875d0022006c0228069003a002c47f807a803f002c298401d80163622008c069079d0026004800b11fd0026034800900ae029a004c29d00d2011457a8021003e002435a802280130f64034800b008a2bd41838021003e008c00e80c70076068c05c801118e6112c2f0886b00c20024186804e80473784055401d8e2e007405c802b00210076248801d0afe07fc3d4809d0b2d004635e86ef04de31ca005c069008a2bd4034802f014e01a4022801100460b6c00580ab04ee0c1c00f802701a600c435a86c11bba0092018c0211bc1009e02280690042008c16d80ab003e3784034800b008a008c16d802f0156009c3d483bf04ee0c1c27c801f0d761ad438e86f90d820b4c26984cf02b217746e8859303fe00c4248803d05ee0be418885f1004a1fec57287ef0d4219d2013c0450042007c254803b018e378435e86ef18e6113c013826f0b1202e200cc1b71bce023a005c069008a2bd4034802f006e029c1e78069001600dc02280210022008c16d802f0156007c6f086b50e8a38b41888ccb0d8209dc65f86f90d761c74043801900d201142d3804b00a613b403d4019862213e43d480350d4e006404840258042009465f806e806f002c017802305b600440228069004200dc0558af706861ea41888dbf09f2007c6f086bb0d6a1c743a286f9006a024403a801980de034c1df82d31bf631cc00c80a8806b184401a8640806f2bdc1888021003e0324055400b808a01a457a8037062e067c0228069017200bc010801f0082029c66581b7011e1aec35e87110dde002c6398377017a0de2020c06905fa02e4017802300220114010801f014e332c1e781b7011e021c35d86bd04421c4434686ef03fe002c0ba8173007a31cc0ac846105f205542f885f50512003c59f82bd00b6021409d8ac0806f0044716402f80d2008c16d80ab00ae0144022806915ea01a42d487a90b5a02e4022802104ee04246fa402b889e31ca012c0210c8a2bd4064809a80470044449401b9996021c0534011808a01a457a8069002207dc01180450042007c00d82771bc21ad43608025033e230a012c2a7002207dc03480450042009432287a10a7e1434211809b025e048c65f863d1791009600881f704d2011403480210d4e02443cd853f0a1a108c097809f039d006e49980aa802323fc0348c73002201a4053801f00d2008c00d80451266009408f8b41004e1bc435f802115ea007c6f0808d00d500960228069004a2bd2013c0f1005211ca012c025008a07dc03480270c8a017a013c021003e184413b8de10d6a1b04158831111850096011804511fe07dc008827104d601a4010801f00ca024c035807518da00941888dc1014601ec0438054804b378435e86ef0d6a1b0413b82b10bb2373413780f10afa02e200dc1f7004a23fc0348045003e362400d40258b0a008a008c01109de09a413582fd063201740cc87868037008408b848d17110046277826b00d20044194805d003613bc008832906560114034879d004201fc03e8749001e05ba008c4ef04d201a43d38799004601a43d3853f01da13bc134827104d61e6c28680db083602fc46681f9002207dc6e0401187ee18dc3c388f7004a0044013828b1c9a00aa011c023005e23a42d684ed0b122282017c02300d202a413480450042007c017834301aa169c29e80c503be045c0fb8c83000216240fc81c515962e1407b8563170e07a45c5402f80d202740118041008a0084031802f01521ea429c809d003e0bf406a831b006e029c0558de104ee1aec35a865d0e3a164c4ea83bd018e034c06d80d7014a01fc29f402f84b201a439382fd0636025c32285d500ea1624017409784d601a46658271008a362404b83cf0146021c03d40638d6e018c046c01f0c8a378406a805e80c7007c6f080d500d50106034808c804701a4054804501722bd4135804500d2008400f802300821aec0478cca80831c446c786450141008e0118092803f01a40228af5003e010408283ce808303bc639401f81aa03f4278830902fe007c3b8879500c60104099406380d2007c031801a81df03f4276847f0a6614b41da8901026500ae015886707f604ac0778136821306dc66540cf8066033c23c4107811e37941f141018282318a026c391009903ee1cb804c81f30e5402640f78732013207ac39b009903ce1d0804c81e312fc02640eb87260132074c4b30099039e1bd804c81c7132c28e400989be002206fc4e3001103761e4800881b7142400440d78a160022069c507001103460b28008819f139c00440c789ca002201ecd950079031629e8178817f18840f040498092080a05ec357009900c60188114817300c43e040ab8062) (ReplayFast.packedGroup 5 0x14e0da808b11be2354029861880ab192402f404d808a192402685bb00d50136324804d054e16f42dd85b500ca017400d8052809b01342dd8649006e01c2029c523101a2024106807d0bea1ef201cc039020d006601c801880a300e4044404d80720c2a023c0391b3500f601c894e800307ec000403180ee000200dc1f30001005601c8167010a041c1b7400783ee0002002c1eb000300ec0088053004a006c0368007000a000401b8045008e17bc3018015015e030c56a852d01ae1144018864500ae016c034853504ee1ecc1a9802d08ee010200ac12f003601b401880e7002900c600d8007005600863228050802b27840f680050002039402385ed003601b40158955000e0114322805b00d209dc010801500f6105c20a80d90061005656a844500160052010c52900aa16dc01e8c7b09062f6200dc653000f011401080250056006c02180068037014c003808f00a60014000802b12aa013400d8037008a3154046897b136a21e40168c4b01120db4006881a8037230400d88b6809b014c003804d011f039c44c404d804e011c2f78477000a0004015805312aa2fec62a8153076a2c62003c005000200ac031803900a6255403680e701d23152002c053007601140108425006e00140038024800b10940158005189e01340478c54800b1094015800501f6312c047cd970a620092046c0950081021e043808d162603e4622408d81d603cc5884087961e310407a8c42806b14b401a8180810b00d41e6407d806a092203dc03515b5005e01a80168023381c00840778c560042036c03500d901d601a88ee80e700d43e44071806a2432037c035064101ae01a885080d300d442a4065806a2462031c035122501862bd801080bf00d4454405d806a200202dc0351155015e01a891080ab00d448e4051806a245a021c6491401000601a80510086011400082c51615010e02880010522010c3248050802b16a400a40518022160c0088dbd006a015401d805100020a44036805718ea039c01a807280af00d46d88d97071a31fc63e8adb0f59015600880350076014448b85871222014c03680e718ea10c40278c6f005a23ca029cdbd0021014601d80111b7a00d4036809511e6009c2998024800300442c58c590056014462980f501d62c6c6268e19021607e45b281ed03ea269461f8001182605f462e4051802200ac0288b1b1b7a0c52028c011005631640798c4d1b7a10c2027c027001210c41a4404b806a2c2a023c62d0021010601a88f2807b18542db853901ce1cb201dc58b002100de2c38010806b01a4008403180021d7c0808487090a2f02017c0271106361c23c402b8b06)) (q (ReplayFast.packedGroup 4 0x104038802d00a200f402e805900e5002613b864913f200240818013805a011a007c003009609dc006800b007600dc007899512d6040c0148046801f000c006800b009614d40078041019601d2007c003009600ec00681e304ee002c32489a3007e011a006c645001600ec025800d006e194c02b400d8006010401687650e261bbc0a2400b807603c4004c041000700ec0228011000602dc05a808100fe009c037801705f6003c0334003804a0154015804f00120044017801b000a00dc0008027001a047404185f700062c0c18180ff01760844104820f0b661c1401a872102ba0682001c00d00aa03f40048045004e000c00980490012011408e80330bee112c00380010056013c0438011005e006c01b8027070614b4005801d004613e406680c10426172c2c78ac5077a1e0c04c80150096133c37e86b9108a173c02940158cc2006402685350fc5003602a803101fa0024022802706a61fec1c1852d088a13e41ec800d07e20fcc58180cd003e00740048011005e006c003802b006e00040228783021a050c11d804b002a03a422882b9027a185c34c86450ff10066330804d00961edc00c87e2806300240228027006202c405780b30a5a038c019811d0ff601e40708b0301a2217a02ac009002200bc0008132809b004402685bb00a9) (q (ReplayFast.packedGroup 2 0x440038649009600044fa800511b9000e001899c800f00ac00380010041001e000802b00c5001608180f104ee004a000c003006e0044025803b0002001c002801b0016003400488d5116e14d4081802d07f200e445887f500b2045c5c08b7b15a602b45bf400980060034005803b006e012c13b800f0012) (ReplayFast.packedGroup 1 0x3b008a00040018061000a010c03140058006018400086530041000e0158007000200143248002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19253 : (runProg 6 (evenMask 217) (s19253,get4 s19253 0) p19253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h80 h84 h93 h108 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19253 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5244 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,(R (R Z5867 u120 120) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z7461 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5395,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z6446,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z7847,Z2189,Z2189⟩,Z3388⟩,⟨⟨(R u12 Z453 12),Z5630,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6799,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2413,Z3739⟩,⟨⟨(R Z702 u80 80),Z5761,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1789,(R Z7124 u108 108),Z1789,Z1789⟩,(R u116 Z2700 116),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5294,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5998,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z7588,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z296,Z5432,Z296,Z296⟩,⟨Z1337,(R Z6554 u108 108),Z1337,Z1337⟩,(R Z2239 u108 108),Z3517⟩,⟨⟨(R u12 Z499 12),(R (R Z5651 u120 120) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1604 u127 127),Z6847,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2459,Z3805⟩,⟨⟨(R Z754 u80 80),(R Z5786 u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1833,(R Z7195 u80 80),Z1833,Z1833⟩,(R Z2767 u125 125),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5326 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),Z6130,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2074,Z7705,Z2074,Z2074⟩,(R Z3237 u61 61)⟩,⟨⟨(R u71 Z330 71),(R Z5478 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1393,Z6717,Z1393,Z1393⟩,(R u12 Z2258 12),Z3572⟩,⟨⟨(R u12 Z554 12),(R Z5686 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1692 65),(R Z6897 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2544 121),Z3868⟩,⟨⟨Z895,(R (R Z5815 u120 120) u127 127),Z895,Z895⟩,⟨Z1893,Z7250,Z1893,Z1893⟩,Z2863,Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5362 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1203 u20 20),Z6370,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R Z7765 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3328⟩,⟨⟨(R u71 Z364 71),(R Z5505 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1431 84),Z6757,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2345 u125 125),Z3691⟩,⟨⟨(R u93 Z631 93),Z5723,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1743,(R Z6978 u108 108),Z1743,Z1743⟩,Z2626,(R Z4366 u127 127)⟩,⟨⟨(R u84 Z952 84),Z5841,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7289 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2947 57),(R Z5044 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5250,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1054 93),(R Z5871 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R (R Z7483 u80 80) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57)⟩,⟨⟨Z268,Z5401,Z268,Z268⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6490,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2198,Z3449⟩,⟨⟨Z473,Z5636,Z473,Z473⟩,⟨(R u126 Z1542 126),Z6811,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2429,Z3763⟩,⟨⟨(R u7 Z707 7),(R Z5767 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,(R Z7133 u108 108),Z1814,Z1814⟩,(R u116 (R u84 Z2708 84) 116),Z4582⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5306 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z6014 u108 108),Z1123,Z1123⟩,⟨Z2042,Z7592,Z2042,Z2042⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z317 7),(R Z5440 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1346,Z6602,Z1346,Z1346⟩,Z2245,Z3531⟩,⟨⟨(R Z540 u76 76),Z5665,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1634,(R Z6859 u108 108),Z1634,Z1634⟩,Z2482,Z3830⟩,⟨⟨(R u1 Z817 1),(R Z5793 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z7202,Z1845,Z1845⟩,(R u126 Z2806 126),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5343,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),Z6194,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2082 u120 120),Z7734,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z334,(R Z5485 u120 120),Z334,Z334⟩,⟨Z1398,(R Z6733 u80 80),Z1398,Z1398⟩,(R u12 Z2262 12),Z3642⟩,⟨⟨(R u12 Z558 12),(R Z5695 u120 120),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2551 121),Z4116⟩,⟨⟨(R u84 Z903 84),(R Z5820 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1905,Z7256,Z1905,Z1905⟩,(R (R Z2875 u120 120) u127 127),(R Z4988 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5372 u127 127),Z141,Z141⟩,⟨(R u84 Z1213 84),(R Z6386 u108 108),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2138,(R Z7799 u108 108),Z2138,Z2138⟩,Z3353⟩,⟨⟨Z387,Z5590,Z387,Z387⟩,⟨(R Z1443 u76 76),(R Z6779 u80 80),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u126 Z2382 126),Z3708⟩,⟨⟨Z652,(R Z5737 u127 127),Z652,Z652⟩,⟨Z1753,(R Z7012 u108 108),Z1753,Z1753⟩,(R u116 Z2640 116),Z4443⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5847 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1954,(R Z7399 u80 80),Z1954,Z1954⟩,(R u121 Z2952 121),(R Z5054 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5265 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1067 93),Z5962,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2007 71),(R Z7518 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z287,(R Z5409 u120 120),Z287,Z287⟩,⟨(R (R Z1311 u30 30) u58 58),Z6514,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2228,Z3472⟩,⟨⟨Z486,(R Z5642 u127 127),Z486,Z486⟩,⟨Z1553,Z6832,Z1553,Z1553⟩,Z2438,Z3780⟩,⟨⟨(R u7 Z722 7),Z5772,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z7153,Z1819,Z1819⟩,Z2735,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,Z6070,Z1127,Z1127⟩,⟨Z2054,Z7598,Z2054,Z2054⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z321 71),(R Z5461 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1364,Z6634,Z1364,Z1364⟩,(R u12 Z2249 12),Z3547⟩,⟨⟨Z545,Z5672,Z545,Z545⟩,⟨(R (R Z1656 u80 80) u128 128),Z6866,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),Z3840⟩,⟨⟨(R u65 Z856 65),(R Z5799 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1854 116),Z7215,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 Z2818 126),Z4927⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5349 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),(R Z6298 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z7747,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z338 7),Z5492,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1406 12),Z6743,(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R (R Z2318 u46 46) u61 61),Z3651⟩,⟨⟨(R u12 Z563 12),(R Z5701 u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1706,(R Z6936 u80 80),Z1706,Z1706⟩,(R (R Z2585 u54 54) u58 58),(R Z4242 u120 120)⟩,⟨⟨Z909,Z5828,Z909,Z909⟩,⟨Z1919,(R Z7268 u108 108),Z1919,Z1919⟩,Z2888,Z5015⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5379 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1225 84),Z6410,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7809,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u65 Z421 65),Z5606,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1490 93),(R Z6784 u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨Z663,(R Z5750 u120 120),Z663,Z663⟩,⟨Z1761,(R Z7049 u108 108),Z1761,Z1761⟩,(R u116 Z2646 116),Z4462⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5851 u120 120) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1962,(R Z7413 u80 80),Z1962,Z1962⟩,(R u121 Z2957 121),(R Z5205 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5276 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5982,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z7548 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z291,(R Z5414 u127 127),Z291,Z291⟩,⟨Z1326,Z6538,Z1326,Z1326⟩,Z2234,Z3498⟩,⟨⟨(R Z490 u76 76),(R Z5647 u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u93 Z1582 93),Z6841,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2451 u127 127),Z3786⟩,⟨⟨(R u71 Z746 71),(R Z5778 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z7188 u80 80),Z1825,Z1825⟩,(R (R Z2744 u54 54) u61 61),(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5320,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z6110 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z7624,Z2061,Z2061⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z326 71),Z5471,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,(R Z6690 u108 108),Z1388,Z1388⟩,Z2254,Z3566⟩,⟨⟨(R u12 Z550 12),(R Z5679 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),(R Z6878 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57),Z3861⟩,⟨⟨(R Z885 u20 20),(R Z5808 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 Z1863 116),Z7227,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2827,Z4940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5355,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,(R Z6330 u80 80),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z7759 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨(R u7 Z343 7),(R Z5500 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1422 84),Z6753,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2334,Z3672⟩,⟨⟨Z599,(R (R Z5706 u120 120) u127 127),Z599,Z599⟩,⟨Z1726,(R (R Z6942 u80 80) u108 108),Z1726,Z1726⟩,(R u116 Z2602 116),Z4330⟩,⟨⟨(R Z940 u20 20),(R Z5835 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z7277,Z1924,Z1924⟩,(R u57 Z2940 57),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5387 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),Z6426,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2185 u108 108),(R Z7827 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),Z5620,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z6789 u80 80) u108 108),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2401,Z3733⟩,⟨⟨Z685,Z5757,Z685,Z685⟩,⟨Z1771,(R (R Z7078 u80 80) u108 108),Z1771,Z1771⟩,Z2665,Z4474⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5861 u120 120) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1974,(R Z7444 u80 80),Z1974,Z1974⟩,(R (R u121 Z2964 121) u125 125),(R Z5221 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5245,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1048 u29 29),(R Z5868 u127 127),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R u7 Z1986 7),(R (R Z7464 u80 80) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5396 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6454,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2193,Z3390⟩,⟨⟨(R u12 Z456 12),(R Z5631 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6801,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2423,Z3750⟩,⟨⟨Z703,Z5764,Z703,Z703⟩,⟨Z1799,Z7129,Z1799,Z1799⟩,(R u116 (R u84 Z2701 84) 116),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5295 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z6002,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z7589,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z297,Z5433,Z297,Z297⟩,⟨Z1339,Z6558,Z1339,Z1339⟩,(R Z2240 u108 108),Z3519⟩,⟨⟨(R u12 Z503 12),(R Z5652 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1606,(R Z6852 u108 108),Z1606,Z1606⟩,Z2461,Z3806⟩,⟨⟨(R u12 Z777 12),(R (R Z5787 u120 120) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1836,(R (R Z7198 u80 80) u108 108),Z1836,Z1836⟩,(R Z2770 u125 125),(R (R Z4726 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),Z6150,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u120 120),(R Z7708 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u71 Z331 71),Z5479,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1394,Z6724,Z1394,Z1394⟩,Z2259,Z3613⟩,⟨⟨(R u12 Z555 12),(R Z5690 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),Z6903,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨Z897,(R Z5816 u127 127),Z897,Z897⟩,⟨Z1894,Z7252,Z1894,Z1894⟩,(R (R Z2872 u120 120) u127 127),(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5363,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1205 u20 20),Z6374,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z7767,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩,⟨⟨(R u71 Z366 71),(R Z5506 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1433,(R Z6760 u108 108),Z1433,Z1433⟩,(R Z2346 u125 125),Z3692⟩,⟨⟨Z632,Z5730,Z632,Z632⟩,⟨Z1746,(R Z6988 u108 108),Z1746,Z1746⟩,Z2632,(R Z4368 u127 127)⟩,⟨⟨Z958,(R Z5842 u127 127),Z958,Z958⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7297 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5255 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,(R (R Z5872 u120 120) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R (R Z7485 u80 80) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z269,(R Z5402 u127 127),Z269,Z269⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6494,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2207,Z3454⟩,⟨⟨Z483,(R Z5637 u127 127),Z483,Z483⟩,⟨(R u126 Z1544 126),(R Z6814 u108 108),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2431,Z3775⟩,⟨⟨(R u7 Z710 7),Z5769,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1815,Z7136,Z1815,Z1815⟩,(R u116 (R u84 Z2712 84) 116),Z4594⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5310 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,Z6018,Z1124,Z1124⟩,⟨Z2047,(R Z7593 u108 108),Z2047,Z2047⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z318 71),(R Z5442 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1347,Z6610,Z1347,Z1347⟩,(R u12 Z2246 12),Z3534⟩,⟨⟨(R Z541 u76 76),(R Z5669 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1637,Z6860,Z1637,Z1637⟩,(R (R Z2501 u108 108) u128 128),Z3833⟩,⟨⟨(R u1 Z823 1),Z5794,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),Z7203,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u126 Z2807 126),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5345,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),Z6214,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z7741,Z2083,Z2083⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z335 7),(R Z5487 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1400 12),Z6738,(R u12 Z1400 12),(R u12 Z1400 12)⟩,Z2295,Z3644⟩,⟨⟨(R u12 Z559 12),Z5696,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),(R Z6913 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,(R Z4120 u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z5822 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1908,Z7258,Z1908,Z1908⟩,(R (R Z2876 u120 120) u127 127),Z4992⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5375,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1219 84),Z6390,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2151,Z7800,Z2151,Z2151⟩,Z3357⟩,⟨⟨(R u1 Z398 1),(R Z5595 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1484 93),(R Z6781 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u126 Z2384 126),Z3710⟩,⟨⟨Z653,(R Z5740 u120 120),Z653,Z653⟩,⟨Z1755,(R Z7038 u80 80),Z1755,Z1755⟩,(R u116 Z2642 116),Z4450⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5848,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1957,(R Z7400 u80 80),Z1957,Z1957⟩,(R u121 Z2953 121),(R (R Z5055 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5267 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1072,(R Z5970 u80 80),Z1072,Z1072⟩,⟨(R u71 Z2010 71),Z7526,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z288,Z5410,Z288,Z288⟩,⟨(R Z1312 u58 58),(R Z6518 u108 108),(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2230,Z3475⟩,⟨⟨(R Z487 u76 76),(R Z5644 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1560,(R Z6835 u108 108),Z1560,Z1560⟩,Z2440,Z3782⟩,⟨⟨(R u7 Z725 7),(R Z5773 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,(R Z7154 u108 108),Z1820,Z1820⟩,(R (R Z2740 u54 54) u61 61),Z4666⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5316,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,Z6074,Z1128,Z1128⟩,⟨Z2055,(R Z7608 u108 108),Z2055,Z2055⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z322 71),Z5462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R Z6638 u108 108),Z1370,Z1370⟩,(R u12 Z2251 12),Z3550⟩,⟨⟨(R u12 Z547 12),Z5673,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6870 u108 108),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R (R (R Z2506 u80 80) u108 108) u128 128),Z3854⟩,⟨⟨Z859,(R Z5801 u127 127),Z859,Z859⟩,⟨(R u116 Z1856 116),Z7217,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R Z2821 u120 120),Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5350,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),(R Z6306 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z7749,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 Z340 7),(R Z5493 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1407,(R Z6744 u108 108),Z1407,Z1407⟩,(R (R Z2319 u46 46) u61 61),Z3658⟩,⟨⟨(R u12 Z564 12),(R Z5702 u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1712,(R Z6938 u80 80),Z1712,Z1712⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4302 u120 120)⟩,⟨⟨Z915,(R Z5832 u120 120),Z915,Z915⟩,⟨Z1920,Z7273,Z1920,Z1920⟩,(R u64 Z2898 64),Z5016⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5380,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1232 u120 120),Z6414,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7812 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u65 Z422 65),(R Z5614 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6785 u80 80),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u126 Z2391 126),Z3718⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5751 u120 120) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1762,Z7058,Z1762,Z1762⟩,(R u116 Z2647 116),(R Z4466 u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5852 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1963,(R (R Z7419 u80 80) u108 108),Z1963,Z1963⟩,(R u121 Z2961 121),Z5206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5282 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5986,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z7557 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z293,(R Z5415 u120 120),Z293,Z293⟩,⟨Z1328,Z6542,Z1328,Z1328⟩,(R Z2236 u108 108),Z3500⟩,⟨⟨Z491,Z5648,Z491,Z491⟩,⟨Z1585,Z6843,Z1585,Z1585⟩,(R Z2452 u127 127),Z3789⟩,⟨⟨(R u71 Z748 71),(R Z5780 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R Z7191 u80 80),Z1827,Z1827⟩,Z2755,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z6114,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,(R Z7639 u108 108),Z2067,Z2067⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z5472 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,(R Z6698 u108 108),Z1389,Z1389⟩,(R u12 Z2255 12),Z3568⟩,⟨⟨(R u12 Z551 12),Z5680,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),(R Z6880 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121),Z3862⟩,⟨⟨(R Z887 u20 20),(R Z5810 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1866 u108 108),Z7241,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2830,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,(R (R Z6334 u80 80) u108 108),Z1184,Z1184⟩,⟨(R u121 Z2121 121),Z7760,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨(R u7 Z344 7),Z5501,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1425 84),Z6754,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2336,Z3674⟩,⟨⟨Z621,(R Z5707 u127 127),Z621,Z621⟩,⟨Z1729,Z6949,Z1729,Z1729⟩,Z2605,Z4342⟩,⟨⟨(R Z941 u20 20),(R (R Z5836 u120 120) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1925,(R Z7283 u108 108),Z1925,Z1925⟩,(R u57 Z2941 57),(R Z5026 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5389 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),Z6430,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u108 108),(R Z7829 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3384⟩,⟨⟨(R u65 Z431 65),(R Z5622 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6792 u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2402,Z3735⟩,⟨⟨Z687,(R Z5758 u120 120),Z687,Z687⟩,⟨Z1773,(R Z7091 u108 108),Z1773,Z1773⟩,(R u116 Z2694 116),Z4478⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5862 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1975,(R Z7446 u80 80),Z1975,Z1975⟩,(R u126 (R u121 Z2992 121) 126),Z5235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5246 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u29 29),(R Z5869 u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1987 7),(R (R Z7470 u80 80) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z247,Z5399,Z247,Z247⟩,⟨(R u121 Z1276 121),Z6474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2194,Z3441⟩,⟨⟨Z459,Z5634,Z459,Z459⟩,⟨(R u126 Z1539 126),(R Z6802 u108 108),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2425,Z3754⟩,⟨⟨(R Z704 u80 80),(R Z5765 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1805,Z7130,Z1805,Z1805⟩,(R u116 (R u84 Z2702 84) 116),Z4554⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z6006,Z1119,Z1119⟩,⟨Z2030,Z7590,Z2030,Z2030⟩,(R Z3069 u127 127)⟩,⟨⟨Z298,Z5436,Z298,Z298⟩,⟨Z1340,Z6566,Z1340,Z1340⟩,Z2243,Z3521⟩,⟨⟨Z512,(R Z5660 u120 120),Z512,Z512⟩,⟨Z1614,Z6856,Z1614,Z1614⟩,Z2463,Z3823⟩,⟨⟨Z782,(R Z5788 u127 127),Z782,Z782⟩,⟨(R Z1839 u52 52),(R Z7199 u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2771 u125 125),(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R Z6154 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2079 u120 120),(R Z7714 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u71 Z332 71),(R Z5480 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1395,(R Z6727 u108 108),Z1395,Z1395⟩,(R u12 Z2260 12),Z3620⟩,⟨⟨(R u12 Z556 12),Z5691,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1695 65),Z6904,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z3880⟩,⟨⟨(R u84 Z901 84),Z5818,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z7253 u108 108),Z1899,Z1899⟩,(R (R Z2873 u120 120) u127 127),(R Z4963 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5370 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1207 u20 20),Z6378,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2131,(R Z7787 u108 108),Z2131,Z2131⟩,Z3351⟩,⟨⟨(R u71 Z367 71),(R (R Z5507 u120 120) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1435 84),Z6761,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2377 126),Z3696⟩,⟨⟨(R u93 Z635 93),Z5734,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1749,Z6996,Z1749,Z1749⟩,(R Z2634 u52 52),Z4422⟩,⟨⟨Z969,(R Z5844 u120 120),Z969,Z969⟩,⟨Z1951,Z7322,Z1951,Z1951⟩,(R u121 Z2949 121),(R Z5048 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5256,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1058 93),Z5954,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1995 7),Z7491,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z270,(R Z5405 u120 120),Z270,Z270⟩,⟨Z1288,Z6502,Z1288,Z1288⟩,Z2212,Z3456⟩,⟨⟨Z484,(R Z5640 u120 120),Z484,Z484⟩,⟨(R u126 Z1545 126),(R Z6825 u108 108),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2432,Z3776⟩,⟨⟨(R u7 Z713 7),Z5770,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1816,Z7145,Z1816,Z1816⟩,(R (R u116 Z2713 116) u120 120),Z4602⟩⟩,⟨⟨⟨Z35,(R (R Z5311 u120 120) u127 127),Z35,Z35⟩,⟨Z1125,Z6026,Z1125,Z1125⟩,⟨Z2052,Z7594,Z2052,Z2052⟩,(R (R Z3120 u108 108) u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z5451 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1349,(R Z6614 u108 108),Z1349,Z1349⟩,Z2247,Z3545⟩,⟨⟨(R Z543 u76 76),Z5670,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1654 u128 128),Z6864,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R (R Z2503 u80 80) u108 108) u128 128),Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5795 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z7204,Z1848,Z1848⟩,(R u126 Z2815 126),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),(R Z6218 u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),Z7743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z336 7),Z5490,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1401,Z6740,Z1401,Z1401⟩,Z2310,Z3645⟩,⟨⟨(R u12 Z560 12),(R Z5697 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1703 65),Z6922,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4202⟩,⟨⟨(R u84 Z905 84),(R Z5825 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1911,(R Z7261 u108 108),Z1911,Z1911⟩,(R u64 Z2886 64),(R Z4999 u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5376,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1220 84),Z6398,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7804 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3359⟩,⟨⟨(R u65 Z415 65),(R Z5597 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1485 93),(R Z6782 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u126 Z2386 126),Z3712⟩,⟨⟨Z654,(R Z5742 u127 127),Z654,Z654⟩,⟨Z1759,Z7043,Z1759,Z1759⟩,(R u116 Z2644 116),(R Z4458 u120 120)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5849 u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1960,(R (R Z7407 u80 80) u108 108),Z1960,Z1960⟩,(R u121 Z2955 121),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5274 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5974,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z7527 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z289,(R Z5411 u127 127),Z289,Z289⟩,⟨(R (R Z1313 u30 30) u58 58),Z6530,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2232,Z3489⟩,⟨⟨(R Z488 u76 76),Z5645,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1580 93),Z6839,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2448 u127 127),Z3783⟩,⟨⟨(R u71 Z742 71),(R Z5776 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z7163 u108 108),Z1822,Z1822⟩,(R (R Z2741 u54 54) u61 61),(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5317,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z6082,Z1129,Z1129⟩,⟨Z2057,(R Z7614 u108 108),Z2057,Z2057⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z324 71),(R Z5463 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,(R Z6658 u108 108),Z1373,Z1373⟩,(R u12 Z2252 12),Z3563⟩,⟨⟨(R u12 Z548 12),(R Z5677 u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6874 u108 108),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨Z864,(R Z5804 u120 120),Z864,Z864⟩,⟨Z1857,Z7220,Z1857,Z1857⟩,Z2825,(R Z4934 u120 120)⟩⟩,⟨⟨⟨Z87,(R Z5351 u127 127),Z87,Z87⟩,⟨(R u71 Z1174 71),(R Z6310 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z7750 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 Z341 7),(R Z5496 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u12 Z1410 12),(R Z6749 u80 80),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R (R Z2320 u46 46) u61 61),Z3661⟩,⟨⟨(R u12 Z565 12),(R Z5704 u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1723,(R Z6939 u80 80),Z1723,Z1723⟩,(R u116 Z2589 116),Z4318⟩,⟨⟨Z917,Z5833,Z917,Z917⟩,⟨Z1921,(R Z7274 u108 108),Z1921,Z1921⟩,(R (R Z2901 u52 52) u54 54),(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5381 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z6418,Z1235,Z1235⟩,⟨Z2180,(R Z7823 u108 108),Z2180,Z2180⟩,Z3378⟩,⟨⟨(R u65 Z424 65),Z5615,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6786 u80 80),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u126 Z2393 126),Z3719⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5752 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1763,(R Z7072 u80 80),Z1763,Z1763⟩,(R u116 Z2649 116),(R Z4467 u127 127)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5856 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1966,(R Z7423 u80 80),Z1966,Z1966⟩,(R u121 Z2962 121),(R Z5219 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5285,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,Z5990,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z7568,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z294,(R (R Z5416 u120 120) u127 127),Z294,Z294⟩,⟨Z1331,Z6546,Z1331,Z1331⟩,(R Z2237 u108 108),Z3501⟩,⟨⟨(R Z492 u76 76),(R Z5649 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u93 Z1590 93),(R Z6844 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2453 u127 127),Z3801⟩,⟨⟨(R u71 Z749 71),(R Z5782 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z7192 u80 80),Z1829,Z1829⟩,Z2761,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),Z6118,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,(R Z7663 u108 108),Z2069,Z2069⟩,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z328 71),Z5475,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,Z6713,Z1391,Z1391⟩,Z2256,Z3569⟩,⟨⟨(R u12 Z552 12),Z5683,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u1 Z1672 1),(R Z6886 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2538 121),Z3864⟩,⟨⟨(R u84 Z891 84),Z5812,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z7244 u108 108),Z1871,Z1871⟩,Z2836,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5360 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,Z6350,Z1191,Z1191⟩,⟨(R u121 Z2123 121),Z7762,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3321⟩,⟨⟨(R u71 Z361 71),(R Z5502 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,Z6755,Z1427,Z1427⟩,(R Z2342 u125 125),Z3689⟩,⟨⟨(R u93 Z628 93),(R Z5714 u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1734,(R Z6955 u108 108),Z1734,Z1734⟩,Z2611,Z4350⟩,⟨⟨(R u84 Z945 84),(R Z5837 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,Z7284,Z1928,Z1928⟩,(R u57 Z2945 57),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5390,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6434 u108 108),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2187,(R Z7843 u108 108),Z2187,Z2187⟩,Z3385⟩,⟨⟨Z440,(R Z5624 u127 127),Z440,Z440⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6793,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2404,Z3737⟩,⟨⟨Z695,Z5759,Z695,Z695⟩,⟨Z1787,Z7097,Z1787,Z1787⟩,(R u116 Z2695 116),Z4485⟩,⟨⟨(R u84 Z1017 84),Z5864,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1976,(R (R Z7449 u80 80) u108 108),Z1976,Z1976⟩,(R u126 (R u121 Z2996 121) 126),Z5238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5248,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1051 93),(R (R Z5870 u120 120) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1990 7),(R (R Z7479 u80 80) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z267,(R Z5400 u120 120),Z267,Z267⟩,⟨(R u121 Z1277 121),(R Z6478 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2196,Z3446⟩,⟨⟨Z472,(R Z5635 u120 120),Z472,Z472⟩,⟨(R u126 Z1541 126),Z6808,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2428,Z3756⟩,⟨⟨Z705,Z5766,Z705,Z705⟩,⟨Z1813,Z7132,Z1813,Z1813⟩,(R u116 (R u84 Z2707 84) 116),Z4562⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5297 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,Z6010,Z1121,Z1121⟩,⟨Z2041,Z7591,Z2041,Z2041⟩,Z3071⟩,⟨⟨(R u7 Z316 7),Z5438,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1341,(R Z6586 u108 108),Z1341,Z1341⟩,Z2244,Z3524⟩,⟨⟨Z535,Z5663,Z535,Z535⟩,⟨(R u64 Z1626 64),Z6858,(R u64 Z1626 64),(R u64 Z1626 64)⟩,Z2472,Z3827⟩,⟨⟨(R u1 Z814 1),Z5792,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1842 u52 52),(R Z7201 u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u126 Z2803 126),(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5342,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z6182,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u120 120),(R Z7729 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z333 71),Z5481,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u12 Z1397 12),Z6731,(R u12 Z1397 12),(R u12 Z1397 12)⟩,(R u12 Z2261 12),Z3635⟩,⟨⟨(R u12 Z557 12),(R Z5692 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2550 121),Z3881⟩,⟨⟨(R u84 Z902 84),Z5819,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1900,Z7254,Z1900,Z1900⟩,(R Z2874 u120 120),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5371,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,Z6382,Z1210,Z1210⟩,⟨Z2136,Z7798,Z2136,Z2136⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R Z5508 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1438 84),Z6763,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2380 126),Z3707⟩,⟨⟨Z647,(R Z5735 u120 120),Z647,Z647⟩,⟨Z1752,(R Z6997 u108 108),Z1752,Z1752⟩,(R Z2637 u52 52),Z4434⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5846 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1953,(R Z7398 u80 80),Z1953,Z1953⟩,(R u121 Z2951 121),(R Z5051 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5257 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1060 93),Z5958,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1996 7),(R Z7508 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3030 57)⟩,⟨⟨Z271,(R Z5407 u127 127),Z271,Z271⟩,⟨(R (R Z1310 u30 30) u58 58),Z6506,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2226,Z3469⟩,⟨⟨Z485,Z5641,Z485,Z485⟩,⟨(R u126 Z1546 126),Z6831,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2434,Z3778⟩,⟨⟨(R u7 Z714 7),(R Z5771 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,(R Z7148 u108 108),Z1818,Z1818⟩,Z2719,(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5312 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,Z6050,Z1126,Z1126⟩,⟨Z2053,Z7596,Z2053,Z2053⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z320 71),(R Z5453 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z6626,Z1358,Z1358⟩,Z2248,Z3546⟩,⟨⟨(R Z544 u76 76),(R Z5671 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6865 u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R Z2504 u80 80) u128 128),Z3837⟩,⟨⟨(R u65 Z849 65),Z5798,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1850 116),(R Z7211 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 Z2816 126),Z4921⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5347,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z6294 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z7744 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u7 Z337 7),(R Z5491 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1404 12),Z6741,(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R Z2316 u46 46) u61 61),Z3649⟩,⟨⟨(R u12 Z561 12),Z5698,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1704 65),(R Z6934 u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4218⟩,⟨⟨Z907,(R Z5827 u127 127),Z907,Z907⟩,⟨Z1914,Z7265,Z1914,Z1914⟩,(R u64 Z2887 64),Z5002⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5377,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1222,Z6406,Z1222,Z1222⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7808 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3372⟩,⟨⟨(R u65 Z418 65),(R Z5605 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1487 93),(R Z6783 u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨Z657,Z5748,Z657,Z657⟩,⟨Z1760,Z7046,Z1760,Z1760⟩,(R u116 Z2645 116),(R Z4459 u120 120)⟩,⟨⟨(R u84 Z1008 84),(R Z5850 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1961,(R Z7411 u80 80),Z1961,Z1961⟩,(R u121 Z2956 121),Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5275,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z5978,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z7547,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z290,(R Z5412 u120 120),Z290,Z290⟩,⟨(R (R Z1314 u30 30) u58 58),Z6534,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2233,Z3491⟩,⟨⟨(R Z489 u76 76),(R Z5646 u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u93 Z1581 93),Z6840,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2450 u127 127),Z3784⟩,⟨⟨(R u71 Z745 71),Z5777,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z7167 u108 108),Z1823,Z1823⟩,(R (R Z2743 u54 54) u61 61),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R Z6086 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,(R Z7623 u108 108),Z2058,Z2058⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z325 71),(R Z5470 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R Z6674 u108 108),Z1379,Z1379⟩,Z2253,Z3564⟩,⟨⟨(R u12 Z549 12),Z5678,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1659,Z6875,Z1659,Z1659⟩,(R u57 Z2512 57),Z3859⟩,⟨⟨Z882,(R Z5806 u127 127),Z882,Z882⟩,⟨(R u116 Z1860 116),(R Z7223 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2826,(R Z4936 u127 127)⟩⟩,⟨⟨⟨Z88,Z5353,Z88,Z88⟩,⟨(R u71 Z1175 71),(R Z6318 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z7751,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u7 Z342 7),(R Z5498 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1421,Z6750,Z1421,Z1421⟩,Z2332,Z3663⟩,⟨⟨(R u12 Z566 12),(R Z5705 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1724,(R Z6940 u80 80),Z1724,Z1724⟩,(R u116 Z2598 116),Z4322⟩,⟨⟨(R Z938 u20 20),(R Z5834 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,Z7275,Z1923,Z1923⟩,(R u57 Z2939 57),Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5382,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6422,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z7824,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3380⟩,⟨⟨(R u65 Z427 65),(R Z5616 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6788 u80 80),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u126 Z2394 126),Z3722⟩,⟨⟨Z683,Z5754,Z683,Z683⟩,⟨Z1764,(R Z7075 u80 80),Z1764,Z1764⟩,Z2651,(R Z4468 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5860 u120 120),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1971,(R (R Z7440 u80 80) u108 108),Z1971,Z1971⟩,(R u121 Z2963 121),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5290,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5994,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z7578,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z295,(R Z5417 u127 127),Z295,Z295⟩,⟨Z1336,Z6550,Z1336,Z1336⟩,(R Z2238 u108 108),Z3505⟩,⟨⟨Z493,(R Z5650 u120 120),Z493,Z493⟩,⟨(R u93 Z1591 93),Z6845,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2454,Z3803⟩,⟨⟨(R u71 Z751 71),Z5784,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z7193 u80 80),Z1831,Z1831⟩,(R Z2766 u125 125),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5324 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z6126,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,Z7692,Z2071,Z2071⟩,Z3231⟩,⟨⟨(R u71 Z329 71),Z5476,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1392,(R Z6716 u80 80),Z1392,Z1392⟩,(R u12 Z2257 12),Z3570⟩,⟨⟨(R u12 Z553 12),(R Z5684 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1689 65),Z6891,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨(R u84 Z892 84),(R Z5814 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1879,Z7248,Z1879,Z1879⟩,Z2843,(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5361,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,Z6362,Z1197,Z1197⟩,⟨(R u121 Z2125 121),(R Z7763 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326⟩,⟨⟨(R u71 Z363 71),(R Z5503 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1429 84),Z6756,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2344 u125 125),Z3690⟩,⟨⟨Z629,Z5715,Z629,Z629⟩,⟨Z1740,Z6961,Z1740,Z1740⟩,Z2613,(R Z4358 u120 120)⟩,⟨⟨(R u84 Z948 84),(R Z5840 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1937,(R Z7287 u108 108),Z1937,Z1937⟩,(R u57 Z2946 57),Z5042⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5394 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),Z6438,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u108 108),(R Z7845 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3386⟩,⟨⟨(R u12 Z452 12),(R Z5629 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6794,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2407,Z3738⟩,⟨⟨(R Z701 u80 80),(R Z5760 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1788,(R Z7103 u108 108),Z1788,Z1788⟩,(R u116 (R u84 Z2696 84) 116),Z4486⟩,⟨⟨Z1023,(R Z5866 u120 120),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R (R Z7457 u80 80) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2997 121) 126),Z5239⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19253 ok19253)
