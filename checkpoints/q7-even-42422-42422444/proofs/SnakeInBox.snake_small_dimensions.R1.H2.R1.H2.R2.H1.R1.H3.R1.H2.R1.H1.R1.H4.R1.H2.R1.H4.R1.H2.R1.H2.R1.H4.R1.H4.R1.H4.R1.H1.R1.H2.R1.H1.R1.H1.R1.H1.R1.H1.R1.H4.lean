import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23918 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469572636) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 837764096744439852) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871749) (lf 105561170149440) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941725) (lf 7969930273233320935450) (lf 1941725) (lf 1941725))) (node (node (lf 81000833945388945089052676) (lf 123158187999296) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 8043645206227906461748) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573102740) (lf 1008922871206690900) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3309881) (lf 8560289157077627813956) (lf 3309881) (lf 3309881))) (node (node (lf 117110136348821) (lf 7084360458003596869660) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064422427) (lf 105559827677238) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401054597152) (lf 7305541231908302716936) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391859)) (node (node (lf 12819112095) (lf 810740298748952616) (lf 12819112095) (lf 12819112095)) (node (lf 116561924366468) (lf 1008908577555415098) (lf 116561924366468) (lf 116561924366468)) (node (lf 129758144315562) (lf 7231817308207136849932) (lf 129758144315562) (lf 129758144315562)) (lf 864783491727163403))) (node (node (node (lf 1597579) (lf 131952670539816) (lf 1597579) (lf 1597579)) (node (lf 102816082665643) (lf 94564711465004) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 981901273039798344) (lf 6376005711) (lf 6376005711)) (node (lf 3383707) (lf 8560262117887677497380) (lf 3383707) (lf 3383707))) (node (node (lf 1695889) (lf 116561923440716) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 98964100153396) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034163412) (lf 119854821228630) (lf 15034163412) (lf 15034163412)) (lf 3391821)) (node (node (lf 32437673631771) (lf 954848888547098652) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362575917) (lf 112156897542198) (lf 4362575917) (lf 4362575917)) (node (lf 6913024035) (lf 6125057697579801018376) (lf 6913024035) (lf 6913024035)) (lf 3416479)) (node (node (lf 864779649745649808) (lf 1080956277062434856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745223) (lf 1080966172667314234) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192090799) (lf 6272568606372032331796) (lf 132507192090799) (lf 132507192090799)) (lf 1053947874981527616))) (node (node (node (lf 11074117765) (lf 12080300084) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 981879284820557868) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 119853613269064) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162391) (lf 7969930279830390702118) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 16107044950) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1053941275965440052) (lf 3959857203) (lf 3959857203)) (node (lf 999920078253801626) (lf 123153356193888) (lf 999920078253801626) (lf 999920078253801626)) (lf 3440987)) (node (node (lf 33537319477275) (lf 864776896133988380) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592305) (lf 1008926169741606966) (lf 4362592305) (lf 4362592305)) (node (lf 62129454243913) (lf 7453277314084833198088) (lf 62129454243913) (lf 62129454243913)) (lf 12483387450)) (node (node (lf 55528894341157) (lf 7084360466799689891884) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 918839882871832640) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192074417) (lf 7674737328758622568468) (lf 132507192074417) (lf 132507192074417)) (lf 112159514984524))) (node (node (node (lf 9740205152082650513412) (lf 819254) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 1053941275965177908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360118928) (lf 1080992560946430024) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3309867) (lf 7969885249331675054128) (lf 3309867) (lf 3309867))) (node (node (lf 1812127763) (lf 6641584557038233780252) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 8855491096656953032756) (lf 4228309015) (lf 4228309015)) (node (lf 123710025195727) (lf 1044912087619141644) (lf 123710025195727) (lf 123710025195727)) (lf 3359079)) (node (node (lf 121506572181645) (lf 85769960620060) (lf 121506572181645) (lf 121506572181645)) (node (lf 111063963566275) (lf 128650914381878) (lf 111063963566275) (lf 111063963566275)) (node (lf 1908904) (lf 8560199052099731406856) (lf 1908904) (lf 1908904)) (lf 983047)) (node (node (lf 783718705347707014) (lf 94563771793452) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8634058124478226456714) (lf 105559827857472) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091)) (lf 9328967780)))) (node (node (node (node (lf 548899) (lf 128653330300956) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 864785692227010604) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724033677) (lf 1053947873974894656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040845503) (lf 7969786161343779700768) (lf 16040845503) (lf 16040845503))) (node (node (lf 112711552868493) (lf 131954281152576) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8633941016587685855284) (lf 16040468655) (lf 16040468655)) (node (lf 12617996333166656897046) (lf 981901273710936148) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3473723) (lf 8191327255104513048646) (lf 3473723) (lf 3473723))) (node (node (lf 954862087519248530) (lf 810733700605444124) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558541550665754) (lf 105561169854518) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025113761) (lf 7231790284410349322248) (lf 123710025113761) (lf 123710025113761)) (lf 3539315)) (node (node (lf 14966579355) (lf 92364748537896) (lf 14966579355) (lf 14966579355)) (node (lf 113263053914246) (lf 1080966172667084858) (lf 113263053914246) (lf 113263053914246)) (node (lf 15906726061) (lf 7674593209172499939340) (lf 15906726061) (lf 15906726061)) (lf 837768490630152199))) (node (node (node (lf 7158066364012550996100) (lf 105564659515436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 94566053642284) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449862223) (lf 1053958868151468104) (lf 7449862223) (lf 7449862223)) (node (lf 3293449) (lf 7453277330577507614758) (lf 3293449) (lf 3293449))) (node (node (lf 1302663) (lf 13691191372) (lf 1302663) (lf 1302663)) (node (lf 106114751766697) (lf 918833286741590068) (lf 106114751766697) (lf 106114751766697)) (node (lf 1835225) (lf 128650914381910) (lf 1835225) (lf 1835225)) (lf 3539277)) (node (node (lf 102814874558611) (lf 85769960472604) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094009373) (lf 116554004594742) (lf 4094009373) (lf 4094009373)) (node (lf 13134604253569890156580) (lf 7231871349203642138632) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539325)) (node (node (lf 1008911880453079184) (lf 954855486690852904) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874309) (lf 1053944575440011322) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 7305631310497920057364) (lf 16040943791) (lf 16040943791)) (lf 9060401224))) (node (node (node (lf 13221798021) (lf 12080431156) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 1053936878858616876) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 123152013983816) (lf 62128917192777) (lf 62128917192777)) (node (lf 3375389) (lf 7231916403891613597738) (lf 3375389) (lf 3375389))) (node (node (lf 10805715085) (lf 14630715482) (lf 10805715085) (lf 10805715085)) (node (lf 3557187605) (lf 981883682867068980) (lf 3557187605) (lf 3557187605)) (node (lf 14832853197) (lf 131948912361572) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 10478020867438799962132) (lf 8633941003393546321948) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115691323553) (lf 1080983764853276726) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642341) (lf 8781442887394336833544) (lf 66528037642341) (lf 66528037642341)) (lf 13691347020)) (node (node (lf 99517145063587) (lf 810742496698466348) (lf 99517145063587) (lf 99517145063587)) (node (lf 113813212455107) (lf 8633995066380284166208) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507057660081) (lf 8560226080294565445652) (lf 132507057660081) (lf 132507057660081)) (lf 116557561380948))) (node (node (node (lf 1138699) (lf 983094) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 7527109350565335220276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107603027) (lf 1008918473160179788) (lf 6107603027) (lf 6107603027)) (node (lf 3522861) (lf 8560262124484747264048) (lf 3522861) (lf 3522861))) (node (node (lf 84672462880915) (lf 6862963500321660567580) (lf 84672462880915) (lf 84672462880915)) (node (lf 3691421737) (lf 918836583665713206) (lf 3691421737) (lf 3691421737)) (node (lf 15101321375) (lf 972859991139221526) (lf 15101321375) (lf 15101321375)) (lf 3441003)) (node (node (lf 990878240020267148) (lf 1008892085149630492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 7822284280641524072506) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 8781587002582412951560) (lf 61030076604459) (lf 61030076604459)) (lf 756690508633669660)) (node (node (lf 2751782949) (lf 1053936877918666796) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921925) (lf 981890278594658368) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 8560172038198548529174) (lf 991349) (lf 991349)) (lf 128652189450342)))) (node (node (node (node (lf 1204357) (lf 102265856147496) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 864785693300752428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 981896874993221704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3195139) (lf 8191237162221244547104) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 704584) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 954862082686779444) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 8634085149367948017748) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408193) (lf 8191327260602071187536) (lf 3408193) (lf 3408193))) (node (node (lf 47832446984211) (lf 810733701679185948) (lf 47832446984211) (lf 47832446984211)) (node (lf 12752216218) (lf 119852807815222) (lf 12752216218) (lf 12752216218)) (node (lf 1013431976714764496) (lf 6272568599774962565128) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424633)) (node (node (lf 53328528793629) (lf 864783493203755048) (lf 53328528793629) (lf 53328528793629)) (node (lf 113263053914246) (lf 8265096210403906191418) (lf 113263053914246) (lf 113263053914246)) (node (lf 1080994218401956012) (lf 7674638245168773726220) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 98962757812235))) (node (node (node (lf 4630585349) (lf 123156845821996) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 954857685714108460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 123151745466440) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 7969849215037097885734) (lf 3162383) (lf 3162383))) (node (node (lf 1695919) (lf 14227898452) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 954862083760619572) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765696389844703002698) (lf 119853613351002) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3424597)) (node (node (lf 120409073868947) (lf 8043618171436002656284) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 116555078336566) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208364209916567371814) (lf 7969741112153366380552) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 11275395112)) (node (node (lf 2886000675) (lf 92365822656552) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 981890277923422272) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913457) (lf 8560009907512451268628) (lf 62129856913457) (lf 62129856913457)) (lf 6711476235))) (node (node (node (lf 581639) (lf 12482723894) (lf 581639) (lf 581639)) (node (lf 11068316686594672508940) (lf 98960878780468) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132505178595533) (lf 123153356161096) (lf 132505178595533) (lf 132505178595533)) (node (lf 3522845) (lf 7674737340853250474026) (lf 3522845) (lf 3522845))) (node (node (lf 11879456905) (lf 15033368672) (lf 11879456905) (lf 11879456905)) (node (lf 1482916) (lf 8855446060660679245876) (lf 1482916) (lf 1482916)) (node (lf 15101304989) (lf 131949449314404) (lf 15101304989) (lf 15101304989)) (lf 3490145)) (node (node (lf 88521223397525) (lf 954848888547246108) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 1053965465221333046) (lf 106115624206496) (lf 106115624206496)) (node (lf 66527500738601) (lf 7969876220142187741192) (lf 66527500738601) (lf 66527500738601)) (lf 14630871130)) (node (node (lf 810742502202319010) (lf 810742497772208172) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129206375243971) (lf 8265096213702441074752) (lf 129206375243971) (lf 129206375243971)) (node (lf 1085498367919390896) (lf 6125012669280108625942) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 116557293224020))) (node (node (node (lf 1155211) (lf 116560715481146) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 837768493448773684) (lf 3288719403) (lf 3288719403)) (node (lf 12544308436063486623764) (lf 112157031956556) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3375413) (lf 7969885260326791331908) (lf 3375413) (lf 3375413))) (node (node (lf 46731190509573) (lf 7822194192156302082076) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120623145) (lf 102261292744758) (lf 8120623145) (lf 8120623145)) (node (lf 1843297) (lf 972881981371777086) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 2214846487) (lf 85769960849436) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 864793389747929146) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355992207350703931434) (lf 5903624713299868942348) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 85771235803164)) (node (node (lf 2751782921) (lf 7527109346167288709164) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104516) (lf 1008911876358930496) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121032793) (lf 7969930271034297679894) (lf 8121032793) (lf 8121032793)) (lf 128651921129578)))) (node (node (node (node (lf 1335431) (lf 11274993704) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 918828887084433452) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1053954470104891464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3350935) (lf 8781623044573571514400) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 835656) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 98962757976116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 116556286443604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162439) (lf 8781695132953935151192) (lf 3162439) (lf 3162439))) (node (node (lf 86871553228934) (lf 837755296490635292) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094124085) (lf 128649974579254) (lf 4094124085) (lf 4094124085)) (node (lf 1013430876934635680) (lf 7969669054559328321544) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3187075)) (node (node (lf 123708011454623) (lf 918826688061177896) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 1053944574500323386) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143398363182) (lf 7969876222341210996748) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 105557411676171))) (node (node (node (lf 10000343173) (lf 105565196386356) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 981879282807259180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 131948912230472) (lf 14966972615) (lf 14966972615)) (node (lf 3326223) (lf 8191237165519779430438) (lf 3326223) (lf 3326223))) (node (node (lf 3288473613) (lf 14630469718) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607889) (lf 954862085102796852) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510733373595) (lf 119854821326938) (lf 121510733373595) (lf 121510733373595)) (lf 3359063)) (node (node (lf 8043618171440365453450) (lf 8855274910680699322396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325103) (lf 6711590966) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 6494019600652427411464) (lf 66527500755045) (lf 66527500755045)) (lf 12080734260)) (node (node (lf 93469629776035) (lf 1053934679835361320) (lf 93469629776035) (lf 93469629776035)) (node (lf 57730333745161) (lf 1053947873035092032) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792259289136) (lf 7305793440084505690132) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 954875280517398604))) (node (node (node (lf 1630343) (lf 14227767350) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 981883680853508148) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 8053882952) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407))) (node (node (lf 14027202705) (lf 15704342630) (lf 14027202705) (lf 14027202705)) (node (lf 4228309043) (lf 98964100382772) (lf 4228309043) (lf 4228309043)) (node (lf 8265136760400524181660) (lf 675614719150833672) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424613)) (node (node (lf 121506572230805) (lf 85768618442780) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 131948912345142) (lf 5033746499) (lf 5033746499)) (node (lf 62129453998121) (lf 7969885227341442498568) (lf 62129453998121) (lf 62129453998121)) (lf 1138788)) (node (node (lf 810742502202318980) (lf 864785690750533676) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 129207314800843) (lf 8855392024062220468288) (lf 129207314800843) (lf 129207314800843)) (node (lf 958547) (lf 7674593214670058078230) (lf 958547) (lf 958547)) (lf 1080983766665396314))) (node (node (node (lf 1155085) (lf 112163071557696) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 864790089333997620) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 112158239932492) (lf 121510330671253) (lf 121510330671253)) (node (lf 3506485) (lf 8191291225207982391364) (lf 3506485) (lf 3506485))) (node (node (lf 117108525670547) (lf 8855211860285916020764) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705065) (lf 954868679756480566) (lf 8120705065) (lf 8120705065)) (node (lf 53332287299617) (lf 999917872787210328) (lf 53332287299617) (lf 53332287299617)) (lf 3441009)) (node (node (lf 6375596055) (lf 6862999535715749363752) (lf 6375596055) (lf 6375596055)) (node (lf 116561924366530) (lf 918836583665827898) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407411765419) (lf 7453160222693544607756) (lf 131407411765419) (lf 131407411765419)) (lf 1053928084040663068)) (node (node (lf 2751766537) (lf 837764095402262572) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 1008911877701107776) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007675) (lf 8560172040397571784730) (lf 1007675) (lf 1007675)) (lf 98966515908636))))) (node (node (node (node (node (lf 286725) (lf 112160655638556) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 864785691287486508) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 1053947873035337792) (lf 121509793849485) (lf 121509793849485)) (node (lf 1933532) (lf 8560226083593100328986) (lf 1933532) (lf 1933532))) (node (node (lf 81000834017446539126980612) (lf 12885721152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 8265006135112823734324) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 116554944135252) (lf 52232775721031) (lf 52232775721031)) (node (lf 3359035) (lf 8781695121958818873412) (lf 3359035) (lf 3359035))) (node (node (lf 117110136283269) (lf 810733699665920028) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 105559961894966) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 7453115184498247565320) (lf 123710025212065) (lf 123710025212065)) (lf 3424627)) (node (node (lf 14966595743) (lf 8633886966795087544360) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 102261292859450) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857655943338) (lf 7231862344203410636812) (lf 130857655943338) (lf 130857655943338)) (lf 92368037019688))) (node (node (node (lf 1335443) (lf 11275272232) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 94564845682732) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1008922871206674504) (lf 7449747535) (lf 7449747535)) (node (lf 3178761) (lf 6494019617145101828134) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 119860458373196) (lf 1302667) (lf 1302667)) (node (lf 132503030849709) (lf 7822338320538517733428) (lf 132503030849709) (lf 132503030849709)) (node (lf 15034163412) (lf 1053965465221333078) (lf 15034163412) (lf 15034163412)) (lf 3440973)) (node (node (lf 50031738724379) (lf 1008892084880850972) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 112157031759926) (lf 4362575901) (lf 4362575901)) (node (lf 57731139018789) (lf 6493992579054663139336) (lf 57731139018789) (lf 57731139018789)) (lf 3441021)) (node (node (lf 1008894837821505680) (lf 92367030386728) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964745) (lf 102262635266106) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194319) (lf 6051252713483388846100) (lf 16175194319) (lf 16175194319)) (lf 112159514787912))) (node (node (node (lf 13221601413) (lf 119858847760436) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 1008900882584829996) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418185) (lf 1053962166686400584) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227927) (lf 8191291208715307974694) (lf 3227927) (lf 3227927))) (node (node (lf 3288604689) (lf 983126) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 98964100268084) (lf 3959873587) (lf 3959873587)) (node (lf 120960977551514) (lf 123153356210272) (lf 120960977551514) (lf 120960977551514)) (lf 3473755)) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 119853479051318) (lf 4362592289) (lf 4362592289)) (node (lf 66527500755017) (lf 7674638242969750470664) (lf 66527500755017) (lf 66527500755017)) (lf 12886007872)) (node (node (lf 55528357404677) (lf 810742495758942252) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829979623499) (lf 8043699256020504772672) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507191877809) (lf 7969885233938512265236) (lf 132507191877809) (lf 132507191877809)) (lf 1053954472319729740))) (node (node (node (lf 79174032212100) (lf 835638) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 1080962874132054068) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 128650914381896) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326251) (lf 8560181059691454447664) (lf 3326251) (lf 3326251))) (node (node (lf 10134659219) (lf 7084306414808068325404) (lf 10134659219) (lf 10134659219)) (node (lf 3691307031) (lf 1053941276905127988) (lf 3691307031) (lf 3691307031)) (node (lf 15101321435) (lf 972858891627593748) (lf 15101321435) (lf 15101321435)) (lf 3457383)) (node (node (lf 720662262378037388) (lf 918820093944234012) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 131949449314358) (lf 1613893) (lf 1613893)) (node (lf 16108036264) (lf 7969930263337716285448) (lf 16108036264) (lf 16108036264)) (lf 1106040)) (node (node (lf 95668787273862) (lf 981879282806997036) (lf 95668787273862) (lf 95668787273862)) (node (lf 8634058123378647646346) (lf 1053947873035206720) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811059) (lf 7453367393773962166294) (lf 811059) (lf 811059)) (lf 128652189450340)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469965852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 8043645201829859950636) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 1080969471739166784) (lf 121510062301325) (lf 121510062301325)) (node (lf 15973728446) (lf 7969849211738563002400) (lf 15973728446) (lf 15973728446))) (node (node (lf 112711552966797) (lf 12885884992) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 8855301945472603127860) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 8634058127770183745620) (lf 1777753) (lf 1777753)) (node (lf 3506491) (lf 8560262136579375169606) (lf 3506491) (lf 3506491))) (node (node (lf 954862087049461892) (lf 8043591149838238384156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178115550791936065562) (lf 112155286896694) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709890961617) (lf 7305577260705321746440) (lf 123709890961617) (lf 123709890961617)) (lf 3252619)) (node (node (lf 12819095703) (lf 1008898681950617640) (lf 12819095703) (lf 12819095703)) (node (lf 113263053914246) (lf 102262635036730) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175177933) (lf 7231889365801174908940) (lf 16175177933) (lf 16175177933)) (lf 837768490630152203))) (node (node (node (lf 872488965) (lf 11543314476) (lf 872488965) (lf 872488965)) (node (lf 102816082649251) (lf 918828890037256236) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 1080980466318344264) (lf 14027448523) (lf 14027448523)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765))) (node (node (lf 1695879) (lf 14227783764) (lf 1695879) (lf 1695879)) (node (lf 97318390276241) (lf 8633995059783214399540) (lf 97318390276241) (lf 97318390276241)) (node (lf 15034163412) (lf 1008926170010091610) (lf 15034163412) (lf 15034163412)) (lf 3342673)) (node (node (lf 120407060603027) (lf 7084387479601361141788) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 981901273039798326) (lf 1564735) (lf 1564735)) (node (lf 13134604255219358924836) (lf 7305658325498614562824) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3383707)) (node (node (lf 1008911880453062800) (lf 92365688324136) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535120437257) (lf 918839882200711232) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913600174) (lf 7674566191972782178324) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 119856096297032))) (node (node (node (lf 73735) (lf 128654940913716) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1080958476622889004) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 123152148201544) (lf 62128917192721) (lf 62128917192721)) (node (lf 3391773) (lf 7674728333653995716650) (lf 3391773) (lf 3391773))) (node (node (lf 11879456909) (lf 15033204832) (lf 11879456909) (lf 11879456909)) (node (lf 4094074901) (lf 1008905279289163828) (lf 4094074901) (lf 4094074901)) (node (lf 14832853149) (lf 8053899364) (lf 14832853149) (lf 14832853149)) (lf 3342687)) (node (node (lf 10478020867438799962124) (lf 8855301932278463594524) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115624206496) (lf 119854821228598) (lf 106115624206496) (lf 106115624206496)) (node (lf 62129454227529) (lf 7305793433487435923464) (lf 62129454227529) (lf 62129454227529)) (lf 14228185172)) (node (node (lf 99517413499043) (lf 8043591158634331406380) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410416455883) (lf 918839885153534016) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789224625) (lf 8191327227616722354196) (lf 132506789224625) (lf 132506789224625)) (lf 981901276328181844))) (node (node (node (lf 106507) (lf 105565599039546) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 7822257255745224917044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 8855419052257054507084) (lf 6107619411) (lf 6107619411)) (node (lf 3178801) (lf 8560172060188781084734) (lf 3178801) (lf 3178801))) (node (node (lf 1220629) (lf 7084324429206577840156) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 954865381221548086) (lf 8120623157) (lf 8120623157)) (node (lf 14967070927) (lf 765696606900404250) (lf 14967070927) (lf 14967070927)) (lf 3457387)) (node (node (lf 990879889489035404) (lf 8634085118581622439964) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 864793388808405050) (lf 55531042054213) (lf 55531042054213)) (node (lf 13355992209000575549514) (lf 8191327221019652587528) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 810733704162213916)) (node (node (lf 22542605918217) (lf 1080958476085542956) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 8634058116775067467840) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 7674737329858134196246) (lf 958565) (lf 958565)) (lf 131950724382822)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 8633941012189639344172) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 1008918473160097864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3227907) (lf 7969885240535582031904) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980976582794) (lf 14630469704) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 98961818452020) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1008922872817385556) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522881) (lf 8560262142076933308496) (lf 3522881) (lf 3522881))) (node (node (lf 10256632915856606773254) (lf 8633886960198017777692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155389082) (lf 123151745351734) (lf 104466155389082) (lf 104466155389082)) (node (lf 1013431976714764448) (lf 7231799291609604079624) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3449251)) (node (node (lf 53330676293661) (lf 8265006128515753967656) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 954865382295502906) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999)) (lf 98964099989511))) (node (node (node (lf 1409392645) (lf 11543707692) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 954857685848326188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 6711590984) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 7305793449980110340134) (lf 3211535) (lf 3211535))) (node (node (lf 7600842271574581133446) (lf 128657088397396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 954862083894837300) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696389844703002650) (lf 1053962166686482522) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3473749)) (node (node (lf 6862900449933387776138) (lf 8264979100320919928860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 1053958868151468086) (lf 12953575611) (lf 12953575611)) (node (lf 13208337187768711561254) (lf 8191102041038283653128) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 11543830572)) (node (node (lf 11208532131) (lf 1080956277062664232) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1008911876090298432) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657386792662138960) (lf 8781370836397368541204) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 9328951368))) (node (node (node (lf 1122439) (lf 12885426230) (lf 1122439) (lf 1122439)) (node (lf 11068316684945203691532) (lf 918833285130797108) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 132506252353743) (lf 6845923400) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211553) (lf 8560226092389193351210) (lf 3211553) (lf 3211553))) (node (node (lf 14026940553) (lf 835684) (lf 14026940553) (lf 14026940553)) (node (lf 1482900) (lf 1008905280631341108) (lf 1482900) (lf 1482900)) (node (lf 14832804045) (lf 128650914381926) (lf 14832804045) (lf 14832804045)) (lf 3514795)) (node (node (lf 88521223397517) (lf 85767678918684) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953452704) (lf 123153356161078) (lf 12953452704) (lf 12953452704)) (node (lf 57731139051561) (lf 8191237149027105013768) (lf 57731139051561) (lf 57731139051561)) (lf 15033491552)) (node (node (lf 774711505958748292) (lf 8633886968994110799916) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314784459) (lf 954868680830386240) (lf 129207314784459) (lf 129207314784459)) (node (lf 1085498367650955440) (lf 6272586621870053474326) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1008926172627337306))) (node (node (node (lf 1269899) (lf 128655343566906) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 837768493582991412) (lf 3288719399) (lf 3288719399)) (node (lf 12544308434414017740820) (lf 1080976068271964236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3391797) (lf 8560181070686570725444) (lf 3391797) (lf 3391797))) (node (node (lf 46732801187861) (lf 774704904525938716) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362510377) (lf 1053944574500094006) (lf 4362510377) (lf 4362510377)) (node (lf 53332690018385) (lf 1044942873944719428) (lf 53332690018385) (lf 53332690018385)) (lf 3309935)) (node (node (lf 2080595991) (lf 1080949679992913948) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 864793389882146874) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407546245323) (lf 5682272791614206427148) (lf 131407546245323) (lf 131407546245323)) (lf 981870490002604060)) (node (node (lf 7046766631) (lf 7822257251347178405932) (lf 7046766631) (lf 7046766631)) (node (lf 1495239061920104460) (lf 1008911876493148224) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1693419988130267224) (lf 8560226081394077073430) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 131950456012912)))) (node (node (node (node (lf 1597575) (lf 123156577386536) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 954857684640268332) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 1080976068271767624) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3416479) (lf 6494001601647080685604) (lf 3416479) (lf 3416479))) (node (node (lf 1187975) (lf 15704342600) (lf 1187975) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 98962892193844) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 1053958869091172436) (lf 66526963769429) (lf 66526963769429)) (lf 3260743)) (node (node (lf 10134634630) (lf 864776894657511452) (lf 10134634630) (lf 10134634630)) (node (lf 4094124077) (lf 131948912115766) (lf 4094124077) (lf 4094124077)) (node (lf 6913040483) (lf 6272586614173472079880) (lf 6913040483) (lf 6913040483)) (lf 3219847)) (node (node (lf 106113677893777) (lf 954855485617012776) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 8634058113476532584506) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 8560172032700990390284) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 6711328779))) (node (node (node (lf 11074084997) (lf 12080185396) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1008900880974135340) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8053768264) (lf 16040714439) (lf 16040714439)) (node (lf 3195157) (lf 8560172046994641551398) (lf 3195157) (lf 3195157))) (node (node (lf 5435957261) (lf 15033172054) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 981883680853770292) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610245001371) (lf 1053962167626055770) (lf 122610245001371) (lf 122610245001371)) (lf 3424599)) (node (node (lf 8043618172539877081226) (lf 864776895194464284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325087) (lf 6845808694) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498697) (lf 7674611221371986198536) (lf 57731273498697) (lf 57731273498697)) (lf 1105974)) (node (node (lf 1351717) (lf 1080956277599633448) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1080969471201968192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192107241) (lf 7674728321559367811092) (lf 132507192107241) (lf 132507192107241)) (lf 112159514869836))) (node (node (node (lf 9740061023700435124228) (lf 704566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 1008905279020384308) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 128649974825032) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260711) (lf 7969876242132420296752) (lf 3260711) (lf 3260711))) (node (node (lf 7674638256168252833928) (lf 983142) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405351) (lf 1053941275965571124) (lf 3691405351) (lf 3691405351)) (node (lf 1826911) (lf 675616918174089228) (lf 1826911) (lf 1826911)) (lf 3457381)) (node (node (lf 121506572230797) (lf 85768752660508) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 8053882934) (lf 13356277955) (lf 13356277955)) (node (lf 66527500509225) (lf 8191246156226359771144) (lf 66527500509225) (lf 66527500509225)) (lf 15704580202)) (node (node (lf 88858040197222780681601030) (lf 94562832269356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 954868682172563520) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007715) (lf 7969741119849947774998) (lf 1007715) (lf 1007715)) (lf 123154631262304))) (node (node (node (lf 42333143932933) (lf 116561118134336) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468971) (lf 7527136372163099492404) (lf 7449468971) (lf 7449468971)) (node (lf 120960776315076) (lf 1053954471044661324) (lf 120960776315076) (lf 120960776315076)) (node (lf 3522869) (lf 8560226106682844512324) (lf 3522869) (lf 3522869))) (node (node (lf 117110136283283) (lf 774704905868115996) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271735988264) (lf 105558888153142) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1585320401457315920) (lf 1044953869060997208) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457393)) (node (node (lf 6375858207) (lf 810740296735686696) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 954865381221662778) (lf 112163408068740) (lf 112163408068740)) (node (lf 130857723322570) (lf 7674521151578461880332) (lf 130857723322570) (lf 130857723322570)) (lf 1080949681804935196)) (node (node (lf 3288670217) (lf 837764095536480300) (lf 3288670217) (lf 3288670217)) (node (lf 121510062301387) (lf 105559962189888) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007677) (lf 7969885237237047148570) (lf 1007677) (lf 1007677)) (lf 10469425180))))) (node (node (node (node (node (lf 548869) (lf 10469802012) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 7527136367765052981292) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301381) (lf 105561170165824) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958079) (lf 8560262112390119358490) (lf 1958079) (lf 1958079))) (node (node (lf 95118293082253) (lf 12885737536) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 864790091213045812) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 1053958868151484500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391803) (lf 7969930297422576746566) (lf 3391803) (lf 3391803))) (node (node (lf 810733704834072708) (lf 7527082315773431414812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 1053947873035026486) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025179345) (lf 7674476113383164837896) (lf 123710025179345) (lf 123710025179345)) (lf 3473779)) (node (node (lf 10671579287) (lf 8855247895680004816936) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 102261427077178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177963) (lf 7969732107153134878732) (lf 16175177963) (lf 16175177963)) (lf 94567060668460))) (node (node (node (lf 1597587) (lf 98967589650476) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1053936877918814252) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 116554944118856) (lf 6375989319) (lf 6375989319)) (node (lf 3227913) (lf 7231889380094826070054) (lf 3227913) (lf 3227913))) (node (node (lf 1433739) (lf 128656551526476) (lf 1433739) (lf 1433739)) (node (lf 106114751783081) (lf 8043699249423435006004) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034163412) (lf 123153356161110) (lf 15034163412) (lf 15034163412)) (lf 3457357)) (node (node (lf 102815008792731) (lf 85768618295324) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 1053954470104891446) (lf 4094074925) (lf 4094074925)) (node (lf 13134604255219359170628) (lf 6272640657369000624136) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3473789)) (node (node (lf 1008911880453079196) (lf 7822338313941447966760) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729259986953) (lf 1080966172667330618) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 6493974571253223391252) (lf 16175194287) (lf 16175194287)) (lf 116557292929096))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 94566053871660) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1080983764853276744) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293463) (lf 8560226090190170095654) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 14630551642) (lf 5436219409) (lf 5436219409)) (node (lf 3691405347) (lf 981883681524891700) (lf 3691405347) (lf 3691405347)) (node (lf 15101305051) (lf 1053965466160939104) (lf 15101305051) (lf 15101305051)) (lf 3490139)) (node (node (lf 33537051025429) (lf 8265006121918684200988) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362477601) (lf 119853613269046) (lf 4362477601) (lf 4362477601)) (node (lf 66527500754985) (lf 7969786148149640167432) (lf 66527500754985) (lf 66527500754985)) (lf 1105992)) (node (node (lf 88253503491431971867082756) (lf 7527082324569524437036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979639883) (lf 8265060184905422045248) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507057856721) (lf 7969930269934786052116) (lf 132507057856721) (lf 132507057856721)) (lf 1080976070084001868))) (node (node (node (lf 756683911430455428) (lf 15704342582) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739076749) (lf 98964100005940) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653840) (lf 131949449314376) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3440941) (lf 7969930285327948841008) (lf 3440941) (lf 3440941))) (node (node (lf 10403094675) (lf 8633832917002489233436) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1080962874669400116) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195679) (lf 747680009770287126) (lf 123710025195679) (lf 123710025195679)) (lf 3359083)) (node (node (lf 990879889489084564) (lf 954848890963263516) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021443) (lf 864793387868880954) (lf 55531042021443) (lf 55531042021443)) (node (lf 16108036264) (lf 8191291192222633558024) (lf 16108036264) (lf 16108036264)) (lf 983051)) (node (node (lf 95668720124038) (lf 1008900880973873196) (lf 95668720124038) (lf 95668720124038)) (node (lf 8634058124478159274122) (lf 105561170034752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987)) (lf 131950724382820)))) (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 8265006130714777223212) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323533) (lf 954875276826345544) (lf 130306155323533) (lf 130306155323533)) (node (lf 3162371) (lf 7674728328156437577760) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 13690830920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 864790092555223092) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 981901275053113428) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522875) (lf 8560226109981379395658) (lf 3522875) (lf 3522875))) (node (node (lf 7822230220957683957892) (lf 8264952078723155656732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911211163) (lf 116553870278710) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 7674512142180183867400) (lf 123709890896033) (lf 123709890896033)) (lf 3375481)) (node (node (lf 14966841503) (lf 1080956277062287400) (lf 14966841503) (lf 14966841503)) (node (lf 13356253318) (lf 7822338323837052616762) (lf 13356253318) (lf 13356253318)) (node (lf 16175177901) (lf 7674611223571009454092) (lf 16175177901) (lf 16175177901)) (lf 864790088797028359))) (node (node (node (lf 1409359877) (lf 112161729380396) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 954857684774584364) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 116556286296136) (lf 14027448519) (lf 14027448519)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))) (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (node (lf 132503030833321) (lf 918833288083767348) (lf 132503030833321) (lf 132503030833321)) (node (lf 1794139) (lf 8634085152666482901082) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 120409073885339) (lf 837755297430192156) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 1008922871206674486) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 7453232278088559411208) (lf 61029808136231) (lf 61029808136231)) (lf 10470088732)) (node (node (lf 1335331) (lf 1008898682219397160) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 954868679756546112) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 7969714097152671875092) (lf 1974385) (lf 1974385)) (lf 123154631229512))) (node (node (node (lf 188423) (lf 131953475846196) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 837768490630168628) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901350691461298487312) (lf 1053965465221333064) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3440925) (lf 7969876238833885413418) (lf 3440925) (lf 3440925))) (node (node (lf 14026940557) (lf 15033221216) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 1008905279423381556) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 1080992560946430052) (lf 15101305045) (lf 15101305045)) (lf 3408225)) (node (node (lf 10478020865789331144716) (lf 864776898415689756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567408) (lf 123152013983798) (lf 12953567408) (lf 12953567408)) (node (lf 62129454227497) (lf 7453367386077380771848) (lf 62129454227497) (lf 62129454227497)) (lf 14228217940)) (node (node (lf 99517413531813) (lf 8264952087519248678956) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206509478091) (lf 954868679890862144) (lf 129206509478091) (lf 129206509478091)) (node (lf 1085498367919587536) (lf 8560262109091584475156) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1008922874092453972))) (node (node (node (lf 221195) (lf 12482838586) (lf 221195) (lf 221195)) (node (lf 1062944631225090188) (lf 8043618184630142189620) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 981896877006602316) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309873) (lf 8560262132181328658494) (lf 3309873) (lf 3309873))) (node (node (lf 46731190509587) (lf 774704902646890524) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362526761) (lf 981886979388424246) (lf 4362526761) (lf 4362526761)) (node (lf 14967070879) (lf 855775196920397862) (lf 14967070879) (lf 14967070879)) (lf 3506539)) (node (node (lf 1302559) (lf 85768752889884) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 13355992209000575549482) (lf 8560262102494514708488) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 918820095219302428)) (node (node (lf 3288670247) (lf 94566053494828) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 8855419045659984740416) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 7969885235038023893014) (lf 958549) (lf 958549)) (lf 9060679782)))) (node (node (node (node (lf 1597573) (lf 11274879016) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957384) (lf 8855301941074556616748) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 112156897542216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3260675) (lf 8560226086891635212320) (lf 3260675) (lf 3260675))) (node (node (lf 7527046286980775231620) (lf 15033172040) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 981883680853655604) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 1080980466318475348) (lf 66526963769431) (lf 66526963769431)) (node (lf 3547567) (lf 8781695128555888640080) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 8855247889082935050268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550750362) (lf 6711476278) (lf 12550750362) (lf 12550750362)) (node (lf 1013431976714698912) (lf 7305586267904576503816) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473785)) (node (node (lf 10625612834976808796176) (lf 864783494143279144) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 8634031091878768312378) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 7453367388276404027404) (lf 62129856929895) (lf 62129856929895)) (lf 98965107179572))) (node (node (node (lf 4630814725) (lf 12080037940) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810634) (lf 8634031084182186917932) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 6845808712) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 7674728331454972461094) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 131955623329876) (lf 1140957193) (lf 1140957193)) (node (lf 106114751733905) (lf 8634031088580233429044) (lf 106114751733905) (lf 106114751733905)) (node (lf 12765696389844702937114) (lf 1080983764853358682) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3490133)) (node (node (lf 8043492070650799079562) (lf 837755299309240348) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 116556286296118) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (lf 11543863340)) (node (node (lf 11476967587) (lf 92367030616104) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 105559827742784) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662138928) (lf 7969759133148945661972) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 128652189450312))) (node (node (node (lf 1237127) (lf 589878) (lf 1237127) (lf 1237127)) (node (lf 11068316686594672459788) (lf 954862082686631988) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353741) (lf 128649974808648) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244321) (lf 8560262121186212380714) (lf 3244321) (lf 3244321))) (node (node (lf 11879587985) (lf 15704342628) (lf 11879587985) (lf 11879587985)) (node (lf 12148048020) (lf 98962892423220) (lf 12148048020) (lf 12148048020)) (node (lf 14832803997) (lf 131949449314406) (lf 14832803997) (lf 14832803997)) (lf 3375461)) (node (node (lf 121506840682651) (lf 981870486714122268) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 6845923382) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 8560172030501967134728) (lf 66528037642313) (lf 66528037642313)) (lf 15033524320)) (node (node (lf 810740302977712260) (lf 8855247897879028072492) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410416439491) (lf 954868680964603968) (lf 120410416439491) (lf 120410416439491)) (node (lf 1085497268139327664) (lf 6272613643467817746454) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 119856096378970))) (node (node (node (lf 1400971) (lf 12483231802) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 8633913994989921583156) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486509076) (lf 112158239916108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3424565) (lf 8560199085085080240196) (lf 3424565) (lf 3424565))) (node (node (lf 10182836931262867980292) (lf 774704904660156444) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705077) (lf 105557948629046) (lf 8120705077) (lf 8120705077)) (node (lf 53332690018337) (lf 972886379418288198) (lf 53332690018337) (lf 53332690018337)) (lf 3342703)) (node (node (lf 4228112411) (lf 85769960865820) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 8855301948771138011194) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407546245291) (lf 6272568601973985820684) (lf 131407546245291) (lf 131407546245291)) (lf 1008892087766876188)) (node (node (lf 3288670245) (lf 8043618180232095678508) (lf 3288670245) (lf 3288670245)) (node (lf 1495237412451287052) (lf 8634085138372831739968) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1007723) (lf 8560262110191096102934) (lf 1007723) (lf 1007723)) (lf 92369446043676)))) (node (node (node (node (lf 1204363) (lf 11275108392) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 94563771940908) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 112158239719496) (lf 1695823) (lf 1695823)) (node (lf 3482023) (lf 7969759141945038684196) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 16107044936) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 1053941275965325364) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865737) (lf 1080980466855444564) (lf 66526426865737) (lf 66526426865737)) (lf 3293511)) (node (node (lf 10604437638) (lf 85766739247132) (lf 10604437638) (lf 10604437638)) (node (lf 4094124061) (lf 8053653558) (lf 4094124061) (lf 4094124061)) (node (lf 7181475939) (lf 7969687068957837836296) (lf 7181475939) (lf 7181475939)) (lf 3375485)) (node (node (lf 123708011454621) (lf 92365688209448) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 981886981401952314) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194347) (lf 8560226075896518934540) (lf 16175194347) (lf 16175194347)) (lf 9328951350))) (node (node (node (lf 13221568645) (lf 112162266251316) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 94566053756972) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1008926169741606984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227925) (lf 7674737338654227218470) (lf 3227925) (lf 3227925))) (node (node (lf 2214731785) (lf 835670) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 1008905279020646452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060556427466) (lf 1080983765390327898) (lf 122060556427466) (lf 122060556427466)) (lf 3359067)) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 128649974693942) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273498665) (lf 8560054936911655288840) (lf 57731273498665) (lf 57731273498665)) (lf 1138742)) (node (node (lf 55528357404707) (lf 810742494550982700) (lf 55528357404707) (lf 55528357404707)) (node (lf 1663051) (lf 105561169920064) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 7969876226739257507860) (lf 132507192107217) (lf 132507192107217)) (lf 981896878281670732))) (node (node (node (lf 9740205138888510980100) (lf 14630469686) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 98962757828660) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670284) (lf 131948912361544) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3309863) (lf 8560172052492199690288) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 15704457322) (lf 1543675923) (lf 1543675923)) (node (lf 3691405335) (lf 1080962874132447284) (lf 3691405335) (lf 3691405335)) (node (lf 53332690034775) (lf 720652914045222924) (lf 53332690034775) (lf 53332690034775)) (lf 3506533)) (node (node (lf 88521223348365) (lf 1053928081825792028) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 131948912361526) (lf 13624713411) (lf 13624713411)) (node (lf 1966313) (lf 8560181037701221892104) (lf 1966313) (lf 1966313)) (lf 15704612970)) (node (node (lf 88859811084653856798556166) (lf 918828887084285996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8043708269824413548682) (lf 981890277923536960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007699) (lf 7453250300183650320406) (lf 1007699) (lf 1007699)) (lf 1053965467436007520))) (node (node (node (lf 42334217805837) (lf 12885606464) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 7822284277342989189172) (lf 4228243495) (lf 4228243495)) (node (lf 120960776315028) (lf 1080976068808933452) (lf 120960776315028) (lf 120960776315028)) (node (lf 3178809) (lf 8191327254005001420868) (lf 3178809) (lf 3178809))) (node (node (lf 99516339626117) (lf 810733698457960476) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 981890277923356726) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 5903588682303826657288) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3482023)) (node (node (lf 10805829787) (lf 7822230227550390878248) (lf 10805829787) (lf 10805829787)) (node (lf 116561454579844) (lf 102260353335354) (lf 116561454579844) (lf 116561454579844)) (node (lf 130857723322538) (lf 6125012663782550487052) (lf 130857723322538) (lf 130857723322538)) (lf 85770967646236)) (node (node (lf 7046832169) (lf 8633913990591875072044) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323595) (lf 1053947873035321408) (lf 130306155323595) (lf 130306155323595)) (node (lf 958525) (lf 8560181047596826542106) (lf 958525) (lf 958525)) (lf 102265050841116))))) (node (node (node (node (node (lf 286739) (lf 10469818396) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 7822284272944942678060) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 8855491103254022799424) (lf 130306155323589) (lf 130306155323589)) (node (lf 1827007) (lf 7969741125347505913888) (lf 1827007) (lf 1827007))) (node (node (lf 112710479126669) (lf 128655746220096) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 864790091347263540) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 116556286312532) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440955) (lf 8560226107782356140102) (lf 3440955) (lf 3440955))) (node (node (lf 954848892909928580) (lf 7822230220953321111580) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 1080969471201902646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025179297) (lf 7969624018563054534664) (lf 123710025179297) (lf 123710025179297)) (lf 3506547)) (node (node (lf 12819095707) (lf 954855485616865320) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1053944574500208698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726093) (lf 7231871351402665394188) (lf 15906726093) (lf 15906726093)) (lf 98959670804491))) (node (node (node (lf 1597603) (lf 11543167020) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 1080958476085690412) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731143) (lf 116555078336584) (lf 7449731143) (lf 7449731143)) (node (lf 3260681) (lf 7674611237864660615206) (lf 3260681) (lf 3260681))) (node (node (lf 1695883) (lf 131955086458956) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 8265060178308352278580) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777876) (lf 8053882966) (lf 1777876) (lf 1777876)) (lf 3490125)) (node (node (lf 120407194837147) (lf 1053928081825644572) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 112158239719478) (lf 4094074909) (lf 4094074909)) (node (lf 13134604255219359170596) (lf 6494001586253917896712) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3506557)) (node (node (lf 8265006124671624773776) (lf 918826689671823400) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852101) (lf 102262635282490) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943823) (lf 7010483405318030360596) (lf 16040943823) (lf 16040943823)) (lf 116557561364552))) (node (node (node (lf 13221666949) (lf 12080414772) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 94566053888044) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 119854821228616) (lf 62127843418129) (lf 62127843418129)) (node (lf 3326231) (lf 8560262118987189125158) (lf 3326231) (lf 3326231))) (node (node (lf 9731940489) (lf 128657491050586) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 8634058110177997701172) (lf 1482805) (lf 1482805)) (node (lf 14832853205) (lf 1080987063925211232) (lf 14832853205) (lf 14832853205)) (lf 3277151)) (node (node (lf 33537319477269) (lf 864776897073512476) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806208975238779502624) (lf 1053962166686400566) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 57731273269289) (lf 8560081958509419560968) (lf 57731273269289) (lf 57731273269289)) (lf 13691314252)) (node (node (lf 95119098552483) (lf 7822230229749414133804) (lf 95119098552483) (lf 95119098552483)) (node (lf 58829979607107) (lf 918839883811356736) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507057856689) (lf 8191291198819703324692) (lf 132507057856689) (lf 132507057856689)) (lf 116557292945492))) (node (node (node (lf 92368171745412) (lf 16107044918) (lf 92368171745412) (lf 92368171745412)) (node (lf 792728653582860428) (lf 837768491569725492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 954875279242330188) (lf 5839167571) (lf 5839167571)) (node (lf 3457325) (lf 8560226095687728234544) (lf 3457325) (lf 3457325))) (node (node (lf 10403111059) (lf 6641602571436743295004) (lf 10403111059) (lf 10403111059)) (node (lf 4362526773) (lf 102259413696566) (lf 4362526773) (lf 4362526773)) (node (lf 15101321423) (lf 891795197846405142) (lf 15101321423) (lf 15101321423)) (lf 3391851)) (node (node (lf 990879889489084556) (lf 981870487385358364) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 7527136375461634375738) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227)) (lf 1138808)) (node (node (lf 1384489) (lf 94564711317548) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8265123235300205346880) (lf 1679437) (lf 1679437)) (node (lf 13651140117477859147826) (lf 7969876227838769135638) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 9060679780)))) (node (node (node (node (lf 1138821) (lf 11274731560) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957412) (lf 864785693166534700) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886822541) (lf 112155958018120) (lf 130305886822541) (lf 130305886822541)) (node (lf 3187075) (lf 7969876233336327274528) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 14227767368) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 918833285130944564) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1008922871475208276) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 8560262138778398425162) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519248516) (lf 810733701544968220) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12752216234) (lf 5771952182) (lf 12752216234) (lf 12752216234)) (node (lf 123709622460577) (lf 5682272789415183171592) (lf 123709622460577) (lf 123709622460577)) (lf 3408249)) (node (node (lf 1318945) (lf 864783492264230952) (lf 1318945) (lf 1318945)) (node (lf 13826056326) (lf 918836585276473402) (lf 13826056326) (lf 13826056326)) (node (lf 15906480301) (lf 7969759128750899150860) (lf 15906480301) (lf 15906480301)) (lf 864790088797028363))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 8043735273822407524396) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 119852807929928) (lf 14966989007) (lf 14966989007)) (node (lf 3293453) (lf 8781442903887011250214) (lf 3293453) (lf 3293453))) (node (node (lf 1695903) (lf 123159530176596) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 8265096207105371308084) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 1008926171352268890) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 120409073901723) (lf 7822257242551085383708) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 116554944118838) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208364209916567371846) (lf 7674593206973476683784) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 10470121500)) (node (node (lf 2885984291) (lf 8634085125178692206632) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 105558888218688) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913489) (lf 8191075026037589147668) (lf 62129856913489) (lf 62129856913489)) (lf 6711476231))) (node (node (node (lf 319495) (lf 12080578612) (lf 319495) (lf 319495)) (node (lf 11068316686594672508964) (lf 864790088797044788) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 123709085573325) (lf 1080987063388209224) (lf 123709085573325) (lf 123709085573325)) (node (lf 3490077) (lf 8560172049193664806954) (lf 3490077) (lf 3490077))) (node (node (lf 10805715081) (lf 131956428636256) (lf 10805715081) (lf 10805715081)) (node (lf 93091568025196665124454420) (lf 8634085131775761973300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305037) (lf 128650914381924) (lf 15101305037) (lf 15101305037)) (lf 3440993)) (node (node (lf 10478020867438799912972) (lf 918820090991411228) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12953567392) (lf 123152148201526) (lf 12953567392) (lf 12953567392)) (node (lf 66527500738633) (lf 7674728314962298044424) (lf 66527500738633) (lf 66527500738633)) (lf 1106006)) (node (node (lf 99517145063557) (lf 810742497637990444) (lf 99517145063557) (lf 99517145063557)) (node (lf 120410282221763) (lf 8043735284817523802176) (lf 120410282221763) (lf 120410282221763)) (node (lf 1085498367919587504) (lf 6051225692985136201750) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1053958870366240852))) (node (node (node (lf 352267) (lf 112162668904506) (lf 352267) (lf 352267)) (node (lf 1062946280693858444) (lf 8264979113515059462196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486623812) (lf 1008918474770874444) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326257) (lf 7674737355146901635140) (lf 3326257) (lf 3326257))) (node (node (lf 29139004465157) (lf 7527046286976412385308) (lf 29139004465157) (lf 29139004465157)) (node (lf 8120705079) (lf 1008908577555300406) (lf 8120705079) (lf 8120705079)) (node (lf 1008928926708908190) (lf 972868787232243750) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539307)) (node (node (lf 2214846491) (lf 1080949679992897564) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150469) (lf 8265006138411358617658) (lf 55530505150469) (lf 55530505150469)) (node (lf 13355992209000575352874) (lf 8781695088973470040072) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 954848892238331932)) (node (node (lf 26940786663433) (lf 7084387488397454164012) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 981890279936835648) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 7674755344256643710998) (lf 958517) (lf 958517)) (lf 1080992562758418538)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (node (lf 1044931881915941000) (lf 864785694508711980) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 112157031759944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3318163) (lf 8560262115688654241824) (lf 3318163) (lf 3318163))) (node (node (lf 81605370723245044590002182) (lf 819272) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 1008905279020531764) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882121) (lf 116556286427220) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178821) (lf 8560289168072744091736) (lf 3178821) (lf 3178821))) (node (node (lf 86871553228934) (lf 810733702887145500) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362575931) (lf 6845694006) (lf 4362575931) (lf 4362575931)) (node (lf 1013431976446263456) (lf 7674521149379438624776) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506553)) (node (node (lf 106113677910173) (lf 8633941009990616088616) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 954865383637680186) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 7674728317161321299980) (lf 62129856929839) (lf 62129856929839)) (lf 98964099989515))) (node (node (node (lf 9463472261) (lf 102266661453876) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 954857687056285740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 128649974693960) (lf 16040714443) (lf 16040714443)) (node (lf 3293455) (lf 7969876236634862157862) (lf 3293455) (lf 3293455))) (node (node (lf 2214731789) (lf 14228062292) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607913) (lf 8855392017465150701620) (lf 132504104607913) (lf 132504104607913)) (node (lf 12765696388194831515674) (lf 119854821310554) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3539285)) (node (node (lf 8043618172539944263818) (lf 8633913981795782049820) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 123151745466422) (lf 12953575583) (lf 12953575583)) (node (lf 62129454243941) (lf 8781397851398063046664) (lf 62129454243941) (lf 62129454243941)) (lf 12080701492)) (node (node (lf 11476983971) (lf 92367030632488) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 105559961960512) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792661942320) (lf 7969786154746709934100) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9060679752))) (node (node (node (lf 1368199) (lf 13690830902) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 98961818304564) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085556881) (lf 131948912345160) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227941) (lf 7969849220534656024624) (lf 3227941) (lf 3227941))) (node (node (lf 14027071633) (lf 983140) (lf 14027071633) (lf 14027071633)) (node (lf 12148048020) (lf 1053941275965554740) (lf 12148048020) (lf 12148048020)) (node (lf 14832738461) (lf 1080992561483350122) (lf 14832738461) (lf 14832738461)) (lf 3391845)) (node (node (lf 86322065875085) (lf 1008892084880998428) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644342851) (lf 128649974808630) (lf 6644342851) (lf 6644342851)) (node (lf 66528037642281) (lf 7674737322161552801800) (lf 66528037642281) (lf 66528037642281)) (lf 1106020)) (node (node (lf 810742502000967812) (lf 810742498980167724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206509461699) (lf 8634031095177303195712) (lf 129206509461699) (lf 129206509461699)) (node (lf 958563) (lf 7231871356900223533078) (lf 958563) (lf 958563)) (lf 1053962168901124186))) (node (node (node (lf 1663115) (lf 12885491776) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 8855274923874838855732) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1080976068271980620) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473717) (lf 7969930296323065118788) (lf 3473717) (lf 3473717))) (node (node (lf 99516339626131) (lf 8633850931400998748188) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120606761) (lf 918839882200645686) (lf 8120606761) (lf 8120606761)) (node (lf 53332689952801) (lf 972891876976427088) (lf 53332689952801) (lf 53332689952801)) (lf 3408241)) (node (node (lf 6375596059) (lf 1053928082765594652) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 864793391090106426) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900137643) (lf 7231799293808627335180) (lf 130307900137643) (lf 130307900137643)) (lf 85771235917852)) (node (node (lf 26940786647049) (lf 8264979109117012951084) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920055308) (lf 8855446067257749012544) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1007707) (lf 7674593216869081333786) (lf 1007707) (lf 1007707)) (lf 94568469331996)))) (node (node (node (node (lf 1335435) (lf 128654135607336) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 981879282807144492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 116554004594760) (lf 5436465227) (lf 5436465227)) (node (lf 3514795) (lf 7969876235535350530084) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 983112) (lf 1433745) (lf 1433745)) (node (lf 97318524526761) (lf 1080962874132201524) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769417) (lf 1008926169741606998) (lf 66526963769417) (lf 66526963769417)) (lf 3457353)) (node (node (lf 1269787) (lf 918820090991263772) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 981896874993221686) (lf 4362575925) (lf 4362575925)) (node (lf 7181492323) (lf 7969714090555602108424) (lf 7181492323) (lf 7181492323)) (lf 3391869)) (node (node (lf 123708011454609) (lf 92365822427176) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453641) (lf 102261427306554) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090831) (lf 8560262104693537964044) (lf 132507192090831) (lf 132507192090831)) (lf 9328967734))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350187) (lf 981879283478380588) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 119853479051336) (lf 1712209) (lf 1712209)) (node (lf 3277077) (lf 7969885243834116915238) (lf 3277077) (lf 3277077))) (node (node (lf 3288473609) (lf 15704342614) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 98962758090804) (lf 3691421747) (lf 3691421747)) (node (lf 122060556427418) (lf 1053965465221365856) (lf 122060556427418) (lf 122060556427418)) (lf 3391835)) (node (node (lf 18143888236557) (lf 7822284264148849655836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8053768246) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 8781415865796572561416) (lf 66528037642343) (lf 66528037642343)) (lf 12483354682)) (node (node (lf 55528894308389) (lf 6862999537914772619308) (lf 55528894308389) (lf 55528894308389)) (node (lf 50033081294923) (lf 7822338327135587500096) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107185) (lf 8560172037099036901396) (lf 132507192107185) (lf 132507192107185)) (lf 1008918476045942860))) (node (node (node (lf 79791760605864921497911300) (lf 15033172022) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 98962892046388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 8053899336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244331) (lf 7674737344151785357360) (lf 3244331) (lf 3244331))) (node (node (lf 1812111379) (lf 16107110512) (lf 1812111379) (lf 1812111379)) (node (lf 4228309031) (lf 98964100399156) (lf 4228309031) (lf 4228309031)) (node (lf 12913153249393488019486) (lf 720652914447876108) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3539301)) (node (node (lf 121506840682645) (lf 1080949679992668188) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 8053899318) (lf 13624729795) (lf 13624729795)) (node (lf 16108036264) (lf 7674755336560062316552) (lf 16108036264) (lf 16108036264)) (lf 16107233392)) (node (node (lf 783718705347707014) (lf 954857684640120876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8634004080183119200394) (lf 1008911876090413120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1007667) (lf 7969849206241004863510) (lf 1007667) (lf 1007667)) (lf 1080987065200279648))) (node (node (node (lf 80999653353768227677749252) (lf 119859653066816) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 864790090273521716) (lf 7449468967) (lf 7449468967)) (node (lf 120960574849172) (lf 981901273039814740) (lf 120960574849172) (lf 120960574849172)) (node (lf 3277113) (lf 8560262135479863541828) (lf 3277113) (lf 3277113))) (node (node (lf 117108525670533) (lf 6862999529118679597084) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487963) (lf 1008911876090232886) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401457250336) (lf 7231754255613330292744) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359091)) (node (node (lf 10805829783) (lf 8264952085320225423400) (lf 10805829783) (lf 10805829783)) (node (lf 954875284410613892) (lf 981886979388538938) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071986469458493610) (lf 7010456379322219577356) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 92362600939531)) (node (node (lf 7046766601) (lf 8855274919476792344620) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 1080969471202197568) (lf 114912724082829) (lf 114912724082829)) (node (lf 208915397509180) (lf 8560199061995336056858) (lf 208915397509180) (lf 208915397509180)) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p23918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c2183c5f9060d12de2fb84b6896717dc259430b8bf20c2a184c5f9061111be2f6846e8de33a944a546d986423a72295c5eb0a5514962f585248a4f17ac29346d38e261c0a35dc7130d751a8638986d88d2b1c84350464b8e42192a32bc70b0cad18f6385863c8c1b1c6430646938d2a1a4a346c6950d1919ee34a867a8cd31a5433446518d2a1942368c6d30da11b1636986c48d6b1b4c35a46a78da61a9a327c6d30c9d1bae37e86ea8dc71bf437146a58dfa1a9234fc6fd0d3d1b6e37e86da8c2b1cac30a46e58e561b92370c72b0dc11a3e34786f48d971a3c36546ab8d1e1aaa364c6c90de51a0636486808d8f1bc4363467f8de219fa2ffc7290bfd1c2639385fe8e0f1c942ff45e78e12179a382c7070bcd1bfe38285e68c2b1bfc2f3400b8c2a002a306c60d00151a1605e804b0d093b96146859d066608e20d8c04f03611c6e070804d0e35077e02b81de8cc317dc3304ee380ea3b8a760c0751dc93ad602c8ec087bb01dc1ee409580e20252048c07101210f7e03b83de87c701dc1f141e580ae07920f0c05703c1078e02b81e2847301d411c423180ea08c2119c075046508d603a8234871f01d475a423780ea08da08ec0550239023e038808e811b01c4046409380e2024a08dc0550235046602a8118826b01cc09a413380e604ca09cc07302710e3602c838c871301641c7435f86be0e2257fc05715fd05fe0ae817e8d0b1a1402d4f0b80aa3c2a790c5870c05199e37e866682ff0324038808f011a3aac0d1411780aa05fc08b4f1f8b1e09a278ec03b1d910e4601381d683df01641c841db83de076a78dc59d0c1500060b982e300011c0603981890cb9019601d80648d3306cc0e9465d81b210bc05946138016184c31646198c32020a31fc6f10c7d188e34c8622836309e40d8464380ea0a0c05943e180ee0f82159c2b30165025e04b864302290f9603b83e48ca7033413746138e16184a322c3051d6d18ce39087010bcd076e05f8000800f02f40f782730003012c00086c90cba076c00380030ca5000602586290c8a0002308c00b012e18cc30846198c32025a342c6550329198623584dd0965087e037821e8c631c84342462f8cc21b24317425f80e2032c12f86308c1f183c3554809916603cc4044f19831e0d3a0efc28503bd187e30f86b48d7f1c8435f47118e261c4231bc637012d1abe39086ae9e2f06741a84f158d060d4a782c037018e018a341c0c91e091886310868280cf00ec0334f13886202ca788c03900cd185e06386168cab1954312c70b0c4919ae3958682853719ac14d4eb78bce17fc75b86fe9e13149c391c5e71e121b5232cced30a4d18e639185fe8c630104046462b833a0d4a30cc6310e3218aa30bc071006e0232307c0970c3218e2002c6590cba183c30b86230d3a001231ac635012d0016002805e822700e4764400180b600040894f0f80ee3c3621580b29e0f030c1a28f068c87190c38586348cdb185c3364005800a0e1a782c07102ba3c12320c7190c811c6e0b981128d331c6434c46338e3618ca09bc073026d3c2e07181168ca7044c02d86410e32188a31dc19501ea194c38d863a9e131cac37f4ecf80ee3b3a373c6170cb9076639086e683a3074400981d8827701cc09d41b18362076a09dc0e702753c1e14c866b812e19ac38c86309e0b00fc046406780a6019a37dc057052206cc0f0461d8c3a1bea781c07302753b7e24f84490aaa3b7a30fc61f0e2d3c06043841a9dff048c0a44ed18be617a430d870e8ce71c84339471f81ae069a310c6210e3b1c742ff44ff8bfe13fc768871e9dfb13f477dc6cd0c37186c38f85fe9df313f42f684670d9e1ac42384ed18e421b3233ac5ff1da219d2381c7030bcd3bde22c85d09deb1934358c7130d613bce36286d30d153bc635686bd8e561af2777c6bd0e561c32776c19d0a313bae2f386c10e261c0a35cc72b0d713ba638986749dcf0ae415380b29dcb0a341184ee3851608ca770c58709920f4c2084edf8be613ec232c7110e261b3a22ec45d0142119276ec311062a3b1e03a81b5051a08ca63cc333062131de1af8ec6886701dc219835f07c931ce6398c770a6e152463c4c7798fa14e463b4c7398ea31cc29f8c709db73b6c6b1839d1ab13b6e1d98d670742355a76cc0a1015e068a1d9c3b30736357276bc0a7015600a276ac5eb0a563b4e2ff86d91da31c4c391438980b210cc1c44ecf886a0f92766c4cf082d3b2e0c184ee9d93033c031c05300c506ae267841a834b06ac04e81a481a3163c301406580a6034410380649d8f01dc21983dc9d8b143430145038306068c28186029d8701dc1ae8ec2871701641ad838a9d870fe421583dc9d8310b41c44ebf89ae180a75ec5f707863aee2588eb98bfe1af475bc72b0e393ad60db82309d6717dc1e1856e9d631c3c36bc7210dad3abe1278ead8bfe199c37e87249d57163c754c4cf0c053a9e2fb83c3096d3a9619183291429252e4a5832111f13a8e14b85b89d4317e4161832d062e0c1a57fc1b70516079257dc5f709ba11ac25849939326125424b8bb293272ebc24f8bde93232644587849f166d264624a84971625262e4c882ef05f226264c58495131126464c882f115f6125457f4991932212544c94e9f97ca2fe42498bbc9d3b0a5c12745f38bd217ca74dc443089231ba1ddc3830775) (q (ReplayFast.packedGroup 6 0x186c38782f10be61da429a879f031e140421f84450ef60adc2ea479f8ed20d4c15b877b0a921dda3b8c6010ede13c403b80710ee61364234846f06c6105421f84fb0c4313743b8413f8e7a04fc39a831b0bd217e43ac861b0e1e18843cf875d092a1f223cfc735027e18842f4831b0bf21d6430d870f0bfe1a341618fe30f3e0c24091875d093e1eaa3aec75d0be51e7e7f1879f02461d423cfcfe30ea20cac7e68735027e188418d85e90bf21c7435e80a500ee01c403a801f00e619842c081e50b0e35f403e87ba8ebb152429c87ea8c4317a43ac82c309e218847f1875d063617e438e86e50586029c051821d0a3a3ef42b5832b0b261e76277860a8c430c6c2fc85ff0cd201dc03987cf043a3ef4675832b02461f2c6c887b904a30d3403e829504a104fe39a849b0bf20c6c2f4813f0f3a186c38785f30a721e7a09fcfcd093617e4278831b0bd2028c04c807100ea1fa409f87e30afe1f9430d870f0be614fc3f0413f863617e4310813e8fd3126c278831b0bd217e47e680a3013201c403a85ff0c361a34387813f0be6152429c87e90fd71fac2bfc5850afd04fe161813d063608747de830b05c235d409f81a31ba93fee18d85e91ff317e43844ff7898a3fa27f6c58b1fd93fd61be84189fe71b6c33b4fd980e201d41588fd89fcf01c40398fe69aff03ac0b44d7d9ae635f41728d7e9fe317fc328814c8f7b1db409187bc9fdf08746754fed80ee01c422a84169fd714742934fe980ee01cc27184c08faf1f5c3bc4fe789a206740b34fe588d211c27f1c07700e6131c2614fe18a3a08741e1856c8d6f19ec35b405b8056016a7efc4db09653f76383861d0b6533ae2fc807500e60c2c67586209fb716242c04fd98b1a09aa7ebc6eb0d113f563838fd38db614927dec5f906363ef2314c62905f516de383861d0b6d1f5e09187d68aff01dc03a857e8d0317e47de46298d0218a2032c06506a53f4634683089f9f118c20b4fcd803a028c08c4fcb8c3e11c27e4c0a70132118a7b5cf6b0c713e367c6846e9f8f16742e84fc58bd217cc3878fc38dae186c2ed852683c30a2c0db81e09f83080434c4fbf850a06cc10081e0934b010c048499b935226941b4899a9f7b087431e4fbb95f6125426e86bf0d9a13f267ec0e1012d030e05c80c319f939f627984de9c2339f427984f91c2139f673e84f71c1d3ee60c080b2830703540c180b2887710ec1c44e2d8506095c6a3c1b5046134d669a8d4703e238b269ac1fd03da07ec69a4fb78a9e152462e4fb58a7e150c29c8c569d33150c74c8e470a5a3a2a7d9c51d070d3eae7d580b31f6301cc18a4faf8c3a1c52347c3b50756379a331c68f0cc53eb6022810a9f5701d414680b2812f013404b421f835e091410f40e7830a039c08c4fa9830e0c34146833c9f4f135c045816a8cbb0d4c32e85189df3123477c4ddb85c2376a7d2c51b0a4d3e8e233848d08e13c2628d8f089f4315442f94f9f899a180a7cec4cd08f5043e07281328213043c00881089f37192c3664f998b0a180a7cbc5251f2b1a843744f9383760b421c0c04706f50de61bc801507013e4614b84490a961c1c30e85b89f1f03340484f8d8d6a1c227c5c4c708f93e260dd82d69f0f1abc36b85250bc211ba2b7c71d0dca15ba7c2c2b70b9d3ab675682529f071c1c7c0c6eb0ad93dfe11483149efb136c25f4f7b833a0d3a7bcc4c907a612f27bbc4cb1ee13dd636684fa9ee70d8c23d4f71825a12fa7b7cf3b08d23db63608f6b8d6211c27b4c2b706a50ace32885fe85470a8c1594f6788b614527b2c5a501653d8e079814c9ec3063c0a54f5f85620d4a7aec2b106a13d6e33586489eb31c74160866b06153d5e35286c29eab0ac42e84f5385820c2a7a8c1b504653d3e08082d69e9b15b47a5c5f31e931c443744f4785520d327a2c60706213d0e1918f418326052a78cc4dd0cc21afc3668f1909f93cfe28e856c9e7b16243014f3b88d212da79cc071019202ca6c8c4c90985188e1f083e506ba06aa060c0c1016a02fc6c8405f870a188c02f4f3789a205aa01bc037011d3cd614485c3086216aa799c58f08313cc6072817d02a204ca797c2d303a13cb625e81369e570aec05884609e5313543014411899e10420f7c43b03dd3c9e2c385808aff16742bf4f2589a6180a198c33101651976143818d0cb93c8e2c58ebe9db70b440874ea58b16180a31ec621060d18b621c838880ff01fc07a863d0c59196e32d81b09d3f0b041834e9d8b8a180a4c9c0cd02c2102c047463f804e0dea005c63f0015252e0c58f0a8e571a4c2ff465b8cb619fc17d472980461c9e16981d68e371af425846418c821c6a392c35b06f51c86066840901211c662c4826a8e27035c0d1465f8082099420780908caf099430141c5838a195c32f470b81ae117a381c3f10dfb1a9c384403b8076018a0bfc03f02fd0e4600a83908c3301ac30c40398072018a002c05100091bd629a8eda8ae3264c74f400782e2001a1d9c3b50765017e025805e80b7012c02d40618096018202ec04b00b915be2fa856e8adb17d42b8456b8bea15b2294c5f50ad512d62fb84b4896317dc25843878bd614a2041c06b01050e16028838680ff01ac03f41dd80a20e12027c04f03b904560268114810301ac04046f3888a0fc2167c5ef059d11d62f6847488e717b423944718bda) (ReplayFast.packedGroup 6 0x30e26b87d2817f02fc06149938a6e3e921c7c03f13250a2e145838e9c97394472583991a753fb602081d69fd30a3c3054fd187be3f361ae847e9f83039408240038a5a000a7dac5e1096d3e5e3008f709df7027c0508233004e0f7a21cc233051a0c421c5c43907153b8e22284fa9d670c94717c1c104a537760ce875c9bab008c00881d49ba303340494005886e0a3c2bc85aa8007000c0024dcf8a9214fc5cf4db986da3eca45ac4cd08f9229e453836d116915662a585589b43152c2a08555199536561cf87ee8deb1f6c37a4d8190ee0bd441d43b38fb6359c1d98d6c8fc72a6461280f312b11f6e3f187da8aaf156462c8557133915662ac8555136926661b6836b133135f629b854b0a92317a063cc591f6a314a01bc0c7006d35ee0da81d29aef126c7e241b7836e3b8a6bac58707a215ea6b9c4d10fbd35966b28bd109222fe26b2c48d092a2f6a0d9c1b303c9184603680e102e61842685c31f1a130afc75b4cfd89ae05aa3f5c0550fd60e641cf8de499d7134c23f4c7187263592458c46908dd201636685008c273bec280450b8a16180a1acc3590c251fbe3f783ab07623a1a3f7ce6f076e39ca3f5c05500a6344c3f4c3931a2d1f5e1ce87d68c3f3ebc2d9460f8c1e11321d6c61f0be50e861d083ad1a950ee63f48e71077239ca3f4c3af07623a2a3f2c399074a0e8c73f47e387460e7c1d28e928fc335741ca8d548fbf163430147dd9abe0fb468247db8fb60ed41db8e8a8fb73a141dc8e868fb3185438647d7872e353a3eac3d30af51f4e2c7808b08350026055801b00111f3e0b98cfc80bf070429540098b1616141ef40038012000c02f47cd8a3614923e5c4c90c051f2602c87c9073e0eac6dc47c980b2014c68583931a111f1600d800d06f91f0e3a984490ebd1f06233846e8f7f02ac04d84630b16117a1aac4cb025a0592027c33306a10016002804e83bb0d541ca81dc8f7b202c3ff82f50ff11eee05780a103511ee61a081fd05391ed602681790c6d1eb60cf84570a291eae0b38f3701ca3c0a3d1c7070dd614a23cfc6eb0d851dee423880501e622c23bcc72d0e9603cc39b4777904e01f43fd477590c614e443047738e1e1b5c29247718a3a147c638476f86d61db628e85248ebb134428a475586d2153c292475186d63e1a3a6c6010e93059c0b2803f01211d061e984188e7b14ec28d852507e21cd635386dc8e5f147437ecf970a51111e37e86f2883f165428f852886ff163c045826a84a303ac16b421b80e201d415481cd04cd04fe2b48e2e804300843a04121899e3c82010c0210ecd025e28d85eb1d6d01a60348d7b07d235da034c3eb07da3792010c73d0e6a04fc7e6874900421cbc7f185e90ea20b0c18d85f900e2003c03981230bfe33ac34680970612091419582df05c20d346e88fc11b9d008639a813f1f9a1d24128875500420874161831b0bd201c400e800f00ea3ef467582e11aea050c0838da080431cd409f874904a21d5401087dd00d23c843df40698bf21f3418d85e90fba1f6c38486a700fa0db43a683f70b0a1f7c22187ac80431cd409f8fcd0e9209443aa831b0bd217e4038807300421f3c3b687b900fa17fc346809702463fa43e540218e6a04fc7e6874904a21d5418d85e90bf201c4039802100d21f0c03e85ff0d1a025c7f487d680d317a47f687ef0c361c3c03485f30a921f8a034c49d0f69008639a813f0e9209443aa831b0bd217e43b6874d0b0a186c38780210f8a1f042a485f3093a1e8a010c5e9063617e42ff868d0042003c3b6837f1f9a01c4039807d012e048c7f48068812f0b0c6b982e1061101a603e831b0bd217e430d870f0e121a9c03b80751f9a01c403480730fb21f541b6875d1b1635dc1fb8d951b02124410d80e1083e111c09080968edb01dc0388021001e1dca3aac07700e2008400787750ede1d543b687710ef21dce2c38ff48ee30b0c18d85e90bf23fa43b984691d6e14743bb475585860c6c2f485f90e3a1b943aa8779043a3ef41958fe90ee611a475e8eb30ed7136c3acc5930c151d5618d85e90bf218e435087090d6a1ddc1b682eb0ed6180c2c2877b0a923b5429281bb0bc20b5c075847284a30b0c7e68735027e1d242f4807700ea1d5426284cf0ee2087412887730eda0f0c3ac8ddc84a30b0c2f4821d063617e47de85ff19d60cac33482510f791dc639a813f1f9a1d243aa84cf098a18043b8807700ea16043bc477185860c6c2f485f900e201cc3a687c30fae01f46b985ff05c23f423b4c36d0a491d56300807700ea1dd43aa84c90fa6048c3b485810fb91da6161831b1fdd1d563ba82c30bd23f3403880750f7e01f43aa87dd043a35d43acc2e11f791d56300874d80ee01d42c047499fce1d5239cc36d0c431c140b1c6b508dd04fe39a813f0e7a058c397807100e613540b4810105d61ce20b1c62102c61d3424d818f1ff61ad436884fd09b61d2220bc4d7082d1d2603b807100e61d240b484c101d61da23a4c4d709961d243a884690eb20db42374163863617a42fc807100e6059c0b184cb01d61c243a686b509361da623884690ea1188639e876f09363fec36887710c42063c18d85e90bf20d4c3bb861b0e1e0bc42f987690a920adc3bd4621893601dc03984fd09b6130431087728ee31dbc24d8ffb0da21ad418d85e90bf218043b884c90eda))) (q (ReplayFast.packedGroup 6 0x245c48789110a923d2c20f4649a0060ccc1de821920b2412c5719043202e407c563849b0bee2b8230cc2b3029d148e28d85371fa911be0ec86f70b65088628f8f8282db11a4684410d83460d4a01ac7cb077a41cc01a8451086e180c26785d1055a08640b685ef021a088418f8ff105ea2d6a0b6d04b02da3ff44708901150a3e040a08ff08767068428a42f38dea0eca151c4691e763bc423742818a3a3e5429242259f0e1c3a06dc04906f900d63e5807707ca006c01a80db05020a8a086c10d1b5508862f787bd0bde088428e8ff10ada0c9c376894312821b1457d4221932a0ba458040db8f9600d4839852304b641dc0d2825b07ca005411281d50036088403b80db01660a0619d831081b7116406d820b0ba905b6825816d05e60a045408a8d1f7629fa291d07104dd13ce2f783271fe2403a219c2e7167d0bce486907915050a0683c890b122e3eec484416d958e2b3c5718fbb1581043617982f5137100d63e583e5004a0d74839843304320ef411d811f061a04d40b6817d0ef6096412b82ad20ee251483d85ef04320f9c1408035204226a201ac2810bde009400a810d0432186418f8ff1006a26b417b8cc0806b0c7c01a85231cf100d6279831f0a6a170401a896712e23cec77785f28c334104279896b20590a060128015021a192481b403581e613cc0c98f9b1dea35c46d48daf1b66369c6d180bb006a014421282810c311926814860b0b8225a432488e50a4713cc29148e596a2331417889ae8c9325dc47282f1124d148e07981931dea40546d18db10a4619224b4cc09160a0bc44cb4945877a412c4c18f8111c341e448b88e105e223f2404cbd71fe22f4a3decbf1203625123bdc7cb07ca009409a817d023e41cc83887bd101217bc83b83e5004a0054086835d04320ef4601831f1fe21dec21f9039191e32ac6608c4912d23cec234849d01e63db2647c31f205e40aa3bdc4a90ef6324464789651b59324664882f5198132462798dac980741dc1f28025002a043483d857092d717bc19380f31fe23dbc5f44571895215c443d87ff20262202404c7bd07ca009409a817d061a41cc83b83e5004a0054086835d086641ec2548809180625ac64890111b5925ae7088da512d5300e5eb8c0317c51ef61f28025026a05f408f9073077a1ef483a507b87f6180a83cc3231fe22b145658ad920f22afa3dec2190f7941e60c98fba8f7b412c08f87bd1f01407e810901e8f7b211c7f883230f793e067c08a7ca0eb41dc1f28025002a04341ae83bd156a2b1c5678f3b0d821c4483a507788aa188a83ac60307f6175427985350be62b8a324c6490d7a3cec17a8cb69f032a045428f3b0a3a3e043615073844a0ac430183fb0ba23b9480250718806180a837c4370ba12e7e7f8856f174216545cf4ff58bde3fd2836c49b08e925e64bc82f1149941ae321834ca0d30c647a95067855e09ba395c31f0e560d1a7cacf950ad914be1c1852e9b871b4c374856c8c7b24dc2fc82c10c79300e4a48c030ae22ee407983831b852b865708ad70c3615248135065857e1b4a831c327063e2534830c2eb1235417e17a8bd2924b17bc7f8905b2082249424d85f50bde41760798f6aa0b730045adc2e716b5416682a905785ea13e282acc0920a70b9c5b04925928e0bbc492505192920bbc4934f4d950a2a34545851d0a923d32827c2ef14b940de81b8bd69eb317bc7ac8b94a09b1b4c374504b8bd217b455c504982fa02ca823cc9305ea2f42820d041064e0c7c4a2504585ea2fd2821cacb121a2b3c54185eb0a3a0c8c7c15041a082330417a8bf0a08317bc7f8493386320c9c4994cbf912a123c45d496b92d632fc6268ca301e60dac2478dbca07f1a341854f838bea3e0a81ec1930c2540ee7f8903985ea325a81bc2f5193540d618c8327126d40ce48a831d14ed3fbe2ff87070d1a1bac7f749a99fe226a417b8c96a0633e54293502f8932126c62c502d929a0bdc471502b9f3639e2814c327063e252241ac2f11069409e38785f2a04b0bac17b880ea0472a14191890ea0434084193831f127d4086483832314f9407e5588ab5203b17ac7f8501b864e3fc280cc54b0edd405e489832315113bd607990151dea11d280ac1930291404e0798daca02330a42498c849f3703cc7cd500f980240361758b00a01712642468baea013245c803c2ef11f94016158834c9f37064c2808f9b0291400e002860a9b4b03cc0c98da50682369a800cc9b05d62cca7ffc499091a22427feca8915c6372e1778a6092cb22dc24a88aa924325941758920925f0c64193892e9b8b2ac44838a6b156a3bfc2f5851d063a3e0a6d6cdad1b8a13dc6e54ffb909e20e641c82ef10693fd618c8f589fe317d428e8f829eb317e47ac4e7985ea25c2708c2f512ed38362f6832701e63fc26d5cc0909f30bac58244f3891636ac27984f91c2211b46d74dab9b5639e427a8e0c9fdf15b42f1851d061629c27dbca71063a243a77fc5f90bea29d273ec61b0e1e0bbc3ba85f293072b8c4c182f114c115be2fa856e9b8f29d418e89129b5711b46e384f51b551ee624d884e8f5713443d5400183e20002394c0e30e511cf613a87b888430da439e41db884239f2069c27303b500e606980389b2b10fc6ca47e5863a3bfa3ebc3a50fad0ee63f283b88e8313243a04e518a723eda3e9c4c71ee1) (q (ReplayFast.packedGroup 6 0xbac814902b1269274e7ac83bd20721a8e55589d315ae2b6c1b6807d0a360fd435186a10a4a14ec54e503985fa0ef403d81af155a404c56c503787ea1cd43b6407b937a0ca47cd807b0d1526f64de82ef138140d602080949ec717d42f483270e121a9c2ff8669206a01f41f9843f20be07043d18dad04aa164c7b1503585ea2efa7b1c535052a174a7a9c36d0bda1c2431c8ff10d4e1a841fa82451b71177e2f681c106da3d4c1fa82cf0d4a177c38346a9864e0fd435486511ec640b608f84bea02717b480950298bda40a2815c5ed038236b416785e50be211c2814c9e713ba404e1b681c4a0130bbc4de41c58a3a17d438486390f461a9c350859307e2405c292407b8bda01ec7f841af86520c8c4e0407b86da14742fa85ed0e1218e43d186a70d4209ec1fa8db90a4a01f403d81af043e15440e24fef8d4236e2756c07d1d593bd68238aae9b8f010404746938d263d6453a8ab91b6336cc5ed4a7594ea24ba5f8cff3059d1a4e7ac869320b23ff2349cf7717e23d643498db1129a41844804db19eee2fc4349900905ea36c25f8c4c50c051a4e77a8f591b8e0ef47f7902317e21a4c5fc4bf18bea17b419387090d6a03cc5f8888320262bda811ca8d15062a1453d8a8709360db429c8225844a17ca7f7cf59077a3fbc17a869320430b9c5a94fef864617d42f690211fde126c30d82ef0e1e406e52e8a5f200714e42f94bf18bea17b480d8a8317e2400c5e2501b86460bd47f7c5f50bda2b2c7f78aa68d2717d42f6869318022f2c546900386da0c9c38487070d4e1b6c80146938bea17b41918193204217fc07986930ca240540a7811f00f20c4c135832b203540862fa85ed15b22ab47f7c7090e0e0db435386db07ea3fbc7d9501f8a9e29e280dc295068d405e21f85350b99404e1b6906ca0231ad423a500f85d614e458150039b720fd47f7c1bb00f209b27e6c43f0a213eee82b85d89f6f2f2c7dac2e7164d2bde1758af69f3729ec1778a529f2b0c7c1104f8185ea24f27bac42b20dd3dbe09884be9deb3d6477a4f6d888210827acc603097231e27a6c42b07bd3bd610c8dc71eee0ef4140906305023bd480e8f4d20a93d4e33c867b0d6a17fc2ee84729e9b407482b4ef585022d6c2f78ef48503407c6ea8f4d172a408c4c18f3f0a721ba414086a106461db41b68a7a9e9b17b47a5901d0bb13d2e56b822115a93bd61108ccb05ea2fea779c491093a30da73ccb5b0bea17bc73c8be1128e119c82e4e799de603cc73c4ef38bea17bc17a8ca71de3119c7b54eef85ea333a775c36d0f810a06482890f06da0a02708c5f50c35375656c86f5203a2b8a6e3c4c91ee200d26e2c2e705ea2cd26d9c2e7166936c6173892888070b9c5a54035806a1f2c301840304d609b41568dd5061e0cec6d7c135062936b62fa851d0cb11e8e2fa851d0f452d8e04e8b629b531c3c35f8afa9b4f156c2a189b09b4b10ac2884da3863a240a6b8c07708f611f41ae80f9005132d620f8f4912d132c617582f7131932ae2a4854f153d2d1e1778b46992b15242a7895e88370f94215841a992301dc01481051f99323e49a905a9807232c24f8896973f13f4232c4650be52e665f58afb17c52e56814901696c704d4050802507c92d6e49a8cce960f15242a58c6295fb0bac5ac4ae18bd217ac56c4acf85de2c524a2cbef180a2fe45f28b0908d22512563c19d0f552b0635f8f7494eb0bd41758af894e30bac57e4a5985ea2fa24d7c4670da515be00d856e932b0aa413740359d7e00d249ac2f5110524c655c892f94fa242e1778a548d17413c542463d85de29622fec10b02d117666e58a888baf009400a810a8adf02ac1f240358f9608641de80350ade175c2ec892f064e0c6449885fd0a3a24d22fec46906320c9c2fe85fb0ada1ba483289188bb317642eb85fd0bf608641de8dc51f6e11a428e856d0dda1bac3628f3b0c7a23fc17f86fe8c7b0ef42ec82190bae3edc28e856d0dda1b1479d86e90d6211a418e814508e60dac53345d994da0c7448545d7a06a371a2b7c7cb006a17644ca863d0d1608641de85ef1fe217d44d785d70ade16545cf812312d926be64a896f135e2e82345c5ef04320ef47f88cb50ade1654658463d8f9600d42ec899514e21a2c2f782190c7a0cac801468b84320ef453a81231ea61a2c3628f3b1eb129d62fb85ef172a2ea423480f31ed612445cc4a718f96176465d89b985d62d1a4d7c1231e763bcc7a949ad88e6265e35a86dc932b2654305828d0472009c1f280af08a23d5419e4995886e0a3c4ca45d9806a1f2c4cb45d7935a175c2ec856d0f3e12da4d6c71d1f061af47da49a99d723cea4cbc219077a37142f68eff0e3a1af44cb8ff11fde29c45628123121d265e53a8ac71226048c79d49958472009c1f2498392220c8c543496b85ea2faa4b4c53f0be5259e2aa85f2928b2bec15f851f1dd5250e1758b06924b2bec7788fa291cb0b9c5b148e181ae118a404c2ef14b51ef61778a628c930ccc8014035806a1f2c324477b864e0c7c4a646f5922e0c8c54646499d5208641de90030666192437a85ef0ef6408481d88088ef71bd42f786490bea400c1998219077a1dec193831f123625044a18947057e119c28e87050d8a2bec820477b8bde24942f08f828deb1924801833304320ef48259043203e1ee47a69079122a) (ReplayFast.packedGroup 6 0x69c279828082c71db40b186dc89e7133c752428180f6069c48983e107c602c40138025050208cc279451788d2119c65044f3886e182c19585f5077a145c27986010a2a144418a818f0916047c2fa85ed0d922a946d485351f2e174c151829506da1cac5e54517877a1dc427986010a220c54245811f0a2e2a145408ad714f5145e2f683210e12186c362870f1e762a1c56444f3815e36bc1f2c4d10c050a0603d83e1086e182c19583e3034e00940578913077a16343018f7509a20a541568135062a086414083e509e6407479f83270dd225344a088e30e2212447d044f38bda13cc7b143e58bea17b418f8ff11cf2122c28b872a83ab10dc1f041af835e239c1908900834f177c03d81d5006a1bd40d386f50bda0ef41f285931e46323c3d18571863e0c9c19288ea87cb0f94013876e834f162c2f680a1015e114421b85cd0a6a3afc0d381090ae23edc35490128bbf01ec0ea80350bbe1bd6199860b061e10dc2d2892107c9177e03d81d5128a147401a858b0bda15bc03b83bd0bbe0f94013835d14b2164c2d287a30a5208cc0d786e9061e1c4419d80b308b22b1437a890d0936260a562c4d71e01260e37a90031305296603d83e5004e075401a876f8b1615bc03b860b06720cec05982331d7e2d8c18a45df83aa00d42c583bd08a23afc2ef88e7120224347ff83210edd00d62c580350c0525162fa85ed077a2b2c56c8ac515aa297424d84690a3e2afc498c4dd15f61b0435d86d305ba12220eac07b077a0f841f180b1086e009c305833314b207542c68233062a047c2fa86c9128a36a424d8491147624c46344da9954a0bd480749a985d62c0a4a2c5f50bda25147cb831f13512a962fa85ed0d522a9438785f31456383456bc36d05452a962f686bf0c363cec18f8a0a8d9317b456b83250e121b1436441d580f60f8421b860b066629641f18027002a10ac1de8f750b9a36a429a85f50bda1aa40ea8aa51ffe32fa552c82910660c7c73e41d58bea17b430182ad09b20754552826d04323fc479f831f0dd22514388898b0be536a61998c8e954b056c12c831494b30f8c00a802707c202c42fa85ed077a408c52c82330ee20c8438486c5062a047c79d8aa51df62b1252cc43708560ef42c686031eea173426c82ad0a6a075452c851d1b521ba479f821904da056c18a4da98d4214941b68f9b155929665658ad9158a2afc24d8da90be51b2679d8a59196d1a76364869ca003122c5924f9798da24c45204f958a6a40ea7c0c36d16493d8e4a38f9512d900d626b8034922710ac4894e0d94821aa465b4517831e145a6d8c469164925c617589e2926b0db47c346a9864a1aa2498c3251df5249e19087089243009c119491388aa0f82487c135004608ca354c1c11b590716267892680f70ef40e286010b1a162c03d90291f2e0024199890f0d522484483490fa0022ad2354c9311b623d8c4ef82ef140d1a8e1b48a9080f707142c5858d0c020ef4814800906663e5c03d86a30d5241444bb46a9a0ae31ec66786a914911a8e351891280f707147cb860120520024199807b121e3834192858b077a24d44b88efb12c524d6192858b077a24d47c08efb8bea3d4a706c58d1c1a3e5c47d4e0d8b1a2aae17a9016921f180481480090666162c2c683bd0ee217d44878aad15b240e4546490f8bea243c7cd8f5306423e5c480490f9f2e243a3b8c9bd13ad00262c580090b1a01dc305830f086e169477d80b28b7f086479f407b8bea07142f6858b0b1a18041de807b01e60c9c38486390d6a3ba42df902d0ee23e0c10c84bf061e047c1998e0d1556091481582cf057e2c9a2dfc3270bda16fc7f88219061e0ccc809901a8b7f279c1758a4480f717d42f6858b0b1a16fc194807b1ea63fc455682191f363d2e199830e80f717b417e8f4b04320c3c199807b15b116fe2c689d70b1a26f4199860b0b7e0d32816c07d0bea40b47065011a0221b7281dc2b70ba509361b686e90dda1a843538db9049a0fd281cc3211ea540a609784bea037285c80bc2eb13b1404e17382f513d907163e581c49f6f0bd482d476f8bea17b430d86390e1e1a845438ad90f46164c3b785cc950f0bbc80d45df8bea06bc2f685df151a2a0c5428a870936186c7c6c70f2005177e2fa81af0bda186c3878f8d15b21e8c2c985de8edf14d43b78aa09f1b0bbc52d8a5d14be126c8014f59856e0d32778c49f15213bbe2f68ef1166d2f2605681a0964b17b47c645fd810e17f257cc2eb10c92a7615b85d093a7115428a49499dce0d4a493c4550a21177e2f683230c721a8455085df202e1dba48fc54f0edd177e19185ed15422b4c0c984990c2507160e285df1eb23714349caf905d62f6a2efcf59126207163498f771eb2177c0e2891f124e0b9c4a4491f877a3d647bb8a9d13a60c7c4b8901305ce247a54ec2f513a7251c475893d064a404a0e2c5ed1eee3d641de890511ce244c487890106da0c840e245df9eb21a4c4e98a9d0bbd2c861fa8735070d177e0798327077a2c845e48a130bbe2ff2590c0f3064e0ef47778b2105ce27a42efc07d0bbd2c861738b248d530db403e86a8953b1a4c4e98f59077a2a742fa83270bda1c243538b2120263eda590caab15ae01f41fa8367176a2b6e1738b1495af279c1738a0e95572c841738bc6953b17d407983270bda17fc384867b0d6a)))) (q (q (ReplayFast.packedGroup 6 0x12745574a59893e2eb24e7cb2d093a2c4a4d4cd81113d262e3b78ffa89ef01c403b8099014e3f3a115c467164906e67498e1709ee3a5a00cc019037208ac059496593163ffc4b2498b997e320464984971845260e248849d1861007e039801f087125de1758826915b22ac33088ac92d7014c02b821492c711142248a8e928b12545494941938a0c8453d49318a3e16542b5492182020b4a48bc84512271254420490b895211ea480c07300ea0c4a45dc495093e2242094c1290871225644a84971175238e520866114791dc6039807102d106a60d481668edf1dc43b7477b86660d3a3b8c33f07020b9c434476f8702222a20dc44508351ce62fb85f519751bf65a58b3f164e2d8426e8ebc8d1717dc2fa8bea88370f0c34544198836106237ac28304651bbe38e86bd1d4d1aee175885e8d1713745608afa8cc711142208c448c93066c1a8462f8bde18e43838ee90cce0b3c129856f80f235fa201c18f02c90fce2fb8db0843f111403e83f283ab0d741f140838d761b0203dc07b0a92155462a407b999a153c63040358c923d2a00dc1510269002601a80090ade100c03d884b0012087c03d801b010607522ccc5f71d722bea0eac3e1086e10ac0d385ef077a32ec60485f7063e1c7435e81d48107002410f83e1086e10ac00d81a700f6411403d800907c210dc21581a712d600241f084370856069c03d83bd01060c7c4434083834e17dc2f7871d05ea1af45cc401b801201ec00d86f520a9006e00486f50b31002601a84c7097e04bc0048035098e020c25f812f1ede1f4c752801a810700d426384bf025e002403d8ffd006a1f4c03d8b95043e131c3ef84c7097e047c82b8ccf18f625dc6048cc51492334c5b081c10106146c15f814b0c99166603d90568963125424f8c36848b11ac258414d864a07040a6407b806a01ec2b7824508071334489851503560f8c0138025002a0d742cc8c90848b09141de821f08062ab45698adf15b23db4550440380f6087c1f183e1086e182c1998245004e00d41de866309aa180c2c68439023e15c42f785f50c721c7435e868b0a3a100c1d984b715f617943178a3c8d1732dc6608afb194d198e2f783e307c2009405783bd026a1dec18a8219203a3e0c28f8cca8bc7178c167462f8382052a2b8c31f064a285a201d02117f10ece2018bee848b01ec01a83b3043e0f841f1842b086e009c1ae860b066615c42668515048a166623f81510fbe10e22b8c3e3002a009401383e10ade17d41de868b0a3a166426a8d710c06122c2c688490a72400c768870f0ae21b5c35f81d90a4e3cfc12189cb15f627222ccc0af0bd20ef409a84390b1a0c547ba8219055a3fc479f86e90e22262c4c14571939a0c84541443988720c521d9c07b006a0e040d583e1085610dc0d385e907660bac17b8827101e3e5435443b385d621821c0c2f505d6214a17ec54f093e149c13dceb10be5091605784cd0765087e01a81ab8b163c920a6c63902973ba435082cf0ee20e1a0a4c6ef0dda1944353814880f700d426384bf025e01ec004c0090c05052619488e281df131c1c0400986660022041c07d1e8101ee01a87d30e72131c7b784bf025e05340a481ab00f6202c44583bd098e1f4c25f812f02960f9c2b8811f05fa020c5218c510bde1aa429d8cc2810717bc2fa86390e121e8c80e86a10c9e09ec7a0901501d603bc23e847f09160d8c81e8fb30176070410f862f010501ee0d580350fa61ce42638f6f097e04bc0a681490ae217bc2fa807b12c623ec0e086390d423ecc1b4896080f700d426387d31ede12fc09781ab0a3a1ce40a68149077a01ec5e58a1700fa07045908369177901ee01a84c70fa63dbc25f812f003606ac28e8739029a05241de807b148631bc0e0807d16420da4628407b898e12fc08f807a835f0b9c4f641ab829a235a0a4c11f0bea0ef457089d7035e2b642cc81490297162c28e8455035614520a4c91715b22a3457085f515a618e43848dd503261a843278149029603ac122847f06c63eca2ccc917151a047c00d8aad15a601f4384864f1e8106ae0d080d5019217442ea81ab0b2614d41b186fc829b00d433180350fa61ce42cc85710bd2131c2fa814d0c721a8417a894711d607047d9876f1ee5053639c8599077a00d42fa84c7097e047c3e9857105ea05343b7838188f63e2c1ae83808edf17a431c87110916400c4d4414d8bd22f1c507870900fa193c353814c8b3300d43e98599200e24022ccc739006a1f4c26384bf025e3dbc17e85990cc7162c3954599835e17a408f85f50b5a0ef400d86390e121c44350864f0d4e242c4908f41202a1dbc07587a3203a11f423f8fd104f6122c1b1841d20063ecc2cc8663043d248653d88e31381006e1d983df004e006c00a8c908767028421583b29217273455388e380fa05361fa814d0ee30d8c075847e8edf2aa403e89ce8e73163401a872b898e180a03dc5f50bde0c7c384864f0c721a8480a80eb08fe0d8c46b82cd1f6500d601a807a8d2711ac51641a78b1a3d5203dc07b034e1a4c0d3807b1b891b2624a8930834f01ec55c8a7d121601ee0d380351ffa36ac03d8035034e3ff42f68b5b0d92334c5b08cbb0a3617dc2348d0a8d9300d40d38fba8bbf0afc39c4281838227a20eaccc519522bec65d41a7834e00d603d83330dea182c01a81d4834f) (q (ReplayFast.packedGroup 6 0xd9663c812d023e210424d83331e32210a005c2c5003231e4096811f027a06f400588c308ce044639c85eb022214745248faf19750446041832511c6070c4f640838c721c2483286c50cc22d2a005c7390bd62b0c56487970f262b8c53287b908ce1374330851d172a020c360836506e2044435886d300163e8a162c01918f204b408f81bd116e20fc55485eb058a100c20d8a34880714742f5840308370c9438486c51159100e51789df08d619840e1d0650d8106f600c812998f204940968ccc8033106c00c8ef5025206f417a841b00323bd40948809037b33146528ad316a6119c28e85f50bd6342a094cbf9141a2fd45ef8a830382359436c853917e5006620d8129037a070c00c43b381ea0b9e7918f9a83870bd424d8dcb0bea402419082ef1da2295c2a4846701ea2c94791836d1f3500660de8129083600640e18433038617ac39c85710e121ad41d9846908e203ac1738739167e3d0437e84dd023e135c2018efc83871ce42f589d715862b243dc8ae30642249c26e8f530d6a1b1477e8ad9155a3e8c0c7811f09ae1a5a00cc1bd0252106c0e19053083604a40de81c30ae217ac2fa851d0c721a8400c81c1147a26bc4f64019837a04a420d8db905ce006459341c393ae2b0c3dc8ae30642119c2fa8b2506da006455641bd8bbe04a42fe841b037a070c27c9017078f17ac80786a883871a2c2f58a89149e29fc540851d08ce1b241e18f2314f506f60de8881202d06f6345849b0bd627043c68a891516293c53f8a810a3a152423384dd0d921b642f98ed1078a0f1c12181c3037a092438787150e1a1afc0ec861d0d7212cc7ca85b90912165c22586108bbf04a42fe849b083617ac3ec8f23106222bc5048a1313b2281423385f50a3a177a457c1c1064a2bdc82b85bf8bd617d42df4831951229fc53d8467203e37123ecc49b0bd620c44408a091426276450a84670bea147415f85490fb217ca440c1c1064a250c2a48d7690632a245458a7f0bea15242338ed11b8a00644a045fd8252106c2f58be51812285c54684670bea1474192863920ca2c22094c41b106204a444041b785ea271a094c2f5125d006609684cb1e02007c0948edd062a0c4421c81b70676004c2fe8018910336cc55c483197b62f3453e8a0717ae35940e086d90a722f5236cc5f31d623faa20dcda908361b644408f23115e2ca456585eb13062d042348c81106218e2594cbf517be35945e248af998a32bc5218bf9165231ba440cda908361b644578b3313062b2c2f58b4108d222046484b4185de2d02599cbf517be2fdc6b28467165715242f9870f124b1b5c3578feb1ec611c2457c41b11a11b66457841b9b52106c79186d912492ca61908f528db31b64594849b18d2047c1778ffe9653232445488dd1186123415146d98db2126c634811f10fe32fc5e082a317c524966d485eb10f622dc634811f05de2ca220dcda9124a17ac599841b09362cac177885710ba0a8c4324b2b991e2caa20dcaa9083631a408f8eb888372f345e78bd9177e2f5c6b2841a966717ac39c88b70db222a446e88c91afe20ca36ccbef18121b645e549259ffa36a4634811f124a126c5998ffe9657126c595492589ae24927ffc85d197e216a7a0cb0916c227b459f8f4116952cce24d82ef165721fc65f887c924b1ce444582d105a6237c46e88c3119220cc0dd80eb0b6e2492594cb2b16522ccc7a089de9d7320bc45683211d713ff643d88591ff70bbc45b4f77825a0c443038f769fe33fcc7d94083810612ca38dc71b0da93d4e2fa8f52848f091c5904129804604a25f3c6150daa3faa5e2cbe705462f12440c88110630c84418414b857e052a317c1c1057e18ba4d7c2bf135d3fbe08f81649f9f12347754fb786d62c927a9c3c31ea53d8e0758f888db3402c1514613888a184a11fc51d0b6a08fc12490311f2916de1de8297064217ac2ff866904aa01e436c87070db63ecc2b483631ec616da7d7c3251d7219827d0c5eb1ed93e5e0e0862e9f2b14742b54f6d8bea3b4c3b6425384a619a436f4cb38bee17d46594f63887e104a7aac36b0a9611a40b14f418cc21b144934f0189d60f2c2604083810612225f4c43509dd28fe5f48321147d3bee79d879f0a513bc623989970ed92e565ca8ad8999b0ccc6664ee9825a130a73ec3c307e116fe7f7863885470f0c1b688b105461acc08f86eb0b7e0c52115c36d045539e615f846b1d6d38362f586a89bab17ac6d64dc586da058a6d8c44307e136be0b281671b5700fc0854da9825a31a2493c5f5124d32fe2348cbf0cc13606057845e9aff0c8438e86bd191e2b52666c30f198608cc0da82d0998702c4147879c99830bc44294cbf99021b02656cfaf0b71329e1908c908b6f0a5c19085b6992318e4640c6b11901323e08f8c6899170c847684c81973211c2634cedd05a12f4675c8ad8978f1af42594b9981d60b4a5cac6c10d6222c25b1c445088230aa5adc321151910ce24684328f7b10d41ef469781d60592162c2eb165103d63de8a8a80170b1400580f48c1b0bac42e43738c1a1a5c1b942218442086418a4ae18d4a1aca56cc46909652b562348ea6959717dc2fa8cac958b00f41084ac1864218e2554c5f70bea322a553cb5309322c7252cca5917a12a96657846919252a1e5438aa115a6126455c4a87950e1ee47784a87952e) (ReplayFast.packedGroup 6 0x7c00c81b7037a0bd407a41bd92862a2a0dbc5f1003e006416281b7037a0bbc17a8a60837b0bd40de89cb08d21bf20dec5f50a92322a0dbc1bd036e152414b82f50be61c5430e85b50b2a2aca162c0190be2007c162868b0a9210cc5448a13064a3b42219c5490866112e80b89c0886717ac3548a8108d2177c53c42c58a9229f45eb8a0703821b620dec2f51569007e00c800b09a236a400f86ec824b10cc168401f8896007c1778864803f112c09282c5003e002c5f58c070f4211a42a48c810be61b0438786af08e203ac16a8edd023e3f7c0de444b858a112c364859705de278c23485df13b5112e2fa82c507ce17ac308888906420bbc22586388c2315243c283210c211e16595876f88d2119c5ee424386da090a3aec1530015003e007810b0ee11bf64ea85df13851bbe23586148a5f165429746ed8b22180a364ca0b142a3d5450146a38d462a8a1b8c6b506e11a5e5e3871c8d27136c6ee469185a22a42317c51d0bd6070415f8be68bbf0dac2a58162848f3fec59a41258676049418841bd8c5e17f40de875c84870dac60e41c38a3a070a115c36d0d250066005815300310886273860a803300642f8800b09a2180c2c8822b0d721b242d685f10e7217ac34b82210546090c49386b508e203ac16985de84432f6c6338c9906420f0c256811f044108ae39c82470d2232341158ca08d9328dc52482a314551a5e64d8c0918f60c847c0469386d6304200cc00b0032054c3b7462f86723fa4187424d88d21a4a00cc62f0bee00647918ae313ae2b7c11f8ae48033002c00c8153833a1dea00ccf230bee1ae400c87f10f0a1fcc11f87ec803331a4092811f00163c8c00f8019146e29245258a470a3a14dc2ca81631df60d8c1de815306720c3c10c828f1f2a182c12686ec80333c8c2fb82d105a603ac34b85f70bd60c847b580188d7311a42358c868d2f302c604823f180918be1f385f1048f1ce465d8247148232e411fc5370b2a08fa0a9c4d10bfa104c0a980870eba139c05945fd88ae113c05945f18016176626884e31ee116c626a847c8ad71e7c753400b8d7215ac005857190c20bac423456b8016235a20dc1c1064a2fc47d9414d8a962a82041c5eb0299002e20d800b01061aea256c5f50ddd106e04188d0876704b418841af85e2217a005c08300162484422414b86ea11fa094c04906f6009c0e940838296020c0948495083606ba0a5c0830252127c0d7882b0bd6052a094c4ad035e04a4041905705d60ecc59e44ad835e04a40418381095a0ecc17589e0895b17ac17586a90a720ecc59d41af81061ae448981ae876731e419983b2835f1ae409481af18f20ccc08f8f1910810ece08f8f18835f020c0d7849f0d7220ea0d7c0830d72176409480830d7226f42fb85eb035e293c52b832109ba11ac7688ebd0a920eca0d7c51d0bee17ac1778a7f09ba11ac36483c31f363c8c5458edf14f1052e2f886a88253002c3c680830d2e1ae4041800b0f1a210c4dc897103820bac36c8539168904463b7884e8107020c3c986b918f2213c08f88c3095a11ac08840838f26002c26a86b90252020c08f81ae810715c42fb84ad0bd615ac0a581c1147a11ac041456b8bc214740888ca8829717dc25685710bd618e40a58f40835f1ae43c981290ae217dc00584d50bd60c5410c856b0a3a06bc0e089ed1cf228f22b5c571149218bc5b041af825217dc256800b09aa14742b885eb0e3a36b4372856b0b6206bc50b45b18bd617fc3348f97049e179415f85b10dfa2c2479185fc825317dc2f58ae313ae2a34561812909ba11ac75e8aad1e462b947c88aa08f27002c464878d825a0c4430387d28d7324840054697892a22e2348cbef06422902219c1c9039e00a20dec15105a504a62b88b5a8017002c4658691001606f463c811f025a04940948ccd09360ccc2198b431e322ce2219c333118a3c641758abe8253002c0de8c79025a32cc08f86910bd228c4644812915620c9438486c50cc2320a094c129037b1a4400581bd141e0bbc4f341bd8d22002c0de84330d2e0bbc17a8a5c8d2f4034542443388662ff41778b568867126c44185e90bea0c8431c82ef1eee10cc5a141bd837a2cba348c00b11ad18f619085490c2317ac7c98dac8c1b0d1c17a863c868f29c454042d98c361a441a382d91d6d17f64728ae48bbf3ed455645b78d7a2b622cbc2ef13d513e617789e889130bbc4f1444b880610ce2348c8088072d247918b1e86e30db42df8f6308e90d965f68f230be62f0c49a870e849b1b147ef423f8bd608fc30d871d1b5a1bdc37285b5047a3e52123ccbd1e4631b2121c51d17de302c7918bcb07860db47a9824d0ada090c123423f847e1bdc36b81d91fd6090c7ca42c985de277a162c859037b0bbc43d416d966a3fec5ed40198bd628dc64d89270d8a06ec76e811f1d4e12dc63384d70b6e3c8c64e400b858a006463c812d00162b2c2f581bd0592328c51d8abd166e327c28e832502d90b2600c800b18f204b416281bd06ca2b2c2f5849108ce0dc41758b5113ca14741928eb705923bba1b8c00b037a21121b2cacb0bd633145218ad3154a2d4c28e83251a110b160058c93165a06f41758aae8017006463c8125025a0b140058ccd06ca0dc4201841b85d62cf2201c5eb05d62784354853916750dc624d8c79025a047c1998f190c19))) (q (q (ReplayFast.packedGroup 6 0x2af61cf83931aa91dc608084d50ee11f96222850088e3119c248847085670acc3f247a38bd61e8a55cc58f1d7d086e556821b00411fbe29a83a50fdd2ad619982a90041028e05280a300420cf2558cd250ad234da557c9011e8e0082556c0751f6127960128d9113ca12f2555c27b0ed9295e2a78a5695530f2c27084bc954f0ca430d4aa59ca22ffa551c3cd0af52a367ec802095170bac42d497d94aa0bc44be43f787ee1cd4295498785ee261a544c1a700150ffe1ff80cd08561182542c19d0a252a0e39185249503146c7ea4a7f81e6258253ec2f5152529ee42781c111ad08be160821d061508a6114822f03a529d60be8c7885570aac1374a7185522996199834c94c317ac51d4a5d86560c1a127c31b049d18fe009863e8a8300fc04a452f8d762112028c5410a5d0136025804d00a234524b6c54912d9296626284d1026901060208f8e8e3711a428e836d0a4a0f0c38d4a57923e127413d4a4f808e11ea525c229061d292626a847e8823115420844278ffe202c17787fa8007109c0014a47885a0e22521c3690a49290628880d70a2528f62f6861a947715247b64a358aa63342517c17100b90a661208271053128b604e80af08c128ae03e8832942704cc505c01113c12826161830893d70bac42649e985d620ea4f2c18902652786012837a89f70d743de44238852108c27d49dd9e0a08324ebc58d04d1273e26284e3097d038e071811a939713846d284bc93830cbc835830e937b0a542dc49b989ba13f24d7c04903ad26862a48fc4930704047c5497f891220ca2cfcf750b3e15ea462c32b1189248e49182eb12191bce1ed84bc88df11bc294448d891a1bcc57087c092f705f403980d71e191aae0be81328cdf1aac337411582f2121408a41dd884a07722e7c59d0b9d25c628e8082928716742be4941898e12fa493c2ef0e751cde3b18655924e1cda0cac18f0ef502f616083190611017605e81950caa0172497c3991cf511d60798474924f0bac39d491393260ca476948e59f9617ca471c58d0562173a465c08f04dd231614a834c8e830c8c80a40d385c6034a2cbc08b0b2d1cf62658ee88c6f161c3a0412b899604aa20ac4c708f5045e071811688271054300841284eb09d431b866d0e7922e62f5861a916717ac7e142af855e0a840594397898a0e5a457c34b1e6a182a456c4e90a2922ae06b8f12912b067c41c48818bf20c7430d45a38b463d9243cc1cd05a1211e1e584bc908714fc7684839866e0cd4059439789c614520d4c19309f90216042906680e301cc03881a8868b0ee46a883971ad90d061a08e57068a382a418c19d1e6d1c860cd83528c1b1c843064809856e1a2c0cd8f688fe705ac0b380e51f59042e023810a88bf026c055845e83d738846b681eb1c8d1fc66608812849f087412747ed92f6127c4bf41a98132028c0d447d99e06059a3cbc0770f2d092e3ec823d0496363a3eccd8504823872095c12b097d1f3e14182308f7302746c047a1836a08da3cfc1871e051e5e1ae80288d731ae45c0849d17211ae624d86b8822b037408a4793856209ba3c6c3191d3d08e614682388e43273c24f87208f0b121c3e7475d9a8639641cc8e5e872f0e5c6ac4755899604ac3aa87bd09851d5626584f9097e0f7c0958ed68e73049c25f4721961a2c4c24d8b1c8dfb121c618468b8baa1a2c2e746c99176225235cc49f16f516862c085a1046103de07b80288d53010c390468b8862117a31ec42f08bd188e1e4888a882f022c20b461190aa125c42d460d954e2cd21ddc3bb177a2f6c24c8bf88777296424e849b17650d0e22183ba86830d041a18e088be3222c176c86905da208a0ffc2ef05f2203a0fecd3503fe07f40f98d268b2f135c79944f9899612f2247c0e502cd0cc62208330880711243318c1086630d9c24c8e76865f0cbc19843c98806124443e401d8eba00721e3c3c7116504460888ecc803b3c8c00e41118c460f24767401d8222007400c4433893a22aa00ec4330591003e00e800e886724842198489891212742488a1c891328b424b8a1a886710cc225cef31852125c6424433886612742488c390c7a2eba219c88f092e22aa201cbad092e2f3216cc2d9093a124461742d998fe125c610411185b204421e3c8bf091e226a1c0c381116d0b6600584d10c0617c44908019091617ac16c85190a26103426d816702d6047c075883311921ce435c88b709661b0436286b10e1211cc1b5832117790b660c7883305b223721c0c89f091e230a16cc92110d217c446486b90a3a17d42f5888b11be0a5c19082d880331d7400c43719bca344c1cf8de086cb21a4162c2e910450066162838100310d1e1758b0a80330b1400c883885cf14743aa42c9870220e2162c01902210a8e1ad838c837b114c22d8faa829b053457241b78a3a14a200cc921003103d629d8cd4803f153c2a88549134100663ae801f003203d40db8fbb01ea17c40de860d05460b1455582e6858b0c8417783f306d60bd452841bd889617c41a382a3078e0b9a0dbc019003e29d407ac5f101ea06dc0de8b4709f211a42fb85eb194d06f679185eb0bea06f423482a3194e0bbc4ee41bd8b5a12242f5832105de249c1b88402836f17c455482c90bd60c8417786390e22400c59840f590f6221c2f880f51e460a8c43c40f58b5a0d942a78bb0803f) (ReplayFast.packedGroup 6 0x1de63a1862b05a61de43e287c88efb1d0c3db87d10f8a28d4315877d0f2a005c0068106946b016402987b70f8a12ac1ca47958f9203cc16987948f93016402987c91b8236ec1cc8d0c945f1d8c178873a937700bc51749b79f32002a2efc4670bbd26d6263847e8903040424049b38bee18e24d1c08b166924be28d8fd2924f040452447c7924e127424b87c6924f1ea424887a48e871d0c4938762875b14d41d641ed83da348a47cc4cd0a211c8e28d85370a49148e2f585228d6f24741758902845f1b5436f866b0cd219ec117455391f20c9c4ea43f786d20fda2a3c46b0e4514f635b853d1996154c62f453d8a8e14f462c46b7934626d429d89b6873b0e746b3892f1d0d156e18d831d11d90e766ca839d1ab911d619384748903135424045598b2a31ec2d945578a9215361758b1a80f701ec6678b0719ad01ce0399048819f033c1a9424f8cd2093a00fc54d003e155c62b855b136515362a68c65146a26ea2a6c5590aae15344d1447588ea03cc35b4a7d94fa30ea101c20300cd2f3e2f585ed192d1d560368754933711ac5e744f5863a13d2034c069133635e41f78dee992717dc5404c8f8922210a643c3691b61321622d85d099070bd454f465f95fe08320b5c65f02d531fe05a800298f70fa42944c6f8a722aaa474c9691e9224c231ac009030909c67418e4f0ad239d2120c31911d1050e175883e81bf2164434849110b501fe7298d9d0482399a019c0330172090406f814300fd01be03782710c6931ae06c846298d31b2444f4c31869a22541a94c0986da40443b44a4396663f42391ca430a361c8a521c53b0a36290a571c4db1f9a0fc2536c5f70bf229b227ac469024617e45718f6b09ea0aca603c46911c92ff622285b897f301e47a14b318cda1ed202dc0b500b521c64388836948329040d08512965f22dc40580f3109d2b861968a08829b32ac0a64adb88aa1752438c7fd01e621c235bc6b7059d2af65da8adb15312abe08f8f7c927340cc18c83271271296e52d849f14a124ce4998aaf12192ad60c484c2955f24cc18e8a6e94fb29f45d7429381ae0a4a290cb950a41279655a8aae873b0e7455e43cf879e279214cc0b90531272e26289ca8b3f16142cf472980461ca2219c0ad086512e606c84b89553163c3e5414b89a6052a4ebc4c5155110462c5841092870ac44eb47ad8b0a250a3c9c58d0f251e1626787ac830b131c25e403f82ba00fa0bec15102f904ee0c2813a8c4317b43104755884a1e122d0c5850b411ca60088754847f17d411f44bb8bde4192219c33519850ed626a8d70875f0044394438188660e02176c1ff05d90b1617582c4874f13b481443a38a9e369a1cdc4bb16610e561d38ae107460e6c1ca8d4e874f2cbc1da83af074e355a1dace6f076a352a597cb2f1ce11f0628d853909221f02112c36d093608925fbc53918b5265e28d8fcf0a6e265c3b44bf58b1a3ca2290cab900150dce28d852106e51c8615a872097df0ccc773834c97bb14e476847c197ba1f023b9ced10be6176c3b9465d89a219747bd4bed82461a5a5f5c58f1e512fa62688eec97cf11a47f284b301d63fba5f2cb3306f52a162688a84937b26f41a9429388620a4a5f1c3230c712f7e2f5853b0a363b4c5214bdd932e14925ecc3290c71274e26789d2965f2cbc7424bd7948211842884bd18d8e2bfc1874bc98a4e3fcc5cd4bc785d62d7225cc43109712f1605984eb0b4e12f4300857a978717ac2f68c249783073416b826f071e180a219cbc1092e10ca5e0c88f092222425dfc4d308f52e6e1608319059d1afe363820c828f1b1435f87090d9a051c27e4b958b0e3afa339c5f9058618ca2f1c1c10dae19cc2f1852692570874834468582e21a12475c92b11d60c5c474492b86420c6c4954189826604e40c484bc9723353c1f58d4c933701a46f149999332266c4d34b618026008c0834b5b813e2f225a9ca99151e0db4548499b933626641b3899c933326644cd4b518192024a5a5c42b07b92d2631c85db0a492d1e1b68ef0968b163439542b3863a0aca331c0e5026905f6072817d026900fe064803f011d100e201866318d5031e06380f59b4203d42a78543199103d66d080f519a11ce627287388fab161c3ea40f59b4203d213dcb090a9e09ea5a1c027046208dc1478d749683126c768440b88163a7259fc0230022074a59ec4450b652cee52c8602966f163415885d486ef0ddc6754b358b1e09ba599c025002a0412598c18917d12cbe57083ab1ab1186666e8cdf0c310a6e035827104820a6a117c2c1064e0704117821d1c5e050c1674b2d86523ab2595c4911dd52ca626a890a963f12a423e4b1385520d4a584c54f0a552bde19088b895cb0f4c79340cd819a023200dc17d05a6039400d4ae38bee17b45e844178b1e105a149c2931f71031e0638e511afa3192003c2e3000d1a6e06c869a8d8f0a440f24285850a0792282c50509dd0e1629683848d370a2478944b98b86118a241c0af013a118a0eec48303ba137c363869a87c3133423f418b83160462002c28f086e15e400283df07c2009c25c87df04652b865708d51073e39da570c3930732358a569c5f515a52b7e02281068d030c6c161868083c7078c0d982168e73132c39c4ad38bee17e45cd4acb825e0c42564c32320792b0e18a8187061d2afe190832311d9)) (q (ReplayFast.packedGroup 6 0xc062488c3484b71f045d741dd970612c45bd416196f612445be40ab81562f0c0868161182230745bc8c1b181a305460b84690a3605ec04b82c3161505ee18e894f09a2304c24d89690e1e19cc58541618aba031c0558379178604342238c2116f630ac6128c2d184e05841de8c770602210c291871d0d7a19ac12d84d912a213c409184b7096a37f42f2842503ba05ec1844301984e30ac18e895109a2117461184451c063a1c1808e530af23a5457f852d1c8905866158c2d1842180408681611086148c12d8951024637fc1f48fdd0b2615ea12dc4d112c90586615831b06320c7450d8a9112a2134422e8c23088a39ec7468e0307da0c046ce8e5302c2096c16b44478aba031c1bc8bc3112e0db46fc8447188a2e24632812312be08942688c4e888f0db4086844716fe311c6208523044a0c7461e84d112a9111e1b68df908d212c409182ff12b6134422e8c4b088a39ea17fc10d0a361f3429186d5021a0bfc30a427d887e1a4a055c0ab183a2de460d8c0d182a1524115c22b06363cf450c422b821a062e13e8ed08157062c0558c3f1842311c620822b07831f0461740ab8156223a146c31b0c06162450d40ab8932157406383791786043423480ab1712317462b88a70a3637e47278305150502ae23484990aba031c1de837917860434146836d1bf2393c2588301088e0f04625870907e602ac353848b15c50a3679e828c893315dc301438585de2c32181c31b062e280a0c5c18b111a3f6c1bc810d070a031c2ae828d111e0db472784991bf212c41818e6b0c12160a258c36d17162e143e08b7c88c70c5c29143c1821a148a0c5c10d1e7a062c60e8b79181a286460a8c1706362f7413ec491181d062e0c58f3d021a09f41c2cb7f187e30846228c41143e08ac18d852284fb0de45e1810d018e1574146827d16f630ac6138a1b06361c1c36d899303760704348427d8516159c1b68e6b1cea126471d83bf078209f430185751d0618b4739852d070a1a742cd428d821a2e0c6128a2118b2315c629831b191e30ca0c5c28d0c061624118855d0c0e008c013818b071a031c2314347868e2a3a24cce811cea12bc6fc448795422a4454d8b5315321f0454944638702129c74b8df51d1e38147458487095e30ba121cc2d04863162201c00d0de600a20caca7f1859043602b810c824b0034092410d821a21da0c1c3d9178904be1cd857a821b04342fa85f7025e065427184e70306310a0cac10d0bee0654623877b18f22c4400d82eb15290656097810d09d606540c1c00d06662404532877b030608b47a54195880604bc26d810d0bea313463184b1032a2e7a201c00d025e13b4275810d066624045f780c685c316142e7412f821a0ccc0978403000a0b82201c5f50bee310c6238c411e3614fc622412f821a17dc0978403000a224a201c10d06660c3c57f8c7901ce182c21d85f50bee118c1708c3d18863c6c2ba8f2508050b8608683330c1610ec63c80e7061e2bfc231818505c200d2231c965094233e46788cef19ea33a424382e5161d0b8608683330c1617d42ce889a825f003408683330c16164c187828f18f224042fa8463093204bc280859d0b460ae46268c6309620d4445582e08a0300d425e818509922594250845d19ed12662fa85f7187a310c6178c471e36125424c4463821a0ccc30585930bea17dc23180051886311c78d82d90933311430f85f2800b0ccc305830f18f204c409784c5097a001459d4463821a0ccc305830f18f217d42fb84cd0c0615d46218185000b00d42c58004875b0bac53342e1895233da106c4e30a2505ae2648f20821b17e443640f786461a5a055c5f71d7502a60da87268137003407e80f680b321dc02bc89f05de215202acb9119fd014e1cc8e3480a3147c028402d805e1a1200bc02d0d0900363a1800d0136005c26a8053033a180c39b8101124e05ac16b40538ea61d8c0548743041a0adc14a875f0e8a1f0c2aa849f0b720eb437c4017802e12ac05480ab0e86083415b8c6b00b2014c3e240178ec61d143a5849d01521d0c10682b70ebe1554006819d09a20a542538519087e32b44b3400d8ec619541698017001a041c1068743013602a4154808d00ae1d8c396873b08c6015417182e1021a17cc38884990bf233b4199873e80ab043423180a90e86083415b875f052a28bc02c805700aa014c2f987150e2218742dc85b5087e12646748cdb19ce336467284770fd609fc63f449981521d0c10682a90e6617a45ec446381521d0c10682b70ebe15243ab445f8bba2392054c0a908be1d0c106835312d6143474e855c88bf02a423187bf1e4a117a231c753041a25ac29a8743015210fc055809b0a021f9c3e884630f6e12647b48751031e2012280c96b0ea614d43a1843f0156026c2318f69031e1cc423285008e63127c24d87a4875b1c442f9420d945e1cc2054ca2f0e621d8c054810d8e8a125c3a740a9875a02a4266805700a608340dd8603042a14d43a285f30e1e1b5c3ab810d1fd60da43ad85870e8d083602b80530419043613d8756815302a4169873681531d8c1d686550e8602a404d810102190eb6517805900a61df43bc80eb0f921d4c25087950f8e015c02987830f4a1ea410a83ad1f451f263a18017001a18ac08347798ef2016402984ab0f8b1e543a247798ef21d123cac7c50729) (ReplayFast.packedGroup 6 0xef42098bf9189509f63ef858b0b3a094413e85d1081609bc16cc1cd0ac109f6156856084a316742c581dd07f61732127c05f09e602aa0b8cb8b05b22d920adc10d0c721c440ad414786360c644e141458632368a0a0c4dd028a3f9477c86ad028216da0a2c145028e2b620aac1551fd5017e02f888e82c30c6c18e8a1b1572254202fc0c700be227a0acc31b063a28a455c896080bf2f0c055817102c221b413e815900be153454f405f821a17fc33d87070db6093c02f82eb1da21244549405f93b629440e0805f134211b45cd424f821a163c42a82eb16823aa454b415990da04340ac8c4508d22c6c161824f1d52161c2c78c61144e147410e83010d0e0c2c183812306563dec4af424f821a2d046274159849e043431c846902b20c04768851d04a2161c22542519d520c220acc10d0e0e1bac3718469067e09442c38b1902b22c5a184c10d08d20b0c04b8b4118950946754846904a218340dd89a084fb02ac0b0886d06360c7413e8a1f1572255213ec0ab08d20c7418d8bc304fa0c141848a250a3a19cc38784890be50c2618e858f15723aa44ae89570a3a126c3399026860b276c55c891c84fb11a418e85871d7e3aa448e8957093617cc38786730a36256a0b0c0ab170631640b0831b063a288455c895882e3096c0b8827c831701e41de841282e3031c5e180ab031621b444b817102f6318c6ea81bb177a04342ff868d163a0b0c1968ea115c23ef410c812314522584136c58f011609b20b8c17110ed05ee181858f02f505c643682ef02e10946754860d04a23daa16cc2ef15cd062e0c5827d988e2ec41778b10849f043416c8ed0848b0bbc58d418b818e062a0edcbbb0a922ef20c5cbc30156062c436858703b62c5c5db82ef18bd076e234810d0a3605c41618eb702f70c5c18e8ebf127505c60868af5163a0c5c7688491161d058608681711da1055612786de81572234055816102aa224c0bd8bc3048a076c6148c2d184e14e458682c3077e14741e1810d0da61bfc37486db0ada3f847d28219143606ec4a141db821a11a40ed8c630a3a09f429a83050b26238c58e8a29058641347f043058a3a0f0c08681b70dd22c74180c2c30da509f628e846906da04343b686d50c2a0b0c58e41db83b614e444c41db88d209f46e2849103b630d213ec36d18b61f0461b4245978609141df8b0d185a309c28d8bc30ce61c3c1c09002848b16142ce810d06da11a41228c5f163a146c1618a830a6a3e1429e42458b0a167412285350aa214e47c2899e848b11a41b681db044a312c2bd83bd186a2cac24886b30d5a2b5c35286bd02460fc4122827d12b5076e1b6810d0a361f0454182c3161d05ee5e18c3f184a076c62a8c53078611a462c810d0a3e0c042c9817b162a0b0c33986ff0e1e1bac2b6821d144217cc29a88e286030f0c08685290dd21b4c1618b1483b716142ce8c5918a6076c29a85451f0a26720edc59d0b0a076c62c8c25021a0c045a08c4886032c5462c830105e22672180c00d0b0a16743d982b7153a321422988391e360bfe284835083b70c6c18c8a211532238c15881a7178215820aac161178604340aa8c3f1842311c5d883170c721ac45958c2e82ab05840c581db04b60db45e18155177a2ee45db83c918dd0556234810d062e0bfc0aa8c630a3a0f0c7c1864509590556086815517ed0bfe18b846906da043417f83c30a3a1db436a86db0d7a1b9456a856d060a1bfa17fc10d1502316a0edc1db04b730b4115c3851759076e0c5836d03b62ef412d8bb683b70db405585850b3a05845e1810d062e076c29a85cd087e07741de870283bb16142ce857a83b70c5c1b6810d0c720fcc35087cd0602317a0c5cbb5159e31620bdcc5902e31244619416197062e2c5bd836d16fe2dec0b088b10d6a1c5c0add003170902ae055888c82b315246ea851d0b2a025c298893105860b040f4865a816f0bd454740ab815602dc6108b7b1852309461683c3184e003461585490a3a1e9c2ca8cb50f4611bc2458317063a2d8c5d6895118462a140ce865c816f02ac1bc8bc3016d055628e83c308d20c5c2568645203904ee38387a30d4a16bc1f841158a6a007c06ec1cd05520b5c10b811306a502de063855d01ba225c1b680b718ca31743e08c38816f0db405b8c470782310205bc36d016e11a408a8c5b18be1c6c6e28a3b0936136c245831d18962a144ad411588d20db439182ff1bf2045409d8de8816f04340aa8463016e2ec20aacc5b18be2edc18b8a3a816f04342318bb9078602da06ecb8717062dfc5c48b8507860db405bc5950e5d02ae5e1810d018e02ac6088c1d16f2306c6068c15182e11a428d822b02f6062a055c55d018e02ac09d8379178607740ed8c2b184a309c184831706320c74146895109a205640ad815508ba308c2228e7b1be637246ce8e1506de037405b81710c750c26610810d0e0e1b6c4c981bb0612025c1dfc46b183d0c26160869083b702ac0ee855d018e04ec08f8379112e0db46f483bf0612076c6208c5f022a14ac0dd82251896134409c80e51b7e0b541668486877f0db46228c5d022a1f32184c13b06da37a41b6810d03b6310462f846906120c6c30185891445076e1b6811f0e46224c08ac6dd0d6a1b5435e84691e7622c42598473077e12140bc81150c8e1b2c26f81db09e2117473d4309964a))))) (q (q (q (ReplayFast.packedGroup 6 0x30e42a48bc30b1230d411d8a1c83b3025c0ec8381016f02dc233810d06da2c941158bbd063e2a82115c24519062eea0ecc0970c0608ac2338379018e15740ec8c1d1832305c24889251f1907661c081d8845716241bc8bc3018e15741158491188e2ef41218a2918be08ee1908c92845704340ec8c1d1756322c50c41d986da129c73f40979786043462c8bb51866119c248809712b22af4078cc8117c5025e24884671786025c60a810d05ea2a640688c811582288204bc05f0922119c62b8bc3021a0bd454c860319021ba431c83211442162462a80970bb230fa04bc3c3083e314a02fc05f012e03c40c1c58b0f9505ee2ce87d481e3223c115818303b203c404b886d178625940bd855b051a156c4b28bc3021a30544ac8c3318aa2884233821d1ed62cb40758f890fc505ee2c682b1112e08ec0bd8c1d1876318c12784670d66371436d85351b722cdc34581bb0ca508ee086831d12c2253c4a9895d08ce2cac28e823b123908ae00680f1012e017c2718ff7098a0c1c22d84531072182c2d285c3139e12f44bd834a830707640788379012e21b402f8bc30b3a16142bf8183045625942508303060a156c1ab817b183a090c514896100fa36621abcdd10126032c2e84305801a15fc2ce81a70f721c2c4a44303821a31644ac8c33162a0c7423382eb1ed62e6454c422b801a15fc27184c51e360c1c22d883883b3017c04b80f102e205844368bc312ca225c0ec822b051b04340bd8c3b18c6093c58e84670a3a08ee35a82c30e0905ee086863904761ac429c817a8457043418d8a19144a28741b6851d08ce276c161862082e3132c7cc4161801a132c2718ff71bba180c2e4845b08a620e478b40f190da2f0c078816102e2043411586390d621c444b2824f200605ea115c317063a24ea0c1c00d01620284057818282f7305c6258fcf186905c662c8bb502f630cc23382f515320c5c0868c9082c3025c436805f178613140ac87df02c205640b84161860613142718c5518a6288428f821d1f060ef425e40f182c207644368303178603c444b41d980be025c26587de816f02dc60e4171860603c60ec810d0c721c74358866b02e22eac0788bbc82e308ac10e8ea102e22c72115cc1918c62cac61b41d9940628a417789da82c3017c2658f99012d05662718f1b0f5a3ea44e741159e5a130204bc86d112e04540b08b1d05860564616810d1876119c04b8c5e82d7138c7bc4161913a045444b886d00be2f0c0ec896504a2058418d831d0a9217cc3878aa9060a05ac512851d0ce6119c50e41d9801a225c2a4805f022a13242718ff704561e14183844f051a20e437b86f90c1607643888f79097a164c2f983bd036e112a183c4e3094e1442146c00d0f0a10fc22785b310721d62115c22b051a12441e482ef161d0a3602f886d022a0a341288896851b2aa41814115912e21b402f811518563034616830712ca15240868ed10a920c744a884cb05190c1e08a8c2d1856225c2a48c0d10da017c08684c502b6122c7688549051b17cc38a861d0e1e07641468c290a3a2aac2ac8c26822b0de408a845d060e3074632824318a2111425589651ced0c1e08a8897060e0cb660d8c4f018e0892183c965048a223208ac89d00be056c2458897022a0944121810d04b7148c62f42518a9208ee0868ed082b71314271823a822b017c26284e302b6225c436831b06320c741288c1d14522a844b086030b12318c08a851d150a122c6ee84c5181203ac25e83ff10610946271825109161244542895284a315242718245129e06746ee85f3087e1c5430e89bc848b1524055415b82b6096a11dc9cb17ad056e44b815b031608ec1228c64847721b418b8bc3021a18e4358823b049f30746288fcf187508ee086854912ca3b420c5cbab177a076c1128bb282b7227402f889710da2f0c0ad818b047502de05b8baa83171524086818b17560db45408bb6847721b40868243177a118c62f418b821a0bbc31c86b102e32c2c5958b0e82b7131418b830317562ef40ed860306da16245dc876d0dba1ad4078cb2b175d03b62228e76815724d4813405f911e0e040ad8bc3021a21b40c5855b00be30fc1838c4680bf2f0c055805f02b621b40c5824f113e156c076858b0c0611a408683c11da214d412840ed8ab625646248b1505861ec43d7846907ce043427a83f31d6e03c4076835706e6314a0adc0ab17860e040ad8b7b184a30b40b0832c82b702ac02f817107022ae45e1810d02b608ec61f8c4712aa0c74183423b913e225c5e1823b028a11a41e083bf8562162c2ce85d10c060fec2bd423b88d208ec13e83bf0783043431c871120062c5c62d851d06010efe18e830512ba1474339870f2006256a1d6c83b070b0bac42a415b81562f0c5bf838102b50dbe1d68ae682b72e2c5c1815b1d562e0455c892d021a05045be417182e2096a196c10d0c721c448018c26831702ac791805e82f740bc6244171849e05c402f80ab112e2f0c086817b0316311c61e849b060f18e438890031881062e5e1896508d205ec2c58ebf021a0c1c5de896118a2048c56483f30e3a17fc21f83630d7a194425b818b1e850c1e0bd810d060e18e43888309a0062eda183c4690b163afc08683f30c720d8c388900305de0c1c21f895b1592312a183c10d0bfe194438e86bd0b163afc48e8123096e) (q (ReplayFast.packedGroup 6 0x1b407080b5005600a47478081035a0d62051c0a3065908ee02b805f005e017407c80cb09aa180c2078b28819713543018587033a032c0b3823b09c60e5c1fe818484771e7c78180ad015e05be27485ab0c15032e7f38087081a3774273832d1ef5017626a860306121354418840f08fd00be065805700be0d1c1848c69095203fc080845d067e2ca431f823b135e15740638e931d1e38841e4813d02ae00fc7828e051c2e35b40b7802f00b90d1e065845d00be015c26a8603067e04f41a380ff0aba038c2548c691652031c7498df50c7e08ec74783b30793367c1f5888c876700fc78282651c2e35b44dd8e20868f032c02b830989aa2c7a0a6c4a91305032e02f805709aa180c0ce814d008603e407f80cb09c60e5c0c2842b08c2062e06c862a819706740c58ddd09d2181c7818f1702ce032c3a6418b945a3e3c3ec4043833a20c452486a9134a37741cb809d0085053602b805f09aa180c0c58ddd145a3f9c0a6818508560786157862a829b06740a687aa83173f9c27384e90c0e0abc78b414d84c618aa076c10d15423b444a28a9680bf017c4d4404389aa180c26a847d08fe141c79b8165081e010c4f08f0280bf248402bc88f00be015c0768a750ef503b602f805701da07840a68333120229943bd8ed903150b965b082d483c3017c02b81e101d908862a88539133d03c615c80f083c30ccc4808a650ef60ae4153819906060884059414d8666054c09d82b10016077478d839b18f104ee7bb833312020d44324819706061e74305842f0b3e2a22078c18b06060882076c13b12ca227c44b81e100be04ec07685210aba0534078427d806a12f20f0c13b00be015c076852109560ccc7a583110036039c2b2801f03c237d47368e4705ca2152076c13b095603b444b8347061204ec25580ed112e0d1c13e805f00ae006c00f82251119006e199801b14ca1dec56582b5034509f609d84ab01da225c13e8309068f313c1228c12861305341128346829b155c0a6427d80be015c19983b3003504ee1c0813a84570c9c19489c281e3129c084880101e2373209dc05f00ae054c09d84a702122004078855d018e373209dc05f00ae025e00d800589c6001200dc3330622006c3bd405780ae223a039c0cb0125015e4d4805702760eec5de8bb5012e017c5e1810d00e62eac2c585210c0613245d884690792263c2a883090e1e24945dc827d045622e21e4c469021a21e41158c9080e72ecc1128539176d00360068072876b00346184293801a0a4a1b9c00d0cb90d5e0068f0e865f003434d42af801a0aba196c00d10710c7e0068894860f00344554305801a2702181c00d0b450a36006879684b700341974251801a17f20dec00d0379093e0068948847700341da41db801a190a0ecc00d1e71065600687008317003477340b3801a02ca014c00d005104ee09d8876828308242e8413b9352025c02f889701e62f0c086889f10020c8c31c824f112103ce2688d731f320e0400c4097812e223a078c0f3107502de1e187a2812f017c5e1810d012e02dc07889650316132409d823b02822ef44b08c51188e0c8c51e81930d9a26e20a0c23b021a07641278639032a0c8c5d9814117610656086824f0c7208ac360846712be255c4aa828d0cc2047c7bf413b92ca31645da8c331892256455e8c3f032626e412786ce81e302dc04b8bc3021a131426780f1027630ec61c8baf12a6303c2a4832306da2a0461a413b812e133c05b84c501e22f0c08681db18ca2ef412189610646096a078cbc318b22ed46198959157a30fc191824f136502de04b84d709a202da04bc09712ca04ec0788195047730ec61c8251175d065604b813b12ca2f0c086846704762ef44b083231ed603ac0ca82d3154108ee5e1813b01e208ec08681d9049e18e4068822a851b04342a485f30e1e24945dc8be312b903c604b813b12ca2f0c0868bb51866256455e846701e108ee04b813b031712844b28bc301da08ec0c581db187209464a9832304a108ee0868c57176a31244ac8c1502c7064c19186128277025c05b852100bd02de44b84a112ca03b411d813b016d03b622e837918ca307412180ed18a104ee19684670a922e6447240979786025c0b1813b1e420a3461d8c39175e254c61b8549064637547c98a7c851b119c790810d051a07645de8c6312c22a8428e8be309762c72146c10d01a208ac31c824f18ca318c514823f18bd093e2338491190108ae55f893b0652280a0ecc49103b22eec49d8a79064e09420ecc10d05ea053448183231da104ee0b180971786076409d8c3b18722ebc4a98c0f186e0c8c1b68a3a82772f0c086846703b62ef4121896102760c8c800815a83b712440ed80b682772f0c0868c4718ca2ef460e824318c625841e1832302763db20edc467021a320431c822b0156076c1918c94845704345d58be3129d076604b822b02b6122c0ec8c3b047730e41228c0e83b308ac0ad848b02c6025c23386030b120762115c163012e180c2c4823b049e30bc5d78c0f06da08aa127c4670922076211dc0c71786311c5de824318be2afc64941d983b2307460d8bab157e09420ecc10d06da2c9455f86f1048a2ef20b1c09700be058c0688b950039058e02f8f77012e07646178c3b18722ebc607854906da058c61b822b8456180a0b1c36d08d20e040b1422b9876) (ReplayFast.packedGroup 6 0xbbc42845d98ffe0ca441445cf92360ca44ec45b78ea200aa2d9c32106461fda2d1ca07065224fa2cfc59f127a0ca4502459f86420c8c47742ab855621ac18e87fe85570c8c18b87fc8113163c04482aa84430dbc1ef80af021e08822cdc36b06d222822bcc0af06e515b60a584b08ad70dac1b48b8c8ab7125c43e45598ee212c41ba89268aaf125c42d82ef10f91556080847c8aa7395432d8e46806700cc734455185de221a2a7c99b1799037e31182ef01bd14b6178852c8a9b0aa410b448f833a134424788308913122419086228a732e9429c8ba08a8b29dc18d89d48a8717d443245318bf217d4579452d9962298a0b4c2bd03c500360b487bb001914a643382f11041148607188b48a1b00941ef45018a1a14fc4b644918922239c18d88fe88171404205450d92e614e44b74501978e14e457e44f596b214e45ae44e58a9215c20e3c013038e232a0f1c1e30429103e2768184875b0eb4190831713f50ece20783b289bf139426f853908491396430853909bd112e5a7853916990eee1dd844b128d137e1ff877489830c8c1948a1089772fcc1778b4e85230adc10b821503660a441a644b7830e043c16944b586362dba258c2d1039212c2259c36d0c4112c604d82d287d706641f544ad8eee215a187c2d11ea20c3a24dc2d109330b4c59f8ade89230ca418e89be890f047c7b043fb87f600aa1ffc2ef11090fee2a1854f11a504161fd83fe819303240828f8a890b163c792447390ce0bbc444446f93d6219a236c7ef0fae352c1d48d568263204c177880e819304c40644463901e0bac406445980520b4a225c329141d03262668941098613840644447888e0c5c19089fe888f285418d8b7481c30384306440d8aa610341948914886b0ca419288fe884b0bbc441440f862e0c844fc440d858e0c942a9440b95ba150c54f4401855218aa1ffc9d106360ca4539800b12210fee1928319064e27ec00588f487e7272c1ef43f180ba14521f5c4e50a29064e403819311990fa63de800887931ee438f4275817209d2149c8e3166e0a4c80243c188b2114405943bb86420c8c47943b3941e0c6c5b843ad94220c6c5b943a38a9e00aa1c2c49511790c2e475830b063a0ca44f74377804e00540e9409180220242110c941086a0dba082c309020903e61d18221074603e44ce4373936a284c4a0436f898e0d6655a80e509850d4619089f6868f125c40c4029820600a219ec0b314b23d9a185c32311d50c26527847c86030124562423b907e1244420422b9e3a3da20b8c8cf092a2302014c0fb0051058627084bd13ae37741ea83d91e99052654382eb0c19051e0778edc828b067c097c2b506a503fe16881cf1dba0b4c077c0e5020d03b62838f8a81d3162c56d40e185de0eea065c19d1fce0dcc54240c994861ef204bc19300fa1862041c59d0b0a3c6c097831080af0ae477b40438a3a1a1c34486a10cce1bac1c38eb307da15b2015c89f00b2010c01583331eb2025a021c0c90086225c02b80cb01d203b4115836f01c204345888a5113b6131c16080830a362c5a076c0430192032c09e802b00ae06ac44984c709523e2c07780fb156903a60158057168a224a065c02b0192225c02b80e913d2032c0868ae71622247452889db02e2131c16089711631032e5a28bf512a903264368043112e032c064814710aa0386070853905d603b2070c2eb15350326065802b00b221b402b858d17ea3c9435b812313d20514158858d0bd20434528871d1fea19ac10c80c90179032e4368043112e015c06580e10ab604346348bdd11310386015805901c2010c43680e9112e224418e85e908d631a41e040e1856216342ce80e11782069a074c04301fd03862b082e0808721b444b804300ae00ac26687df0ab613cc7cc80e1105603a416184cd0fbe20ac0b0821d0292224a0b0c4cd1f32226a0a4c4e3139e061408f83bd06163f5c79f40e9899a24745858b191622087427189cf030a047c1de81491e7d03863ef855b02c203a40708953181e30dc0918fe107860522070c2c30bd20434235823b0246226c28e821d01c108ee086894f12ba0f0c28e821d1b8503a648e8b0f16162c64091846b01d105862f4810d11da287450c8a2513b6048c2358ea70a3a0c04360404380ae00ac02c84cd0fbe225c791816100863e641b783850bd2043454989c3151e2a544258a5108d63f8428e83010dd103264a1826b0656371c0648350808713343ef84f30202010a0dccbf509aa26da0d6c4a91f1503fe02b80cb100103e62a28c5281d315ac7f040e1a07e179a065c101061102d615a82a5016500ae44e802b075a227a015c02b112e17ac08687070db622647c98992812f21541788814805700ac193883b00560c74194805910da3d2c41582d104ae299200dc097003502061d384e3148100ae015880080db03a41bb802880bf182c0c0833c80bb028405781a08057017c015805700ba1dec26a847d02a231e202ec02b00be1dec02f819d0951015602a87dd07d20fbc681402f8632184a015c05700be00bc02e80f901961354301802b0aba038c2548c691652031c1518e8b080e37d40368607069d01b60dc86fd1d2d00ae11d805700be00bc02e80f9019603fc26a80d107ce180c09e8f310226157401080e3095231a459480c7054637d47028d6d1d16367c1ba8401009a))) (q (ReplayFast.packedGroup 6 0xd4c28783810aba0d1216cc58913290a4e08382d2851f0804324835284030804168420986be07bc2c14201808a0adc07181e7067e0b1c12f82010412129c1c080c71bea391c36582e30c5108a6230843106ae160a069c43b0b050186030822901a634746ac8d071a8a34646b580b904e61d52069c39f1bf637b47448e6102ee034a114ce651ac637c47428e011d2209cc0608754808b195402241399d3631f464e8331198d011616881390ac200c40228585041608a42ea83c7069908a602282b1093107ee2c2834d03020a4c7e34139808a3d7c24c40458aca01141728381094e007c09c860d005639fc40b836b103901160fd803105a6011408380e504520c5213ccd5318e2356a0fdc5650702129c0dd801f1ada09e40fd81f11cd23efc7234279904620443fa8821103a0c744d0422b851e08c207fc39d0055019e73f8e77076e3542018c2d1006203fc115806681ff09e407f82d9094e00c416f8f59056e0f1c2e9843b07f70bcc01543c78302035c0d1830388a6028a16fc49b05b303fc13c820b006109fe0cf830281ff129c01882d9070209fc13c82c701c60d340c08ec705be158410280ff096e0f1c2c585bb16a207dc01542dd872a0b7444d43c780620d343028a9c85bf171414942dd912e2244447864711190a4e762871284ff09e401882b90692171c2e085030c1509e60188f691ebe126a11fc815113e0bc442a420b9fb20a4a101c5c90a1507de0f3833f153a162c1bc81eb03ee077c171868f1be107ae0f58d3083ef3464171864083d738dc1d58e4083bf07c432d82fb0cfe189c02d8d8b075636320e9c27904fe34fa06ec6dd1a6101ee03d82e305be377a03dcddb1c6101866988e3f073e3902018c03100c215741e380dd01fe1824253807b19f63b4446e405380a61ab209ccd6d1c4207ac0fb81df1cd1018601888dd103e0bc443240339f7e1bec1a640318bbe0fec2538381006200cc07182d103ce0cfc1638203041607240e680ff046e154a019c6550063177c1c084a707f60cfc163855d03a6079c0718df500620a8c023860d039207341bc837d01fe08fc1e78025046e0bcc08381391caa154c2048dcd1c0a3efc0198d9e80630e042538d6d0bd217d473f80310de622640308891111e227428f89690c4e119c387867f0c660b7417d41d38bbe0e041fd84a70aba00ac0e9860d0702129c37941d380561bcc024837906fa009c1ad81d305e6101406846f39ada39fc1a283ab148e3a4a372c025002a041a371c3ab1d6a3a4a36ece37073238fa33ec09f015a068a320c2fb0cb619f468886411a351b4e313805a8d9f142c12885908aa737d472382e30aa5019678e80648bbf0e042ef889e8d9735b402d8d9e8bbf237c2ef88b68d7f07ec0fc81f11c351ade34386b38a1e0d4a356cd2f1a520e4c69545699a9215a469c405380a60eac1cf8e3280a7014c71e46a99b120eac6c346a799fe34141c98d00827f388c09f8e288d3b2ac4696446d842a1b1c1a6423f847e22721cec46d07391a6e1d583991bd51a5e35f834c808f011c02482d68d271a4c1d583b71b351a4e6ce83b11b2d0a66725875d05323412348cd691abe15a469d468b9ac234f42b48d6e8d130ee43f0438b8a220e2c179468781b23caa342c03b00c6040c16b468388ee0b4a249c8d10926230a339c45d1f9219862698bbf08fa0dd432ec0fb02491956788806705ad177e46185df11ad08fe44c882b047e225a329c21d146d11062208c7c8ca331ac47083528c933b64470460d8c1a0b5a2f0c5ed0e0e1b6c1b585250bc22c920e2c5370a363022088c4550222071222bc683011a115c28c464788ce2d1a2e7caeb15de2bc41128ae886a31c3c38886d70c3d0836262820c85db0bb418b8350835306a455787408a9f1dbc2a7455b8bea2a9a25ac3151586198a176c4b514190b6e176861105b50bb617782db0ab621da16dc2db05da07fc42942ed85b60bb2004cecf00110bb617685ce8187030c14684168b9f0bc4409455193be3f944f1453d862e0c844f84533940a0c6c5b342db85b621942a882db8a660fec16485f30e2a1b8c38786d70e22191c16d85f50bd214f4156802b10b2247c56089e68a7b00ac29e8a5710b10ab60e6858d055a173a323c2ef0a651856191832111e114ce1fd85f30e1e1b5c1fd82c90a662c0c16881bb1f4a2c02299c6d707fe0b440dd8fa508490b6e1fd85f30e1e1b5c16d805905923d3c493853303760d8c58484248a670b6c1fd85f30e2a1b8c38786d70bd2040452483630a8621943b68b010a7a14cc4f383210c35173e134826f15fe2772299c4d50202191458f42db87f617cc38785e905b618542998b050b9e3842299c533084d185643c82c88a6717a41918e1110c90b6e02c83fb0be61c3438a86e30e1e17a417783ff110e21f428f85f500a20e0c239853305b61854235887f098e1f7c2ec8e108c8b16347cf453d96b22d545ab805116710fae26283ea80af162c02b40a38666028a07cc0f90a79178e19285e2886b0c6c21a46438bea212a1e7c4c9079d18ee01287288c5f17a45e746218bf22fb230fc5eb16910ace2fc82b2853702e414d4305955a0c1230cc5f50c5d000e13f80028c1b011c76d40e381c60b4a304c60906520c6c49b460993fa0c7447b45fd8bfa281c18d8b688bfb0c8418b89f28bcf28c41908bd28bcb) (q (ReplayFast.packedGroup 6 0x4065800109020e0402a805b00620004240838100aa00ac1a2842d0ca1016e015806700b60ea41d58d6c80b7358c1d88e9280ab00c42ae404d98ca30742228c50806300c40268683094d0136000804d0aaa00c47528378809b00c4000803389aa135c1bc4031806201340008927094606747f3862b1ef6080c28a818d09ce093a018c05b05a201340008055124e0e04301858b009600ac523829100ce00cc1bb899903d607cc018405b80aa0004493838103e10156169804d0002249c06589650c06171c1a981971f320b443ef800b0f4216ec74e81bb0a6a0b1c0a8817f022e15840d1820503ed013600084d509a2128c00084d109ae18040268809009a012c168800109aa13444b2860106ee0972026c001009a3da40af82d2809b0b4c29a82d10002135c26a860101d603f40af83531ebe17042e583771af615f41c682dc808b05f43318a2d0a3100c673f83450dc635b200fc32d115d006e2c18590800300c400086850caa0ad406740018002007c00d8f69056e07ea00dc2d1003e15740e4846d003e006c00f80310002157402282a5056a086c0e4845906b60dd40158e2d009a1a0c179404d945a08a2022c2d10aba007c0e4846d003e07242ae800100620ad4022807706be11641eb83d108c203fa022c01f0392157402680010062086c22c8361008a006c3e7404d839a1532022c35f01a5007e16880010062007c7cc804508f20b4a025c20b1ebd011600f8031000216147cf8270803f000401885650096011402480d70252007c1bb8d7b0242161c5728581041202a40158ec3009901162b2804b0092000402282d2809b1f6c6b6404b8aca00c4000801f00960ddc1358121099a00cc23f81031af60824026802b0de60e74100868703f9013635b80fe809716247cf84a90219011601884770b12072c7cf801f020e02a422e837b1ada0d6c3ed802a80030b440188061099a06040888f59056e011410a8e9d0002181c47c400180621a0c00040459eb207243634001805604440c082b703923d640188001039e01840a2808d099a11fc7b48f9d0a1e1b1c10a8f9f0b76141c0ec81e701c616b4278833f058e01141af804d00a603e417181df0036028c35381d304f23cc420e806b02ee02e405d87b50c1e19b437383ef053a06c472440458222060415b81c91eb200c400081cf00c2051404684cd08fe3da47ce850f0d8e08547cf85bb0a0e13cc0ec81e701c616b4278833f058e06140be8edd014610740628ad3008a23742f488a511aa22fc43988c711b20b0c2a3404580aa01141718069105a200c451818910dd0116060804b008a1aa40b9813f00b60eac3128dd71c4a05e40374189843a048c6e940c589e2031443241118002060401880610312035c02484cd02523cbc22b8110831301840188f9d030201840008031047e062411b83770ac207ba12fc2e301f30dc434d80f883df0e740f785d2846f0ddc0c48f9f0b8e0e341ce41118b161cac08841739bb237dc7138e2b1b1205cc14d41a39136225c36c889e82ef05dc0bc8d0e808b011472140c58346015634880550d3a074c11b80c5053a19bc22642378ad235020d1c2fb03be19fc36986a88313080c359418180020624018806103021a0c26681a30cc21bb20d1c683099a04a42b28603080e0e2c0154181806201840c08f9c83132ab40104181831200c42ae8061099a11fc0008181034507661198237013e02b405883048347180c2c8841306be03fa0c4c0610002143c1a9834f01b20a1c15d821b066e1b3a05cc6a71ad2350c14c8d17085202e4598418184be3c52030c06105a103e63f48d1480c300c407c84a9035609cc0e48f691eb23b640c0870b0346026422c81d906b60fec0188273039e03e47b48f5903b212a405481ab1db21c2c0008095056e081401581c90302068c04c845906b6009408c8ed903123e2c765813500c106260e4845906b60d7401284790036181c0c4806083b300c413980f91ed212a40d58ed90e160e240ec427381f200c40d58001025209c62b0826b89520a3a12ec25d0b9a07bc1fd425d9d6a07c61a2802a83b30e5401540f9806212a405480f90ce6031c2ae810d1ada00ac15187da81f312a4000833f058e158c14780490546158c05480f9167e00ac6bd86991ada391c17981f1090604642a940a9815231a206bc4771e5d0006168803101ae191401880d7099a06ec43c833f058e157c07c8f9f1d56195c12e8261069a1bec0fe802b0402000429085528003157c0fe83530a1e07642af802b00020d7c1ce4201868e208a0ecc36301f2122c01588230a52259c38a827b0d3e26ac4d88343134d00061a98031099a11fc7ce81170abe07f407c85070a1e061440f817d00560e7421d868b04e203041d58e671c8a380c6f982730001035e0e58201056216347af9005030219f476c81a303b2035c1358ee50ba108060e5803110f2157c254828f054600ac179845d0b1e0802147c0f902190806269837509ee1162086c02b01521bca083c47906ea13dc01440a98d92124a022cd33075638e2018c2d100ca01140188201015207ec7b440a984020114054855d042d02a602281bb039e073408380a91786043444c889d1002225c489882a820f0df40128292815300c402281cf039a02a414784a7072902a61af838d087600942c1810701510a3e1008a47051e) (ReplayFast.packedGroup 6 0xa030c00105b600542ce858505a204340e480df00c206ac033808d06ba0f5c3d68d4701723b040568f9d0a0a3c6a030c01500020b6c16880df0b3a161408681c9019a037c0e485850002019c0308025011a0f5c3d6811b0516351c71680b91d82027c05683e50702068403d40df839200040ac817b01bb1eb42ce8585021a351c760809f0c7a3c6a033c5850b3a019c2e887cf0f59033622a84510f5a02e66a38ec1015a13bc78d40618b3a161408680610172019c04687ad07ae351c05685051d82182a05cc4550941019e5a5808c80c305642504049955a054425840478242018200ac0010092248406f800105b60054556804905a224840e48047039e00e416980eb037602ec07184730be61c3c03385fb01721b5c7d2852b07fe2c8c1b681a28173179c6038a3e8093000402485570055012600a82d10392000416d8047155a073c01c82d3096a02ec02484cd0052180c01580c70aba15d42bb8bd10156074c67d84271d32130476840ab899a11dc0be83608093005416881c900020b6c0238aad039e00e416980eb037602ec07f80e300ce11ca00ac04700020b6c02480151242037c05c80e302e1005626884e31fee04ac2588027002a100a024c00105b6011c2f4830b01c6012424580cd01ba057c2398427015621fc0c4871d10a61094070887d0a361bba070c2c310d502ae2f482ef0bca02ac413885b1102048c14b846b0dee03dc2dc84db087e23e206ec00101be0122066c16b02b5012600082db008e038c185804900de05c2055c2ef10b901be0b5806e8093011c00080cd0002038c16d85f902be05ac02c855d06f233cc2b58b9306ce2e3a023c00105b600c406e804700c2012407080e301563b42030c00109ae01c4030404780020b6c01880dd02c6011c066800101c10336071830b1da1011e18582db0bf2057c0d486b9008e17cc1e9835106c63b8431b80cd0026045a0b1c00105b600c406e8162815717e40d485cf05de2da45b380ab16e1058e18585e9036617e430d870f01c217cc639850102c62a942a4853f17f5058e2f482ef0896058c27a41b38352173c1778b7316ea2da45b58b6716e2265c5b740dd9242000416d803101ba057c18585e908e6186c387805903660624054896883670bbc431885f093e25a20d4cdcf0a7106261ff8b0282e33b440afc5f70bf217945b640dd80020b6c0188fe3098e03741e981290ada053655a8023022d04a6263810106b103760a6800105b600c418580dd091605c4601841506c604a42fc8523070a12ea094c5e510d5037600082db00620c2c26385e908e6109c26f85f30e1e1c5c38886d70c961a5436880dd1102187c1b1847f01d60d641de812916de2d9c10f89ee82530bbc0d48aee820f16142ce82e10b9a1f3c0138b4a81bb17a4387861b0bf2011a037c4cd09c601dc25f855d00de035e0878f31145a0e5a037c9b506e618fc1bd80ad00de079418040bb80020b6c090803081730b6c22383b30bfa04840948489048901260c482ed076617f41128128808f2dc41778af08073138c2628107080500c6000804705a206ec00381b9015202ec05c84df1f89001e041833b155a0ce42ce858505a2043401582d31f320e3c1e081b30002079c018815f01ae128c0034031805616742c2810d071e079c1e484a11e16001e523896500070de401c80dd006202e42e5859b0006396c6a880071bcd011e556800103b2248416984b101d605444b281df08e6072c0248321008d072e0e5854f0a92239443d41df92420b440dd847312ca268405c41d983b2000423982d1037602e436489a083b3000405d41cb97fe2f845e9846700922392089c88b0a76064a07cc0f90226285a05fc4390396198a001cd1f1c1238647038e131c1e02fc1cc8002822703e408941d3899a3e741848724839702b41198ac283630db44d68768834728cc57b8bd4831b1ce40594189888e15241d9418181ce05920bfc8d706d622da0b9c4d31e4104e609c81111ced05060b98140827f1c1c497813e82fb18b452383f1071105e65d1821d1489033e2a58965019d05de0ea84fb0af23f420b9c31b06422dda0a8c12d09960f6c261414194020c5c50b413f875a3e84669412f9936194c5cb40c3804e009408b81cd018612e44d1406189622d0c03041298a7a14ca089c32311f5014e12f8052822304440898c96824b00dc32f4119842e0a1410941178b0e3c9c115857a82270d9c1b58c7482230da41b58c66809b3a6c026410d82821732083c4c51edd03fe37883bb0b3e091430a85a281c7038c05c40f986520c844a640e38a9211ca06bc3af0231034e056806f0aba078a067c5e1116d032e1ba8124818b146c060c5eb0cb102ee2d985d88173235c2128860811b16142d0857a80f70d0403d885280ef009426383db156901be056809d057901ae073894b062101a62fb85f91739019e76889a10bee117c6444065869a0d3c1528199016501861e88f2680ab264c46b40498a7e15244694047905e2394233824d147100ce194807d04a900c61a283b907421a22000c0010062019416b40018062000407e81131e2204bc0314031806200042538683124d00c6018804700920004019892106fa0d6c02a80610055011e018804700023d3c02a803306fa00ac1ad806185e6101c75f405b88922342019c001006200cc2aa83788063)))) (q (q (ReplayFast.packedGroup 6 0x24e19383191231022604482f705d62622044c7ed05e2296a041c5e9120a22042ad8a6910960206199808280ff270c24f89cc80f7110c4b18a9680ef2634175898480e3066413f406f96660882036c84b156e2b442fa8b4080d70184486406995a2127c54f406780ce0c9c19287f680cf209419487f880c30ca419389cc80bf2be4425405d81460d2a01cc0010071016e26284be80b323241e188a880ab10c4217860a806b0e6c01a405383fe1fc2024c5a90b4e02ca023c001008b000c2f8803980720be46604039800604c2018c5851f8d00a609188c8804f0db45404015835e206a006c5f70bf227d2003c0ad015e0cdc0b7400390f2005400680030b16180c26481ab1e46001c07e82d2800f00340018015035613cc003400390f200340148003004e005400e88d6805321e4000800301f2009c033802900620b42014c5f511b9009e0138b950029009e0018001002a048401382d30dca031c1c68038804f05cc00a400d90f20b44014862f000200540138f23001a000c0a0809b006306ec02a400d804e005409080470002135c03881cd0112022c4d1800d04d900a600a8559004f21e400a8045079e009c0bd80290062259425280010006235c015816d06d6000c000830b0092026c0d2830b019a044c70740498006026c000836306fa033400981cf007a14d408c4045805200c4001800100d2259446b830b0056222c12385171f6d00c601381ab002900a601384f30029009e43c800300020c2c01388df11ae024c01484a512ca00c2014c02700020c2c00a80450376072402483cf1fc600a40d64049802a134c000800311ae17ac46f809300d2030404a851b01d630140c980d6808b0004001802711be024c16b804502520d7c01cc1a50056157425480a9007203fc7454045804e000400188d710660c2c03488b90dee237c049802b1116016c75140278006000418580270056031c2ae8381094e33ec46b888b0bc2091a013c01500020b440e4855d008a014c1e7806f09c600a40c289d719d60fe40138396808b0b440e48015099e000c000802b018e1574445804900a6011407d802911be20cc0658ea9168605f414b8059073a185c1038e631cba0e4c03f405987fa0d82029c099014a00ec0b44049813a00ec06940458296047409b806c8073157425480a91c2d00c6015855d19f6033a013cb5b0b56017a00ac003004e21e400a89210062002c1f288d701e61642018c015004e21e4169800301d62484000804900620184070862f05a603ac16881bb12fe237c190807b00a900c643c89210b0a0f94003402790f20054013800305a20b4c08080eb0f4206ec1bc8381012e129c726812f00ee404407b402780720054018857f0962009c43c80dd05a100c601c803100b900e600a84d11f32041c018c921002b0114018887905a2073c1698147008a005401882d1039e072443c8aad0072001c018801505a2073c0e48aad00720174022c2d310f20b4407590350006000407c8045000600c443c82d105a6073c07d806b03922f445568459002a131c0dd8001007202047cf89cf09c602ac1d3817d08ee164402c83bd07aa02ec19c833d037a3b2402988d713da24a45938b5f0a3601f41b48b2081770c3c2d2860a802b005406184d90c0200c416881c910f20b4c05f84b5045a073c00180bb01de1674188810d067606f2061c015000621e4168800101f20b4c0759035099a011200ac00300620b4400a887903920b4c05f8f990175005601882d1155a072443c82d3017e116425a800300023e642ae80c31f3e15dc00a40d7974e25d41598cb8819b17ac09f40978222090a03bc179199d0176001837900562594250845d027100c604b8003000200c402e80cd055a01da066c965000603ac070407781d60c2c2a0804480bb025c066803100ee088407d8103098e0dbc013828d121500c604b80cd00ee000402e820d094e000427184c51282035c0188f9e812f033403b80030136025c0d680de812f033403b800100ba083404b84a681bf259407188d680ef01dc0668879020e037c1684107800602ee2ae80ba80ef033403b8fe30cba041a022c1a50089041e066807705aa26d40e7837a81ff230c445838303250336000800300d2033401540558c721a8402a4095800602541b1847e81fb2d8405f405591be015446d407b8bee01ec65c8537196d038e43488750586038a07bc3871f66146c669409591ae025476a40e39152236c46188b70a36119c25940c3818e030c46f40e191be22a446d88b7038a235a066c8a911b6235c1558bde818700ac22e84a901523a6c74940bb894e031c01583790702044473f4045808a222a018c4e300ba273c28a810f0b7a00c202ec4e3098a01744e784bd0a1a1aaa05cc1dd020e1eb204bc4cd017101860308c0a808b20cc454880b012e234200ac0ab002a01147a240b9936a0236271808c812b237c049c8d70a6e236a039d03500e6185c04980950422027c00981e4813717e42fa8ba8811b05dc0c2407b8bee176c2ee8c6d196e06c464640678bd6235a030cc010c4630145e581c517b5000e43c8002801b0a7c113800d01fa026c6ba83d10185003626b800d19f900c60c3860a802b2f5c0578a408007005400081e705b616742c282d10392073c086806101760b4c018806b17a23b142858f8f1f3e114c1c0802b0712) (q (ReplayFast.packedGroup 6 0x66c0cb858f01160aa44ca837f044602cc1e68597082e0c1c6ba80da80c3175c085841880af3fb43f9405582ce039408586371e0500de0068b95003a00dc27184e709d22b1c04380a31ef500e65ca801d006e138c27384e9007e2b1c78b8087014500de7f3819d1bba1e14227801e806b02ec0488f02801b0e8c0068047059100360008035001a0bac42084970055003601a82eb006e003453283330ef603544808a751e9631e40ed821905060124425807100fe04d40118233055201dc4748038801b00d4175803700aa134c06880ab0be61c3c00680571dfe3b4202ac03505d617ac2f9806b0e1d00d603d899100c200dc01a84d3035629943bd80d102e6035453a8c791e96076c37a807f019500d6030807b006e2994199877b01aa240453a8f4b18f20a0c0ed8055009201c401a85f30e1e01fc09a802304660aa412c806908260d8c7c3407f899213ac13e407185063a9415884c9121d01262c380491545018603d885f00e201ec0308093006e01fc030808907a60dbc0d64093814a3b42044c5311da101fe0848061094a3b442fc8ce301ae246203dc03700f6037c53280050ef60aa41528a7502423d2c4878c7880f7184403d80a500fd01ee308807b0a8601fe0308ed080f705ac01b4071893e2152035c5b701290036055800c80cb05144eb825b00c901a604b82eb12f9019e2f581c11d5d015e26983d3029900c622a8057006206641a480f080af274c22a84cf0b3a00c445684e700ae0a9c059400d8bd6186c4598a6d03820032030c093015900de023803680a708bc7f5403780a600dc07c4053907a00de1d182c900a6037c0308037064e03dc35d403785d60c9c00981bb00ce0aa4532803680cf004c0dd8067064e11bc4d080e301dd019e17582b700e22994015834d06d22c24070858500be209c117885080c3004c034831d00c207444bc8a6504ae3d2a030c069063a019c00981bb03ce01fc03082a914ca24cc49c87890f1622ec03d406180d602dc030407f856e29944998a730a360bf4015407b865217cc38a87170c3a1b4459e8bfd0fca108c13b80fa80d3019c0448067002606ec03482a9018901a60338013037603f47e2802b00d201ec061807e81fb019c00981bb056e0316532802b06d2031476a85f914dd019e08680df00ce0aa407e410d81be043400981bb01c63f12086c013037608ec7e241038c7e26ba05bc495016d03de062802a80a71fe417587fa8027004c07b805281ff01f475940f780260376001898a818b127c06e40898112043201cc98105e2297a009c0130072037a009c01301fd02b6526831d11f9018600180ab066629943bd8f59052a063c20681110be61c5438b861d0da216d42c9860b09b613f4030892280270314154801314ca02b41758092815b000c05640c581ee004a041c495151500de42888630bf20312009c0371176004c01b88bb020500de041803701060aa44a181250f25020e1d1808282231524205410d81ba00aa041c0831f8a07044bb401380261aea041c0030026020c42285f31da21c5438b85f90c3a1b4441e884d106e2cf477183330ed5041e41e8225107d020e00980030be61c3c1a8802b06d2020c4e2410380260406001884481ff000c2b840378aba0aa410b820f006e2bfc13340fb83223c1a07bc00300cd03761b48772819311943f2408f88d60372009c001011e004c272846e816f27241948908811f000406f80130006023c15480f7091615c4237814501f603fc064810105d61fec432885710c621741938595016d040607f884b01fa13342458f7314c103fe2f480bf01fe0bac3fd854310ae218c193802681ff17a43218849107a009c07eca65015903ee154858905b2071c01b86968193032403740f7811e000c0098f4708de03dc06780fb01fa0bac19387fa81fb0ccc05640fb81f60bac4318543108503ee3218ed081ef15c423780bf048a03ea047c08f01ee038e001848b099a038a07bc00300261574039802b0aba15c423780f712cd03ee41e80f985d6215a07bc0671da20d446708369095a0bac41e408f811e000c077c02b093a02fe0a18858811f004c0018379005615742b88109094e388473f8dcd059a0dac351403f856a0a944f280b2802702fc15887931ebe00dc01f819f05ae023c06f80130d2d02fe01c80bf01be01c615b8a65151a01c47b440bf807202fc06fd025106a118a05fc003056e03bc5328a8d069a038430085850b8a0ed406f86070a2202fc25383e116660e341f1843c81e73f642c681a7190a114c196860b0a123d72077c5d308b6114c05182ff0c15038e23e830917ca11ea070cc850606174206fc0051fee138c00184c501be1674038806f094e144a06fc00509c6131430584bf066a0cdc09984bd021e008c0128a0b136a08c425387ad07e5037618e86208087070402140d7827a21c2064c4c70191034e563826307c902e60ee82e10b3a161415882a7057217341ab83371e3606542768c79017102b63fc831d106d02367f384d102c20632037c4cd00de023405640cf8b123e7a066c3690055032e0118134818701f41fb40bf8546075421e409181222b1a05dc19d09a21d22056c06f136902ae2488435064e0902054c4fb082902962fb85f915d9026e21982348133271418d8a6880db15140364097930e295203bc52d00ed0256483888114d5) (ReplayFast.packedGroup 6 0x403d40558bda17fa024c01310660c6c03482531b710006000806a808f20cc009806906363aba007c4850212022c3f94003808e003c3b282f505f21e1c001877e808f1d94177800f808e00043b2800f0f360bac3c840478eca011c3cc878f05e2000c3c040478eca0bac3cc40359ef6001419b8034808b0abc1a9402586123f0423e402386363fe200fcfeb00e6000c0e0803a802721d4428801185d6011c01d400980120fa2006c2b101e5001e29a800c800b01147fb84e3002200140cc831f033e02cc30585a509e2157400640058022007c2718005098a08340098007097e182c19b80a3097a04cc087878500ea129a003c4e3002613140028007013a045404f8011072e116c2d58573041a3e7c2534007800e004400f805c800f0e5c0088ff70b860364197800702d61182009c39709c6004c78b860b051203640464013872e004400f818b0145004600f84e3000a131405880a1015e00441cb842b089e020c08a4011815e007c2718005098a06740248115085610dc288860b008e016c1a4802300221b1c764805700261a5c02a401f89c600142628089004a12f400f83d91396011c03784a6803f13140448ff7004a3cf400f4089939e3fdc09381e1098a0582012c4c501a1007e26284e3000a273c25e83df004a04cc355809d003e0faa043c5670bde232402c859880fb0b3c15f88688013060c004403b909e00ec022405980b22372039c045000200b2031c8a91456202a02ac0551045005621f8420801b003446880150d76040201dc00f0ae1006e0228869001e2182006c00d10d2003400d880b008a000401d800d11523aac0068045007622a4016807f109e20cc46b84cf113e03d47068f2111b9012e59782cf0cee1b6c01ec99311b500ee01d800d008a012c46f83e70036227c00088d701ea0da401e80cf11ba1db436a86e11186014602888da807b2cbc08483791b7d00ee006883307ce003400d808700e6011404488df011e235c15b807d07ce227c1b48091028a018c01d803d1b050246001821702060e446cd8cff074a1a4c75a8d92811f000c006805e8113021c001800d00be16b403e800d113e110c46b80f507ed021e006882305d2011c427400d808a000400d800d0ae101fe15b80e8803701147bd801b0c0e3772016c0df06ca213a00dcf7b0c563f9c00d80d90659006e0228f7b014202c405380af00fe09440168401017610c4041830d08a610ac268801b0c05020e0468034805b02bc022862b00fe02c405384d1005a020c0b080d28107054c022407f808a139c6ee4045808a262a03dc33f131501de16081c11fd608740aa86d5052a19ac52e834c80eb009450589b507b901c60c7861280db0ccc525406b81ba17c2034c833043a21d202dc5070d56016a02fca7b1065015e011801103ad009e2fc802680ab015435f81ed1a4101560fa81e903f2349a029c58900a62e6c0dd826f04d201e410c814f1eb61e32029c6710cf219ac327878d029e086403c8718809b2fc44c9404989c20f2c08a40278bd6009a021c1c100a500fe28d853b0382030201cc04d198e1104632403789ba023a017c5eb1e1100b606c80b308a60aea010c21d008624aa007c0010746003a00bc08b0b0e265426b80690fe5003e006800f002e18ac15480de802f003400b802109aa003c06f82a90a5e1f7c532860306a611bc2c4818f00be00dc2fa85eb005a20f43f286cd0dae0b9c015402d85d603e40178850802f003c06f800d0552268c1bf81b500ea163c5328f291e8e0d4c0348238801f003400780df002e3dec3158145050e02ec0c3808d066600d200bc0df001e00342f5802109aa00b40dc8f591f320cac02f8039002e296c4128681106d005e007800d004213540168f9900be00e441e80cd002d00e61758e0d104d00b6237852f005a063c01b852f001e00e4064883c8073032407c402d801a037c390800f00423ca4297877b069e0d4c3a6832b052a047c01685f3006f020c48b402d8e1e1c54318861d17fa03e453480991412294a010c52f004203e411280be8043041c297400f801a003c01c80de802f17cc38786d7155614ac42582eb0501003e00b800f02e6003402f8aab06c62ca200bc91701061aea007c037001a135c752800d172a003400b84d7001e037c0cd8197004200b41a68055065900b601f80b48043005c006800b0136008401684a500be17d40a485f30db21c3c02486af1b6e36d403b823d138e11c44e4404980da0b347688249104900b602f800d029203ac0ae85f30db2129403d870f0376092c3578077138e27347d18fe51575008602f85f502920a54036807a802f003400b877b004200b200bc01706c6017c0a48aaa807f13ac423402d80920d3a00bc00d09ae3a9400684d7067e04f41a78353066a0524015802d19fa059404382bb03ce039c2508f05017e0dac6a88de71c1e005c6de402d80560524006834f066e0d4c26b833f027a037c03584ab03ce00fc0388f051b56008c05f805706d635446f38e0f005a387a036c0ef001a002c03686bb05960b346bb80be80f7409c006800b15a601dc036c84b0be61c5430e806c80ef1abc17585e30aa101b603685b50b2a04145598b41159901c6199833709ae33f40b380e500aa3c0a035c94b0301015627583cb09f10126199833700aa021c02480a280ab135c02a8cfc80d3))) (q (q (ReplayFast.packedGroup 6 0x401d800d000a00240058013058223740348833064a001c1de85f50bde1d842ff8fbd1fea19a40ba811f0986232446b83c51c1a019c13a8eb2801f002400688dd000a002c03480131066000401d8007077a22dc2f780231fea1ad4362811f001e135c26188c9095e00540c7896517cd0056000803b000a003446e80091066002c009806911a23fd400385ef077a047c00784d70986232425780230da2259427e400f800200ec002800d11ba002441988d1064a001c2fa85ef11520164265863b002a259403840099572235c00383bd001a22a402c80090e7a004a004c005116e234400688dd0bea000401d85ef063218e43588fcf1185001e0078219001a2374000803b000e202c1938008800f001c02b888b002e237c158800f0432001400688dd000200ec46b901d063204ec0094017801a23740078219116e005c37486a111ae406444f4017801a237479f88d6801f015c4458007116e001446880010076003c0dd894311be235c0df882305523c7c454836d091a230a007c0571116001c000803b11ae016c15480170632003c0094017801a237445b85f5000200ec2f785ff0b7e19ec454807d06fe2cba007c0571116001c538805a800f000402f80010076001c00982c1001a237441985f500ae222c2f78fbd118a011a004d01d11ad001e00688dd1066000401d8325000a17d42f7800b165e005a002c001001a003c0048005000e018c02c88a911ba235c02f851d005e2c82003c00d001e001402c88a911ba001c46b851d1f3e163446f802b018e0da464387350a49001e46b8005119222dc234800900022cbc00788a909e2003446e851d000e06c200ac00100760c9400688dd0bea22dc6d78055023e04b4346892b0025002600788a911ae00bc002800d11ba235c02b888b033a134400788a909e20164004816700f2001c81b4009801a003c02c88c9002a235c02b888b1152002446e8001023e055c00c86c10d861a8435286eb1f661db473e81b700be16bc3c988de8033003400788c911522374753846b1185005646b8057111613440ce8165023e20c403c800f115200bc4618005001a237445488c900b211ac1fa8f571d4d003e0048057111613c400688dd000200ec007801510660c9446b801d003100560ce84cf1346163c04580851f4e0a84247808d17d60182007ceab001a237446b800f000200ec405832709e220cc02f801e801f003446e8001165e235c28e88c30056133c06881ab00be237c06385270daa1b84028400980ae222c0008009001e03ac00a858f004e022c41840279f3e2cba00ac00f0012015c445800d000200ec00a86d50cd6009c009802d1e8e1004195880b165e02f40378028804f003c02b888b001200040138b2f1f3e09845324027802a1b5435e88a9001e03ac00480571116003446e84d1033a20c40b2835504ca047c4648f2915aa22da007c0090376015c44580010076003c00a86df0cf601f4193880b10d20ba42008822801f015c4458009001a23740dd85f5000200ec2f7800f10160c9c00bc67500f9003e267819d001e3e9a00ac8d7001a23740dd80311f65002600688dd11ae14740dd80571116000401d883303a20c9400a88df0012004c03482c1002e01f420d8bc90cee14d433386eb00fe3acc79f83ed1151005e00480131066235c278800d11ba015c44580010076005c013880a8013005446f8001007620cc0e8800d11ba235c28e81bb00ae222c00480eb002e2cbc0d588a900c600bc59080591ed203b431a4009800200ec00a88df10d20afc1c8800d001220cc46b88dd08360d8c2088031915200be1b4889e802b000401d8833064a003446e88d7037613c42d68015003f01f433b86db000e007a00ac00103a220cc46b8057111613c400688dd00761d9c00b880b1186009c00980150b2221a4063861908d601944644027800e010a00bc0eb064a13c441880170033004c0038076802f007400c804109162fa200ac0010c060f942668b2e801b235c00688df00ae222c000803b002a005c43482bf004e004c1998a4b00be00c43268665005e05cc025402f8002017c419805711160ccc405803b1152018c07f803304320a541898487009d009e000802d11b600342fc801711be009c000805f13261a84419880b007617bc5ec4027802e202c02b888b0b120aa47a38b130656063c0178027118500be00b880b002a000401d8b2f00a5009e000803b0bde3e7c39588d1006e232200bc001007600f400982c100ae222c00a800d11be21a400b805f172a22a446d80c705d20134411802701d61c8445b85b1006a12a200bc0571116162479488b710d200f40098015001a00043b388db018e009c4548017005d00f600080571116003446f806d00be00c437c833314ca2e547bd8295018e22a45fe88d080631a8401e401580ae222c000803b064a0c64419806d00250036000803b10d20b142c2859d0af60ef400680571116235c4548a9d11b60054015400d80ae222c000805d11ae00342698f3d1066000401d803100260c642fc88db007e00aa006c001007600c400982c1005600342c288b712ca05fc23a8ebf101500c602b888b0102003602b888b0ece00c4006405d877e017a02dc001005900be162803a801b235c02b888b000200ec05c859d000a14d400688691192230c02f82bf0bee11ac01788da80af) (ReplayFast.packedGroup 3 0x234446480590bea000401d85ef1186235c434846b03862bea004c8d70006001400688dd000200ec005800f00be00242548f8b082a03ac1b18ff100f90026005800d11ba001446880070002002401d400f8016003446e800511a2001c001800100762d14004400b8006000401d8325064e20cc5fa880a8013021c46140078002000c26980d111ae001c01d8833001a23740638e0c800f06ac001c0010076000c4058327165e001445b88d1001a23742fa85ef0c721ac47d188c28007001c45b8005001a2374000803b001220cc00580130582000c45480590996235c02f836d0042012420d811f0add000e26b8003001e)) (q (ReplayFast.packedGroup 2 0x340028003000e002c00483270632202c00987d30e7a12a40544009800a23440048001007617bc00688dd000e17d4001800b098e00e402b888b0ece003c1de8185081e130c26d84eb095213fc012818f1e5201142c8400f801a23742fa800911be000401d85ef0e0e1bac20f88da8017003446e8007000a) (ReplayFast.packedGroup 0 0x6c00880010076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23918 : (runProg 6 (evenMask 217) (s23918,get4 s23918 0) p23918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h64 h76 h94 h100 h114 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23918 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,(R Z5233 u124 124),Z997,Z997⟩,⟨Z1956,(R (R Z5641 u114 114) u124 124),Z1956,Z1956⟩,⟨(R u126 Z3207 126),Z7388,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z269,(R (R Z4831 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1149 7),Z5344,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2188 u122 122),(R Z5754 u107 107),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3586,Z7815,Z3586,Z3586⟩⟩,⟨⟨Z485,Z4939,Z485,Z485⟩,⟨Z1455,(R (R Z5437 u91 91) u114 114),Z1455,Z1455⟩,⟨(R (R Z2480 u46 46) u64 64),Z6724,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R u71 Z739 71),(R Z5083 u115 115),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5525 u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2770 u113 113) u125 125),Z6924,(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,Z4139⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4765 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1051,(R (R Z5252 u100 100) u114 114),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z5664 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3341,Z7562,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4849 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5361 u100 100) u124 124),Z1210,Z1210⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R Z5794 u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3672⟩,⟨⟨Z602,(R Z4956 u91 91),Z602,Z602⟩,⟨(R u62 Z1515 62),(R (R Z5458 u91 91) u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2522 57),Z6793,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3875⟩,⟨⟨(R Z805 u76 76),(R Z5135 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1826,(R Z5574 u114 114),Z1826,Z1826⟩,⟨Z2855,Z7041,Z2855,Z2855⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5290 u124 124),Z1079,Z1079⟩,⟨Z2041,(R (R Z5682 u100 100) u115 115),Z2041,Z2041⟩,⟨Z3422,Z7623,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4873 u12 12) u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5386 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2345 u125 125),(R (R Z5841 u114 114) u124 124),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3737⟩,⟨⟨Z655,(R Z4982 u107 107),Z655,Z655⟩,⟨(R u28 Z1611 28),(R Z5481 u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2672,Z6833,Z2672,Z2672⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z882,Z5195,Z882,Z882⟩,⟨Z1876,(R Z5599 u107 107),Z1876,Z1876⟩,⟨Z2911,Z7153,Z2911,Z2911⟩,(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R (R Z4807 u12 12) u76 76) u91 91) u114 114),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1115,(R Z5323 u91 91),Z1115,Z1115⟩,⟨(R Z2079 u100 100),(R Z5702 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3524,Z7714,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z398 1),Z4905,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),Z5412,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2429,Z6095,Z2429,Z2429⟩,Z3784⟩,⟨⟨Z696,(R (R Z5000 u100 100) u124 124),Z696,Z696⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5504 u91 91) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R (R (R (R Z2716 u100 100) u114 114) u115 115) u124 124),Z6872,(R (R (R (R Z2716 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z2716 u100 100) u114 114) u115 115) u124 124)⟩,(R (R (R Z4041 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z966 u115 115),(R (R Z5213 u91 91) u107 107),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1921,(R (R Z5619 u107 107) u114 114),Z1921,Z1921⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4676 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4747 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1009,(R Z5238 u107 107),Z1009,Z1009⟩,⟨Z1963,(R Z5648 u124 124),Z1963,Z1963⟩,⟨(R u127 Z3257 127),Z7440,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z289,(R (R Z4835 u12 12) u76 76),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5348,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u59 59),(R Z5762 u114 114),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3594,Z7827,Z3594,Z3594⟩⟩,⟨⟨(R Z489 u76 76),(R Z4943 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1470,(R (R Z5441 u91 91) u124 124),Z1470,Z1470⟩,⟨Z2489,Z6740,Z2489,Z2489⟩,Z3841⟩,⟨⟨(R u71 Z746 71),(R (R Z5093 u91 91) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5529 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),Z6966,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4257⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4771 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1058,(R (R Z5256 u100 100) u124 124),Z1058,Z1058⟩,⟨(R u7 Z1997 7),(R Z5668 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3357,Z7582,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4857 u12 12) u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1219,(R Z5367 u114 114),Z1219,Z1219⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R Z5812 u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,Z3679⟩,⟨⟨Z631,(R (R Z4964 u91 91) u124 124),Z631,Z631⟩,⟨(R u62 Z1520 62),(R (R Z5464 u91 91) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2585 u54 54),Z6810,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3879⟩,⟨⟨(R Z809 u76 76),(R Z5151 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1830,(R Z5582 u124 124),Z1830,Z1830⟩,⟨(R u127 Z2866 127),Z7075,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1087,(R Z5308 u124 124),Z1087,Z1087⟩,⟨Z2047,(R (R Z5687 u100 100) u114 114),Z2047,Z2047⟩,⟨Z3451,Z7635,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1291 28),(R Z5395 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2382 126),(R (R Z5854 u114 114) u115 115),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3756⟩,⟨⟨(R Z675 u46 46),Z4987,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1640,(R Z5485 u91 91),Z1640,Z1640⟩,⟨Z2677,Z6838,Z2677,Z2677⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z892,(R Z5199 u107 107),Z892,Z892⟩,⟨Z1898,Z5604,Z1898,Z1898⟩,⟨Z2920,Z7165,Z2920,Z2920⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4811 u12 12) u76 76) u91 91) u124 124),Z194,Z194⟩,⟨(R Z1124 u94 94),Z5329,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5718 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3534,Z7728,Z3534,Z3534⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4923,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u28 Z1396 28),(R Z5420 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u127 Z2437 127),Z6219,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3805⟩,⟨⟨(R Z703 u94 94),(R Z5036 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,Z5511,Z1724,Z1724⟩,⟨Z2735,Z6877,Z2735,Z2735⟩,Z4052⟩,⟨⟨(R u28 Z972 28),(R Z5218 u91 91),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1925,(R Z5626 u114 114),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7270,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4696 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4754 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z5242 u115 115),Z1019,Z1019⟩,⟨Z1971,(R Z5655 u100 100),Z1971,Z1971⟩,⟨Z3319,Z7465,Z3319,Z3319⟩⟩,⟨⟨Z296,(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5353 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z5770,Z2245,Z2245⟩,⟨Z3615,Z7843,Z3615,Z3615⟩⟩,⟨⟨Z509,(R Z4947 u115 115),Z509,Z509⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5446 u91 91) u100 100),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2501 u128 128),Z6752,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3860⟩,⟨⟨Z762,(R Z5118 u107 107),Z762,Z762⟩,⟨(R (R Z1817 u107 107) u115 115),Z5544,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2821 u114 114),Z6987,(R Z2821 u114 114),(R Z2821 u114 114)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4777 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z5271 u114 114),Z1070,Z1070⟩,⟨(R u71 Z2013 71),(R (R Z5673 u100 100) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,(R Z5376 u114 114),Z1223,Z1223⟩,⟨(R Z2316 u46 46),(R (R Z5823 u114 114) u115 115),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3710⟩,⟨⟨Z644,Z4971,Z644,Z644⟩,⟨Z1582,(R (R Z5468 u91 91) u115 115),Z1582,Z1582⟩,⟨(R Z2635 u59 59),Z6814,(R Z2635 u59 59),(R Z2635 u59 59)⟩,(R (R Z3978 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5178 u114 114) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5590 u100 100),Z1834,Z1834⟩,⟨Z2885,Z7080,Z2885,Z2885⟩,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1100 u54 54),(R (R Z5315 u91 91) u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2059,(R (R Z5691 u100 100) u124 124),Z2059,Z2059⟩,⟨Z3458,Z7668,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z5400,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R (R Z5860 u114 114) u124 124),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3762⟩,⟨⟨Z679,(R Z4992 u100 100),Z679,Z679⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5490 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2681,Z6859,Z2681,Z2681⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),(R Z5203 u115 115),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1903,Z5610,Z1903,Z1903⟩,⟨(R Z2928 u128 128),Z7175,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4816 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5334 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2159 u46 46),(R (R Z5738 u114 114) u115 115),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3563,Z7799,Z3563,Z3563⟩⟩,⟨⟨Z458,Z4927,Z458,Z458⟩,⟨(R u28 Z1403 28),(R (R Z5425 u91 91) u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2454,Z6587,Z2454,Z2454⟩,Z3823⟩,⟨⟨(R u7 Z710 7),(R (R Z5045 u114 114) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5515 u114 114),Z1732,Z1732⟩,⟨(R Z2744 u54 54),Z6886,(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u28 Z978 28),Z5224,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5632 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u28 Z3091 28),Z7283,(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R Z4714 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4759 u12 12) u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5247 u100 100),Z1023,Z1023⟩,⟨Z1975,(R Z5659 u100 100),Z1975,Z1975⟩,⟨Z3328,Z7485,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,(R (R Z5357 u100 100) u114 114),Z1203,Z1203⟩,⟨Z2253,(R (R Z5781 u115 115) u124 124),Z2253,Z2253⟩,⟨Z3642,Z7851,Z3642,Z3642⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4952 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 Z1507 62),(R (R Z5450 u91 91) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2506 u128 128),Z6760,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3866⟩,⟨⟨Z794,(R Z5127 u100 100),Z794,Z794⟩,⟨Z1822,(R Z5555 u107 107),Z1822,Z1822⟩,⟨(R Z2850 u63 63),Z7012,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4786 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z5277 u107 107),Z1075,Z1075⟩,⟨(R u71 Z2021 71),(R (R Z5677 u100 100) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3390,Z7609,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1228,(R Z5380 u124 124),Z1228,Z1228⟩,⟨Z2330,(R (R Z5830 u115 115) u124 124),Z2330,Z2330⟩,Z3716⟩,⟨⟨Z650,Z4976,Z650,Z650⟩,⟨(R u127 Z1594 127),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2668,Z6818,Z2668,Z2668⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5188 u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1838,(R Z5594 u100 100),Z1838,Z1838⟩,⟨(R (R Z2904 u54 54) u64 64),Z7145,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4516⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5319 u91 91),Z1105,Z1105⟩,⟨Z2072,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2072,Z2072⟩,⟨Z3498,Z7707,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4894 u12 12) u76 76) u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1342 28),(R (R Z5406 u114 114) u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2396,Z5963,Z2396,Z2396⟩,Z3778⟩,⟨⟨Z685,(R (R Z4996 u100 100) u114 114),Z685,Z685⟩,⟨(R u1 Z1672 1),(R (R Z5496 u91 91) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2685,Z6865,Z2685,Z2685⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z916 u114 114),(R Z5209 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1911,Z5614,Z1911,Z1911⟩,⟨(R u57 Z2936 57),Z7222,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4640⟩⟩,⟨⟨⟨Z247,(R (R Z4827 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5340 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R (R Z5745 u115 115) u124 124),Z2180,Z2180⟩,⟨Z3569,Z7809,Z3569,Z3569⟩⟩,⟨⟨Z473,Z4934,Z473,Z473⟩,⟨(R u28 Z1412 28),(R Z5433 u91 91),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2472,Z6691,Z2472,Z2472⟩,Z3828⟩,⟨⟨(R u7 Z723 7),Z5074,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5521 u100 100),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2761,Z6911,Z2761,Z2761⟩,Z4108⟩,⟨⟨(R u28 Z984 28),(R Z5229 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1951,(R Z5636 u124 124),Z1951,Z1951⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7375,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4735 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4740 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z5235 u100 100),Z999,Z999⟩,⟨Z1959,(R Z5643 u115 115),Z1959,Z1959⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7390,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z270,(R (R (R Z4832 u12 12) u76 76) u114 114),Z270,Z270⟩,⟨(R u71 Z1158 71),Z5345,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R (R Z5755 u107 107) u114 114),Z2194,Z2194⟩,⟨Z3589,Z7817,Z3589,Z3589⟩⟩,⟨⟨Z486,(R Z4940 u100 100),Z486,Z486⟩,⟨Z1461,(R (R Z5438 u91 91) u115 115),Z1461,Z1461⟩,⟨Z2484,Z6725,Z2484,Z2484⟩,Z3837⟩,⟨⟨(R u71 Z740 71),Z5084,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,(R (R Z5526 u100 100) u114 114),Z1773,Z1773⟩,⟨(R (R Z2771 u113 113) u125 125),Z6951,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4766 u12 12) u76 76) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R (R Z5253 u100 100) u115 115),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5665 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3351,Z7567,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4851 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1212,Z5363,Z1212,Z1212⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5798 u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3674⟩,⟨⟨Z609,(R Z4959 u91 91),Z609,Z609⟩,⟨(R u62 Z1516 62),(R (R Z5459 u91 91) u115 115),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2576,Z6795,Z2576,Z2576⟩,Z3876⟩,⟨⟨(R Z806 u76 76),(R (R Z5136 u100 100) u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1827,(R (R Z5575 u114 114) u124 124),Z1827,Z1827⟩,⟨(R u127 Z2859 127),Z7068,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4791 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R Z5296 u124 124),Z1081,Z1081⟩,⟨Z2042,(R Z5683 u100 100),Z2042,Z2042⟩,⟨Z3425,Z7624,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z4874 u12 12) u76 76) u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5388 u107 107) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z5845 u115 115) u124 124),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3738⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨(R u28 Z1612 28),(R (R Z5482 u91 91) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2674,Z6834,Z2674,Z2674⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z883,(R Z5196 u100 100),Z883,Z883⟩,⟨Z1879,Z5600,Z1879,Z1879⟩,⟨Z2914,Z7154,Z2914,Z2914⟩,Z4540⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R Z4808 u12 12) u76 76) u91 91) u115 115),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1118,(R Z5324 u91 91),Z1118,Z1118⟩,⟨(R Z2081 u100 100),(R (R Z5703 u100 100) u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3525,Z7716,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z415 65),Z4908,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1349 28),(R Z5413 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u127 Z2430 127),Z6155,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3789⟩,⟨⟨(R Z699 u94 94),(R Z5010 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,(R (R Z5506 u91 91) u124 124),Z1712,Z1712⟩,⟨(R (R (R Z2717 u100 100) u115 115) u124 124),Z6874,(R (R (R Z2717 u100 100) u115 115) u124 124),(R (R (R Z2717 u100 100) u115 115) u124 124)⟩,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5214 u91 91),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1922,(R Z5621 u107 107),Z1922,Z1922⟩,⟨(R u57 Z2946 57),Z7266,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4680 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4749 u12 12) u76 76) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1012,Z5239,Z1012,Z1012⟩,⟨Z1965,(R Z5650 u124 124),Z1965,Z1965⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7457,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z293,(R (R (R Z4836 u12 12) u76 76) u124 124),Z293,Z293⟩,⟨(R u71 Z1167 71),Z5349,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z5764,Z2242,Z2242⟩,⟨Z3595,Z7828,Z3595,Z3595⟩⟩,⟨⟨(R Z490 u76 76),Z4944,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1472,(R (R Z5443 u91 91) u100 100),Z1472,Z1472⟩,⟨Z2491,Z6741,Z2491,Z2491⟩,Z3854⟩,⟨⟨(R u71 Z748 71),(R Z5095 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5530 u100 100) u124 124),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 Z2812 126),Z6974,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4259⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1060,(R Z5266 u124 124),Z1060,Z1060⟩,⟨(R u71 Z2007 71),(R Z5669 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1220,Z5369,Z1220,Z1220⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5817 u114 114),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3696⟩,⟨⟨Z632,Z4966,Z632,Z632⟩,⟨Z1553,(R Z5465 u91 91),Z1553,Z1553⟩,⟨(R Z2586 u54 54),Z6811,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3881⟩,⟨⟨(R Z810 u76 76),(R (R Z5159 u107 107) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1831,(R Z5587 u100 100),Z1831,Z1831⟩,⟨(R Z2874 u115 115),Z7077,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4795 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5310 u124 124),Z1088,Z1088⟩,⟨Z2050,(R (R Z5688 u100 100) u115 115),Z2050,Z2050⟩,⟨Z3452,Z7662,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1300 28),(R Z5397 u114 114),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2384 126),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3757⟩,⟨⟨(R Z676 u46 46),Z4988,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5486 u91 91) u124 124),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2678,Z6856,Z2678,Z2678⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z895,Z5200,Z895,Z895⟩,⟨Z1899,(R Z5606 u124 124),Z1899,Z1899⟩,⟨Z2923,Z7167,Z2923,Z2923⟩,Z4560⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4813 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5330,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z5729,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3545,Z7774,Z3545,Z3545⟩⟩,⟨⟨Z440,Z4924,Z440,Z440⟩,⟨(R u28 Z1398 28),(R Z5421 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u127 Z2441 127),Z6245,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3806⟩,⟨⟨(R Z704 u94 94),Z5038,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R Z5512 u107 107),Z1726,Z1726⟩,⟨(R Z2740 u54 54),Z6878,(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z4060⟩,⟨⟨Z973,(R Z5219 u91 91),Z973,Z973⟩,⟨Z1928,Z5628,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7273,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4700 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4755 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1020 u92 92),Z5243,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1972,(R Z5656 u100 100),Z1972,Z1972⟩,⟨Z3321,Z7470,Z3321,Z3321⟩⟩,⟨⟨Z297,(R (R (R Z4841 u12 12) u76 76) u100 100),Z297,Z297⟩,⟨(R u71 Z1175 71),(R (R Z5354 u100 100) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R Z5772 u124 124),Z2247,Z2247⟩,⟨Z3619,Z7844,Z3619,Z3619⟩⟩,⟨⟨(R Z514 u12 12),Z4948,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5447 u91 91) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2503 u128 128),Z6756,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3861⟩,⟨⟨Z774,Z5120,Z774,Z774⟩,⟨Z1819,(R Z5545 u114 114),Z1819,Z1819⟩,⟨Z2825,Z7009,Z2825,Z2825⟩,(R Z4305 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4782 u12 12) u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R Z5272 u115 115),Z1072,Z1072⟩,⟨(R u71 Z2016 71),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,Z7605,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4864 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,(R Z5377 u115 115),Z1224,Z1224⟩,⟨(R Z2318 u46 46),(R Z5824 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3712⟩,⟨⟨Z646,Z4972,Z646,Z646⟩,⟨(R u127 Z1583 127),(R Z5469 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2637 u59 59),Z6815,(R Z2637 u59 59),(R Z2637 u59 59)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5180 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5591 u100 100),Z1835,Z1835⟩,⟨(R (R Z2899 u54 54) u64 64),Z7081,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u54 54),(R Z5316 u91 91),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2064,(R (R (R Z5693 u100 100) u114 114) u115 115),Z2064,Z2064⟩,⟨Z3470,Z7680,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z5401 u124 124),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),(R (R Z5864 u115 115) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3763⟩,⟨⟨Z680,(R (R Z4993 u100 100) u107 107),Z680,Z680⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5492 u91 91) u124 124),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2682,Z6860,Z2682,Z2682⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z5204,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1905,(R Z5611 u114 114),Z1905,Z1905⟩,⟨(R Z2929 u128 128),Z7176,(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4822 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5335 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u46 46),(R Z5740 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3564,Z7801,Z3564,Z3564⟩⟩,⟨⟨Z459,(R Z4931 u114 114),Z459,Z459⟩,⟨(R u28 Z1405 28),(R Z5427 u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2459,Z6623,Z2459,Z2459⟩,Z3824⟩,⟨⟨(R u7 Z716 7),(R Z5048 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R Z5516 u115 115),Z1735,Z1735⟩,⟨Z2748,Z6901,Z2748,Z2748⟩,Z4092⟩,⟨⟨(R u28 Z979 28),Z5225,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5633 u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7285,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩,(R Z4722 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4761 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5248 u100 100),Z1025,Z1025⟩,⟨Z1976,(R Z5660 u100 100),Z1976,Z1976⟩,⟨Z3331,Z7490,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4845 u12 12) u76 76) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1205,(R (R Z5358 u100 100) u115 115),Z1205,Z1205⟩,⟨Z2254,(R Z5784 u124 124),Z2254,Z2254⟩,Z3647⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4953 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u62 Z1509 62),(R (R Z5451 u91 91) u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2509 57),Z6767,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3868⟩,⟨⟨Z798,(R Z5128 u100 100),Z798,Z798⟩,⟨Z1823,Z5562,Z1823,Z1823⟩,⟨(R Z2851 u63 63),Z7014,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4347 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5278 u107 107),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3413,Z7610,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1231,(R Z5382 u107 107),Z1231,Z1231⟩,⟨Z2336,(R Z5833 u124 124),Z2336,Z2336⟩,Z3719⟩,⟨⟨Z651,(R Z4979 u100 100),Z651,Z651⟩,⟨(R u127 Z1595 127),(R (R (R Z5476 u91 91) u107 107) u115 115),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2669,Z6824,Z2669,Z2669⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z864,(R Z5190 u124 124),Z864,Z864⟩,⟨Z1839,(R Z5595 u100 100),Z1839,Z1839⟩,⟨Z2905,Z7147,Z2905,Z2905⟩,(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,(R Z5320 u91 91),Z1108,Z1108⟩,⟨Z2076,(R (R Z5698 u100 100) u115 115),Z2076,Z2076⟩,⟨Z3503,Z7708,Z3503,Z3503⟩⟩,⟨⟨Z386,(R (R (R (R Z4896 u12 12) u76 76) u115 115) u124 124),Z386,Z386⟩,⟨(R u28 Z1343 28),(R Z5408 u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2401,Z6035,Z2401,Z2401⟩,Z3780⟩,⟨⟨Z687,(R (R Z4997 u100 100) u115 115),Z687,Z687⟩,⟨(R u65 Z1689 65),(R (R (R Z5497 u91 91) u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2686,Z6866,Z2686,Z2686⟩,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z938,(R (R Z5210 u91 91) u100 100),Z938,Z938⟩,⟨Z1914,(R Z5615 u124 124),Z1914,Z1914⟩,⟨(R u57 Z2942 57),Z7223,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4652 u114 114)⟩⟩,⟨⟨⟨Z265,(R (R Z4828 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1145 7),Z5341,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z5748 u124 124),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3570,Z7810,Z3570,Z3570⟩⟩,⟨⟨Z476,(R Z4935 u124 124),Z476,Z476⟩,⟨(R u28 (R Z1415 u12 12) 28),(R (R Z5434 u91 91) u107 107),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6695,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3829⟩,⟨⟨(R u7 Z725 7),(R Z5076 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5522 u100 100),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2766 u113 113) u125 125),Z6912,(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,Z4112⟩,⟨⟨(R u28 Z987 28),(R Z5230 u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1952,(R (R Z5638 u114 114) u115 115),Z1952,Z1952⟩,⟨(R u62 Z3183 62),Z7379,(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4745 u12 12) u76 76) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,Z5236,Z1000,Z1000⟩,⟨Z1961,(R (R Z5645 u115 115) u124 124),Z1961,Z1961⟩,⟨(R u127 (R u123 Z3255 123) 127),Z7393,(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨Z287,(R (R (R Z4833 u12 12) u76 76) u115 115),Z287,Z287⟩,⟨(R u71 Z1161 71),(R Z5346 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R Z5757 u107 107),Z2196,Z2196⟩,⟨Z3591,Z7823,Z3591,Z3591⟩⟩,⟨⟨(R Z487 u76 76),Z4941,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1464,(R Z5439 u91 91),Z1464,Z1464⟩,⟨Z2485,Z6726,Z2485,Z2485⟩,Z3839⟩,⟨⟨(R u71 Z742 71),Z5085,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,(R (R Z5527 u100 100) u115 115),Z1787,Z1787⟩,⟨(R u126 Z2800 126),Z6955,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4768 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5254 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1995 7),(R (R Z5666 u100 100) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3353,Z7570,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4855 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1213,Z5365,Z1213,Z1213⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R Z5800 u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3675⟩,⟨⟨Z628,(R (R Z4960 u91 91) u114 114),Z628,Z628⟩,⟨(R u62 Z1518 62),(R Z5460 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2581 u54 54),Z6806,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3877⟩,⟨⟨(R Z807 u76 76),Z5138,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1828,(R Z5578 u115 115),Z1828,Z1828⟩,⟨(R u127 Z2860 127),Z7071,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4792 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5301 u114 114) u124 124),Z1082,Z1082⟩,⟨Z2044,(R Z5684 u100 100),Z2044,Z2044⟩,⟨Z3428,Z7625,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1250 57),(R Z5391 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2377 126),(R Z5848 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3739⟩,⟨⟨Z658,Z4984,Z658,Z658⟩,⟨(R u28 Z1623 28),(R (R Z5483 u91 91) u115 115),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2675,Z6835,Z2675,Z2675⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨Z885,Z5197,Z885,Z885⟩,⟨Z1885,Z5601,Z1885,Z1885⟩,⟨Z2916,Z7163,Z2916,Z2916⟩,Z4544⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4809 u12 12) u76 76) u91 91),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1121,(R (R Z5325 u91 91) u124 124),Z1121,Z1121⟩,⟨(R Z2082 u100 100),(R (R Z5705 u100 100) u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3530,Z7723,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z418 65),Z4917,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5415 u124 124),Z1358,Z1358⟩,⟨Z2431,Z6183,Z2431,Z2431⟩,Z3801⟩,⟨⟨(R Z701 u94 94),(R Z5019 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1720,(R Z5509 u100 100),Z1720,Z1720⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6875,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R (R (R Z4043 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R Z5215 u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1923,(R (R Z5623 u107 107) u124 124),Z1923,Z1923⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4684 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4752 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1017 u92 92),Z5240,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1966,(R Z5653 u100 100),Z1966,Z1966⟩,⟨Z3317,Z7463,Z3317,Z3317⟩⟩,⟨⟨Z294,(R (R (R Z4838 u12 12) u76 76) u100 100),Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5350 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R Z5766 u124 124),Z2243,Z2243⟩,⟨Z3596,Z7835,Z3596,Z3596⟩⟩,⟨⟨Z491,Z4945,Z491,Z491⟩,⟨Z1487,(R (R Z5444 u91 91) u100 100),Z1487,Z1487⟩,⟨Z2495,Z6743,Z2495,Z2495⟩,Z3858⟩,⟨⟨(R u71 Z751 71),(R Z5099 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z5532,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u126 Z2813 126),Z6977,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4261⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4773 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z5268 u107 107),Z1064,Z1064⟩,⟨(R u71 Z2010 71),(R (R Z5670 u100 100) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4860 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1221,(R Z5371 u124 124),Z1221,Z1221⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,Z3707⟩,⟨⟨Z635,(R Z4967 u100 100),Z635,Z635⟩,⟨Z1554,(R Z5466 u91 91),Z1554,Z1554⟩,⟨Z2632,Z6812,Z2632,Z2632⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z811,(R Z5172 u114 114),Z811,Z811⟩,⟨Z1832,(R Z5588 u100 100),Z1832,Z1832⟩,⟨Z2878,Z7078,Z2878,Z2878⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4796 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1093,(R Z5313 u91 91),Z1093,Z1093⟩,⟨Z2054,(R Z5689 u100 100),Z2054,Z2054⟩,⟨Z3454,Z7663,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),(R Z5398 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2386 126),(R Z5857 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3759⟩,⟨⟨(R Z677 u46 46),(R Z4989 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5488 u91 91) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2679,Z6857,Z2679,Z2679⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z901,Z5201,Z901,Z901⟩,⟨Z1900,(R Z5608 u107 107),Z1900,Z1900⟩,⟨(R Z2925 u128 128),Z7168,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u94 94),Z5332,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z5730 u124 124),Z2151,Z2151⟩,⟨Z3550,Z7792,Z3550,Z3550⟩⟩,⟨⟨Z447,(R Z4925 u100 100),Z447,Z447⟩,⟨(R u28 Z1399 28),(R Z5423 u91 91),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u127 Z2443 127),Z6415,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3808⟩,⟨⟨Z705,(R (R Z5042 u114 114) u115 115),Z705,Z705⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨(R Z2741 u54 54),Z6879,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4080⟩,⟨⟨(R u28 Z975 28),(R (R Z5220 u91 91) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1931,Z5629,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7274,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4702 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1021 u92 92),Z5244,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1973,(R (R Z5657 u100 100) u114 114),Z1973,Z1973⟩,⟨Z3323,Z7481,Z3323,Z3323⟩⟩,⟨⟨Z298,(R (R (R Z4842 u12 12) u76 76) u100 100),Z298,Z298⟩,⟨Z1182,(R Z5355 u100 100),Z1182,Z1182⟩,⟨Z2248,(R Z5776 u114 114),Z2248,Z2248⟩,⟨Z3620,Z7848,Z3620,Z3620⟩⟩,⟨⟨(R Z515 u12 12),Z4949,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z5448 u91 91) u100 100) u114 114),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2504 u128 128),Z6757,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3862⟩,⟨⟨(R Z779 u12 12),(R Z5121 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,Z5547,Z1820,Z1820⟩,⟨Z2826,Z7010,Z2826,Z2826⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1073,Z5273,Z1073,Z1073⟩,⟨(R u71 Z2018 71),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,Z7607,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4865 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1225,Z5378,Z1225,Z1225⟩,⟨(R Z2319 u46 46),(R Z5825 u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3713⟩,⟨⟨Z647,(R Z4973 u114 114),Z647,Z647⟩,⟨(R u127 Z1588 127),(R (R Z5471 u91 91) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2666,Z6816,Z2666,Z2666⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5181 u114 114) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R Z5592 u100 100) u114 114),Z1836,Z1836⟩,⟨(R (R Z2900 u54 54) u64 64),Z7114,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u54 54),(R Z5317 u91 91),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2070,(R (R Z5694 u100 100) u114 114),Z2070,Z2070⟩,⟨Z3471,Z7683,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z5403 u114 114) u115 115),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u126 Z2393 126),(R (R Z5866 u115 115) u124 124),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3775⟩,⟨⟨Z682,(R Z4994 u100 100),Z682,Z682⟩,⟨(R u1 Z1663 1),(R (R (R Z5494 u91 91) u114 114) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z6861,Z2683,Z2683⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z914 u114 114),Z5205,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1908,(R Z5612 u115 115),Z1908,Z1908⟩,⟨(R Z2930 u128 128),Z7190,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5336,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u46 46),(R (R Z5741 u114 114) u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3566,Z7806,Z3566,Z3566⟩⟩,⟨⟨(R Z461 u12 12),(R Z4932 u115 115),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1407 28),(R (R Z5431 u91 91) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2461,Z6639,Z2461,Z2461⟩,Z3825⟩,⟨⟨(R u7 Z719 7),(R (R Z5049 u115 115) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,Z5518,Z1743,Z1743⟩,⟨Z2749,Z6905,Z2749,Z2749⟩,Z4096⟩,⟨⟨(R u28 Z981 28),Z5227,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5634,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7288,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4733 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4762 u12 12) u76 76) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5249 u100 100) u107 107),Z1032,Z1032⟩,⟨Z1977,(R (R Z5661 u100 100) u124 124),Z1977,Z1977⟩,⟨Z3335,Z7508,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,(R Z5359 u100 100),Z1207,Z1207⟩,⟨Z2256,(R Z5786 u124 124),Z2256,Z2256⟩,Z3649⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4954 u91 91) u100 100),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u62 Z1510 62),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2512 57),Z6775,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3873⟩,⟨⟨Z800,(R (R Z5132 u100 100) u114 114),Z800,Z800⟩,⟨Z1824,(R Z5564 u124 124),Z1824,Z1824⟩,⟨(R u127 Z2853 127),Z7029,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z4348 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4788 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5283 u107 107) u124 124),Z1077,Z1077⟩,⟨Z2024,(R Z5680 u100 100),Z2024,Z2024⟩,⟨Z3415,Z7613,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4871 u12 12) u76 76) u107 107) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,(R Z5383 u107 107),Z1232,Z1232⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z5835 u124 124),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3733⟩,⟨⟨Z652,Z4980,Z652,Z652⟩,⟨(R Z1600 u91 91),(R (R Z5477 u91 91) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2670,Z6827,Z2670,Z2670⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨Z871,(R Z5193 u91 91),Z871,Z871⟩,⟨Z1871,(R (R Z5596 u100 100) u124 124),Z1871,Z1871⟩,⟨Z2907,Z7148,Z2907,Z2907⟩,Z4524⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4805 u12 12) u76 76) u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1109,(R (R Z5321 u91 91) u114 114),Z1109,Z1109⟩,⟨(R Z2077 u100 100),(R (R Z5699 u100 100) u115 115),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3505,Z7710,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1344 28),(R Z5409 u115 115),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2402,Z6041,Z2402,Z2402⟩,Z3782⟩,⟨⟨Z689,(R Z4998 u100 100),Z689,Z689⟩,⟨(R u65 Z1692 65),(R (R Z5500 u91 91) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2713 u100 100) u114 114) u115 115) u124 124),Z6867,(R (R (R (R Z2713 u100 100) u114 114) u115 115) u124 124),(R (R (R (R Z2713 u100 100) u114 114) u115 115) u124 124)⟩,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z940,(R Z5211 u91 91),Z940,Z940⟩,⟨Z1919,(R Z5617 u107 107),Z1919,Z1919⟩,⟨(R u57 Z2943 57),Z7232,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4660⟩⟩,⟨⟨⟨Z267,(R (R (R Z4829 u12 12) u76 76) u107 107),Z267,Z267⟩,⟨(R u7 Z1146 7),Z5342,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z5750 u124 124),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3581,Z7812,Z3581,Z3581⟩⟩,⟨⟨Z483,(R Z4937 u91 91),Z483,Z483⟩,⟨Z1447,(R Z5435 u91 91),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),Z6716,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3830⟩,⟨⟨(R u71 Z733 71),Z5078,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5523 u100 100) u107 107),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2767 u113 113) u125 125),Z6919,(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,(R Z4114 u124 124)⟩,⟨⟨(R u28 Z988 28),Z5231,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1953,(R Z5639 u114 114),Z1953,Z1953⟩,⟨(R u62 Z3190 62),Z7381,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R Z4737 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,Z5237,Z1008,Z1008⟩,⟨Z1962,Z5647,Z1962,Z1962⟩,⟨(R u127 (R u123 Z3256 123) 127),Z7419,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨Z288,(R (R Z4834 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1163 71),(R Z5347 u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,(R (R Z5759 u107 107) u124 124),Z2207,Z2207⟩,⟨Z3593,Z7825,Z3593,Z3593⟩⟩,⟨⟨(R Z488 u76 76),Z4942,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1469,(R Z5440 u91 91),Z1469,Z1469⟩,⟨Z2487,Z6727,Z2487,Z2487⟩,Z3840⟩,⟨⟨(R u71 Z745 71),(R Z5092 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5528 u100 100),Z1788,Z1788⟩,⟨(R u126 Z2806 126),Z6963,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4255 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R Z5255 u100 100),Z1056,Z1056⟩,⟨(R u7 Z1996 7),(R (R Z5667 u100 100) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3355,Z7573,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4856 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,Z5366,Z1217,Z1217⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R Z5805 u107 107) u114 114) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,Z3677⟩,⟨⟨Z629,(R Z4962 u91 91),Z629,Z629⟩,⟨(R u62 Z1519 62),(R (R Z5462 u91 91) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2582 u54 54),Z6807,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3878⟩,⟨⟨Z808,(R Z5142 u114 114),Z808,Z808⟩,⟨Z1829,(R (R Z5579 u115 115) u124 124),Z1829,Z1829⟩,⟨(R u127 Z2865 127),Z7073,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1084,(R (R Z5305 u115 115) u124 124),Z1084,Z1084⟩,⟨Z2046,(R (R Z5685 u100 100) u124 124),Z2046,Z2046⟩,⟨Z3430,Z7628,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4879 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5393,Z1288,Z1288⟩,⟨(R u126 Z2380 126),(R Z5850 u124 124),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3754⟩,⟨⟨Z664,(R Z4985 u114 114),Z664,Z664⟩,⟨(R Z1630 u64 64),(R Z5484 u91 91),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2676,Z6837,Z2676,Z2676⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z891,Z5198,Z891,Z891⟩,⟨Z1888,(R Z5602 u114 114),Z1888,Z1888⟩,⟨Z2917,Z7164,Z2917,Z2917⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4810 u12 12) u76 76) u91 91),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1123 u94 94),(R Z5328 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5715 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3531,Z7725,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z424 65),Z4921,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1395 28),(R (R Z5419 u91 91) u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u127 Z2435 127),Z6207,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3803⟩,⟨⟨(R Z702 u94 94),(R Z5030 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨Z2719,Z6876,Z2719,Z2719⟩,(R (R (R Z4044 u12 12) u76 76) u124 124)⟩,⟨⟨Z970,(R (R Z5216 u91 91) u114 114),Z970,Z970⟩,⟨Z1924,Z5625,Z1924,Z1924⟩,⟨(R (R u57 Z2948 57) u59 59),Z7268,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,(R (R Z4686 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4753 u12 12) u76 76) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1018 u92 92),(R Z5241 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1969,(R (R Z5654 u100 100) u107 107),Z1969,Z1969⟩,⟨Z3318,Z7464,Z3318,Z3318⟩⟩,⟨⟨Z295,(R (R (R Z4839 u12 12) u76 76) u100 100),Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z5352 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R Z5768 u114 114),Z2244,Z2244⟩,⟨Z3613,Z7838,Z3613,Z3613⟩⟩,⟨⟨(R Z492 u76 76),(R Z4946 u114 114),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z5445 u91 91) u100 100) u107 107),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2498,Z6748,Z2498,Z2498⟩,Z3859⟩,⟨⟨Z758,(R Z5115 u100 100),Z758,Z758⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5536 u114 114),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u126 Z2818 126),Z6978,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4774 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z5269,Z1067,Z1067⟩,⟨(R u71 Z2012 71),(R (R Z5672 u100 100) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4861 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5375,Z1222,Z1222⟩,⟨Z2310,(R Z5821 u124 124),Z2310,Z2310⟩,Z3708⟩,⟨⟨Z641,Z4969,Z641,Z641⟩,⟨Z1581,(R (R Z5467 u91 91) u114 114),Z1581,Z1581⟩,⟨(R Z2634 u59 59),Z6813,(R Z2634 u59 59),(R Z2634 u59 59)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5174,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R (R Z5589 u100 100) u107 107),Z1833,Z1833⟩,⟨Z2884,Z7079,Z2884,Z2884⟩,(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4797 u12 12) u76 76) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u54 54),(R Z5314 u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2058,(R Z5690 u100 100),Z2058,Z2058⟩,⟨Z3456,Z7665,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4886 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1313,Z5399,Z1313,Z1313⟩,⟨(R u126 Z2388 126),(R (R Z5858 u114 114) u124 124),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3760⟩,⟨⟨(R Z678 u46 46),(R Z4991 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5489 u91 91) u115 115),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2680,Z6858,Z2680,Z2680⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z904,(R Z5202 u114 114),Z904,Z904⟩,⟨Z1902,Z5609,Z1902,Z1902⟩,⟨(R Z2926 u128 128),Z7174,(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4576⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4815 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u94 94),Z5333,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u46 46),(R Z5736 u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3551,Z7798,Z3551,Z3551⟩⟩,⟨⟨Z457,Z4926,Z457,Z457⟩,⟨(R u28 Z1401 28),(R Z5424 u91 91),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2449 u107 107),Z6435,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3809⟩,⟨⟨(R u7 Z707 7),(R Z5044 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1731,Z5514,Z1731,Z1731⟩,⟨(R Z2743 u54 54),Z6883,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z4084⟩,⟨⟨Z976,Z5222,Z976,Z976⟩,⟨Z1937,(R Z5630 u124 124),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7278,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4758 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1022 u92 92),(R Z5245 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1974,(R (R Z5658 u100 100) u115 115),Z1974,Z1974⟩,⟨Z3326,Z7484,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5356 u100 100),Z1197,Z1197⟩,⟨Z2250,(R (R Z5777 u114 114) u124 124),Z2250,Z2250⟩,⟨Z3632,Z7849,Z3632,Z3632⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4950 u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u62 Z1504 62),(R (R (R Z5449 u91 91) u100 100) u115 115),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2505 u128 128),Z6759,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3863⟩,⟨⟨Z787,Z5123,Z787,Z787⟩,⟨Z1821,(R Z5549 u124 124),Z1821,Z1821⟩,⟨Z2829,Z7011,Z2829,Z2829⟩,(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4785 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,(R Z5275 u124 124),Z1074,Z1074⟩,⟨(R u71 Z2019 71),(R (R Z5676 u100 100) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3388,Z7608,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1226,Z5379,Z1226,Z1226⟩,⟨(R Z2320 u46 46),(R (R Z5826 u114 114) u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3715⟩,⟨⟨Z649,Z4975,Z649,Z649⟩,⟨(R u127 Z1589 127),(R (R Z5474 u91 91) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2667,Z6817,Z2667,Z2667⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5185 u115 115) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R (R Z5593 u100 100) u115 115),Z1837,Z1837⟩,⟨(R (R Z2902 u54 54) u64 64),Z7124,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z5318 u91 91) u107 107),Z1103,Z1103⟩,⟨Z2071,(R (R Z5695 u100 100) u114 114),Z2071,Z2071⟩,⟨Z3491,Z7701,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z4892 u12 12) u76 76) u114 114) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5404 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),(R Z5869 u124 124),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3776⟩,⟨⟨Z683,(R Z4995 u100 100),Z683,Z683⟩,⟨(R u1 Z1669 1),(R (R Z5495 u91 91) u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2684,Z6864,Z2684,Z2684⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z5206 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1909,Z5613,Z1909,Z1909⟩,⟨(R u57 Z2935 57),Z7219,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4636⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5337,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z5744 u115 115),Z2177,Z2177⟩,⟨Z3568,Z7808,Z3568,Z3568⟩⟩,⟨⟨Z472,Z4933,Z472,Z472⟩,⟨(R u28 Z1409 28),(R Z5432 u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2463,Z6675,Z2463,Z2463⟩,Z3827⟩,⟨⟨(R u7 Z720 7),(R Z5052 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5519 u124 124),Z1756,Z1756⟩,⟨Z2755,Z6909,Z2755,Z2755⟩,(R Z4100 u114 114)⟩,⟨⟨Z982,Z5228,Z982,Z982⟩,⟨(R (R Z1950 u46 46) u54 54),Z5635,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7327,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4764 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z5250 u100 100),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R (R Z5663 u100 100) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3337,Z7542,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4847 u12 12) u76 76) u100 100) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1209,(R Z5360 u100 100),Z1209,Z1209⟩,⟨Z2259,(R Z5789 u107 107),Z2259,Z2259⟩,Z3656⟩,⟨⟨Z599,(R Z4955 u91 91),Z599,Z599⟩,⟨(R u62 Z1513 62),(R Z5456 u91 91),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u57 Z2518 57),Z6789,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3874⟩,⟨⟨Z804,(R (R Z5133 u100 100) u115 115),Z804,Z804⟩,⟨Z1825,(R (R Z5572 u114 114) u115 115),Z1825,Z1825⟩,⟨Z2854,Z7032,Z2854,Z2854⟩,(R (R Z4352 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4789 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,(R Z5286 u114 114),Z1078,Z1078⟩,⟨Z2030,(R (R Z5681 u100 100) u114 114),Z2030,Z2030⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R Z5384 u107 107) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z5839 u114 114),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3735⟩,⟨⟨Z654,Z4981,Z654,Z654⟩,⟨Z1606,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1606,Z1606⟩,⟨Z2671,Z6828,Z2671,Z2671⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨Z879,Z5194,Z879,Z879⟩,⟨Z1873,Z5598,Z1873,Z1873⟩,⟨Z2908,Z7150,Z2908,Z2908⟩,Z4528⟩⟩,⟨⟨⟨Z164,(R (R (R Z4806 u12 12) u76 76) u91 91),Z164,Z164⟩,⟨Z1114,(R (R Z5322 u91 91) u115 115),Z1114,Z1114⟩,⟨(R Z2078 u100 100),(R (R (R Z5700 u100 100) u115 115) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3521,Z7713,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4901 u12 12) u76 76) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1346 28),(R (R Z5410 u115 115) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2426 u63 63),Z6043,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3783⟩,⟨⟨Z691,(R Z4999 u100 100),Z691,Z691⟩,⟨(R u65 Z1698 65),(R (R (R Z5501 u91 91) u115 115) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6869,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R Z964 u91 91),(R Z5212 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1920,(R Z5618 u107 107),Z1920,Z1920⟩,⟨(R u57 Z2944 57),Z7261,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4664⟩⟩,⟨⟨⟨Z268,(R (R Z4830 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5343 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z5753 u107 107),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3585,Z7813,Z3585,Z3585⟩⟩,⟨⟨Z484,Z4938,Z484,Z484⟩,⟨Z1453,(R Z5436 u91 91),Z1453,Z1453⟩,⟨(R (R Z2478 u46 46) u64 64),Z6723,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R u71 Z736 71),Z5081,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1763 u114 114),(R Z5524 u100 100),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2769 u125 125),Z6923,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4131 u91 91)⟩,⟨⟨(R u28 Z990 28),Z5232,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1954,(R Z5640 u114 114),Z1954,Z1954⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7386,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23918 ok23918)
