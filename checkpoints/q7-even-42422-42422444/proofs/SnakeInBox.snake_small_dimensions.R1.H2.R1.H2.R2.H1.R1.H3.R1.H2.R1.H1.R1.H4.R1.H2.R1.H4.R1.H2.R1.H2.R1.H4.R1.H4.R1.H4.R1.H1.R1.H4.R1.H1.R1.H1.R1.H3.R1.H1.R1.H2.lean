import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s34263 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026904287253135384) (lf 765702102512386084) (lf 90117)) (node (lf 1335331) (lf 8855464061865049227292) (lf 1335331) (lf 1335331)) (node (lf 7047159877) (lf 1035953267077333092) (lf 7047159877) (lf 7047159877)) (node (lf 110620845065368920025317422) (lf 8191102041038283653128) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 918836587893719098) (lf 104460584468536) (lf 1400971)) (node (lf 837765199679471754) (lf 7822239241346715402292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461298487312) (lf 134700106973204) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 7453178237092054122508) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509573) (lf 1080989264223535204) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 8855464076158700388406) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 1130514568285077542) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 693635710233821204) (lf 3211543) (lf 3211543))) (node (node (lf 84122707067016) (lf 8412670144302153367576) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819341473) (lf 9150566961834990714964) (lf 12819341473) (lf 12819341473)) (node (lf 15504007331) (lf 138002265997386) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 8191210135125922136086) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204363) (lf 1116978477548142603) (lf 90165859713060) (lf 1204363)) (node (lf 29140078338083) (lf 8412526040109193527340) (lf 29140078338083) (lf 29140078338083)) (node (lf 113813212455107) (lf 1117024657439916144) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856716849) (lf 74772696727560) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 112157300195339) (lf 6980042808) (lf 7527046280383705464964)) (node (lf 1062952877763625100) (lf 954862085505450036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1531272257522516036) (lf 137998776008726) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2040052) (lf 738667311682322444) (lf 2040052) (lf 2040052))) (node (node (lf 117110136348821) (lf 1117024657037197319) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 954865384040333370) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 1130534359763107882) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 738671708655091732) (lf 3162407) (lf 3162407))) (node (node (lf 837755303000948874) (lf 1008889887871205400) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 15235375299) (lf 8412724221582542372950) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 138004682096728) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473755) (lf 720660608680460314) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 1080958477897957420) (lf 91266445148198) (lf 4630683653)) (node (lf 1368103) (lf 7896161321232462676012) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 137997836746760) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 909801896888844296) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 116557561708628) (lf 108858631192646) (lf 1695919)) (node (lf 16040452263) (lf 1116991671688314932) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 137999044509722) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523604031) (lf 999876089398820876) (lf 8523604031) (lf 8523604031))) (node (node (lf 118209782161559) (lf 6641602569237720039448) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 1035930177333149754) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 138002265882680) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375413) (lf 81370840236052) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 7895981168451274506268) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964839618) (lf 9150593986731289870426) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720846502) (lf 666607518621007880) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 765696606027989018) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 1080962874132037643) (lf 8191264189316566958122) (lf 1122439)) (node (lf 11141415048) (lf 1008900882987483180) (lf 11141415048) (lf 11141415048)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 666609717644263436) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 1117012563684425818) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 918834387998048310) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 137999715532836) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178761) (lf 891789697939456012) (lf 3178761) (lf 3178761))) (node (node (lf 48932092846103) (lf 7896026202248525037592) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685107373) (lf 1008918475173527628) (lf 12685107373) (lf 12685107373)) (node (lf 15101313244) (lf 134703328395332) (lf 15101313244) (lf 15101313244)) (node (lf 3506491) (lf 720658407509721110) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 837755301054070812) (lf 4228112407) (lf 4228112407)) (node (lf 1035945575395639430) (lf 1026943867457142880) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545429098538) (lf 7231817306008113594376) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375481) (lf 87966299324448) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548871) (lf 83571339624459) (lf 90163711967268) (lf 548871)) (node (lf 3422871587) (lf 8855473069064303984668) (lf 3422871587) (lf 3422871587)) (node (lf 5973352457) (lf 9150666049822886068324) (lf 5973352457) (lf 5973352457)) (node (lf 132507192058031) (lf 7305676339897124077576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80999653353768227677749252) (lf 1008908580441292858) (lf 107757508788280) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1130512368053829652) (lf 6107619411) (lf 6107619411)) (node (lf 1117028512710705334) (lf 6051252709085342334988) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99516071190675) (lf 126453166194790) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098981675319459988) (lf 8855473083357955145782) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1558295504352788506) (lf 137999850209318) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408153) (lf 8781343814799604269076) (lf 3408153) (lf 3408153))) (node (node (lf 32437673631771) (lf 954846692342661144) (lf 32437673631771) (lf 32437673631771)) (node (lf 1556640) (lf 9150593983432754987092) (lf 1556640) (lf 1556640)) (node (lf 57731139018789) (lf 16442392656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 882787997316579350) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 810742500255236140) (lf 7010528451209908797478) (lf 1597587)) (node (lf 12148056227) (lf 810742499382820908) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300426) (lf 1130488177992351752) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175186156) (lf 7305793433487435923464) (lf 16175186156) (lf 16175186156))) (node (node (lf 253969) (lf 1117004865827602443) (lf 891820483728162884) (lf 253969)) (node (lf 4228259887) (lf 981883681927544884) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 7010528436916257636364) (lf 2056413) (lf 2056413))) (node (node (lf 7822230220957885309074) (lf 131949851967499) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 981886980462428218) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 138002265882672) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 765693306419363860) (lf 3309863) (lf 3309863))) (node (node (lf 981886983751221386) (lf 8855473066865280729112) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5704884293) (lf 1008923972731666518) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 5534653800828964536328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 7305649328194964455450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 94567329153068) (lf 93465468076074) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 954857687458938924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 134699302060040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 74773770665992) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 117654858416139) (lf 999910174930747466) (lf 2214731789)) (node (lf 1369121227842879504) (lf 1116991672091082804) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108007568553951430) (lf 1130514567479771162) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040497) (lf 909804095509299212) (lf 1040497) (lf 1040497))) (node (node (lf 7896026202252887867526) (lf 8412490000317058220056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629402) (lf 9150666026733141884986) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099727) (lf 138003608223800) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506485) (lf 882786896194338836) (lf 3506485) (lf 3506485))) (node (node (lf 6936696433977169445004) (lf 774704906270769180) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670172895966150788) (lf 1026940570264436826) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 6272568599774962565128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 84667764506650) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 98964502642699) (lf 108856349229104) (lf 1122313)) (node (lf 32438747504683) (lf 1035922479409578028) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 134699570298892) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 6272568601973985820684) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 123152416636939) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 954863185017077814) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 1130514568150859812) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 8781559983183671934988) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846101) (lf 8855256894083166552088) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548445) (lf 9150621000632472748108) (lf 1548445) (lf 1548445)) (node (lf 15101296800) (lf 134703328591940) (lf 15101296800) (lf 15101296800)) (node (lf 3277119) (lf 738672805482364950) (lf 3277119) (lf 3277119))) (node (node (lf 18144022470681) (lf 8855392004271011168284) (lf 18144022470681) (lf 18144022470681)) (node (lf 5973270597) (lf 1035951066711900256) (lf 5973270597) (lf 5973270597)) (node (lf 16175177933) (lf 693629115311538184) (lf 16175177933) (lf 16175177933)) (node (lf 3539321) (lf 87967910002720) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 90166933192740) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 85770363551772) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1117019159479009382) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 8191120055436793167880) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 95118293082253) (lf 1080966172666970123) (lf 108857557303352) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 837768495193604148) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698586323) (lf 134700107235348) (lf 14698586323) (lf 14698586323)) (node (lf 8121032793) (lf 7231844329804901122060) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283283) (lf 126453166358630) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772698647) (lf 1116992771199942710) (lf 31339772698647) (lf 31339772698647)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 7010483405318030360596) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 9150548914451132366872) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 9150621005030519259220) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 16845176912) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539285) (lf 82469278318614) (lf 3539285) (lf 3539285)))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 91266444886054) (lf 872488965)) (node (lf 12148121765) (lf 9150404810258172526636) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 134699301601288) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974508) (lf 8191237149027105013768) (lf 1974508) (lf 1974508))) (node (node (lf 81605370723245044590002182) (lf 981901276328181844) (lf 107758045757508) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1008905279691817012) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 137998776336406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007229) (lf 765688907835981836) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 136348771008632) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8855446063959214129210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 16845045808) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 1071938082557001748) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 1116976278525526040) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 9150621006130030886998) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 630578719991365640) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424613) (lf 765696602806763546) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221601413) (lf 918833289358835764) (lf 909820588183715882) (lf 13221601413)) (node (lf 15503581351) (lf 8486484153190006341676) (lf 15503581351) (lf 15503581351)) (node (lf 1062970472097415308) (lf 1130485979237498892) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 117657073336406) (lf 122052770775128) (lf 3288473609)) (node (lf 1369155862660497424) (lf 8855274924974350483510) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1108007568553853078) (lf 1130525562596212762) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 925793) (lf 1071933684510556172) (lf 925793) (lf 925793))) (node (node (lf 13745439023113) (lf 8264952076524132401176) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 9150539935839179931724) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269340878) (lf 1130511271360757822) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178809) (lf 891794097059708948) (lf 3178809) (lf 3178809))) (node (node (lf 8117414155484147122316) (lf 8855247889082935050268) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6912925767) (lf 1035947769519194202) (lf 6912925767) (lf 6912925767)) (node (lf 7584161895) (lf 675614716265152520) (lf 7584161895) (lf 7584161895)) (node (lf 3482023) (lf 7305766421785276301338) (lf 3482023) (lf 3482023)))) (node (node (node (lf 684626317392527492) (lf 963870385144250422) (lf 107757508788272) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 1080958476085968940) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 134699570495500) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 675616916899020812) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1080987065200279648) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 963870384271835190) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385241) (lf 134701181108260) (lf 5973385241) (lf 5973385241)) (node (lf 3260685) (lf 999876089399148556) (lf 3260685) (lf 3260685))) (node (node (lf 48932092846089) (lf 9150422813661565763608) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 9150666036628746534988) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 138001997496390) (lf 6778806339) (lf 6778806339)) (node (lf 3457353) (lf 765694403246637078) (lf 3457353) (lf 3457353))) (node (node (lf 10805813401) (lf 9150548916650155622428) (lf 10805813401) (lf 10805813401)) (node (lf 7047094343) (lf 1117015860944126048) (lf 7047094343) (lf 7047094343)) (node (lf 15906480301) (lf 8191093033839028895752) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 1071944679627030560) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 882795692287361060) (lf 1597573)) (node (lf 12013887651) (lf 6715425585324827770924) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1117019159881777254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913489) (lf 74772696662024) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835717) (lf 102263910547514) (lf 111057654333496) (lf 112711552835717)) (node (lf 1062952877763674276) (lf 8265096207105371308084) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134467) (lf 1130491477466808342) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543862660726840) (lf 7453223273088327909388) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117108257235077) (lf 136347495776267) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104703966975552176150) (lf 1116992771602710582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224362949183415074970) (lf 138000118448170) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 6272631656766815633428) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 981868290106933272) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 1080980467258097748) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 138003608223832) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490135) (lf 6272613645666841002010) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 1035922481624170540) (lf 882796792335859750) (lf 1409392645)) (node (lf 15369412773) (lf 837764097147093036) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920104516) (lf 1103490769484300296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 891787498916200456) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 116555346771979) (lf 999906876395864132) (lf 1433739)) (node (lf 11745452199) (lf 9150611980239078457396) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 1130493676758532122) (lf 52232775721031) (lf 52232775721031)) (node (lf 1126034063100707004) (lf 76969572433932) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 84023517438318590189256710) (lf 8412417942723020161048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 66524279119897) (lf 1026922978078392378) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232909938767) (lf 138004682096688) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 909808493555810324) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 6641602571436743295004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 9150666042126304673878) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 666607515399782408) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 7453250302382673575962) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 1008905281906409524) (lf 8781505956480817807402) (lf 73735)) (node (lf 11208532105) (lf 8412724198492798189612) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1130494775330652172) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 119856096428122) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 8412634131997808754742) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 137999447097376) (lf 66526426882133) (lf 66526426882133)) (node (lf 3252619) (lf 882782498147827724) (lf 3252619) (lf 3252619))) (node (node (lf 31338296188951) (lf 9150395792063801491480) (lf 31338296188951) (lf 31338296188951)) (node (lf 9224218816401005428890) (lf 8486511192379956658252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 138001460691006) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 81370840498196) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 8855256896282189807644) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 9150666044325327929434) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121032805) (lf 8781325793804024987656) (lf 8121032805) (lf 8121032805)) (node (lf 3473779) (lf 84669375381530) (lf 3473779) (lf 3473779)))) (node (node (node (lf 352267) (lf 100064887128118) (lf 6980042800) (lf 352267)) (node (lf 6862972516324592599178) (lf 1080958477025542188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965261) (lf 1130493676355878932) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 693631312187310092) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 123153758814219) (lf 1220629) (lf 1220629)) (node (lf 1387139475112869924) (lf 8412724203990356328502) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769369) (lf 137999849816102) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 675621313334919188) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929289) (lf 9150503878454858579992) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325111) (lf 8412679184486756958292) (lf 12819325111) (lf 12819325111)) (node (lf 15504023779) (lf 138001997692998) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 82470351798294) (lf 3293515) (lf 3293515))) (node (node (lf 10805780625) (lf 8412724189696705167388) (lf 10805780625) (lf 10805780625)) (node (lf 7047012361) (lf 1117015861346893920) (lf 7047012361) (lf 7047012361)) (node (lf 69826572574827) (lf 7305658325498614562824) (lf 69826572574827) (lf 69826572574827)) (node (lf 918817896196046872) (lf 765702100364902436) (lf 918817896196046872) (lf 918817896196046872)))))) (node (node (node (node (node (lf 155653) (lf 1080947480969019403) (lf 8191120070829955956772) (lf 155653)) (node (lf 2617548835) (lf 9150611967044938924060) (lf 2617548835) (lf 2617548835)) (node (lf 5973254153) (lf 1080989262411546724) (lf 5973254153) (lf 5973254153)) (node (lf 110621361578709332567638062) (lf 8781397851398063046664) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1663115) (lf 954865384912748602) (lf 1071961172301299768) (lf 1663115)) (node (lf 1417261) (lf 8043600170231632674868) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 137998641856532) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 693631314334793740) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 1117018059967332363) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 9150611981338590085174) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558297154224275530) (lf 137999850012710) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927))) (node (node (lf 87971199107208) (lf 954846691000483864) (lf 87971199107208) (lf 87971199107208)) (node (lf 1556668) (lf 981901275455766612) (lf 1556668) (lf 1556668)) (node (lf 1035953273856082082) (lf 1130525565817438282) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539277) (lf 8781505945485701529622) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 999889283538681892) (lf 1335435)) (node (lf 29140078338053) (lf 8486313016404165951532) (lf 29140078338053) (lf 29140078338053)) (node (lf 120410416455883) (lf 1103458883646619656) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161841) (lf 74773770469384) (lf 7584161841) (lf 7584161841))) (node (node (lf 7527046286980976582794) (lf 112159515033676) (lf 130849266401336) (lf 7527046286980976582794)) (node (lf 1433647) (lf 9150548929844295155764) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 137998776074262) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056411) (lf 8781388846397831544844) (lf 2056411) (lf 2056411))) (node (node (lf 117110136283269) (lf 1117024657037197323) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 8855401027962940342330) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853149) (lf 16844783664) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 738671709728833556) (lf 3211559) (lf 3211559))) (node (node (lf 981870491076804746) (lf 8855464059666025971736) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8338874188302428700867) (lf 1008923971389489238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 6272631660065350516762) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 1116987273641295883) (lf 93462246850602) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 8265096202707324796972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 134699301928968) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 909801897425715208) (lf 2056437) (lf 2056437))) (node (node (lf 927837190414745734) (lf 1008923970718318603) (lf 111056580640842) (lf 927837190414745734)) (node (lf 16040583343) (lf 98964503085108) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 1130507970409906202) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438225983) (lf 76972793659404) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 118209782145171) (lf 7822194189957278826520) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 1080966172667363386) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 16844980280) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 1071938082557067284) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 8412490002516081475612) (lf 88521223348365) (lf 88521223348365)) (node (lf 954875284410613892) (lf 1008926171754922074) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071983720075411622) (lf 5682272789415183171592) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 8781415875692177211418) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1237127) (lf 1080962875944468532) (lf 93465468338218) (lf 1237127)) (node (lf 1360008) (lf 8855464070661142249516) (lf 1360008) (lf 1360008)) (node (lf 6375989319) (lf 1130512367516958732) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 119856096591962) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 7896161326730020814902) (lf 12148170915) (lf 12148170915)) (node (lf 8120901719) (lf 137999715598372) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 909804095912099852) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 8264961083723387158552) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107357) (lf 8486529206778466173004) (lf 12685107357) (lf 12685107357)) (node (lf 123709958095008) (lf 138001863278660) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522875) (lf 720658409657204758) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 8265060165114212745244) (lf 6375596055) (lf 6375596055)) (node (lf 1035945575865442438) (lf 8855464099248444571744) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630363545428901930) (lf 7305604282303086018568) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408249) (lf 87967909937184) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 83572212875288) (lf 891802890870849572) (lf 286739)) (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 7047094281) (lf 1080989263351119972) (lf 7047094281) (lf 7047094281)) (node (lf 131957436235982) (lf 7453250292487068925960) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000833945388945089052676) (lf 1026922976333217803) (lf 107758045659192) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 9150404814656219037748) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1130514567077117972) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 6272613637970259607564) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 1117019159478976523) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 9150620988537844842550) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 1130534359494672422) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 6051252713483388846100) (lf 3162395) (lf 3162395))) (node (node (lf 50029859676187) (lf 8265105198911463276568) (lf 50029859676187) (lf 50029859676187)) (node (lf 1540256) (lf 1008922873220038740) (lf 1540256) (lf 1540256)) (node (lf 1603338648727339076) (lf 16845045840) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424597) (lf 891795195497594902) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 819749699509993516) (lf 8781415882289246978086) (lf 1597603)) (node (lf 15369281699) (lf 7527091331768779194412) (lf 15369281699) (lf 15369281699)) (node (lf 981896882577490058) (lf 1103472077786349576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175186156) (lf 7453367386077380771848) (lf 16175186156) (lf 16175186156))) (node (node (lf 647185) (lf 1117004867103031372) (lf 891820484265033796) (lf 647185)) (node (lf 7449485359) (lf 9150566944242804670516) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056381) (lf 7231889365801174908940) (lf 2056381) (lf 2056381))) (node (node (lf 7822230218758660702340) (lf 131950724497520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 8855419042361449857082) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 16442327088) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 81367618945044) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 9150620972045170425880) (lf 1286173) (lf 1286173)) (node (lf 6778626117) (lf 8855464093750886432854) (lf 6778626117) (lf 6778626117)) (node (lf 61029808365607) (lf 5682227753418909384712) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309923) (lf 738675007189975066) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 819754097556504628) (lf 1071950177184907306) (lf 13221568645)) (node (lf 12282290339) (lf 8265105209906579554348) (lf 12282290339) (lf 12282290339)) (node (lf 1062962225558880396) (lf 137997836943368) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 999873890375893000) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 117657073172566) (lf 122052099637328) (lf 3288473613)) (node (lf 1369155862660497452) (lf 7527109351664846848054) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 999917328870719638) (lf 137999044706330) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040481) (lf 76971183112204) (lf 1040481) (lf 1040481))) (node (node (lf 963870386017198214) (lf 9150359763266782461976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1414164371814563866) (lf 1080966173606936634) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708973774) (lf 16442523704) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522869) (lf 882786896731209748) (lf 3522869) (lf 3522869))) (node (node (lf 8117288054694580748428) (lf 6715425576528734748700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276964839556) (lf 1035947768177016922) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243941) (lf 675614714654539784) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244399) (lf 84668301377562) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9739988966106397196292) (lf 98965375664180) (lf 5906038832) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 8855473077860397006892) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 137998105182220) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 675616913140924428) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 123154631311456) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 134701180911652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 76971720179724) (lf 3178765) (lf 3178765))) (node (node (lf 31338296188937) (lf 9150404799263056248856) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058221) (lf 1035940072937799756) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 1130534361507938372) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 738672808166719510) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 9150539909450900865052) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047012421) (lf 9150621011627589025888) (lf 7047012421) (lf 7047012421)) (node (lf 16175177901) (lf 720650710928326664) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 882793493800976416) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 918820095219302428) (lf 90165322645540) (lf 1138821)) (node (lf 11476983971) (lf 9150666010240467468316) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 126452293779558) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317645164718) (lf 8781415865796572561416) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479126669) (lf 1080966174479351866) (lf 108858631045176) (lf 112710479126669)) (node (lf 1351106279510409228) (lf 8265060178308352278580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916739) (lf 1130525562193559572) (lf 14295916739) (lf 14295916739)) (node (lf 8121032761) (lf 738667308461096972) (lf 8121032761) (lf 8121032761))) (node (node (lf 99516339658901) (lf 131948912394247) (lf 99516339658901) (lf 99516339658901)) (node (lf 34638307581975) (lf 100064014712886) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1130511270018580522) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 7231844334202947633172) (lf 3391773) (lf 3391773))) (node (node (lf 85232590831888008332066826) (lf 963853891597418520) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1117009263874359380) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681093) (lf 134706147213392) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359063) (lf 82470352060438) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 1008900880973791243) (lf 8191210143922015158310) (lf 1409359877)) (node (lf 11611185285) (lf 819749698637578284) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 137997836484616) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 882780300735184904) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 1008922871206674443) (lf 107759119499332) (lf 1187979)) (node (lf 4228243495) (lf 9150593965840568942644) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1130525562327777302) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 765688908372852748) (lf 1941725) (lf 1941725))) (node (node (lf 47832447000599) (lf 6346382606463792283672) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 9150593969139103825978) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690034775) (lf 138003608223792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 855765297222058004) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 9150666008041444212760) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 1035945570495938646) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 630578720528236552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457381) (lf 7010528444612839030810) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074183301) (lf 954862082686615563) (lf 93464394399786) (lf 11074183301)) (node (lf 15503646887) (lf 981879283881033772) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1130488178260787212) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 6272559594774731063308) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 1008926172627337306) (lf 130849266532440) (lf 5435957257)) (node (lf 1369155862660481040) (lf 9150422830154240180278) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076798001593970114710) (lf 137999044902938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3187075) (lf 7453340366678639755276) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301653) (lf 8412526029114077249560) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029098) (lf 8412679180088710447180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610177982670) (lf 1130512370872401982) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227961) (lf 909808493958610964) (lf 3227961) (lf 3227961))) (node (node (lf 8117414157133615890572) (lf 9150395794262824747036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768159698950) (lf 1080983764853407834) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 675614716802023432) (lf 8121032807) (lf 8121032807)) (node (lf 3359091) (lf 855768597501820954) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1138699) (lf 981884783653765174) (lf 107758045659184) (lf 1138699)) (node (lf 96218878664867) (lf 1116987273641803820) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 1130534357749841932) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 6051225687487578062860) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1117015861950873696) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 981884781439172662) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 1130534359360454692) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162383) (lf 76972793987084) (lf 3162383) (lf 3162383))) (node (node (lf 84628054252200188107210772) (lf 837753102030815256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 69823216705591) (lf 1080976069211586636) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 134703462678598) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7010528442413815775254) (lf 3195211) (lf 3195211))) (node (node (lf 123705863938201) (lf 963856090620674076) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436399625) (lf 123153758896224) (lf 5436399625) (lf 5436399625)) (node (lf 1080994217999302828) (lf 6272640657369000624136) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473791) (lf 87967910264864) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 85771235967004) (lf 882795692824231972) (lf 1204359)) (node (lf 15235113123) (lf 7527082324569524437036) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1117024657037197418) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856913457) (lf 882780298319167496) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 981896878281670732) (lf 5906235448) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 8412670159695316156468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1130493676490096662) (lf 14430134419) (lf 14430134419)) (node (lf 16712122612) (lf 738667310071709708) (lf 16712122612) (lf 16712122612))) (node (node (lf 117110136316053) (lf 136348770959466) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 9150503897146556252218) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 138000118513706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 738671705970737172) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 8412724187497681911832) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 1117009264277127252) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 16442523736) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359067) (lf 720660606532976666) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 94565113888779) (lf 7453376409769309945894) (lf 2483134469)) (node (lf 15369281669) (lf 8265060173910305767468) (lf 15369281669) (lf 15369281669)) (node (lf 1495239061920104460) (lf 1130512367248523272) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 8191246156226359771144) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1080980466318344203) (lf 8781560015069509140550) (lf 1695883)) (node (lf 12819226795) (lf 1026919679543509044) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1130494776270176282) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800671) (lf 891789696731316236) (lf 8523800671) (lf 8523800671))) (node (node (lf 84023517546408279848181766) (lf 8855139800492854706200) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1405154423445291032) (lf 1035930175990972474) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 69825364451415) (lf 134703328297016) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 81369229623316) (lf 3211569) (lf 3211569))) (node (node (lf 1279039888305586188) (lf 6715389547731715719196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 1080981566769725526) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 7231790284410349322248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408231) (lf 765696604417376282) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 1026919677798285323) (lf 8781541985277836836906) (lf 188423)) (node (lf 11141415048) (lf 1008900881645305900) (lf 11141415048) (lf 11141415048)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1080983764853276683) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 918834386655871030) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603545) (lf 1130507970812559392) (lf 48934106603545) (lf 48934106603545)) (node (lf 3285391) (lf 882782498684698636) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233367) (lf 810731504266543128) (lf 48930482233367) (lf 48930482233367)) (node (lf 9224227823600260169882) (lf 1008918473831350348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338081) (lf 1130525565012131902) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 1071938082557329428) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 9150404801462079504412) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 1080983765792981082) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 6125012661583527231496) (lf 8121098345) (lf 8121098345)) (node (lf 3506547) (lf 6272631663363885400096) (lf 3506547) (lf 3506547)))) (node (node (node (lf 614411) (lf 1080963973643681803) (lf 130849266401328) (lf 614411)) (node (lf 783720904639398026) (lf 1116987274044571692) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448785) (lf 1130494775867523092) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 7010456379322219577356) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 123154631475296) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387139475112869908) (lf 8855446061760190873654) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8120901657) (lf 1130507971215212582) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 675621313871790100) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 918817895323631640) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325103) (lf 963886875604074580) (lf 12819325103) (lf 12819325103)) (node (lf 15369789635) (lf 1130534361642156102) (lf 15369789635) (lf 15369789635)) (node (lf 3375437) (lf 82468741251094) (lf 3375437) (lf 3375437))) (node (node (lf 15100813465) (lf 1008892085552283676) (lf 15100813465) (lf 15100813465)) (node (lf 5973352517) (lf 1035953265735155812) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574823) (lf 7453232278088559411208) (lf 69826572574823) (lf 69826572574823)) (node (lf 954846693215076376) (lf 7305676355290286866468) (lf 954846693215076376) (lf 954846693215076376)))))) (node (node (node (node (node (lf 286725) (lf 1116976278524854279) (lf 765702103586127908) (lf 286725)) (node (lf 2885984291) (lf 1026906485403975708) (lf 2885984291) (lf 2885984291)) (node (lf 7046995977) (lf 1117018059967381604) (lf 7046995977) (lf 7046995977)) (node (lf 110621361578709332299202606) (lf 7010528434717234380808) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155085) (lf 981886982408585274) (lf 891820483057057848) (lf 1155085)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 1130507970007253012) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 693631315408535564) (lf 16577781943) (lf 16577781943))) (node (node (lf 83417800140907063963435012) (lf 1117018061242564708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574676) (lf 1026920779055136822) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1558297154224275482) (lf 137999850078246) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277079) (lf 7231817312605183361044) (lf 3277079) (lf 3277079))) (node (node (lf 87971199090824) (lf 8855392002071987912728) (lf 87971199090824) (lf 87971199090824)) (node (lf 12752224416) (lf 8412724220483030745172) (lf 12752224416) (lf 12752224416)) (node (lf 1876069) (lf 138002266128458) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 882787995705966614) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 85771236130844) (lf 1071946878650351652) (lf 1597579)) (node (lf 55528894341157) (lf 810742498040643628) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416439491) (lf 1130480481410842632) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 7453340364479616499720) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980775231620) (lf 1080976068271767563) (lf 130849266532408) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 963869284760207412) (lf 3288719403) (lf 3288719403)) (node (lf 1531270608053633044) (lf 1130507970141470742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056379) (lf 7453232280287582666764) (lf 2056379) (lf 2056379))) (node (node (lf 6641530511650192507012) (lf 1117024658312331376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 9150548933142830039098) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 138001460478000) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 765693303735009300) (lf 3227943) (lf 3227943))) (node (node (lf 981886983818403978) (lf 9150611964845915668504) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 134706147213416) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 738675004505620506) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 891806189405732906) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 8412670155297269645356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 137997836812296) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 8191264170624869285896) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1008923973604081750) (lf 999910174259544138) (lf 1187857)) (node (lf 1071961176664260774) (lf 9150666023434607001652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804653068487) (lf 1130511268944838682) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093884494345342271550) (lf 882782497342423052) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 819738705199775878) (lf 7895981166252251250712) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 32439015923739) (lf 1116994970223198266) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 16442392632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 855765298966937620) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638221) (lf 8486276978811053899804) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026932878448541828) (lf 8855464095949909688410) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108012517094375590) (lf 5903633718300100444168) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 84666153828378) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1368199) (lf 1116991671687872523) (lf 93465468403754) (lf 1368199)) (node (lf 1343624) (lf 9150611975841031946284) (lf 1343624) (lf 1343624)) (node (lf 7449731143) (lf 1103492968776024076) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 5682272791614206427148) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1026943867054456843) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 5973401625) (lf 1130507971080994852) (lf 5973401625) (lf 5973401625)) (node (lf 3227913) (lf 8191264172823892541452) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 8412535036313332006936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548469) (lf 9150611993433217990732) (lf 1548469) (lf 1548469)) (node (lf 123709958095008) (lf 134703328460868) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162431) (lf 720658410730946582) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 918820094346887196) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489704943750) (lf 9150612004428334268512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 7453178234893030866952) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3449251) (lf 1071944679626768416) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 810733704162213916) (lf 909817289648767012) (lf 548883)) (node (lf 11476967587) (lf 1035913684658733084) (lf 11476967587) (lf 11476967587)) (node (lf 7047159817) (lf 1117018060370149476) (lf 7047159817) (lf 7047159817)) (node (lf 131957436235950) (lf 765686708812726280) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017446539126980612) (lf 1035930178205564986) (lf 107759119401016) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 819754096684089396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151123) (lf 134700107169812) (lf 5839151123) (lf 5839151123)) (node (lf 8121147481) (lf 720652909951582220) (lf 8121147481) (lf 8121147481))) (node (node (lf 99516339626131) (lf 1117019160754192486) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638441930791) (lf 1035927978309894198) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066907) (lf 138000118186026) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 6272613642368306118676) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 963853890255241240) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 138003608223824) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473749) (lf 891795196571336726) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 91264834273318) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 8412535047308448284716) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 1130493675550572552) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175186156) (lf 882780299124572168) (lf 16175186156) (lf 16175186156))) (node (node (lf 253963) (lf 112158642372619) (lf 891820485338775620) (lf 253963)) (node (lf 3154468903) (lf 981883683269722164) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364932) (lf 137998776270870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007277) (lf 7305676342096147333132) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957683957892) (lf 136347898544135) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 9150566947541339553850) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 16844980272) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 909808493555744788) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 1035911485635477528) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778691653) (lf 9150611998930776129622) (lf 6778691653) (lf 6778691653)) (node (lf 65428391780391) (lf 7231754255613330292744) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 6272640667264605274138) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 837768496066019380) (lf 855777391849963562) (lf 10000375941)) (node (lf 15503515811) (lf 9150548925446248644652) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472097464460) (lf 1103512759717183496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 74773770731528) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1117010363385823243) (lf 6980042832) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 8043618185729653817398) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568553951382) (lf 134700509888538) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991345) (lf 76971719983116) (lf 991345) (lf 991345))) (node (node (lf 963870385950048390) (lf 774702707247513624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 1116994970625966138) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373654) (lf 16845176888) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359031) (lf 882786897804951572) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615939732) (lf 8412526031313100505116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 8855473103149164445786) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 7231799291609604079624) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 999883785980280858) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10268778629) (lf 837769595577647158) (lf 6979780656) (lf 10268778629)) (node (lf 90067113590792198824411146) (lf 9150620983040286703660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 134699570364428) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 7305586270103599759372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1080987064931844192) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8412679167994082541622) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 137999715794980) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 999876089399083020) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 819738703521300504) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058205) (lf 1117004865827848268) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 1130514570432561222) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 8191093041535610290198) (lf 3227975) (lf 3227975))) (node (node (lf 10625473221738958618640) (lf 954848891365916700) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294601) (lf 1035951068054077536) (lf 4765294601) (lf 4765294601)) (node (lf 15906676941) (lf 720650713075810312) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 891800693055733792) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 90165859516452) (lf 1204357)) (node (lf 12013854883) (lf 1080949680932519964) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 9150666050922397696102) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 882780298319101960) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 1116994970222805003) (lf 111056043720760) (lf 112711552868493)) (node (lf 95119232770189) (lf 9150503893848021368884) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 8120901689) (lf 7231862344203410636812) (lf 8120901689) (lf 8120901689))) (node (node (lf 117108525703317) (lf 131948912394251) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 9150666024534118629430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 1130512369530224682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 720657309608706068) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897477251082) (lf 981868288764755992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 116556689129556) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 138004682096720) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 82470352125974) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483101701) (lf 1008900883859898412) (lf 8781505954281794551846) (lf 2483101701)) (node (lf 15369347237) (lf 8486340038001930223660) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 137997836550152) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 7453376393276635529224) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 999906875724726340) (lf 1433745)) (node (lf 7449468967) (lf 1008905281033994292) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653250196) (lf 137998776467478) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1941693) (lf 765688909446594572) (lf 1941693) (lf 1941693))) (node (node (lf 47832446984211) (lf 6641530511643681980440) (lf 47832446984211) (lf 47832446984211)) (node (lf 66524279136309) (lf 1008908579568877626) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825498701915) (lf 16442523696) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506477) (lf 882786895388934164) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635348) (lf 1080947481909264408) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840311491) (lf 1117010363385987158) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 8190984947447971807240) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 7231889373497756303386) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221666949) (lf 954862086377865268) (lf 93465468141610) (lf 13221666949)) (node (lf 127005875298467) (lf 9150566939844758159404) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 1130491476795719692) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 666609714423037964) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 119853881704455) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 837769594705231926) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 855760900920426508) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 810731502924365848) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029082) (lf 963882478899740748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 1130514569895690302) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 909808494495481876) (lf 3277113) (lf 3277113))) (node (node (lf 2214846491) (lf 810733703289798684) (lf 2214846491) (lf 2214846491)) (node (lf 118211393151171) (lf 1117012562409242714) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 8191029983444245594120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391859) (lf 882790195266093082) (lf 3391859) (lf 3391859)))) (node (node (node (lf 106507) (lf 1008906381418037302) (lf 5906235440) (lf 106507)) (node (lf 102815948431523) (lf 94566456573996) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978770998051014) (lf 1130485979774369812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523800631) (lf 6125012663782550487052) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1117015860944044043) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 9150566945342316298294) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120967257) (lf 1130496976098770982) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 675621311724306452) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929301) (lf 918817893981454360) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719070832476190) (lf 1117004866230616140) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7181459523) (lf 1130525565549002822) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 8191120063133374562326) (lf 3244363) (lf 3244363))) (node (node (lf 10805813393) (lf 9150566931048665137180) (lf 10805813393) (lf 10805813393)) (node (lf 7047159879) (lf 9150666047623862812768) (lf 7047159879) (lf 7047159879)) (node (lf 1957999) (lf 7010510420318724866056) (lf 1957999) (lf 1957999)) (node (lf 702645114081869848) (lf 1071944679627227168) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1335431) (lf 1080949679992307723) (lf 8191246171619522560036) (lf 1335431)) (node (lf 8338730055520019054755) (lf 7822230229749414133804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 131949851967594) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211025) (lf 891787497708126216) (lf 7584211025) (lf 7584211025))) (node (node (lf 6346382602072256233604) (lf 1008918476045942860) (lf 6979977272) (lf 6346382602072256233604)) (node (lf 1062952877763674252) (lf 8855392017465150701620) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 16712122612) (lf 738667310608580620) (lf 16712122612) (lf 16712122612))) (node (node (lf 99516339626117) (lf 8456585227) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841255) (lf 954865382698156090) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 1130525563669954602) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 738671706507608084) (lf 3244321) (lf 3244321))) (node (node (lf 120409073885339) (lf 8855446045267516456984) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 9150566962934502342742) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 16845176920) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391835) (lf 7010483408616565243930) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 94567328989228) (lf 8781559997477323096102) (lf 4630618117)) (node (lf 125906229436549) (lf 9150503889449974857772) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495237412451287052) (lf 1130514566271811592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 891787499989942280) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 1117009263874179083) (lf 108857557385286) (lf 1433735)) (node (lf 16040452267) (lf 9150620987438333214772) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 1130496975293464602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735135) (lf 76971183046668) (lf 8523735135) (lf 8523735135))) (node (node (lf 84023517546408279781031942) (lf 9150287705672744402968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1405189058262908952) (lf 8855473085556978401338) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 69825364451359) (lf 134703462531128) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 81369766494228) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 7527046286976412385308) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 1117010363788755030) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 666607517010395144) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359083) (lf 765696604954247194) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 1026919680415924276) (lf 909820588586516522) (lf 319495)) (node (lf 1360036) (lf 8855446056262632734764) (lf 1360036) (lf 1360036)) (node (lf 5302214727) (lf 137998104920076) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 666609716033650700) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1080983766665396314) (lf 10805715081) (lf 10805715081)) (node (lf 3959873587) (lf 8855355989767643299894) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 1130534359092019232) (lf 6510288983) (lf 6510288983)) (node (lf 3293443) (lf 8781532961585907662860) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301641) (lf 7527091320773662916632) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548475) (lf 8855446073854818779212) (lf 1548475) (lf 1548475)) (node (lf 6510223393) (lf 1130534361105285182) (lf 6510223393) (lf 6510223393)) (node (lf 3440955) (lf 8191048005539336503318) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 819740902544556060) (lf 4228112411) (lf 4228112411)) (node (lf 963883583311200390) (lf 1117012562812010586) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076604459) (lf 6272586614173472079880) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539315) (lf 7231862355198526914592) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155211) (lf 1116992772475125814) (lf 104459510726712) (lf 1155211)) (node (lf 837765199746654346) (lf 6863008549512073887796) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192781) (lf 1130496974890811412) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 7231817308207136849932) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 125351439925259) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 9150593966940080570422) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1130511269750145062) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 6051225691885624573972) (lf 3227925) (lf 3227925))) (node (node (lf 720660063086346376) (lf 7896161310237346398232) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819292335) (lf 9150548947436481200212) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 138002265931850) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 82469278122006) (lf 3440973) (lf 3440973))) (node (node (lf 15100813457) (lf 9150593952646429409308) (lf 15100813457) (lf 15100813457)) (node (lf 7047094341) (lf 8855473108646722584676) (lf 7047094341) (lf 7047094341)) (node (lf 69826438324327) (lf 747672310303211528) (lf 69826438324327) (lf 69826438324327)) (node (lf 963853892469833752) (lf 7453250307880231714852) (lf 963853892469833752) (lf 963853892469833752)))))) (node (node (node (node (node (lf 286727) (lf 1116976279800709144) (lf 8781415881189735350308) (lf 286727)) (node (lf 2886000675) (lf 1035913683316555804) (lf 2886000675) (lf 2886000675)) (node (lf 7047159889) (lf 125352782151780) (lf 7047159889) (lf 7047159889)) (node (lf 132507192058063) (lf 7231889363602151653384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 42334217805837) (lf 981886982677020730) (lf 909834881834975288) (lf 42334217805837)) (node (lf 26941055131661) (lf 8412535051706494795828) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1103489670777962516) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 8781343810401557757964) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657363) (lf 125352782102539) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857884217955877012) (lf 1035927976967716918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224209946) (lf 1130525563401519142) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293463) (lf 693635712381304852) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 9150539907251877609496) (lf 1269787) (lf 1269787)) (node (lf 12752224416) (lf 1008922871877861460) (lf 12752224416) (lf 12752224416)) (node (lf 57731139264581) (lf 1130534361910591562) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375445) (lf 882787996242837526) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 810742494416699403) (lf 1071946878650482724) (lf 1335443)) (node (lf 11611185315) (lf 9150395803058917769260) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1130484879457419272) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7583965233) (lf 8781505937789120135176) (lf 7583965233) (lf 7583965233))) (node (node (lf 139275) (lf 1080976070084001868) (lf 104460584681534) (lf 139275)) (node (lf 3288719399) (lf 8412697181293080428596) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 1130511268676403222) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056429) (lf 765688906225369100) (lf 2056429) (lf 2056429))) (node (node (lf 7822122132367603810436) (lf 131949851967495) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 963872583295090746) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 138001997414448) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 7453250299084138692628) (lf 3260711) (lf 3260711))) (node (node (lf 8043618171440365453450) (lf 1026904286380720152) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6778560579) (lf 9150593984532266614870) (lf 6778560579) (lf 6778560579)) (node (lf 61029942616103) (lf 138004682096744) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 738675005042491418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 94566456066059) (lf 93464394334250) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 9150539918246993887276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472097464516) (lf 1130525561388253192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007251) (lf 74772696924168) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 1035945568885194763) (lf 111057654448202) (lf 1140957193)) (node (lf 62125695672337) (lf 1080962875072053300) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040505) (lf 891789696731381772) (lf 1040505) (lf 1040505))) (node (node (lf 963853893275631750) (lf 8264916047727113371672) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414164371814629418) (lf 102263037968442) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 16845045816) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473717) (lf 7453367392674450538516) (lf 3473717) (lf 3473717))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 9150612001129799385178) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 6124994647185017716744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539307) (lf 909811792090693658) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1630343) (lf 1116991672963498036) (lf 999892582744703018) (lf 1630343)) (node (lf 1400875) (lf 1026915281496997932) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 6051207673089068548108) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 1026943869671735392) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 9150539923744552026166) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1130512369127571492) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260681) (lf 909804097522712588) (lf 3260681) (lf 3260681))) (node (node (lf 48929945329673) (lf 819738702179123224) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548461) (lf 1026932873683042380) (lf 1548461) (lf 1548461)) (node (lf 15101313184) (lf 1130525565414785092) (lf 15101313184) (lf 15101313184)) (node (lf 3211583) (lf 6272631657866327261206) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 8412670146501176623132) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 1026943868799320160) (lf 5436399685) (lf 5436399685)) (node (lf 16175177957) (lf 693629114774667272) (lf 16175177957) (lf 16175177957)) (node (lf 3473785) (lf 87966836260896) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 819740903416971292) (lf 90165859450916) (lf 548899)) (node (lf 12013838499) (lf 1116978477548781596) (lf 12013838499) (lf 12013838499)) (node (lf 12101532535097922191368) (lf 1080990361923174502) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1080995317645164718) (lf 765686709349597192) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136398098442) (lf 102263910383674) (lf 108857020432440) (lf 81000834017453136398098442)) (node (lf 1351106279510458380) (lf 9150422829054728552500) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430150867) (lf 137998642053140) (lf 14430150867) (lf 14430150867)) (node (lf 8121147449) (lf 7010483400919983849484) (lf 8121147449) (lf 8121147449))) (node (node (lf 117108525670547) (lf 126452293746699) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638441930775) (lf 1080963973644107830) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245001371) (lf 138000118251562) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 720657307998093332) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 8855401009271242670104) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1026937271729553492) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 16442523728) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490133) (lf 8191264178321450680342) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 91265371144230) (lf 1089541)) (node (lf 125906229436579) (lf 8855256905078282829868) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 1130496974085505032) (lf 1679437) (lf 1679437)) (node (lf 1974510) (lf 882780299661443080) (lf 1974510) (lf 1974510))) (node (node (lf 385055) (lf 112159515197516) (lf 909834882774548548) (lf 385055)) (node (lf 4228243499) (lf 8412724202890844700724) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364884) (lf 134700241453078) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007261) (lf 7453250294686092181516) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957885309060) (lf 136347898544139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 981886981804605498) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 16442392624) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 81369766428692) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 1080947480969691160) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778560517) (lf 1026938371241181270) (lf 6778560517) (lf 6778560517)) (node (lf 61029808136231) (lf 7453115184498247565320) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 8191102050933888303130) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074117765) (lf 918833285130780683) (lf 891806189405798442) (lf 11074117765)) (node (lf 12282355879) (lf 963864886713696300) (lf 12282355879) (lf 12282355879)) (node (lf 8707854107422429315212) (lf 1130484879725854732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 1071931485487562760) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1117010364661170262) (lf 130849266401360) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 8486340043499488362550) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108003719927611542) (lf 137999044771866) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991329) (lf 76972793724940) (lf 991329) (lf 991329))) (node (node (lf 1253401) (lf 7896017195049270280216) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 8855392030659290234956) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269373646) (lf 134706147213368) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424567) (lf 891794095985967124) (lf 3424567) (lf 3424567))) (node (node (lf 8117414157133615939724) (lf 8486313007608072929308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5839052867) (lf 9150621008329054142554) (lf 5839052867) (lf 5839052867)) (node (lf 7047274597) (lf 7453160220494521352200) (lf 7047274597) (lf 7047274597)) (node (lf 3309935) (lf 84669375119386) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10268844169) (lf 954863185889493046) (lf 130849266139184) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 1035922480751755308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1130525561656688652) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 675616915825278988) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1080987063388209163) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 9150548930943806783542) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 134701180977188) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 76972793921548) (lf 3244301) (lf 3244301))) (node (node (lf 48932092911641) (lf 837753100688637976) (lf 48932092911641) (lf 48932092911641)) (node (lf 12684992669) (lf 112158642618444) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 134703462613062) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 738672809240461334) (lf 3293511) (lf 3293511))) (node (node (lf 87046200935750735069642768) (lf 963856089278496796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973352519) (lf 1080987063388291168) (lf 5973352519) (lf 5973352519)) (node (lf 15906676909) (lf 720650714149552136) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 87967910199328) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 981870490002604060) (lf 90166933258276) (lf 1335429)) (node (lf 15235080355) (lf 1116978477951549468) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 1080990362862747750) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 74772159791112) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 1116994971498381370) (lf 111056580591672) (lf 95118293049477)) (node (lf 846771849111306380) (lf 918833288486420532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698602707) (lf 1130488178931875862) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 7305649320498383061004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516071190661) (lf 131950724382826) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 1080963974583681078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1130514568553513002) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 8781370836397368541204) (lf 3473693) (lf 3473693))) (node (node (lf 85232590957989897410068490) (lf 9150566928849641881624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 9150666041026793046100) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 134705073340504) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 6051252716781923729434) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 1026915282369413164) (lf 882796791798988838) (lf 4630585349)) (node (lf 12148056197) (lf 9150422824656682041388) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 1103489669972656136) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 891787498379329544) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 1026937269984591883) (lf 107759119564868) (lf 1695889)) (node (lf 7449600047) (lf 8855464075059188760628) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (node (lf 1810621) (lf 8781415867995595816972) (lf 1810621) (lf 1810621))) (node (node (lf 84022336846697872777953286) (lf 7822122132363240767512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136281) (lf 9150611983537613340730) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825498701911) (lf 16845176880) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 891794094777892884) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635340) (lf 1116976278928293912) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377182403) (lf 117656200757334) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 5534689829625983565832) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 7305676349792728727578) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 981883680853491723) (lf 1071950177184972842) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 981879285223211052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1130493675819008012) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 7010429357724455305228) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 119853881704459) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 1130496975696117792) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 8855247886883911794712) (lf 18143619768329) (lf 18143619768329)) (node (lf 9224227824150619963546) (lf 9150566957436944203852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338129) (lf 138001460625470) (lf 6510338129) (lf 6510338129)) (node (lf 3309881) (lf 81369766690836) (lf 3309881) (lf 3309881))) (node (node (lf 2214846487) (lf 7527091322972686172188) (lf 2214846487) (lf 2214846487)) (node (lf 127007486173379) (lf 119855224012890) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584161893) (lf 675614717875765256) (lf 7584161893) (lf 7584161893)) (node (lf 3424627) (lf 84668301574170) (lf 3424627) (lf 3424627)))) (node (node (node (lf 221195) (lf 1035927979182309430) (lf 6979977264) (lf 221195)) (node (lf 102816082649251) (lf 9150666019036560490540) (lf 102816082649251) (lf 102816082649251)) (node (lf 6510223437) (lf 1130488178797658132) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 6272586616372495335436) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1117015862219309152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 981884782781349942) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 137999849750566) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 7305586274501646270484) (lf 3244303) (lf 3244303))) (node (node (lf 84122774184073) (lf 8855355973274968883224) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732696719070564040734) (lf 8265105231896812109908) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 106993846205060452603936802) (lf 134703462809670) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260747) (lf 765694407004733462) (lf 3260747) (lf 3260747))) (node (node (lf 15100813469) (lf 981870489130188828) (lf 15100813469) (lf 15100813469)) (node (lf 5973270537) (lf 1080987064327864416) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 7231871349203642138632) (lf 62129856929895) (lf 62129856929895)) (node (lf 810731505138958360) (lf 8191102056431446442020) (lf 810731505138958360) (lf 810731505138958360))))) (node (node (node (node (lf 1597575) (lf 1080949681804935196) (lf 909817290588504100) (lf 1597575)) (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 136347898544234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210993) (lf 74772159856648) (lf 7584210993) (lf 7584210993))) (node (node (lf 7526974222789667537028) (lf 1026932871938015243) (lf 122052099637304) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 9150539922645040398388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 16712122612) (lf 8191093036038052151308) (lf 16712122612) (lf 16712122612))) (node (node (lf 117108525670533) (lf 9329164394) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 138000118644778) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 7453223277486374420500) (lf 3277089) (lf 3277089))) (node (node (lf 120409073868947) (lf 9150593950447406153752) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 981902374967394390) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 134706147213400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 7231844337501482516506) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 1080958476085461003) (lf 91265371340838) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 918828890439909420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495239061920055308) (lf 134699301863432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1666396739890462770) (lf 8781541966586139164680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 1117009265149542484) (lf 108858631127110) (lf 1695879)) (node (lf 12819226791) (lf 1035926878798266420) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 137999044444186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735103) (lf 76971719917580) (lf 8523735103) (lf 8523735103))) (node (node (lf 100615582834835) (lf 702645113209454616) (lf 100615582834835) (lf 100615582834835)) (node (lf 1405189058262892568) (lf 9150620990736868098106) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 105785658228184424664121374) (lf 138001997414456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 999880487445397524) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397517) (lf 7822194192156302082076) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 8855446081551400173658) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 666607517547266056) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 8191120065332397817882) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 98963160465419) (lf 909820589123387434) (lf 581639)) (node (lf 11141415048) (lf 9150593961442522431532) (lf 11141415048) (lf 11141415048)) (node (lf 6375989323) (lf 137998104985612) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 666609716570521612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1117012562409111563) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 9150503894947532996662) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769431) (lf 1130496975964553252) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 7453376395475658784780) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 7822239225953552613400) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685107381) (lf 9150593979034708475980) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212065) (lf 1130512371275055172) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473723) (lf 693636812966674454) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 9150422815860589019164) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 8486529217773582450784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 7010456377123196321800) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3252619) (lf 7453250305681208459296) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1269899) (lf 100064887291958) (lf 999903577189630008) (lf 1269899)) (node (lf 837764100167843978) (lf 7527091336166825705524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7584096337) (lf 137998641790996) (lf 7584096337) (lf 7584096337)) (node (lf 16712130775) (lf 7305604284502109274124) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 1080989262411497483) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387139475112755220) (lf 1008906380545622070) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909840411) (lf 1130512369261789222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 6272586620770541846548) (lf 3162391) (lf 3162391))) (node (node (lf 87971199107220) (lf 8265096191712208519192) (lf 87971199107220) (lf 87971199107220)) (node (lf 105015844192430) (lf 963886876946251860) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007363) (lf 134703731114058) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 82470351863830) (lf 3457357) (lf 3457357))) (node (node (lf 1008894837687255184) (lf 1008892086894460956) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436383241) (lf 9150621013826612281444) (lf 5436383241) (lf 5436383241)) (node (lf 69826438324303) (lf 747672310840082440) (lf 69826438324303) (lf 69826438324303)) (node (lf 1008889888743620632) (lf 765702101975515172) (lf 1008889888743620632) (lf 1008889888743620632)))))))
set_option maxRecDepth 524288 in
private def p34263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a46ba4cdf8e0246d48d18da71a1a316c8ed80cb00ea0aac15f86a523b20dfc687830b0642327c00391d5051630bc12c8cdea3b71c048da91a318b6343415f8da70d521a9c35286a306fe0c8468791af193e46a40f191b1037a34740f881f718fa153c0a9862d1a3211ac310844d1a2e10cc4bb51d988b634628ebccc7225233224aac0e312a9475602d80d102ba02c437986f70da61b64370870323a701ac00181368e7f035c22d873e859f0b3c05851d181120b248e5c6ed23931fb439d495592aa02c28c6c7df0e0544463818c418fbe1bda4aac6f9222204da380c2bf23661c0403e91c900ca369c35586a506fe030c1c58321238225541418c408e7f02c431082cf8df60b3c36fc6df0e7d310622986a70d4a1a8c62080a9015e46a48e782c90e721b4c3e48c7908de11ac316918d03b632b465586210bba2d0c0c88bd2a31b332c6648cc70c42177430085a519a531e663c8cd103c6325a63cc1db03be32ca620c6a70d46310465f8d0d18f244a42378d290c5a34b469985dd09fe2f4c30c8d3698f3349c12c8c3307f234da620ca2508a6001c12c8a22800f0aac35182c9232a1ce4003805b00be1b4c64f8ca90e5644a413785dd1955289603b80791979288e06b80d118812556105804f00fa1aac35386570caa194c32180a119c60c1407b823f221a0ed42cc4701857e01f48e480651b4e1aac35386a50cae190c14c91cb06fe0c2c190830323660e2c06191c119c625543808a2318f20bdc6878ca31a4633041588a2498f331fc63a8c77055628960ed8c78944728a451282530bfa288a63cc07708a6016c071919501ae323c63c8d428e0332e48c6870092ab1a9c8e8862d12a947468c691a9050a473e65f81db194146a665e81db193d463664d81db1971255635586a705320e2c67186570c860c0c8c6895519721c0603b8700a31b32fc6708ca11a4631fc0718c7899c701f40e1918c98f3016c17b8153067604dc8e6875092ab01f41428cbd193e343c02d80e312aa0274017804d008a31f48d48c2e92ab070c0f88c7d05ee054c4aa89570bf2256a380c4530d561a9c14c807d0cae19546708c9b1972337c671805b01c6473c050809d085e070c07b8c79221a054c1c68421026e33a438085dd0dae1dcc20d51cf80b600bc026804518f230b48d4c153235147363f586fea32301ac05891910dc1472e15f86a504960dfa8e4c6a504260a028e3c2a700ba46528e2c1db026d470e15f832ca38306fc8d851bf8066059403551bd8da61ce416451bb861646e6164911f048546de3f58720a36b1aac35386a5053a0a8404082bb041a0a028d9c6ab01b60e2a3bbc4551b291c3e3519129088635ec6b583e71b291b6e3f686f48013064c386870f0dae1b6c37a87770162002420c51b18d4a1a8c0d2c07f034946be355838aa30f195c325806300ca0cb48c351ad8da61b8403551ab81ca05128d4c0d1234f04dc03586ff0fd61b828d2c7f10fa5468e352919b8102466a884c0832211468638382070486467e36f87288f7f1fbc3df519d8e5202c436f86faa32f1a943519196a3370aec13e5199840e090a8cbc0ed0351465616480b123271ce48c8c7eb0de5463e352837ea31b013404e518b8d46118c22f91899af644a46c351878d4a02f41bf51858d4a460e05a837e9b4f36846d384071b29460653d917f8d9229da8bec239224d45ee35286a322f301fc0d451778caa192c1ef83e108de13328bac6a70c61458e8b187588d3f199434f4217842a085c32f409386d214bc049517380de060a8b8c141065945be0c781b48e871fbc3a1516b8cce45aa8b6c67707a212f28b5c2df060945a63409154a2cf0844016474d8fe21d328b2c665091e14b408a84aea2c71fc43a05161890e128a8afc133062d1f5e3eb863ea2bb1c543c5c7e50f15456e3598568a2b31e8c3d48760a2af1e1c3cdc7f10f354556330869aa2a707dc2b45151897a453e3c387938fe21e4a8a6c2fb22971c543a2c7e50e8945262448504a28f009c0148582812707d404981cea28b19ec2708133097d450e15d8278a2830ae413d513f8a5617b41dc8446a27b198c2cc86b3095944ee26b9139890a128289bc01500520f0a89acedb051641ca107c20f041a4472899c355223a44c6040820d057609ea897c52503fd44b629381fea2570c040748124a253020c23483990859449e3338365060544960ba912381ca0492890d1211c8e0fc471c5121a22e39241fa8e36a23f1c843f5873886b31a941b08358a23b1a941ac47658fd61d9288dc3670d71446605b81fea22f101c1f78e3ca22b019c1ef868307b9444e03080dd02f601c2888c7cd0e09443e1af82e10605443605d80bf0059084610782110cbd442e033846907b9311e0418c47221311ac21651078cfe1532882c0670d3619f433f83e4a20711cc06151018a4e113287fc64d0cb2133287ec455090143ee0ba90f981ca049a87bc52708a143d63528b4c8d43198435044d18d4a2d1a265c4d10c9e132a61ecc3d09fe311a879c49909361974323830321e308f4117802ca1df14bc1b786b8a1db14bc35c50eb857a09f2874c21304f1439e20985e28f5f1fbc3d750e58caa191c2f890e38a4e1ae2870c65d0c9e094c19650df8826142286ec0f50345436e24984950059436610982b904ad435e29984890a05435623c847f16bd) (ReplayFast.packedGroup 6 0x186c3498c1a98ab00cc0354c418d46076c0f18cbb1a0e29c662b91b08f9702c437986d30e72342430d82d08c030aec2d5c6a50cae192c196837e852b1c0435286010529140668085af1ad90a5614a87010a021f2c2d58d0094a31fb437645ab8e02369c35191290b551f2e6d382950a021a8c2d387cb225236123e5cda70b5e169c6bc4191840e01743518bd303221b4c39c82d08b5b0c2c8cc450192ea0a543808da70a0232ec2d38cd28a03369c3e582950e0214042d64a3581ae340a2d6c5dd0d4628d468385ff0b5733fc2d28d088a03369c3e585dd08c225d451282950d2e0aac02e82070b5e29442d5850103221b4c39c861f05a10646379872b0162064413845018d4e1a8c5eb85fb0a0116ae06b84d08a0318ac5e944d19ae217fc6c643458b4e16ac2d682070bba0aac35586a70d4609bc39586d30e720b2c2fd8a7517ae134414c82350a020d1410f8c0714d3163431f91a50f5929466d387cb0bba1a8c51ac4ff0d7a2f5a3e5c975144a0a546d3869705561c043518cf5197a01742d78d15225217fc5288d171a3a11840ef84ff01621bcc369873905a20b1e2fd85f717ad0a564ba8da70d2e0aac38086a3052a44a42ff82c70f9633d468e8cbd1a2e119c03d8a5100ba17fc68e81df232a17fc68e84ff03be01ec02e8a350162294606b8d18946b0a0c03d805d0d4a1bd437b86d70db21c343b98725048e0914185800b001e46141bf8193083202e40d5842f010e028c62d47cb8d4a180604082bb04fa0a04113825c858f0a542ff89751b4e1a5c1558701058e18042ee891319761f2c683491380f201741038d3704de1c8c3f6872c8f97369c3808697052a0b1c30085dd0d46194c32584ff0b822f2a300c0790bfe1a8c8948975199234046c181df08ce28d48e342c780f217fc351912912ea0aac30086210c360b1c3e58cc91a02360c0ef805d1a6e119c8ce48d598821c923e5c6a30bba36343e5805d14d223523e5c4611b1a01e43e586d90e4a34dc68447cb8dee02c40ef8cca8c0317fc4ba82ab14a211842ee86010f961b6439289131a0e29ae02e8d3692271a9c31586a312262f4c69b8a6989fe32ea528c0790bfe1a8c8948975055633246808d8300ba34dc23381df0e4a1b6437b80b1146b035c6be45ff88de338214ac9751b4e1a5c38086a70ca6192c2e482950bfe29443158a3494a30aac351862116760b1c1358bcb00f2476c6818d71199634dc23291e10e4928d63528d23181d17fe14a870123b6192c32985c912ea369c34b82ab0d4e17fc65d8d370e421b4c39c862d1996035c31091dc8bff1a9c14a8a51146a01e438091db0c96194c2e48da70d2e18b45348a6b14e217fa59ec5f917a117fe03e897505561a943518a09181e2f3459e8c17012247b404d85ff144610a406091ce94d701e435286a31afa479c68080d70c42471c5e68191167929a62ee861f181d2946380864b0ca617246d386a714d128d614a870123b6192c32985c912ea369c34b82ab0d4e46d451a8a5114d60a1c534c62d14d129ae03c8c5918a6315469b80d503aa467251ac6971b4e47a451a8a5188b611946b84a35a36a0a5403c870123b6192c32985c912ea369c34b82ab0d4629ac05a80b7146a07f4143854f14a129ae8da82950e02192c32985c912ea1a5c6d386a70c5a29a41438c6318a631ac31083f3141247b46124a6994d229bc2fc8a6a94a301e462c8c5318de479469b4a3585561a943518a51146a29a453785f9239d47ae058808b0de61fac3754295a3d61c0414a8c2f23e734548f8c3f71a350a563528081057609f414a91b4a3d7018c35586a523d6020415d827d050246d400b80d900e205e41c542cd81960a2c16651ef80fa011404e4b3b8d4a2d042fc8b3a94131a943518bcd167a063c50451ed80c61aac35491ed00e205e40bb81cca3db1aac3548045008e07428f5cd151a320fbc68d51e981ae032c63551e788c211946b651e18db206448f051e58e4a077c8f1c6d923c31bdc058429580fa1a9415d827d052a096a8efc7df0ed9473e4ba86a506fe0c2c16887390da61bcc39080b1048e473a8eec6a5181e2cf413582cca3b7017402f8cfea39f064465d5197848a08041404d37840e0912691c26b167933863518c4e99bf009c1404cd9a382336262bc1f70a9d313e26385528d2f1c0467b8da70d4e192c3218d23189e1a743158d370b4e34c434b8c19182217e460a4c4f8ca6192c2e049a99a5244a4693497580fe465a39fc38f08351c066d386ab0d521a9c35286a3057e1c048da8cdf0e7e0dfc1908253071626a462e8d231942473c0f191b1037a34cc0f881f718fe153c0a98d2d08d634a422685dd086625d24d4c9a9050e1a9c3168a6b14e3188430d8d9094d729ac8ee8a7093531aac1c586a718be31440ed8c53236206f40f88c4f0c5a31ac0a98621135226d42fe89ae8e7f369c66f82b100f21c048da91a3057e019435291af06fe0c2c190825319c2476c62f8c510e7e0a1462b8259184a475422d8c6a8e7f314402d82b100f21cfc63551db8d460a1c003845308b6119c8ed80c303fa153c6c651db909220f42fe883899c30ac403c86a718ba348c650805b0c5a34b4066845b0162476c37a8c330dae09643968ce11a6e0a24102861904de29ac8eec5fd14f1476e02d8031018e05748c8400780f20a1c0658006a3b3)) (q (ReplayFast.packedGroup 6 0x349c6a982af01a20b428d3c05923161e9c3948243001600148d3518b80b21ba438391d288cf119c8c548d591aa091a8f7c6c306ed46b68d686f2a3db34941898ca08db7004405886db0da947a666a83431a414796106829ca3c334341a18d24a3bb020488946d98db207b28edc6c71815473e0a88c82a37b12242998504a35f01e413651a982ce057c63a51138d4a444a3adc7ef0eb546963638bb6a31f07c40e6518783f615a28bac6c71585444e10982b9050132d665a8c1e8f3b1fbc3ce4d798df602c26a4ccc312ea3292687cc9714a631d2651cca312ea33023c4c7ef0f112bce16c82fa8ef30b641a4453d8d4e0312134cc9b04d2315465f8af319760a9c02e80ab236a01f40038c570d4a461c8d9837f01860c2c2368cc9199601ec06b853d059232f439e82810fbe0804392824284d309a43bc8c9a98a71a9c3164acf85a2185c30547798506468c62a8cbd197e0a141438cb918a6013c352888f2366027466086ab071607c43bc896e84d3195c3258c9b18ae09a44ba8d488ef330f463b8169199d1cfe3668c1c84d30a0c64d91a3197a09a41428cbe84d30a0c64d91a3197a09a462b8d0f0d4a32e4567837f064232ec02e91990e521e9c3bc82832346289465e918718ae001c65f828718a601f402791b30142030c217845308da11c4664873f198d3526352837f065a094c8ba860d000d350e16c82f89a4735542308d5c99c301fc3528ce09a1f0c2c684cc9b0d4a338e62b837e99c309fc013917a996b1b3c5f94ca786e2326e355838298df30f41c54c5f80fe1a8c3528c5e98cf01fc35186a5006200cc6308c8518bf039c0e081a698af0b0c0034c5592ea2b3e32b864b0d4a001c161837f159e0cb2620c2dd06e60d2261ec0db19c5303e65e85dd19912c2606e91ae946b30f46144a238d4e11cc06240ab8d4a001c161837f23462bcc00382c30cae192c353830b065a02ac23880c58c621842055c975144a2c248ed8a35018a02ac06580d71a322c3c05d846d08e6288c6818c6b199636346be8d7123320114050838f09fe1ca421787a70ef21062587c6530c96171430a4b09854a0a9c67a4a35a3b625d451286530c960b2439e87df0e4a2c3c8cc8cbb0b8a185451a847316112c3e8ed8cf51a2a091c2d48d1e9613077c6834b0788e6153a579c00705861a941bf8acf84a645d43064aa988c6117c1654a7181b247ba529c0e722f528d630686150c2e114c167464385b2190a4cac6a31a2e44a468a496781020aec352827d0506471a489c0b10f9723548cc47598fbe1c92395cc9f18fa30bc38ec151026d1b6638e86d78fbe1b92369c05d18a91a5e2ee8d00859734048948cfe852b016c05891110279064635184b70976154c683400783221c040038d011b4e1a5c14a86a3225233fc2328c9d00b628d415591af0b56030415d8c4119ea01e43e5419183220a546d386970e021a8c32b86530c960cb42d580b901820aec36b9129085a1724014839322f60b2c6548ca707d232c2165ca250d4644a402e82ab0596343c69f8cc1040e11942d781db048a1c9436c86f71a86035c05842cb8d4644a43538311059634542d78b0d0bf218ac58442cb80ba0aac35291990e421b4c39c872b01ae1a742d78b0d159e17e413582ca8daf1c0414a864b0cae0cb40038da70d2e32ac6a083110dad1cae15586a505920b4413585f915a91b5e35386530c9618ac2e08c6f1b09190e17c9163069118063f88758868b057c6c0426f87ee36020c8c2950e0206441378601193d09be0c88007052a1c046d386a30ca6192c13791290b920d143008cf4868b1a8c89486570c960cb48c782bb1a2a343c2d78311160d09be3008d168323001c14a8da70d2e0aac38086570c9601e419691af230a16ac05c8191195634046a0805b040e0c448cc87230dae1cb41378283050a0a1c6748c6719c6013c04e8c8b03e2259a0c8c701052a192c0038da70d2e1a8c32991290b92192c32b832d0d4e18ac62b8643068a06441888d4c8d3b1a8c8948d708c871a8c6808d092252186c67f85a5181d14f6103826f237a1caa1a2c6a70ca6192c31585c1196a064630d85a7181d001e34e8da708c20a5434b87010d46195c325832d235e46142d580b901820aec5388c9f194617740c8800718a2470464b834505060a1464d804f013a07dc2a78cb309fe14f457943458bba01ec1558345122514f635586a30cae190c0f881c3132a0c141998aa88323369c14a8701235e16ac15d8a71193e177406086970d4606448d891c103ee46d4628854f050e32cc53a853d14a506460548da7052a1c042d582bb14e2327c2ee869d08c201ec34b82ab0d4e325c3168191195929c63808295235e16ac15d80c10c96195c196869d0d2e369c3538c5f03b6078c538831119c246a42ee862d199618845874ce18d4645ec8d880e703ee07c42a78d1d192617744b3c15312cd29c63518cc114e2352262fc701052a46bc2d582bb1b4e118434b8ce11a1e001c62f91c11982369c38082950b560aec68785dd0d3a118403d869705561a9c3168d4301ae0646310819099c31c0414a85ab0576192c32b832d0d3a369c34b831119c133e6023911299c31a9c329864b0c56170462b85dd1a3e31be30d85a71611315e5898b0f0bf62c1a34ecda7052a1a5c38086a70c96190c3008cf50bba33e43158d090d3a) (q (ReplayFast.packedGroup 6 0x119c02c80b114121be43618374858b023c4898475006a28341628da701061a8c060842d07260a8c89481df00ee318c8d98b3b8b5e0fb467e42c584ce0dc41624a0d811e00d44898a0d1b4e0ac435184752252119c0ef807700b202c437b87df0e4a318c1f98b3a98c7001c6a94b3b856201643528d031aae081c2d7837f06160922506c91308ea00d41a18a090d861a945a3864b0d4644a432985c9168217dc6298b4a94131a8c8948d7b0ed30fcc6ca461da45e10b201ac913006a18748ee87011a21187601a847501061a8c30e876901820aec216921707260fb46a847698c3a244c6d38475011e1da415582b519ed1da635180830d4a0a04015842b085e09f4141864b2252194c2e4846703be01dc02c86a701621bcc3f586eb0f0a318c3b48443013618b45068535167628242408d030b5e35c259dc5f90bf62cec0c78a06806b11d404186a3006a0304216839319e6477490a83ed1a2533ce23a80830d4600d4060842d00561a9430e827f1226192c35184752252194c2e48083085a0e4c214870f0d86283635486a70d4a1144316809b141a063c5a38b410bee2d2a387cd7b07da35aa30ed1f1242900d6489808f006a477490a91dd1a32119c03b81df00b247d405886fb0f4e1f3c69086c30c3a169468f461d8c3a1812047c0d101a634b201ac91306e2480c32586a308ea44a432985c90106119c0ef807700b21a9c35280b10de61fac37580350d861c3c13e8281005610ac047818f168e2d042fb862d1695318e018808c811f10bc141805901621bcc3f586eb0c96194c2e486a7011e1da404d862d141b285450885f714191da663583f318c51c3e361891308ce01dc0ef83712406016405886fb0f4e1f3c90a8cf50b5e181430e8d18806b020c03b86a30d4a348413e8281050600ac106842b19e610bc3878035011a31ca1bac7cd0ed20dd223ac91309fe11d4233807703be35f40698059054602c437987eb0e72361c6948ce98c420b4223ac4ff1afa034c4898d8708ce077c03b805908ea33a468b82b101621bdc37c87df0f9a1c943b48d67243a1c046aa4d6785621a946808d671aaa0dfc185923099d30164352808122260a04680801d0056080415a919d0b460f7c280447589fe35f406989131b0e119c0ef807700b21a9423a83cd19d2345c15880b10dee1f7c38187252442485c1bf830b2462340419092191a82038c0ae8136a46301648cc522189fe48766c38d7d0d4e0d0c36186290d4a2d2c30c8d849acf0d0c0ef82b10d860dd2674c0bf0176244c27f8d8708ce077c03b80590d4a444c1408d01004e080410682b519d202c401a86f30dee1fac3ef86e10e4a01ac121814f061605141bf921906263552489c6a312264874041912908da10b46ba839307da359a90ec9131b0601dc02c8d8d01a6115491080c105460b0416182bd1a66341c6ad8d1d040e077490e51c7a38e1bca910d2210a7948ae168911f233148864898d8d08e20fcc6ba51e3a46218328d9c05908c6478c8d94c5d81a2031c62e51b380b21c941f68d3719f91b9637287df0e7a0b42489c91305820a8c06080b909fe077c03b86a3236648846afd129085a0e4c91583f307fe357a915cd711ac70fb46b1522180b235f46948d0101a61164103921d8162467437985a3238f1fac3058739246146ce48982bd09fe4872489c53d2366471c27f81df00ee1a94229847108da35b46aa89131afa0dfc90c80d30616038c25d8295054a34a28e3c4ff03be1a9c06280770d4a02ec229846d1afa471c68b51b3a456488415791b309fe077c03b8059243235f4069845901621bdc3ef8725246618542d183f31ada317c6808313040e09228d9c0630d521a8c3539221055e46cc27f81df00ee01646be80d308b202c437b87df0e4a48d430a85a307e635b462f8d371a0148d627f92339afa11c41f98d6ca44313fc0ef80772442488c90ed21d132948863528d170102444c140826f04024882918c61705a148be00f80c2a45b355c1f99216a45711b429e5229850a02aa913c2a523a946ce041846d085210b4061839323661142489cd7d08b2244a912c3210b89244e02c86a51aaa35f416180d306fe0c2c1908d01055a244a8e3d11304fa034c6808283238e34a2911c6a501020af4140802b0d4611b4216522180b235b46be8d0108e2034c22c82b30c2a487e2d1919ca43b13fc35186a504de020c236842d00560fcc68c82bd0501486e6d184bb196d357665b8d5d01c60d0c0cb520f86861a949075219996613fc6555213a3ea484a8c4c6a32311485e3518d531ab644a427f8d54a42b265427f8d1ca42734441588d5ca423054409c4c0f84d2303c66a51f5855e47d2907c5dd0d7e2d1a20bc2af068600340078197082e09c2906c4bb0529479e8f38d7b08ba361a905c6f3016148268fb82a91a21481e8c980b0a40b081c8ce51d78d46117c23191d6a327464c1685203a4060ad415b8cfaa407342c1598d5ca3b347646c152018bba2ca21f2c4cd07c946768ce8244a3ff17d400347d58fde1f5431f51fb80b247ea8fec6d70e7947ee01a806aa3f3168c30a48c38d521a8c325865500f201ec66b8d17132a44a425d84d30aca34642ac88c2a35b01648d651f7855e0a946924c5f8b76185262cc0310066316462f8c7a95531a8c55451f5856e34828e9d1dd0d4e185c31585bb1a2a) (ReplayFast.packedGroup 6 0x11c4511400d87e643f43518913001a07740ed8d131aa610766278ca4801b0fcc87e8913000a01dc02c86a3001a354c67d912914120a9c6aa8d110162081c37a8ce70fda1854305870d0ee602e405a8617059e0a0c143828518c2339402780a1013a10bc0d5841d04d60652006c6a70c620032165c5b10faa1eea006c07700b20fcc87e82a901621bd43f687730e1a244c00286a30d4a182c68f8343032e2cac006800b08f2339c20c82ca9a3f0fcc87e89130c220af42058d1e922701dc02c80c108e611c46898cff1aa60acc05886f30dee1fac3ef87390e4a244c2d191e2922733fc02c8d37122543f603b86a71a4a349c0ee8471141211d46868cf7141a081c6738bcb8c62182a59ecb3d179536763108d669b2335542ee8bd29b171a8c35291e11a722ca45978d818bf22caa6b5cd33097632826b3c6a317b62f4c2fe8bcc9ac711c46b84d5f88e636326acc4cf0aa5346e25b80591a2a131c64f8d1b01c6057c09c4d238d461a946ba8d1d1b4644a41a192011b05288e6a98d15144635d2689c1dd03be356a46ac8d501613416156919894470d0c3608b2e8edb16a46c844298fda1dca20ac08308510b16351845908aa476201ac6c30aae14fa002c08f006a001420a82bf14461c02002c76d23fe1db42fa82c5000a1a8c6a98d052252348a3b6c76d1b4e031420a4cf390161b1c4034415800a355c3b68005082a1c3c6d3845b0e0234941558cf2882b10546d3845b000e34169018cf3858a00d4351876d0aa612dc002807700b2354c2ff8ca51ab2038c0ed815f18c702c48888138882b1db420a80c58d4e0b0c0624415800a10246ac42c58eda00141f98415058a1c3e353870e882b0fcc0028c6308292c3e1e68b0e98c70fcc1e6876d000a2c3c1618d5698bf0c841bf4b3b8d4625be041842c8edb001401a846f08e6318c002803508e60fcc20ac0071aad00160478004868b1a9c22d870f231109c604186a308d610b41c98d62800b001404186a3006a11ac6af4005800a077401a827108a633cc1a28d6d0bfe32ac6c0815f082a11d46c3845b1af911d61608c5e882b32ac1578d131a010d1601a800504e233cc1a18455082a1a8c229854f06e214c435586a5070e07ec4b78cfd02be362a138c005055e077401a807700b21a8c05886f70fbe1c0c1c68271241e35b42ff846f1956154c07184b7068a04e2138c38d000a0abc03b81dd00b202c437b87df0e061bcc3f5873906e200d4351876d0aa612dc59d8d05017a09c423a8d6d0bfe32aa682c2c10c22474c30a4b3b8d461db42a984b700b22cec071813902be3682138c6a3006a1db42a785550aa612dc00282af00ee077402c80b10dee1f7c38186f50fda1cb437987eb0f0a0d0c29880bd040e09c420984751676339c305861721fa33f62688cac99cf016490f4b3b9af617fc65b447583ba01dc23a476d88de11cc6bd47698a024812387c2c101890e361fc83f71b39003e2398d94800b077401a8077000a1044007838d24461c3c8c4845b0d391c3e23284571b290e36208899506eb115c68c400f8d4611ac2a984b7010610b41c9838d003e44a41b88059001e444c911920301621bdc3ef876d0e1e1da41ba8cfe8ed3016459d83d2801f10448f88994800b1da4002845b08c235f2002c769056e077401a807700b21a8c05886f70fbe1c0c00291dd001e34542ff846f193e154c07184b70272057c68d400fa3ba47c2002c769006a33f4002803503ba0adc03b805901621bdc3ef8703001e02f602c86a319fe17fc2378c9d0aa6038c25b813902be3412007c081056e016405886f70fbe1c0c37987eb0e720dc435186a5001e02f40608553096e0dd42ff813b19ce34c613f82830591339e37b87df0e4a01640158201048a168c8bb413b80b247b46988ca102be04ea1bac0810dee1f7c39286f30fd61ce437082b700b21a946938375050609fc0138201041a090c673830b062647ec654814f02890dd615b82c8801f020435586a90d461a9c352827d05020a0c00e820d0542003c237854f0186036c2b4400f8de61fac39c82b70592349a002c081056e01dc0ee805901621bdc3ef87250eda1bcc3f586e10d4a0f346b38d010a0209141238201001e0014185831305020f4c0358cab017a12dc1ba4d6780ee359c1fb8d049acf0e3c040805901621bdc3ef876d0d461a942d783d3096e154c06082810402467267ec2b700ee07743518cf523e234542ff846f19fa327a3b4c03504de361c3bb8d210102444c68583712406077403b86a30ed235ec2ff846f196e33f62a980e3062612dc14a426f88e609bc8ee82c118be47ca137c47303ba28341378cfd0bfe282467a8d1b193e35460af8d138626469a67eccf31ada11546b84cf388ba115c6be4a0d85520acc67b426f88e6077403b805901621bdc3ef876d0e4a09bc5068d1512260af48fc4a0d8d4611cc2a984b703ba01dc2ff8a0919ea11d464f4a098d4e0af4062491380b21a9467f8d1501020af48cb426f8d4611cc2a984b700b209bc1c783d30b460fdc30a82bd1a3511d6071831305290dd60a7814a806b00d41ba86a3225235d41f98d8c86eb00d41ba80d31b190dd601a8d8306ea356c489800686eb00d44898da308c201dc0ee80591a66187c15b9206858b1c046ab4035806a244c23a82c506ea1c04916437583be01dc1a1808f055e)))) (q (q (ReplayFast.packedGroup 6 0x114c2398471011e001426889750352009c07382810d3a0e346b68ca9191201ec019815123211a768fb92091a191a5e0478d03195a323c302c1510da51346001846788e2332c1f98cc6883b016465b8d211a16078418991a10839115e35186a500fe06a407380df12ea000c134805900f611842ee8cf518fa327c0a88313026e1c143e686f90162033c0638cd72382316a138c003000a1a8c352807f0352039c06f897500b234846d1841d00f2119c38287cd0df202c406780c704e109be0018c0e801f030405d800304d21a8c352800f08d6332c6be81a90bba009c1408d1884db192c32983cd0b923474137826c882f114c001826900b2105c03c80b10dee1f7c381841d0bba340465582c51915107602c8cb7192a0b14685441788a6030405d805900d202f467a8c9f00f60c4c05891110e550dd60f08cb719560b1e2ee8c9e858b0c4c38e427199ba4704639426f9a4216bc67a426d9a4233d464f86c306262c320cbc4bb2421065625d9211191d0316019815100d5003600186a30d4a330c688807f001902f600186a30d4a332468b800d99be06a2002c1e103ca32cc4ba8cd08007023c0028003000d002e02c922a8007000c00284530189001605e800b0006114c00680050d46195c32586a51aae1c3c1a18d03032a35c48948d7d08be33f4268831306622b320cac003001a11742318d7d04e23632005c00b017904ee35191d8817b000c00686a31b2a11942308d71225235f2005c003001634441ba89950822117c1378d1c8017114c50440038006001c00182c5001a1a94161837f00160a9405e830b00ee340c190870f195a358c6af80e303b6483205ec2c500160a9400186a505860dfc185800d00ee01648cc87290e421e9c3f586fb0e7202c416881df0c2e357c308400b80060b0c162800d0d4a0dfc18580591a32020488991a30502340c1418201054e46e2001c00d1aae000c005800d000a0d0c35286a3165e2ca4353862d1b023652001c00323ba003468c400b801a115c03b8059058a000c8ee920901621bd43f6872d0e1a02f46ab800d000a01dc35186a50686221c0cb8195001603840d5826d05060a1c1428c8f18d633b43878053016e027205ed1dd1a31000e0068457058a01dc02c8417240602c437986f50dee1fac3f687df0dc21ce43868725083a02f46ab8005001a480c35186a506862ca434e80030d2e342a001c00d08ae01dc0028343032e000c06f86a50d4622145978059233234dc035830b0c0a053c0a28d5c817b00346ab841d001a115c03b8059082e480c05886f70fbe1c0c00286a7058e342c05e813b1a0d0b1e006845700ee016420b9203058a001416346058bf60b42163c6a30d4e34643168d950c0a168c1638d668c0b020405886f30fd61ce4352919d040234c220ec00d082e001420e447f84fe0a0c167441d8c96194c1e685c90d461a9c681862d1b2a16bc59e8bcc882f003422b807700b2105c8fb80b10de61fac39c841d1ac60b14681820719ce2b3a22bc1dd1aad107620b91f7001a01dc02c8d031aae081c0ee876d2339105e162800d0d4a340c68c8d570566020415e827d03ba1f3a162c00d1a5904ee361862b0d462f5c329864b17b617dc2e08bd0801b1a9c006845308ae116c22a9189068a0314318845b08ae11548c482c508a6001435186570c961a9430882bd132a04ec89485ff1aaa34041988cab06860c4c566413b88aa115c22d918908a6182c329864b0b8900d635189a8801b003400386a7001a18b41f9800500ee016435186a5027600d420e91dd2426244c0ee80b10dee1f7c38184170c4214fc5958d230686346c2a94417801a10748ee921300ee016400283f30d4e18b409d891303ba02c437a87ed0ee61cb438681870d461a9420b441d806a04ec353800d0c5a0fcc00286a308fe18140ee81db083a344a302c00d240601dc02c80b10de61fac39c813b19d200342048da0806b04ec353800d0c5a0fcc002860523ba484c48981dd0069244e3518da71aa6344431091291b2100d603b805901621be43e687a50dea1fb43b9872d0e1a4774353800d0c5a0fcc00281870d461a94489846f1a4600d420b49138d461a946bd8d150c420d0c595460582761a9c006862d07e6001423f846f1a261a8c00283f3001a1a9c316813b08fe44a490180c1017601dc02c86a50c0a369c6aa862117a60b3c2ee828304fa3442302c00507e60034353862d08fe11bc06080bb0d4a181413e87cf850601dc3e5c0592329181603b805901621bd43f687730e5a1c34353800d0c5a0fcc00281870d461a94691853f082f462469091e9082e2cac23c84188a7f1a8c31086c317b511fe329864b1af617246ce413b8d4e003431683f3000a01dc02c86a31a4a349c69c8d8b03ba0adc0409113016233dc37b87df0e06244c09d8d330d861f2c23f413b8d46154c26384b7027511fe0ee807700b20adc05886fb0f4e1f3c37c87cd0f4a0014361853f08fe1812489c081222633dc15b81dd000a01dc02c86a30d4a030423782811a660804361919d0f972f5c2fb8bda801b0fcc03b81870d4a0034161837f0616244c3e591dd0e1e0c8423984711a7e31e465492271a291f2e48980c50d4a0b0c1bf830b00ee0164239847119fe35d415381df12ce02c43e58d149227349c23880c4801b0fcc00286a30d4a00348ee870f08e6) (ReplayFast.packedGroup 6 0x9bc65e87df05861c942d6837e800b000c02c86a30d4a00146618d4900fe25d40d486f5004e00a406f80e7001e3554894842d1aa60304229846d08d6003414092131ab601e40f1813d0161003e00180051a92330c35186a500fe06a40738c8502a21bd4633826900f6003c67d91dd1a221a742ee8da7003600d40f18d5b006f11cc387403580b2464200dc45308ba11d46a9400f80f6000c0028d4919861a8c352807f0352039c6428151236206ac37a8c670da61b8c3f686ed001e075c66d8d5723823184219808a801f001469280031a92330c35186a500fe06a40738c8502a21bd436986e10fd61bfc37982a700f6037c02c80b10272114c22f84b70aa6356a002c0030d46003c894801b23ba1a7401b80050d4644a404184110006016432586a70d4a19540629189006a331c4ca80d112ea06a403c8029085a10ac229846b085e02c46b8862d0276134c37986210a7e1b0c3f58bbb0f0a14cc24040c58d46020c02c86a5018a13440d486f50052037c073842d08a611ac09e80b100f201d464f8d1d18b64704461413d80b21bdc3ef870307e632b40ca8d8c818b25d4268403788da1c3a00dc6a3001e44a40018037000b00142358b3b0df60e4c4ba801a806f2834351800f2252020c20880030d4a00dc01a8cc719fe03444ba81a901ce1c3201bc00f005e1a8c89480830cae192c352865509a225d40d48331005210b41f9846b195a340c6ca8d8d09a60c4c36184bb15e100be3519129000611b459d8029072645ec00dccc507da331a007c00304d2006c01791dd04de25d41ba801b005e477413786a30d4a01fc0d480e70dea25d48fa800f00b200dc6558c8b1a2e00cc0a88079235a02c422983451af900de00d802f23ba09bc35186a500fe06a407386f512ea47d402c807b006e06440584037800609a48ee826d00b21bcc3f586e1006e17740628c7c806f1bcc3f586e100b2031464a402f801e006c00186a90d461a9c3529203005e01fc4ba91b10352039c01b81e103b200146508cb7195232ac64c846f0a9e47040f9862d195a11346288cb10c4210cc8d48976806f006c0079203005e1a8c352807f0352039c37a89750e42006c901800f005e00dc09e819188c21dda09ecce100f61a8c352807f0352039c06f86f512ea016405886f70fbe1c0c09e807b071904f602c8ca118fe0b1467b40378d461a9403f81a901ce037c4ba8457083900be0018cd504de32fc6648cc7197601ec230802f03c200142ff8c96805f0344040800304d2016435280b10de61bdc37c87eb0fbe1f3437087250f4a00bc64b831311aa090c2fb820108fd00be06880030bfe3344361802f01ca31dc3698167199d00be03380810006016409e91fb00d632e40178037041a00b41c88cc4827b000c2ff8cd100ce053c0a384b70a8213dc667400f8036000c134813d23ba09bc4ba86f506ea09bc8fa81910d4625d41e6864b0caa003c6ac419184de1a8c352807f0352039c06f8975079a479c001826900b2064403d80b10dee1f7c381826d032e177490d92111929065e02c8c7d032e3472136c2c7196d064602c8d171956322c6c1807902a212ec631413d879a000c2688975027a001400786fa827b006c90184d10d461a9403f81a901ce037c013864b12ea1bd41e68655027a356400d920309a201fc4ba86f50d461a940d4802701be039c09e83cd23ce016414a80b10dee1f7c38181910036480c2688975052a1a8c352807f0352037c32b864b06621bd41e691e704da09c4670838d85061f2a14ac6550c960f3426986530b9201ec6c38cab1b06140425d88c684e334a48f68ca11ad601ec14a426d89a201fc4ba86f50d461a940d4802701be039c09e83cd23ce0164302826d04e201e43b4413d8d4a03041408416801f0fcc007401b871a1c3c395838d0eda25d400d81e103ca32c42048cfc80370e34395876d00fe25d437a86a30d4a06a4073853d057a037c50680590036154c25b813d19ea327463d8d0100f2054409c86ff0e0a1fac3e686e10df20f94058413d871a1a9c5e5838d0d46006c2a984b70e561db403f89750dea1a940d480e70a7a0af406f8a0d00b2168c3b98d3700f2081c3948ce70f4e1ba438383e519560c4c09e43e588aa1a5a00dc38d0e561db403f89750dea1a8c35281a901ce14f415e8a0d00b2006c67a8c59193a31ec683807902a22aa48c8401b871a1cac3b6807f12ea1bd435186a50352006c073853d057a00a450687730e1a0f943e7871c87cb192c32a83e48f9f081c03c80590b46339c69b845f0e5232cc64987a7062605448c5470d99521c34644477398fa1c3464f476d941a000c3518cbf1992331c65d80d10eda154c2638c97199e07846a8476d8006282465e820700f632fc0688059000a33448eb80b119ce471a395c38d0e1e0e341e684d112ea1bec37a86a30d4a01fc0d480e7141a2c3c15e86050e43340438eccab19161c361898151234d1bee00186a30c9619546ac80048deb033c0688cd918b918161c7845d00f6283435186a500fe06a407380df12ea016405886f30dea1bdc3f587ed0fbe1b8436a87030e4a181437d8191993a31ec0c892108df71a8c352807f0352039c06f897500b2081c008803318ea0c4c8cc46058d461a9403f81a901ce25d463e8c9f0c0a33d2268c00307f2334a1c6c00300b21a8c35280bb0182)) (q (ReplayFast.packedGroup 6 0x18c21e5c57d045a13421e0c3c100320f2a5e8c64d09a12f3636e82f89797079c2b14b3d8a861582597c51f092212ba595c2e122392ca63c487af0b1618e42504b0f89221072567c68709a52b36343832a9553123c22a4a5386ca08e41844a358c7e1792512c48f095d288e1b286b8941b0d941824a098b561cba4d4c3b908bd26568b18af292ef1a1c0a0832a92eb17e42f1496783ee0e12489c52311a9243e3438141099923560ce84b2918f15f401648c38afa15ec0164885892212023f8c3610d711fbe08a84ae8fdb040c0dc47eb8db20a423f2c2d906991f7e106827a8fbb01ec03c87d88fb71b1c48747d98ade17923ebc4870a111f4e03d84610dd91f4603e80db01851f3e35a86b7088d1f3629084ac8f97014404f47c9882a25bc1c990f681a7034c06380d11d791f0e0658435007a02323dec52903a51ee677485af1dbd1ece022809e8f63152424b84808f5703b40d0450d8a1a105a3d4c4970a3a150c24047a781ce06f40d047a58342069407a84808f47160c32f47998d6a18a23cbc52d0d711e3e1ce839b0cbd1e161b683028f03149c223477f891e10b23bbc2df06051dce36889248ee3031c018806a83db07b4044476d824e04bc0748302820b03940a6403f807e0bdc082476b872a0f1a192c325063e197a3b4c2c322051d8e04481050de61bba14dc29b0a351d5e16c8346811710dc04547558a5612ba3a9c02b07891d3e29586b88e97084411f473787220f7a399c53f0e811c9e060837e85371c9c2ce833a852f0a6c35a8296838b071404e472d804e03bc182823e8e570b0c061469f8d3e15da378d1cd0a3107b6378859b03d91ca61c883c6838f07140e386b8872b0e5c1ca865e8e4b0a9416447218e9a1d0238fc2a7065f032c01d828b0e390c9e1938651065d002603d80088e3b01d48e8471b80ba2352005c2a700151c6633091048e2714bc896470d8a5a44ba385c6a52265001606080048e0f000c51a47058812445a381c6a3188d01ae02c806a84870174121408d80ea02320c9c0770325022603a8088883701ec20d43d380be0f4a124c05d0491091e02e82468273016c09c441980f61062045c0750115107e03d841e826f198409b46ff8fca1f5a37ec7e50f2d1bee3f2874e8df31f943d846f78fde1c4a37ac7df0ea51bce3ef86fc8ddb1fac90546eb8fd61f22371c76b0ec51b763b5874a8db31dac39b46d58ed61c6a369c7a90f451a7e3d487988d3b1ea43c7469b8f521e0234bc7a90e3118fe3e887c28c0b1f443bf45ff8fa21dc22d6c7d10f6514fe3f8853e8b571fc43de45a18fe21ee229ec7a70a79167e3d387568b3b1f343aa459b8f9a1c7a0ebc7ed03ad16663ee863e8aef1f6c31f45418fb218fa29fc7d30c7d14f63d5857680231b7400841d78daa0042067c0cf00b2075a28dc05d1a091466071805b2389145e33f869e8a2b02048a045138102450a280c0532255029603e80a4814301f405044d18cc6166a183c667060d109e04184268857020c215425780ca095a140c081050109e6040827884f7020413d427d810209f225ac08121d109fe040827e86ab1a941aa44af8cca12ba259c6a30a2912c63518516895b1a8c28c44818d46144a1efc06707bd052e031814a829b018c0a6407180c201c204fc07d013d027603e809c814701f4051414980c605220a3c063028d11fe331859888eb198c2d044678cc6167222fc6630b3d115e33284b488ab1994258442d8cca12b220ec66509650c1633383048613199c18443038cce0c0a1adc6a506b50d5e352835686a71a941a9441780fe43720d1c07f0345068603f81a0834f01fc0d343e58d46146a1f0c06707c10f8e03383e287bb019c1ee438d8cfa45521bac667221d0d161cc910a8663019486c42c780063112162c00318750a560018c3484e3000c619426f800630ba136c003185909160018c268403000c61241e1800630a20ecc0031895075e36c806a8397018c0ba91aa839303940a2c063028906a63a381978fa21cca0cac5f1016106462f686b8827b018c0bc81448277072c35b81c8826f19fc34d40c5a3921cb205ec5f1088d02c61b38298815f153c2a884970a3102a635b8382811f1bac3f5870a806f00ac1e44035810243aa017c0b10c42464a00dc0cb2329003e02e8244800b11c4329864b0d4e18c4002400d8d9a2f6a002c5c50c19000e00d800518aa001400186a5057e0dfc19091dd001a31e401b826e8007006c001800f0009000e00680a9015e001400180590d4a32ec65f802f0102468c15d828105060dfc10091ba805f000c00680a9015e0014352826f197a0b0c1bf830b0016185c2338610801b003400dc005005e001a006c08f000a00348ee801b18aa000c65e82a5197d006e002800d0d4a0afc03280590d561a8c00d807f236206a452980df071607d40618453006a02c403c807b017900d600286a5057e0dfc18580590de61bdc3f587df0dc21c0c01a813702ba473a01ac0050d4a0afc1bf83210006016468791bf1945006e002800d0d4a0afc1bf8321061647740018cc904de28946608c97197e4754229845d08ea331a006c08f000a195c32586a5001a0a8c1bf801b12ea0cb200dc00319760a9c65f400d800a0034007cc5712ea16ac002400d800632fc6648cbb001a1154665400d8006332403d800500b21a9405889670dee) (q (ReplayFast.packedGroup 6 0x20403f88710aa614ec7df826b10f1205e041807f10e6204e28e87f9895a193c8aa41918322327a2cfc52719b906464808cdf0d9e167c0c886e90d8e1fdc33281910ff2204c29288fa9027064440986b88ff31b343fb87f911ba063c40b826b122d205e040807f11691fe62f4881704d620d467d87f8902f01f403f88171146021c428481386ca204c36386cd00fa01fc48b8cdd115e021c67b885199ea39e2409c6cd010201fc1358cfb10a20cd47d8818f1026337446e485190c63374428483591a6063c660459f9202337c3678191106a1ba436388c111f61b1c05c80830042004c03f88eb0f5212c425688d106fe14c42418cc3101607ec1c28365025a167a475c6c711d6238c457818f19c123ae366808100fe337446e8917031e23aa3fcc08100fe204c3fc88a304d63ec23fcc335066e21443fc8cff86ca33f2670c07d00fe3382460c6c71181316e1b98c5a99fb07ec1c54cfb80fa02040438ea70d263ad267bc18f11c533860438ce119eb1a4c7424ced8d8e23ea660c08100fe23ae13588b59f621a4c7e0419186d2205443a8191109a22d22bbc57711cf1a7425048b5902a22d43ff84f310ea0cdc4758081113b09ac82948598bce1ae20c8c81506d2020c03e808100fe19943fb852d11a6073c0e881f102421ffc19b885911d609ac82884130322227242cc8590026020401188e7047e08946608ff899cf14bc2264ce59e1e3c040d78e5499c3020c03e807f1cf23f1c2198fc899bf1b1c4244cdd8bd2332266dc58d19b316b43a34cd7846a0a5a65cc36700fa020465c4cd585ae03ec17d4cd185ae0bea40ac36900fa01fc40a48998d8e2262667c5251449332e78581af1ca1226e1b883869027204c0c7889a9993020c03e844c916315bc2c6459f994609ac05c837f1162167a651c081194633240d781b11e193326651807d0102394c0d68e8a920302e41bf8c9a90ab1b344804817902e206a40ac52903ee073a406c56f04d617823fdc4130a051fde041807f0a3e0c6a3fac7f5101a1fdc08187fa901b03f407d88548feb1fd440680ff1029331e33d915e998b121426d84a2998719ec09984db01fa12fc8a784a2997b15bc1358cb788261792656c48709da03fc441c4a310230bec37dc6dd0f211b8603e808100fe39cc7d182871f490c6e24884ac820302e44088883020232b41bf8021029a04dc411887d05ba32f41a4875d0df632dc03f887d004205140a781310b3e3c0c09e8fd31bbe1b8418d867512611b8603e807f1cf6031c01c80811f6602ec01282ad040e01ac37091b7001e168c1fb83df1fa132f6010814d0106063c47087a9197723dc3658930995b2044010814d020232b265cc5eb053932ce31f875e8ee71dcc47b4cad826e21f41b98930994b16b42c54ca380fa020403f8e771f3206cc77f4ca18c7e1782458c87906e6247a437c8e306e621ca080c101106b02e440cc37f0151205e0c788d88b3f01f403f88350b3d0406010814d195a220c40880b91976040440b837f004205346568873144a051465c807d103220d40fd88b11e8a06c476a483599423c440d88e8e903301f403f8fd31e0639ec45881b303f63e72080c021028a461c08046e98d8e20922cfcca31f390406010814d197628944418811028a053c03e807f197a04f4659818f103221bc6528c9d1e0e3a0c6f481030202031c19d806b0b3e1ba240cc021029a2894659818f0d9e20641b2830919861a5403f80811f6201f473c8365061208c441a82871f89330e040807f1f7a08c441a8cc184d623aa65ec021029a32ec5128883102233044078ca5031e32f2660c131198132f603e807f197a3c1a660ccc106e20e2240cc07f103222d442c818f02060cd47804cc18cde0b743678819031e0d243ae86fb062e0cd442c8cbf86ca0e2a511c667144532f67d081b31d0532ee05c837f196d32e61b988e2996f072c1c44cb38d9e2062658c5350a0932b6041807f092e12b2458c8b109d6234a655c1f10709329643784eb10e9327e363887e91070da40108145109b07c41c548118042053464f884d1022220c0e5807d00fe32ac0e78529194932ae42683691021220e0108145109a204403e807f03e204ea426c0b906fe2132436c6b7071521364368021029a04dc44b8883066a2134444c3650705220e1c48021029a051409b889700fa01fc0fd81cb1112327427588831953123c05484ae994b1b3c4444ca39e0606cc73d4ca1835a06bc72b4c9f826e225a64ecf3d1f9606c47664c9980a2028264bc6330c7212f264ac2190436197a649c47107c5323e106827899173b3c01c8f40991301240384c858d8e262263fc49711a931f62b7858e98f70cc412f4c79886610c472c4c779e5a3cc42ee8f2498eb10241ff8f8694d71d641528a6a8c0717743014c7381020aec0614c6b81e645e2633c57f0d0a197a631c3670be2025414e40c5854a0b2406291ae98c303b40a64c2588d2309262ec2df06da0c1262dc26b0bf2416262cc37905ce0d4a62bc1fb18ab14942b44c518ada1632627c48509aa128a625c5a10f5929a62b68a68988f14a42b14c4582260c1261dc11b060930d629286b8986714942164c2f892e12ca097c0e7034104a60978015025130b68ae81b89853196423f4c27892210b2612c39907bd242e37c87c08fb71f6c350890a981f18ec2c74bd38bce) (ReplayFast.packedGroup 6 0x1dc03c846b084e1054015801907260e841cc850f11923ed47db83e71f75232603b80750a2a09fc13d80b505760af405083551d0e39fc73a86510b5f16bc2e487da90071acc401487b80f601d403c81970c0a18fc148843d0bca087c1d2856b08cd200e452892300ee01d445688ef0ad2079c8b481f703f621ec40e880305ae0ccc0db80fb229922b63658928914b1b1c49448a18d6601dc03d80750bde17ac47f87dd0f8a1a6c369843d0a0e0e941d888db184e22ea41dc9150bd620ea418c3b11061222e03d88c921ae235a416c07500f2222c416889f844a0a42430c1f7188d214e0ce8da0905f1b3436486a1125d17562ea85e70bda218445245d58baa227c2f488ff0d92241a2eac07500f21754429882f0bd2245441f87eb8fba08943f587c6905f214c03a8079105e0894450829114121f72429c5eb0be222922eac5d510a5218635086cd1151175603a8079044a0a4439785ab0fba17542b687db0d9a21822eac07900ea0894148872f0b561f7439886f90b1a172c2ea87db10c30e3448c485f85ce0ca242dc0ff1989215e0f3838a90a71b2442385f11159213e1d28c32904f209c72888608bc701ec03c861f0bc5209e42f85e710b61f743e2869b00f601d42f4884f087a17ac41380790f8e1b6442985890521214e2f3885b10be1f743e086f90ade17a4427858b0f8a1b4c359807700f60e941d8885310ae10b2728c6c910d1215e24184910a12215a0e2c0db0389092632d85c4820b052c0828184840f081c1244e3d80a604b26f5d099214a177482a4ddf876231f26e2c525095d36de33b866d0ce630626d3c1691b6d368e2eb85d10bb62ffa6adcd3f22411c1669f8e490e0a393269fcd5b1a7d270e5c883b116d11ece06c87b2937b26f44e183b1137d368624884b29b3b16040164d9592da256c19a89b69b230dfc1ae911c8a2b084c28a4d8d82ca01aa6aac52906de3552306c20b04ad182e30580c10c19362e028809c9b0f36fc0ae8efa9b07136c27084e717113606295841c9afb06fc04f4d7b890e1282121c723048507b606481ec9af301d403d8ea49aeb14b4512408f8082023a6b8c659083935b6295848f08390236145808c9ad71e4436e82fe9acf197432884d29ac7358c855840d2159358e2018405218135661f683f907ee42da6abcd571ab635626afc22505fe357666c85909ab70fdc1fc83f3219935666ab80671a7d355e0338061224238f4033806122423934033806122420fbc7244d558bd61ae26a9ce391c5e0fac7264d5186ce0a826a4d22904dd325e64b85b09a7f34fc204840b218134fe85e840d217d34e62bc84d09a6f196432684ce8b8f1d0c17f45c38b8e19342e14d338a562892698c5f1223534b61f690889a5317c404d84509a4f02fc00f8d229a4b08942c84d238bd2109a690cd1b1c39347e2f3847e9a3b0d9c1c54d1b87e60ffc8424d198a42288a68bc5ef0d71345607f84a69a271ccc17c4d11902e3142687c48f099d343630885c69a1737140b08dea9a0f0d741c34d0581fe2bcc3a4869d1989340e37d8af29a0315e42e2469f8cee1a7c8b64cfb8d0e1e3a0c9c36106a9023e06681df036213fc045808f032533de296842c99eb011406c807099c3006400f80250056436c22a4cdda21a0f7a660c47107bd317e15f8c5e993f02dc05a8614832703840d8819298b70d8c87641e380b6078c6bc4c598742197a0bac175028d09261568248979b01541e24a9b81e2130c0a649e78a42108c3d849cd8c7e1e8249cc5ab0e8123ee1ae8c588b0f1d0436e853f0fd2161c34c48eb91d623ec49c80ff13cd23ee07d8103130123ae4a989cd01fa2a6a471c063028e008406148d98ade15cc5b148d38d4a0d7435c48d1891e232e343865e918b0eb4460c56f0b1522d634384cc8c6b18d431b888291471e9c59748999b4e0b0c306487f875a2ca243ac69b0f6921ce34384c890e30dbc2f8809b053921be02880a490731b4447b48358ade206e2c68817979a1eda409c07d0102203e11882968323064435087f99132225a33ed0551d9e0a1c836454b82f60e2a0c8c80f0a96064443887f922aa20f408080bb017219f441c861506fe21242fe83731f06420c18890348ff321c440a8101017202043fc881b04d60dfc4128373102d1fe64388137020202ec05c807f0ff213f40c7837f0aa620d4409826b119614ec48f4813810201fc7d88fad061a3eca3fcc7f910e609ac041807f102623623fcc86f0a3a020c03f87f890e721c408080b901020dfc40b485181fa331240bd0291ee60c4482641918a9620544078191017602e404088451046205c2cf892506fe24c43088c5b1235205e4558087102e09ac48d4817820202e403e8081102d152e0c8854b1975205e7538e69061e0dfc754454b826e152c46286cb11a1152e2a588170a622144041807f0a4612c240bc54b101e0da425b8871020202ec05c837f0aa20e140f8881690e302e4011838d04ad205e040807f106a21c41b98343101604cc7ba454b896e203c08080bb0172008c03f88170a96455433e825706fe214441a887106e621bc0c7882490e341fc7c083112065214642888d30a6e238a428c5330a7623ea41acfcd1eba0c447d74817896e455405d808300fe193c2a883e4901f203c43a86cb10fd203e0c8887d102e04dc40a880f105621fc0c784fd0176))))) (q (q (q (ReplayFast.packedGroup 6 0x11a42134edf830e141a76bc367070d1fc635287f08b931a0c2e44ed58106436c21684af0726043c0164ed38df231f22d7c083005a04942d74ebd866a2c02754c7c10df22302752c0e702493a3e3d385629203173c2b689009d1739d44308e7a84d32f5c0c782689d0f45641a64e859d0a1b243638b969d0b2e643668b9a9d031a8473fce751cf72fdc36486c717e92fde73a8bf70d9a2fe273ac6cb0da21b3c61048c991921b2c3688c1c9cb3149c2b04e578c7e1f6272ac0f905f5394624286fe803f007c7284e53893200b2728c0bf12dd363634184c89af3458c3ab4d6b8d3a1ed26b1c3a1072611fa6adc21f08bd35663f187430f120bec31e84a29a531b245644ce98cfe1322661cf430c423cea63fc10301fe24fa623c49b0cbd1c166ad8704988b121c3eb91570941245648a858a98770eb46b24a358c821ae2504ca350f4127fe236862c820b04140c1497d8fca458c6a1491592161792480c3d10b6123fe1d6913a91fb0cd466846c39e663d0c3618f3e91df284c0818b968e7f1cfc36486c718351cfe39f8c1e91d31bfc3e048e58d8e1b3456348db95921b2456248d79172235636486cd159123465f386c717c923265f986c917dd22ee6b584a685732a843638a9e8427084c15c828091732b1c3638ac4916f00540d048b389be25f2456c9ed0d8e27aa450cb890d8e2e2a44dc9fd11231b1c4ff487b8d8e2ad2429c1e7113520fe363895a907719a43378a8c8e5b0394396471d81961c72419c0d719d1002e068800a904f00cc6c6408d8076023240ecd591ac51f6e33288d083e707cc623408b819a022a3dcc48519851cd62f486308e5f147c429470386da31122eac52f1a51156e1b28c3a8ab3148c63f400380061c0a25ac2b90969143e352890086a317ac2f480cf06a202dc05180a11116006421543518bd617a40678415084e222c00c80a4819f143c0f780a0814f013c11f4001905e209c2ea842f00ee01ec03a8079019e1cbc00080a71dca3abc74085590ab620fc2f9887b0ebe394c44883511da61b04494455b80ea01ec2ea85ef0e691566000807700ea01ec0538e8100f23abc0678ee5104e17ac2f385151af21564060827b04fa08341a88e991da6156c03d80750c0e11c477387db0b523b7a2adcee90d86241c11288468ab30004053855900ea000403c807b014e3abc2f5851500ee3a0435a80b504f609f41068e508ab301d403d8ee30ab63b7c03385590c5d156e03a807900f63abc2f58515079a35e403d807507e636bc03085590f72170c3ed455980ea01ec03c8eaf00e62822053c001104e20bc067872f0baa10bc359807700f620ec053883f0be621ec38b875f0f42394c448855b103a156444588db08561f5c1c9839f085a22ea2adc07700ea06dc0f3856511de156c2ae8eec905b105421384910b5f0e4c20e455980ee01d428a8559018211b4234827b04fa00ac10d842b033a12cc73a8e871cfe193c2d74559882a109c015839f11aa09fa053c0a70002209c2ea842f02c615622cdc3c50859156603a80791d62109c1c983991d560f9c75641ef802e00640e0c27b0182109a053c827105e033c41d80a70baa10bc13d802b084e058e236862e815b09ec053c2bd0c5d0006413882f019e1acc0e0800101b6159405388ad11dd029e00086b301b61594397882d00f601d403c85e7014e418482e8fdf0ab220cc3f588e4814f02d428a88c880031cbc41685d5085e02840268045014606ac0538001015a01dc03d8079114241847dc8e0b1e4e06fc7ef816300d61b9c2cd855b03dd228621780a1009e011428a825e905b175403d80750bde17ac39ac8ff0fba1f1434d83ab08790706413882f019e1cbc2ea842f0d6601dc03c88b3016e036c20a84270aca00ac00c8393073e12cc39a850f014a222c0e0841d1142209c2ea842f014a179c11f882c8e6b17542f5873491671cbc2ea842f0d6601dc03c883b1932028c05080170032013c46b842b084e030413d888b105a228641f85f3112221ec16c875f0699222e35a86b3033a20c6259865d223920b62ea86b300ee01e42f3882d10623e8c8018fff037e15947ed855911ca0ec4459483190620ea445b4831844a20c2416c07700f601d403c843d1f6a1dec3c1819d0c021b64729882c90771cbc2ea85eb10061cd6477807b00ea17ac2f788ff0fba1f1434d843b0aae2282397c5d50d6601ec03a8079122a20ec2f388fd044a0a4439787350f361a6c21e83a5076222e440188e9085a123c248888a9ca701dc03c87e491af00640268b0f0855200e35985608a1f02d405b827b0056109a067c82f104e1754359807700f601d403c8531019e245441d85e711fa0894148872f0e6a1e6c34d8507087a235c1d283b1184e22e2067c827105e143c40185d50a62228403d807900ea3abc06780d920ba382c204905e819f01e403d80751d5e01dc7dc85d5085e000405680a3014206ac0df81c1008a3f7c7938e0b02c6033a401c50f104e20bc2ea85311142145440180b5119309ec13e820d0d6a01dc03d807511923a04728c351070e037412f48c981b2097a401c8270baa20bc29888a10a2a143c40185e700f601d44648e51041a08fc773804900ae36bc2028ed69ca301cc12f80610c5e11cc504c2bd0185232628a85d5085e0284022804f04bd143e413882f0baa14c4450842f0d6a) (ReplayFast.packedGroup 6 0x313c2c748e98a3e199447488d29d830b5c07d8333229a06e262dc7c70f8a1b5434d8c5a9a4f147c248841114f62dd46068225010e15bc760477b8d8e27520f7c1ef019e147c33288d3100627e20f7c0cf03de147c33288d30e5e200c44841ef819e147c33288d30d8e200c248851f0966199446985e90bce349c2f581871dda1044558856f1dc607bc3678a6115fe089416b833505f21dec3a34ee38ade199446985e90bd61b3c5b08a6117da021c11285cd1f9a31441d287b5083a1a5c07c81b89d833f34728c3a50859358e341865e996b40d463e4c5b810e10f40dc8c4f874a03e420e4be797f23ecc5f54bdf8a3e12445d0c05700a610725b5c5e71ac518a62f3862896c7179c6b1842a96b317ac3164b55875a239e46288e70f692d4e1d88914965312145ce4af98c0a18fc6ef8fd10879033e06786310bd22b660b18414958707c40e94ab1981a296e3678be694b303fc2514a3b8d4a316a4fdcfbd13a9155e2ab86bd17f127e643d8f0293c70ec459449cf84a63dd24e2ccb50d8e3c424ddc0db0139236607e895a8a23190432285be819f18c406786b30d4214423bdc63f118e177a288c561114106de13387d8819f18c42f485eb0822033c0db851114221b2c40189fa8a2317a435985110ef623647da88031f4923662f38c070d96200c5f0477b8bd629d4365880314b5144656186cb10062ac20dbc6310bd617a406781b70a221dec46c82250762245435086b30ac23c3246cc6310bd617a406785e711b2200c4fc48119022129a46cc1b70c6217ac20888d90d8e1b2c4748831071a200c2f38af917be0b5c33a85731f6604dc3e08e51174123a62f386b30ac23e1a46cc631036e14443bd8411010e040c2f388d9181a200c09b8be7175e313c3c687910c0a1b547db48d98c621acc2f386cf0ac22f9a3bdc6310bd617a4067877b1006278a3bdc1b70a2218c42f585e90bce1acc20881030ef623644dd838d0d8e23a24e0c4850a7d26ee2f485eb137620c440186cb16b23e7449c8fb293771b1c2f486b311d315847cc48d9873210443638b6510622b6416b867513760e3446c88e916c526ee241848519d22d4a3bdc1030bd2179c69385eb0d662d9c112877b16ea200c09b8b6116aa313c3c888310dba3e8248ac1031eba31f23bdc56f010610443678b610ef616342e68b6b0aca18bc0fe846d0c12030a3bdc7ad0f6e16ac36e87d91fb63e82288c1b70c6217ac2f480cf0a221dec4e486c7071a271a445cf170f691dee31885eb0bd2033c0db85110ef61b1c1c685eb0f071acc445477b882218c4359877b036e17ac2f480cf0a223bb42f38d270d5a07bc5198783071a29ea3c1c1031e1e23f41338e570e8d1dee31885eb0bd2033c0db85110bce299c363838d14c914462f584110a2215bc3bd83b10f0627144e486711f661f0437c858b0b9a271c8b481371376270416b8e508f0717ac35987830d8e1a8444548c78bea18ba445c5611f751e0e2f485e70bd6104453787830d4229ea418c2e711f60de4340851506511e0e1d8856f1e1e173413389148ef717a42f58a3f0d96200c51d45118bce17ac53386cb100629620dbc6310bd617a40678411111614440db89d50d8e0e344e941b7882218c435986b50bd6179c2f480cf1116144446389cf0762021c21e877b0f0616ac36a87d904ce20c40c381b703ce287e35a838a939f104428885e9152e1b1c1c68a94918f2aec363838d1571144628888c7143e27544e78fb30f821f1437c869b0d42414250fc3b10ade021c21e877d0ef61be42d5858b0bbe287c3508fd295271af47604a1f8d8e173455f48c78bd2200c54945118bce231a0f7c6850d4a020c7c188fb0a2207bc64a8ee30059222e31885eb1006287a067c6b3019e222a828c57320a20ec42c5843d0b9a021c4e950518bd22abe54b86c71529231e4018aae877b11d426883bd118d413616b82f8a06b336417f48e991d23eca819c685065940a624b88729e7f1a1479f4f0d91223c32801c51510bd3ffe408885a9fbf1a4c2c64fdb84ce23ea7e9cac90bfa2af27e8c2890fb13f3621e88750b1d3ed61d880871f693f2632891549f8f013c0524817902e377a7e2c1fb0ac53f0616b833505f13ef636389d298b30e7c62c4fbb94f61b2c52f4fb9843e34e27dbc43b0aba06ea7dac103087a1df43c1878b0daa12943f68483030e12ca787c6c70206299c51f88fb0ade0ec451988fd0e8e1d242d6869d1e1d3ece2b985fd0bbd3ec6043843c90f71b3c43d4faf8bea18a20e0c6c71575033e0e081ef019e0d8c0ce81cf03a207c40954fad844a021c14849e58d8e2e524f1c9e50d96278a4fcca050d9627e2448c6cf11213e965ad86cb16dd3e8e36e82fc9f3b3e843658ad71f3a28ea7d0ca3f15c23e7611282d705f93e665af86cb16e93e1e60686cb17c9287e51486cb143d2a4e54b86cb15252abe55d86cb155d3e0e1ae8f8185ce0de41aa4f758d0a217a0e0c02700520702390c04f013d0c5618a872119a13dce66c82fc9ebb1ed43db86dd0d3a3cc679882fc9e7f094c2e24f33846a0a62798c63d09493c5e34e84a69143228436586cf17353c463658bf09e1f162c34884a69e1b285c36589fc9e072b243658ab29e031d0c47e4eff84ca1ecc1504e639e123c5c0d78e629ddb127c0cf84b29dd311dc21c4ee38d4a0b9c63343998732)) (q (ReplayFast.packedGroup 6 0x28ec00e864713ce441a7c7c68722e12be6350914306c6199c4e28fbb0ade444473d8a3b16be0ec48a690d908263e3c0c38af91fa1444617086a10e062714333914306c61b2c73a914d17ba26dc51d911116e9453e51d8b5f1fa243ae8758ddea29b0b841b1819d0e16449a8a1c6a111412be63cf87a10df22be27c7c2e11f3a2fc488e870b04ce0c1c2f280f90f821e2c7c75141846e0c1a754cea92215161e06b8621059f0aac167457785ae0cd429f85770b0e1f8417c85890d31344e16b83351a25262e27984d9131528ee2f48a3aa2771d1c2d68e5118f944ce37d84a497e740d43a047338e660bf20dbc1b717e544be2418e50a25b0b5c1998ffe9ad735ac6ef485f99b231f21a9c2e706a6217a0dbcbc316c206dc5c5499d86c6009c4ce512b8a7e1eb4458461d81061872890c2d70cf61bfa88bc1870399444e296877ea22313b40db510f874a163a885c56f0bc106a6112829103520bfa883c523033a244c5dfcbbf095944161128d2505221b643db5103844a20d2384c7430e1143f64e685dea1db12946b588c0995b0b5c1998cac863714b40ce831a988b089482641b788260ec46bd8c450f1a061c31f81b7223943ae3cd87aca1d335ac2c8401f8d42007c86ec2e122f943665e186c70aad431626684cf210b11bc2a74fbd802e009c7de5083875242c485784331db5220e16b8487110541fe2428576a0bf19ec25f505d816e154282cc23908cd414624c865ea06b1e6c2824fbd82563ef2801c05103a13ffe07f8ffe803f007c73f852306c61a943974fdb88d6109a7dcc3a922753ece19b89509dd315e42334cab8bce34e2250c5e708e9007e4fc8f03003e32ac36785571f66121c36586cf138a13a41d48ee91fa612827d9c6cf1f3132ae00f8f0319563ecc5fc86c917a62fd27d9c6c71786121c36389c515fe3ecc5fb82d70cde0cd42778d7b0bce1e1c3c8853f0dba15cc17c8fb917d910e6243841309d20ea423b84a108723f4e302878c9fa32d7c7ce8bc121be2fc27dec1cd03a2036c0504cb199621f5c5ba8413183d32ae47d85151f0606641bc836310be0c9c3438cab028d3ede00b802b0785007e00f88a09f6b012c12f4cb1890e32c27d9c3a916c13e962788ea29f4315f4115845e9f3b2f042438b889f1f12945c44a9995322acc2748a9e953313d42778a989d47267c2748986977f11ac2a842779d4613a427a8bbe803b007410e827701853a8e7c784ef1d453e3e5bb84e317113dd61ee85c29e2f01fc0118a929d47135c5d34bbf89ba2df2586c6690cde19ac5864ba582420c125aec5db0ba22af257dc5c50b7e09443084aeb86aa0d5c04088c889c3252c2708a4c933b066454948f189f6138c4c548ed94aa46f452648c985da0bbc016485980fe01f40e848318cda19bc575472f8cc6216200fc52d003e1244397819d095a11ac21686fd87720e4c213467f866a0ce44b1401f8a5a0d8c33186a5003e19fc37e885917ed1bf600f867f0a5a0d8c33186a50d921b2c36386b90bce2fd233fc54d0a5a1dfc1df83b70a9a123c2969107095e043c33f910d0a9d19fe33186a505da15f432f401f803e14b41b186630d4a1ae42f388c90cfe1a845fb467f8cc60d8c352852d0d72179c78186c90d961b1c5df88ed11e22fd45ae883108262bec33a899d0cfe2e9429d84892192431428183f1080e1bf24cec83115f614b43bf8ea3174a267429d813302963e3a774cb7508263ba2788c3391b29255602d89549d4714b47514ac3822a2b0a787c68504a615e42e04e55890618f472a841c96c70de442f467f877e0edc29686630d4a123c5b18a25021e3c3c33f802d05da197a787c57d0af2337276ac5c50b8211c41ee401f803e14b4781842b0056006476a4f038cc617b451d4eed86f223ec343900299d323ec1bc900298070e4c2154b63891e33a237ec4bd0dfa1e7a56cc5db0bb2300a067c0cf16c62b62751c11508ad033e067851f0ac23a8a47ec0fb11f93a8e35081ef13893a6e2f587f083df1a840f74c278a3e309a693c3b9085907be06781ef073f14942b041ef93f207bc5b1841508da2d641cf4c5b8c760bf21cfc1ef16c610ac00c802b003e033c474839e8aaf2f043658bdc873f07bc5b1842b00322dac015823f082a02dc050846d073e3e1c7cc8f0d1f76021c1128e9f1d46155c74d49658d0a160432f47838a7614d45d3439f83de2d8c215839f003200a40158783003e033c4b289f896c7200c06743538a2a0d4a558ca930ca216fa549d11d06aa0aec13d478383de007c0678803085600ac0148019073e1e0c4b2c52510c215940fd85ae8f07200c215802b0032007c3c188e98a5a3b5240dc335067225923c1c80316c610542368b59085600ac060827b074200a41ae912903463e0c88e82d50ca216fc36386cf15622fb45308aff0ade17341128782900719942f4852b11a51e0e19a881a86a3101c20083f5215107be06786650822124428f872f0966061c46985eb06a2179c2f481ef0f062ae44e98a95144e2b242b7808718b61f642ef8e511f9a0a145494783819e1cbc3c18f0d0cca147c40188d28f0707bc067851f0cca234c2f58783019e07bc28f866511a617ac1a885e70bd212442598d2711d215bc1cc8187082208944018f99010e316c7d985df0d9617d435e8beb1d3e2f7c11f820b0b853b8e3a286f905fa) (q (ReplayFast.packedGroup 6 0x2e2c2788b5e884344043e484212211290652084d909e62512520ca4109ce250a4c6c4f109ae26325bdc6830b81260e5bd84e513052e2e5be84e5130d2d7e26b899095f3291c52684db12952ac66ae82f8951b1b1c5044a3b8d9a2c5a504ca8d066e256a4e6c145099d254e334866d1775244e334866f162d23ce3388bb091db29b41128abc91cf0e441f048d18bae2b122efc56f0bbd1876236861c90bf098c644825c9063173c60a481b8d161cfa40bc7e30d311e8616b91028f3f2704181479594ee089456246bd8d7a2f723bed13520351c0e2f4862a8dff1b245dc46bd8d922f62346c5310ac515de339867515dd15762b7822505ae44aa2acc3ad0bae239a221c01d05ab14a48a94093890e12245be401f939a437a00ec01d003e024c35088d08437206c543833712a5024e367801d0d42007c7c3401d8d422714049821b0a5a156400e82e705aa19742bb86c714c22bfc11283350f41067642f82f88127086c296856f0ab2007417382e105aa1974350836314be23dc4798ab315fa0894771877d0f3e1f045fc8e7b0cea200c2ae8b5f033a2f042448413174e177c5f385f50d7a1a34283841d030e0e9404981d0833b1564350801d05c22acc32e821b0a5a297c16a856f044a3b8c3e088f311ee0d8c0ce8913220e12b42a484110886177c5f385f50d19086e2bb821b0ab20074173864905aa1a8436388a117ee298457f8a3b044a0cd440b8b608aef007417086a113f115662bb85588df308947b98c7c8aef1b3c2bb468d85de0bb432d8651023e00b41ec85be8aef15dc10d801d05ce0b843508cac8aef086c296856f003a0b9c16a865d0d420d8c883868d1462293452a867b0a6612243ea86ff0f2a1e7c8a288ed0aee252a346c3630d42007416a82e105ce15bc10d865d220e1a3429682251dc61e7c36585571cea2ef486b880308263e62346c52d15162a8c33d8aab0a6612243ea86ff0f2a1e7c8a291bd12b215de0c38115231d110e296841d03a2110c416401d803a156635089c4803b007457c852d0e061564350856f0aee1b1c346848f22ca268473d90d914c20ce440182250df22d843e084130bca099c47d8aff05ae1e8689d82f88d1b15dc363856f0ab2007457c87a10d1a29823d0c6a111f63e0c13381871cf62ea486c880309122d842098a0921bd1a3638182250aee15bc2ac801d15f21a8441886c71752436457f84891a2515de2b7801d15f214b438185590d420d8c52f8bc1044a15dc2478bf91cf6200c5af84130d1a3b8c16b8eed15f91a363cf87c10bca177c13386bd1dbe44722bbc7030ab21a8452f8225003a2be45e0856f174e12242bb8afd0cf615722bbc5590d42007457c8bc1174e122447d8f8304ce061c5fc8e7b0f06200c2828b5f0f42104c72b455d86c60b5c2cc86dd05f20ccc2ae43538d06197c0dbc57f1b39007635089c504361c0c2ac86a106c615bc0db801d0d8e228486c868d14c22ac424382251a260d4c57f401d836e086c2ac801d0d8e2ac20dbc56f04361c0c2ac86a106c62e2c36388a11cf643640db8a611476121c11286411bbe3bb457f866f0aed377e10d8ba90cda344c6748afe971715bc10d87030ab21a840ce801d1f06441c41884830d8e22842bb8afe96c7160412685c495632e2c26c8ba88e072ac4363870295f300745b147038e06156457c8ab48e072ac42ac86a106c62e2c55a8e7b0cce1c0c51d89a1229a13cc0db4cb187661072558c5590d422acc2ac86a106c6086c09083070a5a23cc78b8ab08ab31b3c2ac499d8c7a14121a9c3790d0e0d4a2acc5590d42086c4ce8eed195b1b2c24791650a5a2c644db8ac9183e29ec16b83330ade089417c87470b5a39442c746f98df21d1417f82f901f218ec887841c933b0d8c4ce8ba586f20e0a4cec6cb174a1a842ac899d06c632b45648187177a46f43cf8c1f091215bc8908b18995b13f4385911d0a9a2ef45648c1f14f62c6428a8533091215bc11282d70cf605347fb85991eda1b7418882f8974b1a845d28557003b0d8c78b819d0e162a4c88e851500392e9636586a104362f745b1c491220d15662ac8af986c62e92558c2370452436c25749c1845208dc01641bd8e1606f418245598d9e086e350801f1f0e1a841b1914315f2086c5fc8bf114be2acc2b782250ab21974324865b05da0b9c57e8e7b147627045af8f9d1bbe067429184ad0f5a10441cc85ab17ce177c2fa8ab08ab31a8410d8a5f15f22acc1128bf10ade2fe48a183631cf615647ce89c115fa3e0c0c3914f11f614545b149c185ae19d42cc86dd05fa03fc2aec84d133d15663508a5f044a2fc42b788f717f20d8c0ce8fd11f0644743858a9316be2bf428a801d1bbe0b5c33a8ba713821eb210dc6a10aba3eea049c085087900761b1819d223a086c01585230ab2125c2a484ad003a024c213455da2862be435083630aba0b5432482e713f227143658e75044a28ec7cc83b11bbe1ed43db869d0dba3cc417c80ff109a36522aed14315f21a844fc89c50d9608942ae8557195a2c647c181871f7a3e648758cb09f7b23ec28a86a11cea28ec5b1c64116c532b6350855d0aae1b2c57c89f922860d8c656884d136d15763508e7506c62be48a1801f033a148c3858a93002e00ac7e88f991f7a0f241d881f1203215747ee4fd186c6067488e8a93043614543858f170126) (ReplayFast.packedGroup 6 0x1b2c4db527d8a8e158293dc959044a269293cc6610cca199c54f898701f627aa93bc9eb01fe274a93ac0f90d5e1ac4332866710b21fd2031c6410c8e018c03384cea4e73dd4080527183e20612937c24f04c549b63568630805f035c017526b85b249a6135834c8f2f19941b78796a4cf32b401652658cca0cb47ee87db028d498e1b88346a4c309d41ac4753802e1d4a92fc04d0149497611a85ef1aa1496e11a85ef09a1496606e81fea4af0ffc8394d278a56349a7b6cf6d0059495624792538d0e050426752518cca1a8c28f86b8a49f147429481a2a3131acc35b829c808b01148c4524d891e243a925cccf0a4a454602a842ca27344e42429150a1770dcc16e83469f3711cc91f4e79a17639e40d88f9aa49317b423a524781ce03ac25952458a5a107285dc1b31cf140f636489b69a27193c68942bd857a0a0281dc25304b93e7e29584569e270eac2c54f059e0a40ec2d2903c9e0b16a42d390ba9d233c140d881ad1d213c1673e81b31f3d3a3678281af1e2539e674681ad1cf1490e4828845044a219a920c0310e3948fe161861082db05b491f815b02b2388291fc16d1b9605bc6e9416d82da05ac0ab8f7ca47b009c092523b804a0f12044c031011148e636389a6a46f1b1c91ac6cd13691ba6374882282731b1c3668a1481c7038c09c5233995a0492918c369039d48be71d84ff1c6948b62928562a45713f40d14725850e1c92914d1b103c1489e4db86c91365488e043894aa443068490bc015242d487e16e8348a43b0cd44ab521b86420e2290cc07900ee39da017c2ab005d031610282850189485e01483c4a42b0a9416852138922154a908c52503ce15a2076c0ed028d448e0239122a41f011c095520d87263f6a905c3670705482667a825a816317ac05852078d6a18c2902c0e50291480e2a28560a4030d745af838295d70d7425984ad08d60e4c5af8aeaa3ff040c66851fb8282060a8fcc11b061147de16b83351ffd47868f08a3c806f015c01b823ea3eb07c48f9c369071547c602b823ea3db181c2e04bd184723f2418186b517a147a6798802d02120c128f3c3030d6a13428f1c57f07b2171262ec12118b947863638a3e8743196425984ad07423f6a57ccaf9128e13ac4a151d9948e297c276894a95f313e42798a429483290457c51d78d6e12ba5e8cbd122a947561b28776a3a70d948e8c2390eed473e3508f0ca393126c26751c7866209728ddc56f0b5a18fc8dd858c9a331a8c68c51c580ae35228acd1590a09368628f8da0a38308fc12f514ba29606d28dfc2d90a7d46f628f8480a377442c10f8267053146e604f82a0a2bb17bc6b8845e90670aac4194d5d86da35724d4c5270ad11fbe29687ee8a4717b44d4408d81960232270c51d09c1066e291819a879717bc1e5444b86be45720bac0e502e9112622586b3089146de2f787f0a36715fc1ee51af808e01c28d6c7af0b2146ae1b58231060546a6244818f0a09469e0818af2a34701541e151a1829a46761728304a33345bc8cbd14b15e546566c38f3d1c4205447be471fa0d64054766871f205d113e03e8083089d354e03f80830959207640e8d52a327050c267910709993db676f8f6ca32304fc196518f8c1218ba8c5c65121893b5634282531da9462606c80a08f63148c3d8517788ea13442bd83c2a29b388485083f921211ffe27a84fb0ffd1f263e4898d8d8e2632479c66911e516e62dc865e8f7b0da40fb87bca23b121c25247b18f62030a86bc6850b8941460378262a08f124424a9178985f01540954b9d8f062e745e04bb38d0e41425c5cdb7176508f611e90d6851b09ac14644e18a8630ba138c4e114bd080649c85e0811709c4045820086c71a941b18b8aa0870f445de500d8dba40063f486989ffb0edc249841c988f1a0c6234f7580fe020488e4ebf9d3240341438ffc9d4f410c7fc828b1d4d3ace829906b050e3b326a4c08322992f9e5f390471d7e0a248074be797ce0a141458eb297cf3a74143900084db09c464d8d4904d9066e0cd8be69197125c4654b7b96f63dd28b6c0af096109be135834681574054766828b20d5022e8d180ab050e09ba01ec03d0115458e106827ea2bb0b841824d879b0e05940a98dd2a2af153c439514f81da05128a6c39300594516215857b0726117a21ccb9b08722fe289dc2c306fd10e660f8b7508722f7289ac2bb05013e967d28a269a93466c6a4512b80c603c4729814ca243051c19651118cb212b2479cdb711e5435e1b690d6a21f0b0c30a510788de0f7a7cecf9d14f53306660862e96533f6c256409381262ca45c050eb93fe105286bd0f11e62435a86fc6851dbe197a86bc10d060940661c88cdc9fef0e4479848f189ea23c27eec32d1fa303c432f4fbda0d6405414290529f4b2a3c1358ac09f3b307c1358b4c9c3b0fc42058e1c9edb1a1c6234f3185c60b940164edf85d23b7a78bcc9f0c593bb652f84e9148d3b7e175802c9d4718543174b9d8a6e2e7273dcfa51d4613dc5c44e5782420c22728c68709360bac32f4ddf9642350c5504ce78136339a6cec141064d357608983089a2719741944cad81d203ac32f45778cd215da5fbc2eb0651024604881ce97cf127c2594bb38cd62eca5c5c5290d712d7e1bd80c2837b0d8c0de8302931b263427884d7132526365bf84e51311260e4c689828f93)))) (q (q (ReplayFast.packedGroup 6 0x1ce1e482ad00e604c471f82c50172020403f83d30cb2196c2698d9122d2020c49888e11236233c25d8e45082622ac2cf922e87a70f241568073026238fc16280b90026008c2e283d30cba0c74269837f19720d7c1c69243047e233c25d8df087a702042e28e3f017201fc06643c99c7e0f241c68cba879302e4041808100fe1474256864f0cb219742e280cd84a63642039c2c5004a004c03980cd055a1fdc1f583c71b990ab606680bb0a9e154c94086831a1e24141f283c8819b38fc05d8025019a1a0c26082ad0a9e4a0448288e107a60f941e4842d179a28921f2c59f0bae24921e4c8bf120a0b140128013079222ac1d883f51c5d0f4e29385250d02246a156c08300fa0094009807f0fee13843e683c922aa22fc47b88ab09d2420a066c0bb0106008403f814d0aa2154c190851d2222435a039ce3f0106020403f80731bba382c6e48e1109fe0f92039ce3f010601f403f841f07ca01cc6d78dab09fe36d2039ce3f058a02e40418021010201fc1e98de51c8a118c0ef8de30b46020c039830b064237ec156871b019a39021e9ce3f07ca0b1401083d3082610640a6868522aa246a20cc76f07cb02e40418021010201fc20c8d91029a04dc32e83e511c11066041807f0d0a0c8486b865907ca455447043d3858a0e3c22e8e3f0b46008425c8dc308321dd48ef875907a612dc1f5814d06160c841038df69b8701fc1f58de109fe38c23b7c38f08ba168c05c808100fe12dc34183d30ede467c6e18d910cba132225cc2c51c7e168c25c8e3f0b460b1405c80250042004c040807f078a0f1c6ea876f233e370c6f1cd91029a376e32e865109913756295838f08ba168c05d80b9010601f401083d3096e053419085c30c2217a42264dc386160c841038ddb09fe380225cc38f08ba008420c877523be1d641e984b707ea05341858321040e37fa20fc2c51baa020c6e7838f00fe370c23184ff00fa36a42d184b9083e10642178435071a378c6e644b988c61dd48ef83d30972374a940c0bb026e154a93cce35254d48be36588f69c7f38ec3428e2a9c7738d490581909c6b020403f8b2a9c57094c2e2865b06512cae1ae835686bf020403f835f1655245e420891704d6224a340c8bf120a020c012801311560f241d884131c550b16340838d1236020470480831c6a177471f8905017602e416286110b3e22ac6f183ab1c511a0693c86811bf3173c4824de3804a004c45583c908261fdc47042c59262241416280bb01060094009807f11ee378c057854f0a421fdc45583c9117e0ec47144de380fe378c0418e3b245e14dc47088cf092e0f92340d155017602e401186810c2a095c71f85a71bf149e6350890c877b17b41de51e78c9a19448f352758bda11fa8dbc5eb0c6135c629583b91ae2148a211c4230a8a1202116c57d045a148a8b8c663236d018e0318c3b8d620e2a032cc49252e363a031c0630cc21994333806516fa4a34551406580c605a46cd86ad0c6201948b882f70cc619043308647250649d40bc8d891a5e133c6778625009230249448c3aa4eb0bdc356863124ea102c675840508160fe46b0929d1add49d694186630cc230fc6188c2b0c4a30241d683f1186e4a7461c517185ee45c494080ff250545c66c78cf1188620cc6244c4381ba3222419c3f307fe4a6a032c6630cc2199c55c8ac50bae366a031c1690cc6199c0318065043617646cd48278d8e3652032c063254605a46cd86630cca199c03281f50bb223aa032c6b107060df403280bf8642217a032d2750c821924323832d00ca030c266846f099d018e95186410c9207ec0fc806322e20504032927880c74a8c0b486410c8e02fc0bc84cd00c6133a05fc0bf02d236246978c4301ae209c8fe883280c707e40fd86b10706019c23784c724f24a3c03186ad0bea18b494947ab8f561332947c6490d621ab4040807d1eea0a740c840bfa5461ac41c18649017e01fc04080b91b2102fe0b486b1070607e405f806380c61cac6cf40bf82d2190432380bf1b3e1da494752a38d8e4a8c0f892a4a54f32e40c852a58cca199c5528b7f020627ca951c667154a0ce44c952a18d8e2b1a94fc6c713694a6e94f8d76a52f0fcc6bb528d81fe19844c881f1252d49e63208647099a133c23786af0c9225dc1be80c31aa64312104c20304120be2938c6c7171d321621f88750b2124de3658b18926b18ec17c48db8d8e27b20b4c93524e205a446d80ff126e1b1c49a927102d2236c07f893724da48d249bc661126e49b436889b2926f19843579153133d236e3308667126e49b446d493789e64a6a49ad26d0cc219947424169a51a05a4938929b24e224d43328103190a49e249ac6650cce198449b893d126a1b1c63f529b8cce19844ac926d0d9a255a0b4c1691a954a4e0fd86611cfd49c6946929b24e201b49448d6907f6363a938c0f924e206140fd9292a53f35a494ec05725114a6e35887050716190433086650c8e07ec0bc84cf04ed4a6604a82a0a52f19843338aa30cc219945be9295820627c2949d2930cce19843328a990206473a949c6610cca22825c4c9fd02062e22948c1f907154a3e23884c8a51b0fd4203840d0802198c3328d61187e35bc945c04b0e514a2633186650e514a1e60492858d923032941c6630cc219945c685d7172d4a063318661134a175c4d9527f933e) (ReplayFast.packedGroup 6 0x3ec56244d58d6a0e0a0b2cd83174e360c2768b7c82a3054477c8f7b02ca37420a8c1511b7a057479d415182a6054470f416781ce068a0afc8b3133e261c26a899082ab46546c381551dea059c6e5415582be05546dc48b39166262c4bf48b389d622ca6f1d1190aa10cae327865d0655345e3318d169bc32f4c73f496786d2259a6eac3ed07fe38e24dfc36906ba06820b6c16d137d373e16c822524d609ac44f81b105f9370e2478d269a07040c68184a69b6b09ac85d4daf830e1f926d5c5d90b21339e2f88ce69b4f17bc11a8d389b0f361c0b081711b4d34361b483869a17342c82482892021342e1458287200916e61b2916a81eb481c1c540f381e603d42dac5b70b7a197a1adc5b50b71064e0c9851506b533b634282550b81339600c807099bf32541404cd78d6618c2307c2c108e2183a665c0dd00e132ee7308e5d080e397a651c321029a03bc7e847838d8e1e0a63fd11f048d26564ca877898f312bc3f7812e87db0fb471783f321610fb61f383ed1c8d319673d84ef09f613d44bf4b85860645ac029812695f713cc27c8b8495f327e40818f0c959b39e467249bf937e37b47f3815d1ec526fe685815f02e23d824dccfbb0d8e250e3678a609283250414482851cd5250673382871ed124ae57c91d8922f22044c449119dbe2b32484c909122226fc07f89b8922303ec07e8a1c9213250c4998103128123662448360911f31e47a4488d911a3d4c21a8e5c911b10dc2188e5a910f0154096460380a24a22158c2b10c05142e28581a4910331fc46c89d48973153c25c80c290f303cc0d0487787523d2a409ca2306d204a22e5c3fd217901ce2e5807300fa020434986911d65172e2e580731972337a3e6c52d10b116a636685a88eeb02ec05c86148edf121426c84a28e37040c73146818bda1a0238cc48701fa128a09dc07d00fe04ec40f891719451b6e135808300fa020403f80871d5e39dc209818f111d172e03986cd0b951a0629583b9089d172e03985a98d8e24aa2d2c8871102104c44745038d9e33b2269c0b906fe38ea260c52109610d8620990fd0a0501ce1b08073197512e635180bb010601fc8b6407380e602ec0128718887f0a241438f1a86c301cc05d80250e320d842cf88ab087e2114040891b00e6020c03e8013004624c440a8823010e12e447084131d5e3194135889706be130429288d30bce490c11f8ebe8983219c411808300fa008400988bf025a040c72d44b98b3e22ac40a8823010e0f34041807d010201fc3fb851d09c2354c25888bf119e197429886730972225c1358eb11d5e10c489c84db0ad207ec40344b986ba3dd2231c43b07fa10f221fccb906c10f262f890ee80e70f2421f916923a601cc6fc890c887f10641e4407380e601a41e483d308330d7c409819087a7094c13143c980e601a41e98463087e01cc2318069017602e400980230792099420c823e87930f241b0446387a601cc1e4806900fa32e492e8263124a241412985cb121910fe00980230d0a094c68091c0883f021c21f43d387a60f2420f81fb1975107e1c583e586ce0d740c843d380e60f24433887d0042004c403833307a6208c09280fb07f23cda1e9c1ab00e60f24433887d100e0ccc03e808107a6413c8348ec7054a0a1c92043d387f201ca1e4c0b9010201fc8b491551c7619446c842ad99963bf20c6ce891f2e06c478541898312063436d4073855a45a403940cd85ce3dd2039c073019a21141e4890d12360ab405d80b9010201fc7c1889704d60f4c03980cd108a246c156807f1f06225c13583c9121a02ec05c807d01020f9412c8bd30c1e24942fb904b1d6e0a2c80343e580e60334422891b055a01fc7c1889704d60f2405d80b907ca106630a862887cb0f24486891b017602e4040860f124a17dc82d85a920550f4e70485a50c2a384a1acc08100fe0b9c1ac43c9855a01cc2bc8f3e86270d7c0c842ad80e602ec05c808100fe0ab41898d91221e1944314915506c32494364893086270ab403980bb0172020403f85791b2219445e98afa855b01cc03e80811c6a335c0c840cd80fa020466b40738172008c03980cd0d422414156890d04ae172c49292a7124a01f4009808100460d7c12e823f0bd60d8414e42ad8d420ab471d880710fa02e403e808100fe36441bf824906be09644338297066621149218ff920120a1c74942ad8d4224142eb892524f202e403e802100260204011807f1b220dfc1ae8cb919fa1974328835f0716211411f88f7027a2f9c26784dd119d092632882488263147425640cda2d2241406689250b96243434282530261033648d8931017602e40098081004601fc7c18cb9112e211413580cd248608fc81d890d0c2a17f480340cd80e60d9465f8cf922d501ce0668073055a03342e782c5a2d22412156d1691219033603982c5019a0c4c2d482ac862702e405d86150172008c12b8e030b4a0ab68aa890c819b194405c802304ae020403f8d9106b6033443c8909123e223c2d483731be9033608080b90046095c05d80810c2a033415683130b5221dc488837311190c4e6f985dd1c050ab670285dd1c4d033605c802304ae020c7128dcf1bf63c14189887680e702e4040807f1c7e01cc32886851b2101ce71f80b9010201fc0398131055a16fc32d80cc855b01cc05d80b90c2104c605d80b91a19)) (q (ReplayFast.packedGroup 6 0x2ec06083db049a436c0338d090b69019e86d8f7b00ce20642574d4987220f0c2de85bb25120f74247838d2246046c0858701042e00b46a4808100fa01cc14b88b3105220f4422882b066a37aa380c7011935430602592890722096403880b3016e44541ef83dd0b7616dc12690c12222448e1e18a251a661acc69c83c4a183001c64d43c3878e0f0c487c5ed1a71172e02585cb00e2012c125839104a63374473849b220e243a2e5c39100964a2403080b3016e3b7c1ef83dd04aa16dc584816487d70fac2e54f6da16e43041f390cc9d5f3abc0818e8e92ab01dc4aa41ed8b5224920d7c1af03d934de34384cf1a6e195432e81648cd319b43344bb3a1b610720b2cbb31ed9057e0b2815ea23f1b2460447639ef6115224fc6c70d9a2dca24ec6a30cbe127c24e802c8073032c01c8762a22f17c487b498f89f6138c4c74be397c62eac29b8c0a8b0f01dc2c350ff896a466c1944879869e21e23a7c6650e9d22160678884a093412487f511180c2011c93350fd8642394a877c497099942f626b8bbc92af2a9426c8aa09277262c49d810312ad2b8e50b86c9142525865dc86c91779257e4af8ae312d613644b04ae389b613cc577495f92be2b8c2738ae6887f10fc65d5077826e39fa831ca2906722532777d0631dde0a1c83b50a9a19e186c83a50819462289c199894a8ec703840d88762a0df309434184cca0d30dac11883088bef17e42fb4db98762222c6dc4d8b8ca2196c2e0444d889a362c223482d93a220b2789c5cf0ada3c4a291cd270cb2148a34fc4dd091214cc34f42cd891e0b32806d00d15e50b36216925520d24932046c08d23960b32834c391220d413e2478a2524aa3dec1c8842c93db004c91d491780fa0a5a440c881122e27b407d8aa0a097008409240f7828603da824d1071a6d40ae0c7848717e62bca808c18f090e456490f4911817205047a4899d24aa0e4476f891093c32a444f081031641401e11382330059221e89b888692231a1c8e18910933b123c6194715836a1c5438887450f36267417d50058bae284a7fcc5d914093fc60f3868c9fcb3f9493b80fd01f62a7a7f2c987127a040c4ac4af195e2333a276c4ed136523462ec88d09fc33f947f0861b1fe13f9631286191fc93fde2a18e588df7129c37d8e5c9d1f1bec17e4d038342138266fc3a91a052bc627085431d1d192632886490cae197466f42ed81de053215ec65b0ca2195c32e8c9504260af42e0406785da19740338f7b11922bc422a4fdd834212b2578c2ef05ce0154025814d030119a6337866915e13f463658bbc9f9315dc33d8b189f2f2e745ee4f7b821604640164b9fa1b23dec3658b9e9ef714dc3678bdc87ef07941fb42b188c20ac2392c0cb0e493dc60fd81849ed314749014d318a4e34c2307c5bb0c1d32c62958cb0811746d404544238a3a108a7b3c17722451e062f487809ec71a0c8f14b8b8d162e2a7b0c5eb1aa1221628f88849bdb070c6f64f5380ea48627a4c48f2495171632586530c161714238923f19353cfe29284569c6f0bac7ee458788b6161a0dec2e103791cb600a872c84db1a9413648cb8d46232a5c5c66917152596174896487370e441cd841c8f97036c3e541a3891e45948de81a29afb036c6be4e2980a6459a6eac1250252015461340e383b6038a044c28701110fde15b91ee87db37541f683f707de0fa47164dd59baa38a420183fb1c6d38a685484091c5137566ea90aa9a4334848474f378bd61e5a799c371198d3c6e1b48f0b83ea0e2a782c18709593bf62bc8d010b7e0b0477e4ca5994a23fa77ec4730c213be607c91169deb094c19347f18be21fc2560d1750d422b02761c5251f8930d63328c349d6f149c2b24ca5994a1e326eacdd521793ad62f783671e653abe08184a69d43040c0da4e898b1a336472e4e7b97b6063c50a4e77a0ae3b44143906e8bf317e460a85fd183517e62fc85fb182117de60c8c210bee307a734c683099d399e19081c89cc716041404e618a5610b2708ce11128239a272fc4cf01ca273272ec2d905f9396e12d8e53857e095a722c3651f920c0a4bbc37905ce25da720c373146d1f5616e87d498b708943d7874318b6163271fc2250f5e1d0c49ac9350b1938ee1d280f90df1291607f8a44969f0eb41d58b4e9c6b1a2c73f4e2788e6443a712c9d10b06451c00b812495630b645584d118b9a344264bc6770f26168464b4e1380ce3fda708c08512823d9c1458f709c1702141438ea69c131e3c1ee4e05802e009c0934e03804e00ac7db83bd078d043608e810d036d380602a876a9bf7036c05148bb820622ea6fcc4510a4225bc2244df581d6394a6f9c1f922e532ce127837d1b390d1e2f08cb3068d37c61b385eb24a137b606d8709809a027a0b9c0fb066605cc3848cd09bcb1e3c1f04b618d9e2d826d1cb9d17f12ff66d188310bb2174c5fe48319b4620c46044d318c82192c69848318b0a368c4184dcb8bd2438a6dec48f09263b52183c46708ea196c35a83069b730ec42c54d8387763602685c36523aa014c8b541cd86de07325bbc49907b2133a54ec2df1f1d0d0e840905506863f3a4f4c049047d274601480190249262e4c580fd01fe27424c5c9e901f62a7223eca7714be11f451e41659b06059427984f916ed25fe041846b018522ce6858ec31d420a1475a44ed9426) (q (ReplayFast.packedGroup 6 0x124129868500e6403c715806f036e0df48f680c2a10f176455d50838bb22e3a83fc5d9134d401e2489006a0f701b41305073804e0ba48904e2b84a61a1403983291c56362c2388609018601bc1e94c178d8e305a69bcd37018541be2ec900ca09f413c5a58e7b1f95413e07381a6a053150c8144bf397e62bca812c111005940861bc8d06a03f0df41c4500f85d64642806c6cd23b5401e33286a317be1d2a4e7c379139d400e3638a0486a70b7c2dc835301ca0cb27efce3722413a3e24281031d1e128a1a9c9c123a9043622582e1224e08a411b89e30cce1a946368d6306a6043408881091ed5358e6368d629faf12641a94fd586be0d745f18f7b83fa0e2a7b5c2e106ba449c11b870b0896039c0934eeb999e03e47754f578c021d5a7a5c48722662bca798c1fb13513c163b086971dd748440da4edf83f60e22769c54321dd3b1683784ca9d5f0dbc04d852f039d3a1e128837e9ce748246a8482d905a3f6a714c26b1bd5380e2088f049beb03ec8064def85ae34426f5c4130912063c7438508997b3cdc00e401f803e32f25f9c18f17e5373e50e84ae9b83491c6ea4dbd816a0b046dcc07104bd054e0ae81531b81364616c9102886336446dc843308623b126dcd087086e3b226c8cecb212a10d48444d89a52232626bfce4d02ba3e526aeced30eb9204e1b788129aaf2ff48504d498cb236f269bc1fd0ad134262c7863b1d5d2ece6ab8bb2999b355c69b41659aae05923b1cd570ec532a66ab904e9223355c4884ca59aae38a2651cd57200d31ce6ab8f7a92ff355c4bf4c6d9aae37d20dbcd57036d0d4e6ab8352821b355c0864c619aae4712395cd570e5530b66ab90de9187355c46144b99aae12e2575cd5715d52f8e6ab9200973f355c8f447b19aae1ec211ecd5704792d7e6ab8b5e961f355c7984ad99aae3b7a4e0cd57138123266ab88c8877b355c1de48e99aae23a22d7cd570b5d2a9e6ab8c728fa3355c3e847699aae1da254dcd5721e1296e6ab90f28187355c061402d9aae00b250ecd5721b5286e6aa844293c70b848d547a58f4a12c240bc9e3102d234633382df1c1120f6112810322c21e343c885ad0dba0bf417f863b1fbd20ae19b8816838b149c2f48e590ad2108406d81c5089a006488448298e3203f461647cf86ca08c43e748138be2026c14f47cfa0d209943cfccf907150d261b883488e03063c0438e728de7063c04381b88ddf0294437804d08390e8628f83a08c33355c3cf45cb8d6a204a2dec11b165d161e2f690f68ab717a487b44ff87663982268c0e5028d05ae6eb816b1ec912760ae81591bdd11a61b281fb0709111e2f4874e85ef10c421b8ee685df17a451142cf89e603f46dc42ad875a15b465241f3810e0a4a0efc51f161d06ce2f78796835b0dbc04d85f10541068e090836d248a066e32e830483330eb483f409183ea02420c9c055200506363d687b70c021b6436e8dce820f124420b40f38236156c32e84af0d66371432891550c6239fa06fc6c71669035e296845680c303f43b7403f8afa082c26840398d8e296a004c5bb0c5e0022017c18d055900262dd806704b20184036824d007201f401681ad068a0f74229846f005e191c33386ad0d621abc24084470f6601140d5810703e60a641098199001100be0d683dd08de114c2dd83450e020184036824d007201f401685b70b7a019c12c911101e606cc01781ab1aba066c004c02d01be3ba41c6803f04ee002406b908b216241cc7a5901b05ee18944688ab681af0ff47ab909b2196430c81082f70b122a9c27f8fd680b71864312907a801342dc83c8fd9219a434c86890c701ae0aac27f81df08620022017c06100fa00b42dd83450e0203cc2db85bd07ba11bc229825900ce3ba43d98a7103460a0c2f882ef0326111c24e8ca30a56455413b802f08d20b3c83c8f951fb24334869805b03b6161a234cfd5216a42bc27f8b9e859f162416783fd219500be7b5901f201e40848128fab00b6076c03d802e859f2f8c1fe90a8836707cc3d98a710a4e02f20d6c061007201f4128806f07b6030a0d1c2590f6629c43e785f1007b084c14c403984a2094c03785bb04b2018401c838d007a030a077cad9180a175c60d403d8102020c0398297116620ac41e88451bd60cd420c88288073093403685bb00ce096403080bb08d211bc1ed910d0e02112406f80ef19f20e3401f803901e6199c35686b10b960a8413b85151922351467782f7034500e667c817908de11a4229814f007a00e201fd0db0ec500f61c683db03f609da01cc03d21163f543be90731e963b6c80d82f7007100f601e8eeb07fa3bca01ec03d1fb20ff47eb403d807e00f41fe8f58807f01d47c89075219a433c81090a900b6076c065828b059d00f60d8803d0dde1bcc0d69097007e407a0d6c08f07fa4342077c5bb08d21c04126806d221a0f6c237825300ce06b40bb8a9b18c203bc1c6856708aa16d413b8c911afe365c6b28c6d1b12023c66641ad8b761c0412680bb0b6e16f40bf8c3b222106360c681b3035a39ca2e5c6af0ac1116e22d802e8663021c65d41a397ce28748418a1a80cf012c1c8825900c2172c86080670662239c88383df184a02ec0608257004e085470181a31b2232a40bd83889033297c3638a6087870a147494067a182172c02592890722096403083c31a92) (ReplayFast.packedGroup 6 0xd9c67e4aed8cda19bc5764ad185ae2b4265ec6a51979097e0298456807b00f412f51b9802e089c8dc516786ce17ac8b380b0a38b059c3855195805610aa3fdc4870ff5463e5c784f3134d455689d862e95f7327c31744eb95f613aa891c26504c6183416082bf224544e61cc84ca90f321e40978304a11f12644e6478586da1e14184811d161d420e8c783829a1b02d40fa837f1a193a1e31c858e985309741ba8e86982f08940438e929023150c1cf45db8bda30a22ecd1670531174e081881088c7174c2ed8463182e118c3638bd30bb2455283fc0db053941be0c381b896f743cc5974a89a0fe44e45974a5d999e274484a474fa32a3f52231c4631b4e2a22349c5f10e9d1a46126821d006a2dec13e4463a11e0b5452e906f0d2219948478525238a234c2f98c57060e176c233868b23961b1c34988d70e7e28544da8b7314f2335404387471d8218140c3908308c62f6a8e2d08f05aa47128e5c6c7162d47163488a89060e1a442ed8a5d211e41bc62b84670d161b1c46b8b17142a29e45b98087136a3b040c390831cf739ec5a5506f8d222a24750c5791d412a2652e906e92d32a2419c8968860f01cc1838a5322fa470e1db82e32049423e71a8a5da36e297270ece1d1c3e0fe484751c199ea0992861c48f0a5613fc843cc73144941fe0cf908294bb2f4c52e4d89821608aa66fcccf212a0f6472f4a5d94ba0b546c44a5d8d2201cc83f80f319be297283fc6930d8e176434884671b12421c5028b05180e1cd45b390db18ae41fc66a8ec10e8e061c30290831792118e2098462a10714942488da1095a15144164d898bb200e266fccbf03fa46cc598d195018529761b2869101e6119c0398cbf11124464317872b236603741bf826504c60b84861870e8d23337c6d390831ca21a442ed84ef1b121b3c34982d52106337c331801d17de29745988239224e09ac15e90529b13337c34882391a7217b4774913706ca01cc181830900aa049c709854b0e09243e11c890e917704a465d47bd875222ea348c6910f7a087c8418cdf0af21a2c2ed88d70d8e39fc3498d8911760b5450a4d89874a0ea493a8b728f7b337c7748d390bda420c2ed91c11a7217b435a8ee9074a119c34588d70d8e39fc3498b1705ae204407c80ff0f7a36244da51c18bb6221c437868b11ae1b1c53c8b73142a021c0818cba96f703045bd51bd85b23a3a7eec51d1fb9420e5e98cde9ff31b1c3678afe99bf41bc3488cde96f3138c2778b789a2b0d7467e4cdfa36e337c2ec846706ca00e467e8889197e46cc1bf81bd1ed5337e2ec8d1519be1b1c2338baf2106421c83f91f71609337e2ec8cdf06ba33f401c4cdf8bb247d436386930e6a420c7fc908716ce337c59c4d63a32a451a68acd150d8e17642ed91b71815345623380731a2a358c363908320fe13cc2ec8b05066e04345338c07167209ac444919b20a546d61bf91b3816a094442f4d639a2a119c0398d630bb2176c3638c0b2222463e8c7837e9ac7199c35282e106ea112c1148237021206dc6b14d1588ce1b1c84190870d2246cc83f833901fe176458282d70bb60bec60587490d3a345439a83a916cd46ce84391b50bb2176c6058c0714ce119c58283352366466c44e8b38a36b17642ed9111181546ce039835d2522467e5af91958c0e18ba4c0c4fb09de26028adc1f700393af675e8ab6a28f0d949488b5e876b0ed493a513d995a049a7b1c49b22d93a861dc9274860f08e418344678d9a119a6dec2d51cfd173624a822a88cf174c8a38c1708ce451c2e685791b7a352476a83b72279119e34585cd228e464c3668467228e39463458e8488cf39447b1914708ce1b1c5dd80ff06723314682879116961b541bc8f832042259c0c381e71d422852728d15b228e39428add1470b9a1a141298f0f1a0211c491f8467253e1a141298d010af201cc807825d064e0f4c11581790722456c23f4fc384d6063c7e15193a3a6235a8c8c5ef22353ed63d4839920513d8e2e691471b7a176c728c5d3182d36f6343866300e615e41298f0f1a023d8c2e283db1ca246441158dbd0c2108ae11d822b005936f67748fb51b79464634382531a020f6c787923f1b3930be0758c2ea2eb456c69c4467a28e38d2183c07308ce0c1c2bd857d204945ce2398560a2db1a1c8c940cf9fb6033a8b3c721053930a61dc8c291a4d451e5e985cca09315ec8244a1b8d4a286a4cdd1471ca113ae4cd84eb1301456628e86b896c70d745d245cda0de2d8c2e691590c6218bc35991619c4e15828acd11120dd17365b180390b9a1b1c3678bec95870da456151558ba630028a8cda108d643ca0bac175064d44e67158124a2471354315511583be48846d05111a40e0e0a863c07318aa431c1cf50f38922147c878cfdd01ce12b2877d0730659437e1128908a1b72814533808716cd433e0fe918f0185431e0fe87690c5d430e385801d020d4306332865f0d5212ba387c70f0c5d42be02682a08e1f1c3c936835aa0e70b7c0a380e50609409609190248b87170c2e0846f236538ae8a884ae96c71a14837807304a641cc7b18e2b06a646dc12e83d300922b6411f8329065a2d8c1be84c307b6030c6218b0918761d2a84acf49078a2672261c6590986435a7dac0571f6941ce83782530d0a46dc81d83d3009238ac8398c43197e08fa715c3d32076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c231868b06ca0bcc0b681f903f609dc850800f046e08a4118809d1ab61b9c2ce833b061610642458029029a3e54188830f2082394c853416d820e003c114818304c643f41c4410786ca041c184816d0eda011c132433fa30e39fa082c365020905b608383650612152c0b642499f2a4104188849482db0994083c23904920d94083812798860e2a083c6a104920cfc08382030f920d940b68d8700a6049c0108029078e35fc5fe82311ed60f747bd91b307a60e0c39380c284070d9410182df170d0cfe3e48558849308e41b28cfd029e0bcc083833f0b3a1b9c37a873d0d4208c411b836504ee32fc0fc809d1ae233e412c844b060a45ac8b181910cba2c3c6b18bfd0492362c1a28e1307ae1cac22485510152120421c8b9d21960ff485a4d7183f209dc11b814f06ca356c0398bfd0916098c12880c307ae1c126b1cef320ca1c9483c4d5b9c9a1dc477943dda2320f726a9c1fb1cfd04163bb810487bb0f741f64d2d86ca34b22acc559136534b616f868521dd23463c7910d1c110bb616f866711a21e3c8864033860a0bb40be4031806600c465d45dd9c1e393c2ee8e429a43098c68dce530705340618480470ed933b672381611ba1337e72d838299ab015402b830897f7201c27288ce97471b245ba499199aa264420583fd1c35264671183ff21192316644807102460c221f9ce1d07e518666908ba31a5a387a27bc61909ee13744c84619933e13945d345758a560d9418c8e61095e0ecc08885750c31016e02d90d320f2188486643f39c4642741f990928aff196c2bf8581113b4094182410797f6041c35087c8884f1b2458c4107820e1a844f18365084e227416f868504a643ba44ec2031efa22742eb8bad134a04cc581489d8ab222745be813315cd15662ac8986913b2314099889c918b276c4628b02913b27c44628bac820f1a844f18b971366284c07e8f3d1c0a041c7b58a77169209fc44e455999be12142ac86c9134d337e3648992918b03f4445c3ad111623125fdccff1d012fa67cd856697c309ac5234bc1831e2f02372c47716e10ad68518e2120d640bc76682b501a21b943b84ba39a360f9c70d4b8786060c1402990f893c717dc4f146d18da2175c2e88bfa8da31b445d18b8717d20ab45f048ff875a43a447f430798360d9407785d1060e109c6084bef97de1b2c60e4cd5a13a387c202908899631a1c0a08ed292df230c56c87da8ffb13ec27187fc845b35c434083b90a5617b47fe8451009e2ecc116809d016e25bc89f442188423962656c49114a60e4c2564c2d98ce06dc6164c798ad6356a617c639094930a68cc8ff117e50a7e040807d053d302e2478e60970b44ac2654b29971e13645d7458b8ade162c897853e95e30ee40ef4aeb843e20d2529c49116523682521c2f90c6e1a62506c3d9139926166d382350bde471c14c493b9276262c4c249e38c16428a493c683091e337a43fc52d22e115d632e857490e715e4824410d86be0432048c367012120ce3368fc8818f14745784089818e02222e5c6ab0b950ef61da83bc905700e47c3480f895230ba3eac58119d91e161998cd4876b15ec1da42ed863e0bb23a7c4931961062603b81888e5b354c575470f85be2e12385c35f17c51a468238c788b93102c419446988d23bb211ec23d0f0913d6846909307ce4272234c4ef09ea290a213c5790472416452980550ed9080e902814905ca2832083c9e3235608c43338203020d06f6834812313c6109c10981bc857b17c494c400f801e278c15e4427a35608c412d8cf500e2203c05a864886d743cc213812f22a10af6007823106d6199c834912704060af44078ded071506f611891c1101d041e13282bd0f66203a007c68b001e15e411c9059195634e435a85ed23a2041c8fc837523ce0c248d183911a0209441bf84691cfd041e00790dd001e08e469c86b523a21a9c655857920b2199c3458a5322fa10648f38cad00aa041c70983b71dfa3a2c3b64107961e1a44016400f801e16e465f8cf907a5003e007810706ca10641c18d6306ca420a083c00f06ca32fc1c18c2921060b840de870b1ed6041c3a7848da23207fc06e870f04c50d4e27784fb1311059e3338e0122821daa021c68b0d8e3a1426c8bba801f003c1b28cfd1c69003e007868505be094c196836523aa1cb416f868504a60cb41b290730b520d4a007c00f0d9a118c2e489130d161b1c74289b5162e20ac605400f88320c641b2868b001e0b84225837502421c2c0b38e7f24a23f5421185f2801f21cc36689130b46118c345898f0d8e1cfc4da8bbb1696249c58b8c0b125215bc16e83370d321f8c3f087af0faa22c4460848d0086003a439c4190d9a1a2c08686c71cfe26d458b8811199e13ec19b82d5209d20ae43f882a86db0db472b45c989de13ec4c24353a3aa08a468585b918da342c16f868504a60ca41a981b707b221cc7cd85c8973f138c2778b7e8e4700a41ec908e8aeb0b8c8128d83161d125683290a105364102245cb0f173d0c661b2865d092a124c30c42b3846a099202dc05b2151080e2f891da801f1d340998cc70632080c159800f0e46075c2ba848b0a7d453e16e9268a273453c89c4b9f973e009c30c51df8292481424a8dc4a3b70d94333823113c646ac15e8298a3b3021c7664c7b8f6631ea3b7c1030edd37560738dd4a397) (ReplayFast.packedGroup 6 0x28c15f82a310f203cc30b82f301a6053c1f681670302131c1cc808f006201aa047c2c71b66391c7258e431c5e37a40478dbe81a718b42f381f922ce028c7a986b3029e185c25b81cb07da059c1cc80af020a0b1c06980e2858f0b1c234411786ca0e2c1c1800f06be0b848a3844b06ea045c0e5833b07aa122a19dc4cb08e615245ac91c484931b3c56b410786ca0e0c1c581ff016644640078667020e47542dc8d0b05be1a1c1bc87a703c643ec0a18321091e4994652839d0742455a0f1c687065a082c6668c6d0f1e16d4660410786ca0e0c1c5814d020e0dfa086c1cb233a0512083c00f021a448a071c107054e0b4439e86df0dae4634071840308120924844815d1f09038e07183fb1b9a38c422c81e281c7387c6768dd101c6379a0b3c1670676100c20490708677385c1fd8e1482cf059c70c431987ce0f1a11bc30d2301044e11b8113081a10042038e2c858f0b1c1fd8e071c2a0a1c6d640ef81de375a177c6150c590bb66238fd700590b1e70b8db1050e3832130c88d111e3d1a11bc113046e100c1fd8e48846f38cc20490b2840700a41e341a3885a1acc22f40339886080a007c1a30066003c1b28309071607c462141a380660d943cf40338d4200ca0cdcf9118ea374a019c0331b7a003a093cb190d962bf2089c12702260ff41ff8e4c8227391c20290cc80671a84089800f06ca066c5e9803302420db411b84ae8067003c5e9811300661f241e082c705dd066e089800f0a5a14bc5e983c08227003c01981130346066c649862e8347003c01991b705aa007444491b52245044e00780330d42068c3e4881c806707c40898032846f19542498057088e0f12077cf9307fe3e22007c00f01e60d9407788c501ba0e2a117c37f09a903b6076832681df03bc13241bd884a030a091c427162903be00780ef037a0d94091822f062608dc4448f7b063202740458263111208a41b286671ca6420c1708e5306b618ba117c123001e03bc29281bd06ca199c2dc8d0b05be0444637822f0952098417683c511120e5c045865f0646098a176c72f076e07640398a9a84c317a49288420845f03bc2dc800f02220b7c68580f30cce30cc8b4864f0caa19647ef820b063223441764123837a003c1b2812300ae0984189822f037a0984189800f01de048c02b852506ca3dec2ba809f0be6288c188c08b19350986091800f01de14942dc811104c2165c1db8a9b144601cc0ec4261801e048c2dc84a9022206f4077805722d21494079822904c2318447d8fdd03362ff40ec8a230be60ecc1cf910d0aa5066e1298d2c8247003c07781bd1866048c1898318824730cc32784930cb2195461383650a4a066c1808111024603cc3338fdf041644342a9856085db20743fe8bfa84c309ec13f80b501821c2a077c1bd001e0d9417691d5224e0dd418482e30322048c18883e705da449c00780ef0cba335c21640ef86ca003c176912705c60c2409181bd23aa0dd40c883110cae03bc8e184ab076617cc51140ef837a0bb489382e306ea09fc32d865d001e03cc722842d060e1acc22f83ed068a0984093860f07ba03bc20285dc85db003c07982ed197e053488c81ff01660c6431786310d6612bc30a830109190bb600780f305da1a84183823917fa10e472688e71a7d0bb60078365046e08a417683d308320f9c18842ed801e03cc1c68307045208dc16383650cce0bb4180826307a6106418c857f06220cec2da83a2845f08bc1db8310837b003c07981bc88730c1c1ee433b984e398420a911907150c46587889c8337066c20e430791e213da176c19b08a90ad6292911a8537427484684371d9d09263b884031db1041e0838dfd080640da083c40907f637da007c365020e003c65f820399f20c22093d0b72162102c7174107820e0d94093800f801e098c31787050b76324a0b3d25720e9041e007810702130d942a5838322d6112c8aa410784ca003c083810906ca014c180917d235633f41c18cbf045230f4131808b0d4209dc1018d2106460bb40b3881c84070d941c18263057e4a441e984191661041e1b2810680670d9401983848307449c1718cde820b185c31582b50bd20f041018183020a0c4463a8f908407080c6ff4107a2d6041a0c1cdd30622060a101d03907fe40fa082c29b0676167437387711d560ffc758406b81a20b448fe806a801f0d940078439020a260c10186a1060e09246804439801e04144c186a1060e10e20b5c49d02d5041667f800f0e7e003c1c68bd1020910e624a8438860f118c1834495840635fc850443993621b344d74107a3420602082c6d117dd003e1b28667020e1a2c23181050f92003c1018249224e0c2432b86510cb6011c89e424985e60964114823118863fcc7ca90a11ed609fc0ac8248801f041c0828463001e10e4473870488731a2c3e483dc87cf0e4438243dd9c9a42dc1ff90cc87af2f9c186c6cd0d8e29e20a6c0b503fd04160838365020a0534893877706120b8c0bd800f0712394c12e4249849242820a6c14f08c61a2c1b282f30092096467e82772142410411883d70832122c014814d0712429c67c830d0896458c24a414da0824284898814d092a0c447ca43d784b2053c179830b0b7212540bb9131064d05b6848909b07ce422a082c1070d16354c0b6810483070cec14d87511b921bc46ee416d829e)) (q (ReplayFast.packedGroup 6 0x12c80c40c585aa067c06286b50bce17bc0c484d50716466c6fd83d6818b11d416a80c50bde152a062c00f110e3edc0cf846310de031435a818904fe22cc67e859283130de426a40c58742239c437800f110e44dc7db819f0cc616348a2854904fe069c2cc8be712123c8465d8f291e9e3cbc7aa8f070076032c10282a500be03141c7845d03120cba2ccc00f033e221c24c804b22ed164e4848f588b1b2f4c4378fb70cc605ac1ae827f07ad12660fd825b243605f21d0c86f17a644dc7db819f08c6198c34384990d4e1ad42c9858d074209fc459830c87430b9c1d0865e8b1b340c17388ca89332f4c0cf860b10de003c44391371f6e198c345854902fe09fc68191450d8e1b3439f830d093e24ec24c8bdb082631dc1458ebe82ff07ec0a0817e8aff0e240bc83268aeb1b1c36784e31751156634881088a970d9c15087cb07151526469924f1f0513e63668968833f067c27bc68b1bc1067e16a819e89bf040c31a8d590d3113262438598898f040c89991fe891b1b343458e8511ae13bc24644a993a20daa0cfc19f0bde354475a8da718f504866d385ef0cc6048415a419f97a6067a246c6c7091a285458b87e302063c0224ec00f11c91266094893b1975125608189dc833f12540cf84ef1ca112560cf800f0d9a1b1c5cc8b73142a2c5c56383a905ae0cd42e944599fa63ec20cfcbd30d1639fc00786cd08b2067c24f852507d21a2c363830d0e7e1a5450a8bdb09c6021c2098bbb133a300c764419f8a4a12445978f69184e38ac37e8cad21e6067c62b812488b31a2c73f8463001e1b3422c448d8d8e1a64245cb17066a2b1a22cc9130d161b1c46b8a15162e0cd434c87e30e861e1462b923688ab2ad419a8afe88971a2c7888a08888f1b344c7443985321c2405a828088431b1c91a84f308410d4e3638352884b3c5c05144218d9a2e6220cc4ef1af50b3e16784f30c66205a204c6cd0d8e3a1420484f31369105e07e86f70f1206e438c818709c22f22206cb51010e291a204c6cd1732205c24f4403872a0e721b6d1010fa226a2138c36d04e10fae45b80a487d337ec2b443d5932e104c4bc43a3970a13221d0c41715250e7610887a2872f1b345a1437586ea2bbc33b8b0a86eb19e433d8bb0845b2bc4116436d86da13e426f894486db251c2738a4a86cb186c146405180a20a821afc67704510d460c78828868b02cc038433ba1e23f6c09784b284530f4411443198472485c7ee423d810e3212082c10516e105be11e8c04806305bc018406b893201aa189c5cf17d50c465238b51010e27aa184ce911d1a32ea182c753072a160a181c02d18da03942664301887e3c62172c48f02360b92176c46d0f4903b6076835485cb475c8b54043973e1b2402142e3976e13645ca42e18ada16ca163c66f102d0b0e3bf8306854733e42b4423d966e09ac53242399806483488a4231890e2e4a018c0311fd2056c7bf416f806205840b78f64845315b42d88c4b0b19078e5c98be1163d06f60f18351037a42cc1f790ac83c73db41f590b107e242aa0dec3fb07d242fa0c1c183171a0ea41d68b6483070eac1d68b5082eb2114135889680633e5401890a082d71a8c8ac41218242326a0b3cfd91f9e05847af415782ea0e22090c60b000d04768b48e7e822f3e643638b60821b1b2c5f54109977e12ca082c3b1172d038e0de87b0811f05ac7118fe902ae3dfa019cb9d1b463e5c2998bbc806305647f9400f801e00c41b28f7b19fa322403880470611003e0078cbf00620d940848032801f41dc007406b8f1e133a018c06b23a601ac0188c5d1a16023a035c7cf062600c4035823d00560d940078a5b197e07c4071823919bd038e0148683141901ae018836500d60c1408e8121011f0c64089406b80620d9442682e50ca21974189800f06ca01ac4e6403186ca00c432b830304620d94047803181c64754007868705be00c4082832d04160d942dc8cfd1a16094c086870f022300a47b1410d8cce26740888d0f072a3372082c36507060e2c0fe8cfd017d038e0828231020a00c40078365062633f41c5810d01c60c1432e865105ca0b8c267800f06ca27041ec8d2081c700c4189810500a60d9467e838b021a003c1148c6d1a421a0c0714107933a0e4484a4105801e106489386510cba0d94184838b02ce072c071c105099d034e13589de80630d940188657060608c40188365011f195c1828c6f062100c60078137001e023c34382df1a1616e48ea803106ca199c06991d11cfe32fc22390fb0ed6078c0128cc107d9034e1e9808f811e0d940718264811f00c4083808f001e0d941ec80d306120c1417289c0820f020403e835f0322462408341058cce0994029830104520bb42db826281a7003c34181050062199c48780d31c02044a069c08f06ca01ae0358112811f00c473f85e91a32003c1b28cbf1112023c225811701a5023e2f4808f160e18b20b3c3650305045e393854e820f0d7c0c885f11991041601884190ae900c60188137001d03ce0e484cc806300c473f40e384523482018c00f026e00c2069c08f1bb60c12047c1cb099501ae66a8e128063003c1b286670706041c01891d50b72342c16f8a9d02820df40f180bb04a63a8a018c365020e03cc1c1811706fe0b0c31685e70782041c08b836507160e0c0fc800f0e4e0dfc16182bb22ce) (q (ReplayFast.packedGroup 6 0xcd419c895c80c30184062803908c60a4c03082c78d160ac68db8e7e852701843638b610d8e0184163868b1cfe1a2c30b86cf1e1a29841128087075634948828c850f5a1ed43db847b0b421a6c36c86dd087a0a4c7e092151ff21cf439c903b0eb21bac5f6851b056219ac17044998d9e2ad2163c68b001e27e4030c0c50dee403403082c70dee315c3a58499239603141e086c70d9a127c1868a15169e1daa3a5c6f70e950e162cc83848ed708940438e948933472c92f87b309311d8e0fe83888e9701848ea88e4858f01848ea82c70dee1c664728339246d1c3e317839f0c62389c26a46f780c240ec27c45d383820ce491c44f98c5e18c4359916109a9108649f8989107a2662167c7a9184a40a2163c061058e475406282cf18ae174a167c061059e0b1c8e591d518ae119c34584f911ad0b1e21082cf058d1bd677a8bf7028d1086030869108420b3c03091d50bba239436386cd093e0c3460b8a148da3151c69b4421859e01848ea81290d8e22042108f3c8d230d9c9058f7b06f209943d98071052e005c89a42cf8b620b3a2e9c6c70ba516c69038cfc82ff07ec0bf91fb022201b409642cf80c20b3c292903b0c5e097416091730c290b3e030846723aa031409482cf11d63d02167c06123aa16c423382cf0252405c86f8f408b6317ac0588367092b482c7bd8353a3720e3a167c06108ce47543638aa1152e2754167895a80c3118c03042c7818a4032030c2c718ae03141a982c7124e003c03085b10d9a086c57689a3092a2eac36e84e7200116c603082c70d9a162e007858b0d8e0efa2c5c00f25410b1e007858b00c20314348858b0b620cd403082c723961b345728add13b228bc1d88103044a3d7469246918d9a3af22d8c0610939162e03080c5201a0184163849d239613e636686c717322dcc50a8a79076216c2163c00f00c2102416343bf8a4a244c1df8c1d162e1d1c3a082d70b5a162a246c969066e123224ac9a314022adc3c28b00877f26d45638a1511fa2c5a1a9c3bf06a6003c0308c5708131024366848da43a25a2204c33709f10d4e85083bf001e031462b8352877f003c0308b0d09190b1e03080c50842003c20483be80c31254030800f0dea0b1a24ac6d1001e0184163c6c70895018623191b7092a18bc30480611a2a0dfc76f4061892a18bc16380c50bea003c1a98061124e177433486990fc61d0c36386f70d2101863638060892b46dc24a46d7895e38ac216921702490b1e23191b7058e196667e8d151dbe44ec3cc42c7818a1b1c007865900c30314094888100c20f047918f4d058e089436b40e3804a038a385c51f19591c1628f8a52896f12dc41945cb8d6e172a27fc49309fd11ae235882c8dfb003c3a546df83b6255224ac00f018a1a2c36f84948dcf147c6e08b2e8dbf18bc37a86df001e03141a946df8dce031400786df00711bde37b894d146627243c28a288def1efc71f88b3152e2ab4560826721cd1b7e58686990fc61ebc36f46e78c5e1b9c37acedf1a2a44ea373cb0d0d321f8c3a1800f018a1b9c58686990fc61ebc00786df8d8e1bd471f86de8deb2a5c7898abe892b20ac34586c70d9e27e47fc8a61092a2fb2378c08116be466a36fc6df14dd1b9e36386908dbf3c4c51f435386a6297416146d787562a5a368c79919f90efe36383bf171d1a464d38a0515761e1458246798d8e2a5a32ec1f90711196610284910a3e2a22307c6c71101057e0af90a0892b08946f7431985e60ec42c887b70dba4134307849505fd081624884a906320812204c68b0d9a244c204464f96b217d48dd460f9a860bfc44089e103f640822eecdfb18a9174e5028abb08ce2e3c2dbc4ef09bd16c60818d5e882f336469242c7929a28cc51f8a4909e60b1a030cb05171e269c50290db231e19bc34c87e30f12105c0308bae8b270ec42c8444793aa021c54b43bf940a137c55d43a189de3a121ccc51d16790e4e247876286d7149416683d685871b1c27184fb132509b624491be839b14b48a941c385aa38d2090c3bf076e25ba08acb7b165e309c1c9836a818b03142d8839906d22f4c296826d0bde0a8443f8115024223c451281c307150456296811503e21a440e6426d8a5a0da4062819f0d160e8416a87ff11e20b0c51283bf076e043c4b7826d1e1601c21d0c11503e2164c0228184873316c4062819f001e0e6422388f1091e1a1c81d83a10d6e147c054838b0e1a431406e832104b5111e00780c5073216c40cf85b717a6111a2dbd03b07ad0e662d880c5033e315c5b183990ae91566248851f0ab10e6692a845d07322dea2d9c367174916c63458bd31cfe03141a9859d99fa07ec2ccc6b70ad1164e2968ac28a971b1c345854a8b1b07ec8ba40ed85ce0d741bc88fb0a2a03b22a5c6cd11ae3a1426f8a1482771b3409d42058952077a062c19f2076031434582d51bc10316062819f040a17bc1b382a10f660a642a5821304b5152e2f7836705420de405483890f9637b48ae42058d1637842a580c5033e003c23183d717162f4c10286cd0d8e26d450a8ac716960ce46fa454b97a603143458c571cfd1526166851f08bb123c343814121890e862478a251c560e82177c14d22320bba1ebcccf1e92123c1d0c9d122da04921c7c3792269031606284f6840b0b9c1ae837911f61454076857f04b506060a0818124a6) (ReplayFast.packedGroup 6 0x47409d91b70a5610840b1837d049e077a0b1c5e91e2e058a0efcd130ea9058e2f480c302c6113209dc13b06ce17ac90581f925220d4a09dc585084245a45b185850c6204ec35986b5071637ec0ef854d0066155c7dd8f0d1f32271420980871dca10ac11c8ce083bf077c91081088843003c3428253207612e40dbd00f04c601b411f81b700563b52172d0d50dca2fd2163cc95053106260868c188303410c60c413b84aa123c5548111030104262488108809b01f403f83690a5e074200fc01f009a003c083c6c70e95013602682c7003e1a542c280130046003c11f881500c2167c0fd807f1f060084083812d0275041e007807f1f0620542c28013004608fc030859f0fee1b342c28013004608fc03f884110c6237440f8893044a063c7d5404d8a06007e0078695003e041c163804d03121b1c210833905c91086363883f0842418a0c4c7a30732013400f8107058e062419c86c705cb04a483188810e321cd40308fc7088e32ea0c4c04d003e041c163883f0d8e418c49f8989132608947478b6305b225ca026c2d50f45007e02683390f46041c16382d507ae06243638aa520c62754548871905ca2ab40c784891582007c39a8a9685cb161439a820483131494332818911a501363638b63058e041c3d1906312b60894233858512e60b64347871905aa0f5c4c9804d05ca26642448a69135a1a1481d84238cb208fa172c95b0a4a119c24882e50f761614211823f004e0494597442380c240ec38189ad0bea2402026c93f12e6005c00a8019009a069c4cc818f12b608942c2842323e2029c2ad897b010e0eac73e4423932640ec4d683e107a23ea2026c01909222f7c03084230bd20eec6c1804d1bf11e8e00787a28f4b094c81947a38d8e041c34586cf13f20ce44d04107801e167408346f7a1c21bda3d0c51d230d15667428a15177646f45a5449b80a608fa083c6950d8e041c8fa82c708ce1a2c24d89770d9e27e4450889114c22cd408182251d1215bc4e2449b820e47d41638b630d9e1a2c4fc88a1112229845d48b35044a46f2083c6950d8e2d8c163810723ea119c34586cf21b2224459a818f034a3f62083c585020e2d8c2ac43d78d0e3d24667812505d6050c196825307ad0b963d78c5b189e349212ac2e90a75041e083877121860ba412a8f8e820f45941728687020e0184803845c858f003c16340f7893603da3bdc08100fa0a72163c2c7236e1c62163d1cb058d1dde731821321ad1dc629582cc83f334740fc91668edb44d410983288e97202c19c886a8def37cc37b84ce897332cc0a09255249a11746f983db0a3e12e237bc3db01851bd612986850de91bae50e86d68dcf31fc164469b86ce17c47bd852724160e2c2b0837d0a8e25fc3e891008cf3020448b4659804e0ba412591208c9f15bc7444499849a029a18cc00f04d3118c13483190c9e1b3c24c464fa3ea092224cc67f0d35122e3258a3488ab0e9479f444b95e63be43bc431986321a2c1348e7e863346dc13486c706321262134c2d50493003c13486c704921b3c22a4249849209a43638f3108950efe366848a84d3118c00786c704921a2c32782690cb217c41b383bf100639fa1dfc2490a56199436788910d72494459a91b10cf22f0a14dce030fb109a6124864f0a56199413486c70cb217c41b382b50fe205ac37386cd0dd60b5c1df866f05350efe36691cb077d0a6e41a821f0cca17c415a852b0ade0a6c62980b10e8e15042fa82671caa0e9475446eb8e6a2c5a373d1b113aa2a445568679831e334a32cc6590c9e09a436382490d9a19e44018b170f4229e233cc67905ae440c39a830c8cf328cc6c88ad488331cd446b42698d8e092434584190be2193c2958a1104d2200c39f42698cca1a2c5a389c506ce446c0b582688c9f193c3458e7f0c9e092434586cd1d0a152c2798f31253d106640d8ac1083219e41248ac10bd214ac3638e59135207f4226897f0c5a2c4c53a860905ae08946888c128cf3193c71a864f0cb20c3471f86cd0fc6244c34c86cd0d8e092472884f31e6226d232cc8e50c9f1cd412444198d8e0c664a182250cb10a6e1b385f10c9d09262c2800f04910a4e1d684188493118c14983190536018410f824905ae0cd4367883516b50926149829b04910a4e23182930536127a149c3190536018410f867905260cd48db8d1513ae2b6c5158acb031b0634458467986320a6c030821f0cf20b5c363883516dd19e63638ae0863319e414dc4630d8e0a6c18c833508963fe419a85b114750c6618c887a8d373ecc542431991ca16c4225429b8d8e1a6c030829b0632087c32cc68b1ff20b5c41a89c48b170b645684319863219643668c570b151b663a991f08cb346dc030821f1f8e196416b904d106a1d1c53a85ad0756349232cca33010e3b3a18cc061043e0c6457482d7106a2e5214dc6c709321b9c366829b00c2087c34583ab1b5616b43f388d710761a6427184fb157e196436c429b80c22b1c8db8fc7006e0a6a373c5a30d9a1b9c38792a08dcf19ac030821f18a216b43f3869909de2a8236cc927129d1a6e231877b0d8e1a6c363877b00c2087c4ee82d705f2018410f87470b5a0eac2c8469b866a27722d0ccb10a861b9a29dc24b1f1d10e621c82a08a3714ec46c447b87621292083c10724a910f603780c285c3021c2098ee68527)))) (q (q (ReplayFast.packedGroup 6 0x13e421f91690972108416a81290f923f942fb860b1eb5108627c82d522d2235c27c843f017e177425c91690a6e29ec5de89b71832285c5ba83d109ca03ec2104537817e17748b484b90d9229dc5dc89b3142613b460a8b7107a21394210c087197627441f08ee0817f45a425c85ed077203b405f8fa107c217dc305827f08421b245de8c191f3a0f4482d442194ee2ee460a8b4918360f44210443f803e45a455c8c090d9210fa28cc97902523f940518331127906165388dfb0309140e21f8aba809f013c4dd44f9a2d23784274d169003e20aa26ec6171cfd12e612985790d0a198c78785c51c6e435c238903b04560e4423f923f09a9111e27f85230b9a349a21fc9a70672303221ec28920891086135905a830b497c0c243d7941e040c5c9438f9722040c505433d948e040c4e34199891e259465440a1997610fc1458f24805f27441cd401f803e1614007802f014201fc009802100e645a440388671f06225c0cc88151046049407d833d0cf2087c327891a867b01f400980810046490c422823f06010666007801f014245a403f802f1f06225c40388f71236066465c8e74833315bc43380730b0a490c4228e89031a03e407f8823117e0da43e6413b8bae222a050c0a102761614888837d09f20cf406192071ef504ee05082d522d20284017801f033204ea1acc18f0ef1066600788d715c6066427680fb20790666571920b06f2064c00788d71a3a079c39f83591d0a066472e89150e920e941d886970376021488b8361974604120ccc36724160dc468e81e7001e235c1bc819306b23a1410f86910be21a6c0cc43598e7e15bc90583790326003c46b8359043e089c1198e5d143a1d1c2d6884f18f90d661b38f7b1a3a482c81d85250e7e003c46b837903260b641b883670bee22641a3869304ce0a5c38487cb08ad06661508299010a099c3ab875d0ec21e2c34b81bb127a33144f8413ba2d200bc007801f05de235c09d819885df33a434380ec8333235c8c082250e7e06640c98e5d04d61d1c3a081970c7e1804146910b0eae188c35f8c208327064c5a6419991ae4604112873f0ade066474481938d922d2209dc4ed0d9226dc07d8a16814300bc00f80a1023a45a48db800f027627e445080ff24fd04ee00789f9114227147dd82250e6a3e641d8813b0c7a1be2084cc6503060f0417290b0814345a45b1802f003e39fc39a80a0817f27443a740a1814202fc2478585001e18c435986d6817f161408a854d00660c1c6cc80bf032634742f582ee817f199434291b720760f4c6a480490df9028639a8f1b06d20e0c1be80c302120d642c2833d06d20e0c78d91b7091e1a1c332800f0b0a466c4fc89c51f323eec2ab8225082602fc003899b22f2047c03880a10dfa096c75f831d18b210aa05fcb0708e202fc56743599e360da41c1837d071614b407187050f4e2892084cf1b06d20e0c1be838b021200cc2a691b70c5e466c2fa861d138a3e647dd85570ade0d84209848920c209ac59241099146042219ec00f236e40ec1e986070faa27a214ec29d054208341c742ad860e43420f5ca5f129607ac4e341938066153400789f91e1a3e647dd8225010e408c7e38ef0823f14b408f8193248908e62a6803305ca0c1c86541df801e0f5a0ccca7b183e285c564818d169904ee6b5847a81270bac07287a4805f024c039808300fa0084009802300fe003c00f85851f0604ec8b48815239607ec43388971046490c11f802f05b203e409690f31d120bf476188e10c721d04298818f206904ee8b48199003e053c185833d0ea24734049807d004a008400980810046003c2c2890d03be249465c9243047e21143708cdd0a3204ec0a08e1083bf024c00f88388333024c011801f0b0a0e341a987728277233c47b88670176004c011858507a204ec1ac9243047e15444988537203904ee26e86770ada225c16c869f11c21fdc0cc88be812708e409d801f012607e42d881de83f3003c16a817e83bf007c09d82390126472c8b4801f001e077c2c28bfd11ae0ab411281f911fe1bfa0efc58517fa2e6c5c88b970bf6077a049c58506be06dc049435f8d0a050465986f681271a14129900f03f640848b48e850126407c1af80b70842149c2b284730b8510860fd91cb001e16141e0818305aa068480280a3061238f483d812c86bf414406140939e621a14129900f0b0a45a40fd90212396003c0c182d50342108421e84470126235c39f835f252a43b2223c51d0a8a159221ecedf04b60df421e44218b0a060c1e0821f1c7a3f1c18488ff13e10636112818c83bf2e4454f8a4703be2df2156ca4d055a29b21afc48509ae2d5211cc01f0276003c2c2811d22d247d45b1823904aa0d4c1af91b713f23c347dd8103044a111c1d68420888f2fac59983130ada3a22210c6cb09d21bec5a6435fa2d222821a9c00f236e40ec1e9806d047d08e608e91690276007c0078585036e22844fc8239044a46dc7dd423983f21b2c5d3831311fd07e65de8c190b9e23fa0dbc00f0d0a46dc12981b72075077e112835e82c744d46ce413b98ae007c8fa813b023a46dc2c2842103be14ac0b1837d049e15fc13141df8b0a0464210800f16c604bc8b480a50b0a152408480330a9a3eec4fc8f0d1f3227142ab8225010e104c74f8ee5232a08fa084c51f021104ee00f91f50b0a) (ReplayFast.packedGroup 6 0x33d492e82ef0a2a02243e490a11f7a119c5138a4d146e252c6828a46811349741779169003e01645e9860b0bee415c73b917f1f39006e08e800b22d2007c00d87c902520b545e9808908ce057a044c25322d2007c4f1401ba2d2007c05f846702de0b5400f800b22d2094c05f846702de14940db80ed096a0474127801b02ca022202cc5230189006e00f8e2300b24154185906d09a204bc06882a51efe3f3c0ed86df003630f4047416f860e428205fc00b02de0b54005811d049605bc132823b143a02fc0b2c5e7240e30d205fc16f0a4a06dc076812f13a212d48b48253017e0cec0b2416fa2d2007c183844717a60b9484d41399f8e19f208ec00b22d2007c08e87c9027245a43e48253003e2f4c4f1411d80160474292824b04ca08ec6e7411da2d2007c1838b2f023905b63128a76828f183c4c68f3c823b047409cc467214104762a68033213d006e8368f530cfa006c76740b98e1a21b2053d27b1295002e00580a70171041e09c8ae2814f029c129800b03fa217a053c00b014e02e62cc838a814f002c0fe885f0172002c0fe81f706f245a400f80a719ea310c67c8071009600540d08f3f0f92355c055908b193a156c7b089bc814f002c05c837d03fa030c00f916903ee0e0412580a706460c7408391730c5d041e35785250a4e37943e483c102d9029e6ab87c904ca149405382330d261baa05cc00b070a1bd4005876322d2007c05c8cf900e200540a383270656093c6e280c309aa02a43e491730c56355a05cc00b22d2482c3b184d5015202e4193825b028e03260138015047d02e600f824b049e030c8b9862b014f355c3e48265047e47c412f408988a60f8c309909308ca4292005d169003e0c1c05c81ab06d20e0c0058d570b461a14129865923e6007c817837906fa0c2c83582a7048e1d6439e808919ea310c38f4089a05e41ac1538e2104b603441648283191e029c759400b86fa0da40d5801f07163c6c83580c30016388467a8c431d9a40547b0832f01120a94829400b88a6007c835861706f23514068800b20a602241418f370bd60f2416983c1038e27fc39d908b1d9a425c52887c281130de48cd400b81a201640d5801f061601e400582a5242a40bc39d873918be29443768f7d0112076c76681bf1f9502e68b48307003e0c2c0838cf51d9a02e41be837924b23f9c064811d0b461a141298659205e05bc141906b054e1b9a0b7c01f061609e482982070eb21cf4392906a823b0c1c92c80f51aad02e6183801f19ea3b3437a8d570c2e41ac06580b8820f45a4183801f07a6355c07a8307003e44641f1914c8173007c835830b20fa0e24154814d2232378c168909f0e721d941fb86152145007e007801e816705d448d401f816605bc05d80b9023a007c0838f0e803f05bc08e838d0046007c1a98855120904b65e9923e823b05bc11c811d102a07ec8b480bb0172185462b86290b520084009812d017602e430a807d00fe219c49888bf0bf21c6c4114239823a472c0b7881522d2004c011801f120a08fc7988060823b05bc08e84e8816702cc0b782c51e1e02ec05c810797a61842059c00f02de01fc7c182c5017602e40408eb522d2185405986290472138440a8107010201fc0b2423982de0b1408ec0bb01721854314811c816705bc05d82c522d202e401080130c2a02cc314812b024a1a043fb8815020e08e2059c16f22d2004c0598071017202ec4718d8719e50b16007801f02de21740b7801f10020ce4162416f801e05ba176cfe11fde3fd43108fe282cb17dc305918115c6064c39f8fc30d7903de56c802d02ca46c407b42cb8c1e3f920bfc36720fe17620b7c17f236e05ba0bfc17f02de472c08e417f823a05bc0bf82cb0a5206da165c16f02fe0b2c08e85ef06ce125475a42cb823a05fc0b78527036f17bc11a86631d6a39cc8ee911a82ff007c8b482cb05da30220b7c35109f205bc16a825506be06040bf416f836e2f4c27c82d509f20d440b781b718ae116402180c5043e07ec8108c570d16464c36386cd0ab1116627c8f3106a106de27c835103f605bc233801f18ae2de422c81b705aa0e2c50f86b70c5a15942fa85310d8e2e3c5028baf157630043b783d1192e1e1a22cc01f201a05ba1a8c35102de1a2c00f8bd30d8e140a1a8c71902dd0bb655b833913450b3e7dc83a908b107e693e80c281ef0bac07b41818a4a32a20b7c4f902de06045e982d5026e12e41b581f91fca04a41a882ef15c60b3c2a08cbb07d617dc30586bd05da3c222a0d181010e10fe5d18b7086a30b5425c836b03f204a409b8fe50cc6149c2f688d3059e17dc30581a51e121af457182ed831e064a0c0c01f09f205bc09b82d514062ae40c08b8d020629941768b630e6a2d94043835106be40ec0948fc719750d4609b801f166e2e3450181f9059e26945e384f106a10bb609b843e8303315c0ef416f83022f4c0c08b6309f20b548b4801f15722eb45018b3705b218c439a862f180a05bc35986b509aa2d946f58f7b0e562f1c3b482ec8a6f021c65d851994e23f1c13244218a32252a165c6c90a05060627c84210a6e315c25c916903f640842fb85410bee30845648bbd18322e6c5a68c1f030236dc2e8848505b215cc165454191e61b2453b8bb9158a305460d8b97169215cc135848505b232842a04537a2d210fe00f92868843)) (q (ReplayFast.packedGroup 6 0x2ec41698bcf021a2cfc4018bfd0bee182c3449007204d0b966678e3b13390b4e33d84890aba1cd4418429b82ae2ffc608856f001e23b40588b0b157a0b5c536820d14162da404382d3179e104c7e683a505362ec41ba8f3f091203e439942d394da08345058b690a4a055c5ff8c110ade003c47680b116162af416b881109222ec43778ee30e621a247d6900718ae26ac0a5813312810b3e5b48c190d921cd460a42c5885e2e441c789c305fa3d743a4858f0d3a30ba0abcc11058a2ec40ab8bcf01622c2c0078abd05ae08345058a6d059e2cfc0c78e29229e2da43ae87450f0a0b92167ca6d05a60b145d8820d1416055c5e786630d4a0d7446981750a4a2da45c88413059d0b4e2f382c8858b055c5e782c505a62da41778d15167d0bbe536820d1416021c0078abd01622c2c0c782ef0a4a2e443f687110c02310460c42ef841a282c0c780b116163f1460c853106e63104808876117221a5c77542d39e620b160ab8bcf0cc6003c55e820d141602c458589ab01f60ccc16285270bda370c4698b91167e121c61442c5841a282c0588b0b001e2af44d580fb02ae2f3c5368b69010e3b040c78b3f0d4a0d7460c86c9182a179c61a8129084a32ea0abc00f157a08345058a6d01622c2c6088157167e0b1462b89ab0f0a1d043008db518310b160ab8b3f182229b413582d317620b140588b0b001e2af45c8912d05cb3cc44d542d38a3a02c4585800f157a0b5c1068a0b09c2150c0c38fc5069a26ac3ae87450f090b160ab851d001e2af41068a0b14da2da404382c9022a0e3c16284e10f52125c1f58b6b067632ea162cb9101622c2c0078abd176244b48c389aa82af1474351835d02ad0a6e1d2899d1385083616a818882af1cbc164410d94da09ac55e82d7092215bc4768ee30eba1f0414d914e8163306408682d505922d8c59f8a0b01622da40078abd05b2083416287410c021d2434b8157031e2f3c3518187121a30643658beb09c21e8400d420d96c6282c0078abd0162083400f80f901f60e3c4d58c190d962fac2ee81fb1b8a411c73c42c5841a29b45b18b3f001e2af416c801f05f208945e98bfe841b0d9c1068cfd031108361648b63167e003c55e82d901622da4505801f135603ec57987410e92180434b8157030e063c5e78df1172234145d884e10311055e1a482ee8163007c5b18b3f1822003c0588abd041a0b141698bff14da09ac0ab905717a6182a169ca6d04d62af4476910b1272350a162c0b12415083660885f7041a482c536420d8bea30645b18b3f003e09ac1068d430e821afc7ab420d844a18a45ff40b198320b4c0ab8b630bd202c43158b3f182229b41358c191416243464f910f0ed211b4226820d0a42149c5e781a517d614d47df40b1921a0df41b88a0b16c62cfc00f8c6301622d64061821f0ed211b4106864305c908360c3818f09822f3a0abcc1116c62cfc00f826702ae2af41628c15041a0dc48cd87570eba1d7c5ac87450c7e17d4579910b01f20e3c1168bfe841b0b1460a85e916c6482c01a862c82af084c16f85b923aa08343b691350d0e055a177c1b50372079c0438ed714d90b960078abc85a71b2460a42c9982a0b163648c18857b007c1998ae6855323ac18c8fe484fb3ba4305419b99ae1582077c0ef0336371c2d38dd88337102c2028f84829302fc47383e1005205240cd40a181420c0213cc017247909d600f8ebd181109a658a82691601097e27e854c84b7319479e424f97fa3d02123c33d144d08e66bc8af284071d0c3c48202840f0dcc1a3420385f618f452c420184d6080457941db80260d120e9c96d0d96258a0e3c6c71c8228c206dc0db0e41039e0e981cf01ce483a0dfc05700a106de00e827c835b1b2458a416f844a05ba0bac66301d905be0078a8a82cb252c13589708217123c47b84ff1b8634cc7308be501f20e940078ab3021605d44fe8165043e328c0b78a5f15fa0b5c0d641758216003c559848f1cc20e9469980f91b862f9427f87ef036e2bf416b800f156605d452f81ad8df22fc20bac8f702e9059627f88f70a56123c715810b005a003c5598e61074a34cc07c8dc317ca06ac09281650f5a1edc30086dd035a297c1b385f1037e2bf456c853a837f2fe414c826704ea42ec59941ad844a06b417e82d715f90596295848f1c56042c27f88f7005a39841d28dc317ca2fc44608313049a0972085c00f1566123c73083a51a6603e46e18be50216267c0db8afd0666059410f822514be0d9c699810f13fa042c295848f1c560af403881bf0d4a1a8c9148bc1166506fe1b38692836f003c559848f1cc20e9469980f91b862f942958e2b003e06dc088825317e232d410f822514be0d9c15e8db8836f003c559848f1cc20e9469980f91b862f942958e2b09fe23dc09281ad02ea297a0d6c22502dd05d665181ac82df007c0b2ccb517e1051e1a78c6a823b005410140ed8bda438a05fc3e307c202dc672402f805e0f82047ccc31e5502268b1825c8037007c04780ed00360b5405f401b81da002c04784670036007c08e8089188648447f4411d818a096c1dc8cf50b0d03b600f9169011e119c0b740bf8252051a047c00b0036023c00f9169017e022412e80d19886315205fc7c905aa04a47f28f3c811f45a41838bd322d2007c25c89e28113098c00dc00b003609641299169003e) (q (ReplayFast.packedGroup 6 0x56603988451046246c45582e111c1054e3388677177905462bd845e827725e4911893c824705bc581402f829e00bc00789f881df030405f86a101de0ccc19b800f156503be00f899f0cfe003c4a840c1817e007c06080ef02461a8457e4123803e0ce40078a84823b007c18c821a81df003c350801f01de1b3c54540ef8182007c19c89368183007c0e980bf817e00bc16a80c10d4224f2060c6a1005e02fc0608979017e00bc076c735244d030601786a1017e03048db89b3003e003c07640c1817e00bc06086a11295030621780bf005e0b54043800f0a321a8440381490a4a03044d9870f18aa18bc8b990ce81831a8406040ed8d923652060c0bf005e40f205fc00f005e007c3458826805f0b5400f802f026e030400780bf06ce03b419c8337023a04a4191812301de0182091c01f01da003c39a8408823b03b419c800f005e04dc05f835d003e0cdc53e82d50182333c40881a5150607240c7846302cd03b60178137017e0d7400782d50182007c0768a8b151e0474667881101f22aac564818f1e0a310208ec00f005e04dc05f80ed003e0d9c84082d501823f94094811d0a6e056208ec137083103b600f802f026e02fc1b3800f21020d7416a80c101f60ccc0768a71023a021c56f873502a62c5208ec01f15a6030465d81491ece20440d28af5031e3a0c0b08e6481db007c0178137017e0d9c007835d05aa03b40a881fd23060e22076c02f026e0ccc00f8735024502fe007802f026e007c05f80ed10ce0ccc43e40ed805e04dc00780bf1ef60b540768cf5235e01c4667801500963f940ae811d041a43dc35386ad027504760178137001e02fc7bd91af199e057427882d51fca01c4025887702b103b60178137001e02fc7bd82d5003e03b40a8920b04c609941058e5304a208cc34180c30a8e0f6c1d140ed81da00bc0078f7b003e05c49058d3121ca098c132820b1ca60944061854707b60e7c26783ed023a05120b8cf7b003e0e0c1318265057e183410580c323e20f6c1f6413b803e372c278817106662b04562813b157105c65888b1502762c0a0aec2bd153d03b605f802f026e003c7bd82d50cc60acc0a880ed1b863f94094824482a3007c84080c101460564043814902a2333c0b08171039236a20acc01f152a0ccc56f4151803e052466781c91b66057473741499fca22ea05fc02f026e003c7bd82d50182007c1248339066e174c42584fb017e0acc50c8149014629fc04384631de5052633180ed08c6076205fc07119120054106819e805f003c05f86a102920ccc0178a27029746dc46b402f829202fc3508333154604cc16a801f005e2a7c7f2812909b6052c77d402f8506052405f86a106662a8c099802f05aa05447508ab909ca1cd456281ad02b20a0c00f85d72366052c7bc8313050e1f7c7bb41ad94e2098c24c826482b3052405f86a106662a8c09981ac82a31a840a48333017e0b540608aa30266054454782dd02b22b1454a80870506007c28c91df1ce2188c73541ad803e477c7374159951e2a545518ac11c522aac5e9820482a302fc35081490666219c017835d1ef60544562919f0705054635080bf02920ccc6944149817e00bc16a86a10182007c5778a8b01f6052429281511606369c750908115be021c58c85dd19760564352835d0e5e06b20accea115162b4c16c8adf162212a47148af482a3007c16a8b1902a242040a98b150e6a2c4456f85dd0ade021c65d89d102b23754382415995be2c4458c8aef15ea231c28d4153803e109a0a8c01f02a5052600f80bf0d422a2c16a80c115de257c573814916062c640a88a3102a746dc0d6415190a21e342d6816f02a21b2456f8735162905461d88c0f1d1d052605f86a1003e2f4c09140ef943229fc7e38330817f003c19c801f151900be00780ef003e00bc19c82d504922a1c3668bd3091900be350801f001e03bc54582d5018203ec0178129003e257c57780b107a202fc7a7402f85aa1a84060800f003e03bc54580fb15de02c4292802f07a205247a885d10b9e2c545e98b0282931a8405880ef003e2bbc1e884e505aa1494007802f240a3e2c0ae81591c7233e47f640ef86660cdc350800f154604cc05882d50182007c27283d101de149401781510292054c2768b5d02963e320a9c00f003e46dc89190810e6a33d40a58a95010e39b20a8c2d5003e003c0588aa307a203bc292802f240a3e2a0a4c0b1001e2a8c1e8801f063a3d448918b5d158903be7f2812902923d3a060c0c106660cdc00789d28183007c4ed8339001e272a05fc01f11ce02fc1f183e119260304015814b04ae0544077815d02a60ff46dd432381fa03ec540431d817e052c77b40e799ea039a189cf6f05163de2180c663232108ae297836f013608ac409413d8056006411f40f182f204f40a580f11b19081e13582dd040d0bb6176898b1e290bbe007812485a711cc06140bd889202f453840eb82520494075842c859f003c00d42c983ce0e22162d02d205e101c818429d85b20894458826b0f5a1804931838285370a741c1422b83a2099c6d7420d876a08ac1de4189803e42820abc6630bde043411a924906ce1ae422282a0821b194c92d40b1859246dc0c4820d01622c2c0078abd05ae055c5ff88ed021a0b14167410d9822003c0ab8bff11da29b40588b0b157a0b5c292829b05ca) (ReplayFast.packedGroup 6 0xbac01682e705be195c1b3848f0d6632a402d85af0342049488c804d073602bc6b3405b807e0ba40fa865706ce0bac016865b0d0e123c3328383064a0df407190c4807f195c1b3869300b600fa033ccb9010601f400f8431114e1b34455403f8fee02ec173801f091e153c45a831f007d016e17582df199e07340fd8124809b0c7c1c14047933a050c2478687239222d46139084808b024c088403f80e6020c040807f0686169484c402f81ea481c31786310d4e0e0c16080dd04b200bc8ea8321008a1da40618471007d011681d8774807f132c00d4031825201cc3fa8f40805f1a8402d802f00620e2c06e8383057e00fc12c8cab0c5e09348db8607015a0114061807302dd00fe39a802f80b600c4023800f04b21a84017825100ce3ba47cf803f05aa02fc1548f3d1e6a10047a0403f9f3e3ba4350803f10da287c02680e7055101367cf8ee919ea319412d82a119763c84797828b01d100fe92c80dd0e263e7c77486a10baa013406181b722b633d40388c6503a200545f3917901d200fc4f3814680cf012c075402f80b600c4023800f04b20904128824d035a00bc05584d500ce287a055c0c105aa011469c80b9063204742758f3d015625245228a20818314b442c814481730b543508d39021100be1208259001e011c018805b049a06b402286a100c202e405f80c101e205640a4813b066600ba0acc04502b102e612c805b03a634e40308241001e011c018824d035a011435080b901e205b40accb2f0142020c0ac416d855205247958f3d1e3a0a2c49540f1a4b221b205cc25900b634e41268031008e003c3508f7b01e202e415481491e763d047958f1d051605b2078c2590a2a07ac15480f100e602820f5cc8119061ae20e9c2590482003c023803100b609340d68a1f01ba17cc774804b00e106b64c281ad017e04740e98eff24b2287a0e9c0bf130a19e43508145021106b60d681eb03a507e667a82a083d719e40a282d5035a261435084630211074e4c286790d423bfc3d980610d66135450f829701420dc406e8aa70552496479591731e86186c45c8269184219d417041ad930a19e43508f41035a3bfc15486b3014106b685086a105aa0514632415f8d061c8a0a2c52d014103c64598ecf20da4154645894b144e0a9407d871c80b7016c00b80eb8062332c1c54067a2b60dfa02dc0311a3500fe0e9892b1e7900c6023800f04b21a8435a86b706d20f9402d80311ca6095c05083890582053431580bf007e012c23a82a9049d00fe05a80708063016c1b3835d096a0da453886b5008e003c12c86a1002e009c01f807101ba18c44df814517fa22cc01880e9159a24ca02dc24d008e1adc1f280a106ce0d7425a800f04b2094402d85bb00cd028622b804b1b9d019e35a8d3906ce0da453886a10552028418e8067071203a479e892b0c622fa2033c36707ca1a8406e838105a603c42658a411e7a3d141878efa80b7096435a8d3904a20d9c1ae84b506d229c41f286b7008e003c350805b01ba019c0258dcf0552028492c80bf03f2290479e4067870203741b3836914e21adc35a86a108ae0aa4050806724b225fc880826100c228f2033c36700ce0c6408e86c314cd019e0d686c314f5016e3cc82590d6a34e41b3835d096a0da453886b7008e003c350805b08ae0aa465d80a100cd03a608e81ac80cf115c228856900c204ec23e81eb05d9016e12c86b51a720d9c1ae84b506d229c41f286b7008e003c350804b0ad2373c15480a112563cf47ac84630359011e007804701d233e41c4886d1876016c1c586ab06d2172c0758279101e394c1ad879880b733e41c48e671876287c43680e9008e003c12c86a10f3e1aac1b4835d06ce172c075827919ea144c40780671ca60d6c2b48e691a72016c1838be6828f0474231815e825715dc25b8bbc80b71a84138805b14ee0c6453140e9808e003c10a80e902560bc409288e9063633e40a3416f91660c4a0a3c04701d204ac092852d0712051c0b742c38a1a38ac75284ae832b2d7c1aa40f3882e311204fc0f30585027604e8195013d03ce4e88129220e123c07942c3864e04a2021c0430aea315c161404380862de4161857503f6003c19c84d908c60c6400f902105aa0b8c3638f3100c2087c45887b70dba377a19cc00f234a010c5bc82c30aea07ec2318319003e408436382d5164e255c16c8f310671010e5e9804285c71b1c171433995d6018219bcbd30e7d0cbe579821a86571494667839f1b8a45cc9094327891e397a191c0570df90c76516831914610c56560846311610c4e41b831910890b8616b8314845b0ee4116852300a603aa15ec6cb04350ade35089710d8e25ca075c0eb08ad0ad620a8706819f1cd4067427d894209f2159c6650569054e3358152851b053c06083330d4200ba0abc23502ae03120eec48f199e48b47a48861224a13320d8c5b72285032e43d86a115650106112856f05b209ac6a1897d033a1d1c3a08041032e18fc300889f051a17842f28757019606c421a82b708c207748f5428385b208946a187470e8218fc300880d0d7e09ba122c6c71609086e06f86a116650836248851f095a110438541d39296289c07f8a46835b007c8404123824628c20cfc2ff05fa007c16b896a82e3007c18c416f99ea33e49184167907e1a844ac41618a4e1fc20aec3d51361))))) (q (q (q (ReplayFast.packedGroup 6 0x211a03dc82f00022f4c452407580021b1c03a4079863201ac000407780021b1c366892880eb1b3c47c406b8d8e241a033c8b112161f72000c6a10112208448c809112062f4c49180931086000445e808300ee01d403c87ed0e2e065c31f85e3051d000604488210126210c48c806b0122240c331800100ee01ec03a80790a4a003c4698865112a49ac3af81970c0a18fc033829118f21792049c0911206198c000806b00ee01ec1b3816b11be024c36980ad0a12141c45e84890a62149400788cd09160772049c09112062f4c491891900f601e43e280928123000448c806b0fba1f1c3e286e30122210c1b380af015a225445e86a5056502460488082815f0d9c03b807906960dc41c140ad81122084035807700f601d434b86d30fda1f5c43288df0cce05aa049c975125d024603a80790fd5022616a806a8107003c432406b8d4201aa000c00f000101ae49786cb11e9019e1d2807b00ea01e444f89031f620ee4454405b801e016c3458f0d06322d8c1b484670d1621ec36780df053a271202dc6cf03560924233868b001e032c5b1821b031a2712028c467003e1a64521863319b5013618c803880630a340a7802f06ba0e2c0188bd3236e18bc00e81ff24b2327c1318265049a16ec8f886188063053c146802f06ba3dec16a86310c5e1acc026803122e62f8a026c6310d6618bc16a835d07060dec387832b0c0e34dc023c013209500be8db802f17a6011c0118013254e08fc81d4047829e00bc0268bd3236e011c81d804900a2181c304804904a61a1409e823f08462b642c0903301862c242618c431876197a028cf0f0faa08fa023c62f005e1824023404d805e098c1e98251008f08bc318402fa36e00bc132912304c6092c02380130eea18a411f4047805e098c89191110642092c13291b7008e18a424d8154808f00bc891814f051a0a5400d826324de444419086151c4e11c4265402f829e00bc57d8c88805f053c017825c808b1c9c395403f8a2a0222012c32f019500260048ccf026e000c73f8f37197a338c9054009891e33dc1b3852d22ca011408f804d07ce123c1b38045023e043c001800909a600b467b802503963abc1e58752804b123c1b38045023e043c001800909a600b467b80250e0a083404d803e804b123c1b38045023e043c001800909a600b467b804700a23b140124051891e0d9c022811f021e000c00484d3005a33dc0239109004b339c0d98752801301442478cf7021e04dc1b38045023e4594296800301221cb40128009039220548c58f74804b123c67b9165021e00941c889cd0ca207240ca84cb0a8e39fa028c0471e6d013667c807101b2073a023d1650006123c287864b193646140e484cd0ed2001a022c51705aa39fc6ba810f0bd645ec3cb403fa3ca0a82004c02d11924982001c009000602b409b803f0d0e007c2478665008a011c026839d08061e3c79b805a809b007c68e8c430529011e0228009003e003c1b580471a3a496414a40478012000c056803f0d0e123c33287db080638940018367091e10746b686b3009901160018233008a0d9c349848f007e19940228c670d0e000c0568137078a011c20e809300ce3292023c48f007e19940228c67015a0f14004852d00a2011c1774051891e00fc332804518ce02b41e28aa8809b347406d829a808b011432986871936489468740458d52123c1ec83db085a0024022807303b60762022c00f091e000c3548ba1015a0f1464d86a3225201142a7848f00061aa45d08653007e1a1c86082270605011624780030d522e843538009199e0db405582bb10e10026056803f24aa4934237800907b2011435386a30a9e2cec84a891106d9011692a848f0cca16d47c74009a49a49542378665059a0f7c3548cfa8007000c0228141007e1a1c1b3848f0cca2aa421686b30d520a7c14c806b192a31ca001c003008a495405683670ea6485c4f68391195200b435980508007011492a8141007e1a1c24785f118161d543b883bb0766000c004832c808b40ec1b380450d2602b409b836700990116022848f015e10743548082815f02b409b803f06ce02e4026c6a5009a02ba05cc6870cca0c143ed40af86ce1a9c0fc81d881070114056803f0d0e0d9c24786650fb60c1420e80af0d661e3c04140af808a0d9c247841d07da1acc0fc4045815a04dc01f8687003e123c33280450d4e17ac3ed80af04ba085c05c8bfd0b060e5427a40b9815a01142f8848f007e1a9c3328c67212a04dc2f58e7e815f19942478687007e02b402286a70be21acc3c78bcd085901161b390af015e0d9c0fc811300070d9c14f80ad007e1a1c24784cf116a0e44298846f220e0f1402286a31936000c14c82bb06da153a022c48f0cca011461640af86ce0a7c056803f0d0e007c2478665028602bc02a81f9052a0e541e2802d192a204c00780aa809b01345fe40afa2260d9c857814305dd02b61b385ef021a08d414f80ad0286048423a40ad807e043443987da8157011409240838b060e74163408185f222e202dcbfd09e901362f581f9007900fe68e82e905ce00fc0268367091e17c404c8d8300a60a82026c01900260d9c2478e2b0d6614b40df83931552140421c403f85d60ba416f803f005a0134667818103ee2742026c65706ce1a4c173804d24a21e5c22e814d0c9205fa026c03f05d2) (ReplayFast.packedGroup 6 0x20e5828a05171e2d9c19a84ef0f79018e00783190381003635080630aae0b54006406586e20ca2006c6a100c60032018c05702c10036007800d06ce155c35e8cfd00620102006c08317b229540078aab00ca007c5b1800d165a2f4c5e3828317a9020e03286c90125019605b86a1010601945ec82491789019604180650d4202340318bc70d422bd416b89f51702040c8db8a55044a0bf43a387490b5a1a7405680e987623a1c23d408d80c6020c03286a1178e46dc04686a114aa089457a82d717aa315c020828d033a1cd41d58b56811b1a842ab40838d42018c5e98bd880cb003c3508aab00c71b1c006405780ca018c02b86630cc21994356862d011a020c02587290a222ff46bb83ef1b1d0236032805707f630ec67c81691919020e041806500ae05a4643817b1875020e03280570d5e198433280e918ca0a8c041406580c6015c33186450c8219843338d9f1a5e49b46cd8bfd0c3616fc2e080ed04b235946778d450b1209d2031c6b100ca03a467e806501d2007c02b86410d621984332864700de018c13b838318764a3c3b481790999018e03280e900ae01bc00f928f00ca03a402b86b1070630ec3b48cf902f21cac6cb8c91195e11c403184bb1ae501966a5808d01da019469d40ed80ae198c332928a811b34f41fa8d4480cb10046a24057a4da098c132805700ca007c6a584630cc2182c2fb8d4e80cb082c02b86b11a41015e076805701de01942dd8d8f1b4a02342e48cf0811b188415586630cca0ffc6b483c10c0610bc0468c7080cb015c03240ef80ae3122076cd3500af015c618840b1a55015e07880570c3618946c985bb07f235ba02bc0f10cc6199407683f9081635bc6b087290b760f0430180571b2610bc63480ef19d503c63318665187e189407683f1186e30e41e086030e5216ec2178c2300ae313461580ef85560232076c40507fa30fa075c30f20bd03a6333828d0cc6198408e804081cf19cc1b9915e81c72cdc1128a8e81133a9c04483c31d7101e634c87e30e861b34345807911c9037e7fc812681bb1d0c297875b06d205d40fb8ca7089501463638b20807f1a2c01f8e7f007e2d8c3668467003e1b1c02880dd19620b540d28e7b1f9d037601f86cd08ce007c06e4051807e1b34233801f00a203764a980430d31014636386cd007e26d402884f305aa077c5cc405188ce007c36386cd007e26d434c800f11ca037c5cc8ccf1e920b54055403f80a2037401f8cb9241634741be81fd0186151c0cd403f8d8e2d8c01f805101ba038c16a8fb50126039c412891f10921b6c45740e78c621acc26a856106fa1b42071c2d50b3e3fdc72c89a903fa1c0c3b481c50705037636391b70d161b3c530805b17a620aa028c6cf08ce007c3638051175219b42ba869880a346dc00f846701ba1b1c02186990cda293c028800f15490146112805081bb2f4c3638baf0cda037434c89a718ae2ca206fc0ff0c6900fe363803f001e2a4201fc6c70d9e086c3668b4b17a62ce406f803f164e139c26c82b718ae2c8201fc6cf04361b345a580e31472119c00f873505aa00fc28c867c81c7000c8e58b2109e60ada06fc467003e1b1c34c80510cd6087c81d8b4081bb19b4273869881b7036c12140018002116a06dc00103ad004600080108107020c6a240d988e61542067cb6d147a09ac58d40c1801e00c205fca1b003902e675b87690e0502de364800c815f0b5c37c40ad8e6a2d5a006c00d0d422f72049c00d22d22f72006c00d001e2ab2006c0ad015e295c04989f7001a2f24124805b044a119c05b82ff0e8e16b44588bd6816f03ec081899918ae2e0a049c093015e295c16a805a815f1b348db8bda815b007c19a8af6814f03fc1014093979200365e9800c81230a1c1458ffa81133a9c70582892011020e0b48c808103003c001800a807700ec0d7407b97aa283c5a291a9176901e62c5808080eb2e345e38ab911062c0a020d27f0033003c02080ed05aa01ec0ae8079129604ec00c8fe5025210840a480b5016e029420a80171e5a3c7c13d82851e4d006603a800f01da0b5403d8525003201e409d815d12f201044d889a5014e15bc7e68e9924be115203cc0ed00f6265c16a893d008201e404185eb244d0066215802b0052006424985ae8107149433282b311a646c415b818f03c21ecc6a8407980f201d44d2407980f6265c4c3848705aa003c7f280ed12f224f42aa8167076211ec03c8791056e1b7407785b323fe25aa03dc00f207a26cc5e9807b236e029a03dd03d13662f4c4d2851d001e059c16a893d01da25e44d88b53130e1244102888508d60b0c098407981de3d2a020c041236e489a020c9b100ea269410f800f02ce252c81e89b300f20adc0b282d90082067c37c8747032e18fc39a889f0fb210d44bc404180f20adc4a58075134a15544d8800f02ce20140204079a07a26cc0078075136226942b7821f00f203e416a8fe5100625e409d84551f9a2cbc0ae4079801e059c81e89b300ea2d8c4b582d7027a033c4a589a513621be41d28781075625e203bc3650401010600080ef008101d65e9922680d703e41154067952a274c0438a268003000403d806b0002118c03a80670d8e247203ac07b000201e410f80010d8e475403b807510d101de00086c700f6241a03ac21f23aa00043638077044a00c403a88092396)) (q (ReplayFast.packedGroup 6 0xc6401f87e3004203e42e3821f00b600542f8803c80430c64233803f0fc61ebc01083a5118200a2010c02b00423604014856f0632016c00180250d9a1cd459140258caa120c06982f3063200fc3f187430fc2016c336853f05ea1b3c05f802480570c64233803f0fc61ebc45880298d8e2d1a00ac31900b600fc3f1874301a6005407c8af30042000c02184670311008618c803f0fc61e24006829300a1005602d85f10b0a00ac0138015005200b41e3802119ea01c422880b505024622010c02d063200ac014805b0b0a00541e385d505d600a400a8021004e04fc3d2858301de0f840de402d80560084013852b014100ae034800d063200fc3f385ff0fc61ebc233805b0b0a01241d2804b118246b4016802b078e000c021840f01a60c6402d805d236e0e5a02ec24b05d2087c01f87e30eb61f84115805d043a15ac32680c713de063c032877880bb0f3413382730fca063c4f783d10eee281a016c31908ce00fc3f187af11821e24006829300b627942f8852b0e9e33240164049863200fc3f18789001a0a4c06987430f5e119c02d85f100ba087c02482271162350c07a8b1c80bb016c07b809b034e0c64185803f0fc61d0c0698cf5012a084c1628209013a010c02e82fb05b6026202ec2c50616422c7e580e100b90276109825502c50266845805d80ba0e9c1d780db054e41aa04ac05b012a026c04c809c81ef016c2f88d5081eb14ac2278bb281db016c05f8e34807b0d9c2d9803c81a7003c18c803f0fce119c02d868b11ae0d9c2f8800f0c5617d48dd8ac080b71b1c02d8319007e1f8c233801f001e034c71f8ac081a729d402dc6c701a6016c4a140d381a60c64233803f0fc61ebc458821f0e6a0b5403040d381a60c32073c4810019034e18c8467003e00fc3f18e3f093903466d0800c818f19b41364097926a0c52046c00f157501d60fd809708ce007c0f88075001e023203ac09702821a1c0f88003091e43143fb85bd00ea401c3b88060812f07ec0f882490071022e12381e31f4a040c06983d6800b001435383690532477412e40058d4e0da404582590ef60e0c78d8007000a1caa045c295003e1a8c00686a505aa0da41c5838301161c9c04b809b1afa153c15a40199aba09ba005c10f0212006459b8c0d1406002c5c68103018e00340c7848701a203d43608bf281a33034063800d00162e34501882b02120bcc00c8b37003e01e40888b030d6e0dcc80885311f89031e415851d018e0e645d640c7821220ac17980c7230e01e2063c10900162e344158019166e0b647ff91871349002e063800b0019031e08482f301a201e400c8b371406010407d8af30e921a5c3a0879b105630340c789951dd61b048a48bac8017042417980d100f2006459b8a03008203ec57987410e9a20ac16c8c0d120a1a8c0638bad01ce002c58140758d46147c0764019803220ac08680ff0082003c55c80f7140603ec53286a506ba4a1460480dd16ca021c5b18b030f0a1d2434b81bb03ce1d043a682d7181a19d4146838706e20c5c0ad8c5500e903de16a882a81a3315c4154019905603f462b80fd181a447c28e80d10922043c39a86ef14ca280c5b28087021e003c00c8ab901ee32ea07ecc0d021e280c5c6810d0d922994604873516ca021c68a8041021e280c07e851d07322eb442887910daa06ec0dc81e7030e15947c185310f722c0a088c28d19fa269207bc10f01ed024e2f48092821f0b547c340198252280c606801900f203e455c810f16060b5c66887410e9a20445d684e50266039c6638173166e0dc40f38d06821f04a435189050b42002a086cc0d0d9246dc6044109801e2ae207fc35d19fa20aa07bca0301f2040c5978b8c81eb040c4ca40bf8be2149c062406b9a862bcc10f806a80af015c05f40f180ae0c8a077c05701ed03b602b819881bb015c6e540d180ae3a6a062c057223502de02b88d2815b015c64a40a780ae0842049c0570d71020e56482d9169901e608e828d008101de6108b4d1592303453d8c1f0ade2bcc3a3819705b2089403b9102809b020c71a8c57009a034402c404d81061a2c73f80631322015c02c8063014e118c6a6804d0476024c007859500f2333c1cf9233098a0fca03cc05700b20134292859711a6003c03184630106087c021866900f1029e0418e3500ae1494026805902260edc2cb823511a63dc40c88d888127020c0e14059809a0314291804d00b2020c031800f018a118c34586c70d9a235c73f8e851e06244c2778b4b0d3203743f14059809a0164231808300c6003c34583a10a95023634589f903622242041cbd30099018e0268bd3001e1b1c1df404d801e0c6403180830ba601344c086c7160a269c5c7866f014e1f8c2318698809b020c18c804d09f648e2026c04d0632003c04185d300c61b1c58289a705ae19bc23186990fc61f843a1874d19a21e1407c8a05199e259c7998bae8107020c798804c810747d40468063009a024c27186c7001e0234030813d043e018c18c8083212a2eba049c0611f8e0c6404983350d8e281453391d916cd024e18c8244811b0c64345882b0d8e02342318319201a015c60381f7102a0d9c2f5816b1aaa0d8c76b800d1a1a1c9c05c841516ce104c6c2408d80ae0d9c03183190d8e2c146038335201a17ac0b5800d0e6a01845b390eb043e104c0418d410565) (q (ReplayFast.packedGroup 6 0x4ce0028af30249047675c8ecb0c4e02d402d91970375019e45c80671d72189c7654113820e46640924077801601dc46b8025046e0a0c09240b9810e0182037c04b0d92019200cc00f11ad001608982d5001e00140fd86a105950016350806f02260b5400782cb239603dc05c8019013a009446b800517a6002c76f8a1f0ade0dc40b785311f5e442c1a3863f0c6e1fcc362401985aa003c03780b902260b2c8e581330206012416c810717a6002c76f83ad044a0dc400c802481ef014408180428173003c08982d51a2a0b2a037c1131d0a003c08982d5059633f41ae8a1f1dbe02e48c1862d00de0f4c64f40b985aa003c08982cb239604cc15c8bd30016089476f8cfd115a03dc07c80b9027e028c1e0811d06123a5406489be832b35746da41938a6206463fd8024831b05847e2411398ae044c0c4c6a10307030402041138a4a15a416a800f03f61a8408980410d92014407d80428303089411b417f8aa205f60ae80e68287050c069417b838e02520bcc0b10b9e002a0b9c78300d214cc0354171955e2f4c1d5800a82df052c72c839f00ce159c0fd8dfb027505b627e854e82d713f4215416989fa069a006c4b30019059e258800c82cb12b400641638a8a00320b0c5430019057628f800c82b714740064159892e0032055c6a30019015602a80aa82af1a0c5bb402fa3ea00bc020414d955e0b5c17e822517a6002a048c14d01223ab41428eba8123024421e415580c6026c1b9805680b30b6416b8058829b3fec74b8287201505267ae911d0b1e1e4431d8fa2828f25fc0f741458d960512045c261022d00ce298888500650016002808a828b00145c4400b800a002a03bc00500ed020e0028082828700147e840e3800a038a067c005019d019e0028066827f00141884041800a0102095c0050255048e0028122827700140a44133800a091a058c005016104c6002843e824f001420640b3800a02ca085c005021504960028192824300143ca411f800a23ba082c005020904760028182806700140194115800a42f2089c00509d9044600285f6821f0014921410d800a3e72084c00521e903fe00288aa81fb001443340f7800a22fa07ac005124103be002892c81db00145dc40e1800a2bba06dc0051649034e0028ba6818f00145a840c5800a2b7a05dc00516e102d60028a12814300144e3409d800a2a3a04dc00515cd02660028a46812f001453b4095800a29ea046c005108902060028afc80f700146104075800a2dd2038c005169901ae0028bbc80d300145fc4065800a2c62031c005173501860028b1a80bb001451b405b800a2d2202cc00515a5015e0028b1e80a30014564404d800a28c2025c0051629012600289de8087001450b403f800a293201ec005144d00e600289da804b00140128c1f0d9246dc60d402da2963342015c78501f6452a012c0250e6a1cfa012c025005600e40068115000a00945a28a73001e2b0419b800b044a00ac0168d430e921a743a385ad17260f5c39f80e90e6a2db201cc005001e2b045398337001608940128b45005a350c3a486970e821e6c01589c5141e307c27e818f0c861b0403d85051dd608c2016c337001e271439f85b100f100ae16a89c4804b003c0028025141e015c39f4025800a00945f88b63162229cc01585a30e7e001460f867515820d74352861717a6345406e800b00f201045b68225188a03ec04387470e923b040d481970d2e061c13381f303760d5c06a8371242a0b84535873c805700140128bf116c62c44560835d0d4a29cc058873f17a6345406e800b00f201045b68225188a03ec04387470e923b040d485ad0d3a061c1338c5101d20d5c8638b92804b00143658c1e8043001439f8b53122a3cc41b0401b800a258200ac49100190016002802116c60132002c015000a13dc01c4015804a0084007801505aa0e7c62b802d0056010c08a8d470aa602ec00d402b8042176c015402d83be0082012c04d004300840ab80248043009427b86c708c600f4016802517a6008400a86cd16c6016458b8913043e413436e87e909de1a6201ec6cd004a00f402c821f005a2f4c010801512262c5c53c858b16963f043a086dd0c021fa42318c1d0d3209bc27983711dbe26d201ec02d004a2f4c0108015007e1f8c3a186cd16960b648d38a1514f21d6c60e826f06e2259a016c02517a63942012c00524e2009416a84ef00420054016846309bd00b600290028057001439a900c8043003c34588d7000a0082014c527016d00963458005105500865e986c70119005600f8062800b05c4010801500b616140128061000a0c62012c21f001e118c18c803f0fc61ebc3a18096800b001433c91f50101008618c8025004200fc3f187af08ce005434580290b26087c6de80608053008400a849e804b3944010d1b700b5005639a80150d4a03b200ac0150a42016c2f886a3018900560698319007e1f8c3ce875b0e861f84185842f00b60034010806b002a031c244856f0ae21b1c508818f22921f943bc85090a7207941578377083610a43b3401581a60c6401f87e30e8600843ad805b00d6003400a8003004a1b1c4f940258632034c01f87e30eb6063c3bc83712416016a00ac319007e1f8c3a180d300422bcc07c875b00b601ac00a8789001a0a4c2c288db01f61b1c4c48b7f028201d40be402181a6) (ReplayFast.packedGroup 6 0x9e001848f0d661adc29684ab004e011c0d181510cb619342be857900a604046399025013d014e00181c91eea0e4a023c02701ca12ac35b86b30006014c23f865b24e6230a013c873004e04dc2928e7e804f12ac68f4023804e48ac1074017999e39fa001d1690006005c926814124aa11bc01187371e1e04b477a4023802e493492a846f133a1dfc0b6815c802f01040608046802743fc10c827e8007003c09b8013004e005c24780550d52000c295852d014a1a1c05380ad02ba149435b88fb02d2008a009c0550006004c29286a90d0e123c02e813d01e20e4c039405d80ba01542968687091e2d8c28587aa80fb0eac08b405d80aa14ac001852d00ba37ec4364023801626e4786807f0045017602a852d0a4a3c3402a852500fa002c02e807f844a27e203ec0031371017602a852b0006057435b802380463e0400f805d1d25008e00f818f1f4d004e02a852b02ba14b435b800300fe008c009807d019a08fc09b808d0ff203fc08787010dd1015609b805505aa01548b280738082030473f4055944a01cc02a877e80e7000c05c801f0efe49541d2839100e609548434073801601cc3fc810f156203f205cc071144a1dfc4bb8054816749ac01240498092040c02b40ab817602d408f8331012d025620980ce811347d4020407180ce110a037c48f1c56166a033c2d50561017e24284a4808f45a401fc0011cfd00c609f813a805b3cc4000402b9a2a000200cc59d0001004662b8000801b04ac077809500e2018c16e8485000a003c02884d709463a3c3c38791044a088c11086010f2614fc36e84bf097a334409a83d1079e03ac008826f0a790006002800f0d4201041468001000e019c02f8025011e02f400c8371011202ac0ad800d1a0e079c01580b3030e00b4037402b80ee02e401581ef030e059a006c6a100820004003806700be023c05e801906e20224055815b004a0a3400280470e821d2430086970d3a00c40aa885b007e0564073913900190226012828d0ec6030405480a30112044430580b91da102ae00c8371017a1a84047802500ce017c0038041051a001405580470e921a5c164916f00ba06ea055c371000a341c0f380bf00df02ac03740bf86e20014668802b0e8e1d240c3863f0d2e2cac0dd826701722f4c005856f221632dc35f807481572f4c00580c502460eac65a4019817a1a84047802500ce017c003800100820a3400280ab16c6006405f86a1011e019c02f800f000e000400287490d2e062405c906f016500661468005017e1b7400c8075018a04c416b867517a6002c1cf856f0992031a00cc7470c7e104c0618bd30032002a061c7490d2e001405c81bb03ce159a05fc78505fe019409186c917a6012a055c0bd0d42019c02f8041051a02ac06080be815702f4047806700be003c00386a1000200140ad80ab00ba02cc1f5812f197502ce0ad80d1027637ec2b240ab81560094020828d15e60b644ca82390e82061c059826b0c020344006809902b23ffc167803e817f04cc3a0860106b2049205ec6a100ce0004007816e811f000472c408984a62d8c0028237026604943a0826b0c0208e43f28371030e063c689800c80ef013404380c480cf000443040618756357a02fc6a10312041a003c0070d420b548db8106800f001c000839e80631494000800501a2061c5e581b4800f003c350814b05aa010414680050252001c02f8af319a2018401885b3018901860028061190602fa02fc00f02961d2434b87410c020d9c8db8005026202fc01880ab00ce0492003c6a10082000416a800f02520d9c8db828d000a482c68e8c8303ce022402f8749000e1a5c0ad81b51a2e061c005800d090601da02fc00f029646dc02f4089801e052c8db874100bd001e2d591b70112002c0038076811346dc75a8da704ce009408890e680ef1d2434e847b1d09019e1ac885322dd00fe070803f00d636d406d4019918e177a003c4871d09000600786a100820a3400280c105aa0004293800724160e2426a838303ce00a43558cc90032019c0b082cf00ee01641168e851ffe006a033c0050225011e02c82fa800f003c350804101820004003804711ad001e05f8f9b000d011e00085270d420b5402080c1001e0a34002806701121a941ae837b1ef605d44bf80251f36002c02380c308de023c1d281811969023e05e83ec81130dc402c82fb0e8218040928237010b09bc012406786e200145b1806680031a8402080c1001e0a34002800103fa3dec68e838906ba0dc446b8067846e049411c826b0049000635080410182003c00088d6808f010414681ed008e023a000c6a100820a34060806705aa00140008d1d03ce157c7cd80070602017c3a48697026202140dd8106810b0214020828d01123cec21984371e72483479a40898082003c146812913a211ac5e6843080bf0014668813306f201ba000c6a1001e010414680c100ce0b5400280a3046e041c098808719763ae402f804701aa079c0f4876907163b441ae82ab0c3e04cc16880f50e8e1ce400086050fa610ea02fc2d5014608dc0838131010e3ae42988005011211cc23781630e2a062c7688ec700be0004765408985aa028c0028aa70112087c17f87490d2e02e40dd406785aa003c002920b071202a426a80a303ce02dc033811d027f041c05cc237010e04c202ec0b900b9)))) (q (q (ReplayFast.packedGroup 6 0x185c01f40298032185c6de4019803200b401e803b00b6017c0058057043e00dc00f8029008a1d1c3a488a10b5a1a740748735022d00de06f80410d6a00da020c05f001600b48db8057007a00942b780590c5601042fa80691032081c10d4041807a00ec007802d236e017c005805b00ae087c2b7862b0bea013417e86cb004d00de01e802d09a60304020838325221c9c3958703007600b48db805b001e017c1c5804f019238f409e80370c56348c4508af9011500f6016803b00be0304020800b00b6015c10f8b631a2a037c16b8055022e00f4450405f97a600b2026c0250e8e18fc2f0804d1371016e01680c10111015e007801913f100ee007802d236e03045e98041001600ec15c8099044a016c0028d151dbe015c1b882d91cba1d04300808480b7228401dc03b00be09dc02d405f805a03042d88040807700b4060804123ea2f4c02f803b0b62002c1d6800f005a46dc54c8469239e089448a802480bf00b48db801723ea003c00582b9013222b402b82251142001467e81fb1dbe397435b856306e21d040b0860106b100ee01680c1008247d45e9800b236e0eb402d800519fa07ec25386b71352158c3c383e9078214c40b0879b1fd6406c76d877d090e14140ea803a80b700b4060804117a6002c1d691f5001e2be400789f900a63c347ae8d08809b043413582bc805b00b473f40318c02063c059402d805a00c2025cd051e620102018c00f1cfe001c45c8e7f000a3a1405d8097009618ec0268041051a3ffc17d80ed0e821d2400b879b0d2e016c01886f3020e064c430404d9cfe012c31d8639117201340028e850176017c10f82fd0e921a741d484a480bf163405885730049012e0268e7f0096087c0008097117202ec74282d5030a02d405580870752221c774827d02223b72025c8b900be0b6416b805b16c6012a02fc0bb1d0a22e473f800500f60bf43a0879b00be03b400b803100b6121c8df86bb0321017e24286730a7d00c60ad81611f8a21841f48030809b39fc0028e850176002c0828049001e22e4090806d1eba303a024c0071cfd00ae081805e8053350c02482fe804706840b2401d80ce007200bc4430056018c00b85e90051005e015806317a6002c5b1802305e6000c1ae8005002e013406291e1018e01d40a682d7090e19d43a0853f0ade0092026cbd300160bcc00180710142026402684870762131c67e807880e300140058003044a01c416b809b07620522038c00b044a0014001806d05fa22b409387490d2e215c0dd406380562d8c011800301be0b5c0318bd30016045c45082f300a600f6179803d00db0ec417e8f5d0e921a740744063805601561ae86a519ae024a022c2f3007b0514013402b805639fa01cc3a9083d009e07b80628047003c3528003007a27ec15c835d11ae27e400280dd002e2abc0b8911d0f1a18147d884130049005e0ad81611f8a0002004c04100120a3400789b9001601c401280df00fe31f43db86dd188a01440ca809c801301f40054003826e005c00580090bae123c00183a5075639842168cd70175000e09b8023002e002c001848f004e048c0328055008a031401c802500ee15bc7e6841108261b2c0be81610101015609b80270006005c00580090bae1cd40254027826e00940118137002e002c00485d700aa025c03680c10082335c013406d826e008c00b800b0012175c39a809680ab003c09b8017001600242eb80551a6603e405787351171015609b80170016003c00485d700aa22e416b82e51cfd0156022800f002e123c66b86d7004f005c09b800902f2009c0ab800f00461dfc51286d902ee0992022c017026e00240bc80030a5a45940af8026804704dc8db806c801304dc00491b71cfe0024003d1cb000d0026004800118ae002609b8073002e003c83b80090016000c011804500aa302a022c00320ee0024007807300464a9c00b813d004e1acc35b80a90c564a440224023a2ca005c09e880306ba1b640138aa902ba008c24d4073826e060c83b4009801204dc036c0111cfd002609b8073001e005c0058c5700a609940399165026e46dc538800918ae003c00b800b010601b44fc811713723c341d580870ed63a7488283c507de099c1c88090810704dc00b800b0006302c40180559a660e9407c805480e7000409b800f002e46dc03c80090016000c0398735026e045a039c47701020eac23b80cb01e62062037c9b9022e014c78683ab047901568db8f31137227e40298d2500b23dca004c137002e002c004852b001e015403c8c0b144a0e9407c8c57021627e473f80530d9617a405b859101063dca02ac05518ae003c09b80170016014c809406193f2016441a405d8246002c0bd822501c60dcc02840558012003c809808f026e005c005805393f239fc1128047a36e26e2004c00f00a60154004805d008d015609b801700160104146800300aa01c416a89b913f2009402c910280ab04dc020828d002e002c02e8f0d00aa03ec4fc405d802e297202ac9b913f2018408b4053826e005c005916500a62674554877f0236046435986b700aa029478689b913f2045c1d5876a80ab459415092910e11014e00783a5026e459400b800b18ae3c3402389b913f2045c112823c808f04dc158402780de005e09b802717a6005a013cbd3026e011c0208027067d011e0a7800120ed) (ReplayFast.packedGroup 4 0x417494882ac800b011c5e9800d0c12005c00c8607004a003c00091b70016000c01a80052306197403c830700c2017485340058002028c31888b3019204f46918005002a001a00cc001000600748fa8d0d01ae0c1c8d783dc802f46dc00786d90ea609ec459886f19320074686400d801a2f4c00c400d802e003c00c800d00370074017400d801e02c400b8001001a002c0018153004a014c00d85fd001602c40bc82288037005c034801b0032005c08b800b236e003c0bc847700dd006e39a80199cfe005e0088000801b00040018142800f05740114005804a0004001816b02e6097c864809520cd0006007800111aa0062000c00109ba0062000c007001a006436481090052185c7428107024a08dc1ae800500ea05d4005822500420002002c0190c2e3a143648007001a049400b806b090a08dc0148107000a045423c84a31fa600e2006c0190d9200b401482f30c2e39fc083802703f6001c11b800d00621c4437989a900e9003600c86171cfe006c3648007005a07ec00f80650052041c1a0815b007e01ac346800c80370064364802d00520bcc30b8037007639fc0838027046e469c3a486970d3a00f409886f3007e006c1d4802a807f056c0c6403d8a4e012c0358fc50a6240ac0b0403b8032185c74240378032185c024402d8032)) (q (ReplayFast.packedGroup 2 0x45c2b78001000611dc065806901a6226c112851b010e00547e6841102fd001e01281170756005c3658051000e010a00bc0cb1136001e112841f10ea31f2002c62f001a00945e98047000246dc00780030c0e182400b8019000a0d74019800701460e0c3788b5f01b2051c77780ff05ee42e2003c0010006) (q (ReplayFast.packedGroup 1 0x3c00d800d000a1a1400f8047236e40ec4e78013000604e2002cbd3236e001400191f50011000e012800f17a6002c023800d000e0ff431785f50c0e) (ReplayFast.packedGroup 0 0xd4200040088e7f0e6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34263 : (runProg 6 (evenMask 217) (s34263,get4 s34263 0) p34263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h36 h64 h79 h84 h88 h92 h96 h104 h108 h116 h117 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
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
  have good : Claims4 f s34263 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4028,(R Z7508 u108 108),(R u1 Z4 1)⟩,⟨Z811,Z5044,Z811,Z811⟩,⟨(R u36 Z1832 36),(R Z5856 u127 127),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2848,Z6815,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4380,(R (R Z7739 u92 92) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u117 117),Z5317,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2054,(R Z6130 u92 92),Z2054,Z2054⟩,⟨(R u121 Z3048 121),Z6926,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z458,Z4684,Z458,Z458⟩,⟨Z1322,Z5496,Z1322,Z1322⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨Z3424,(R Z7058 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4862,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u96 Z1635 96),Z5766,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2548 121),(R Z6660 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z7262,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4115,(R (R Z7557 u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z869,Z5202,Z869,Z869⟩,⟨Z1898,(R Z5872 u127 127),Z1898,Z1898⟩,⟨Z2888,(R (R Z6844 u92 92) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z296,(R Z4539 u117 117),(R (R (R Z7764 u92 92) u108 108) u116 116),Z296⟩,⟨(R Z1128 u88 88),(R Z5381 u127 127),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6192 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R Z6957 u116 116),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z485,Z4721,Z485,Z485⟩,⟨Z1384,(R Z5550 u127 127),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z6492,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,(R Z7091 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z646 u79 79),(R Z4888 u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1704 65),Z5796,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),(R Z6700 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3738,(R Z7303 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4244,(R (R Z7628 u108 108) u116 116),(R u1 Z44 1)⟩,⟨Z917,Z5268,Z917,Z917⟩,⟨Z1956,(R Z6012 u104 104),Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R Z6869 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4588 u127 127),(R (R Z7828 u108 108) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z5413 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,(R Z6256 u92 92),Z2228,Z2228⟩,⟨(R u64 Z3221 64),(R Z6989 u88 88),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z529,Z4768,Z529,Z529⟩,⟨Z1447,(R Z5580 u127 127),Z1447,Z1447⟩,⟨Z2426,(R Z6548 u92 92),Z2426,Z2426⟩,⟨Z3563,(R (R Z7135 u92 92) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z683,Z4928,Z683,Z683⟩,⟨(R Z1759 u100 100),Z5821,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2661 u116 116),(R Z6746 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,(R Z7341 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4303,Z7675,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5297 u127 127),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5463 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,(R Z6360 u88 88),Z2249,Z2249⟩,⟨Z3351,(R Z7018 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z556,Z4804,Z556,Z556⟩,⟨(R u126 Z1535 126),(R Z5737 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6610 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3595,(R Z7192 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R Z4978 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1815 u100 100),(R Z5839 u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6771,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3858,(R (R Z7439 u88 88) u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4047 u127 127),(R (R Z7512 u88 88) u92 92),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z5048,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1836 36),Z5860,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2858,Z6822,Z2858,Z2858⟩⟩,⟨⟨Z268,Z4396,(R (R Z7743 u92 92) u104 104),Z268⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6144,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u127 127),Z6932,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z469,(R Z4696 u117 117),Z469,Z469⟩,⟨(R Z1340 u92 92),Z5500,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6444 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3433,Z7067,Z3433,Z3433⟩⟩,⟨⟨Z602,(R Z4867 u127 127),Z602,Z602⟩,⟨(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),Z5772,(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128)⟩,⟨Z2576,(R (R Z6674 u104 104) u108 108),Z2576,Z2576⟩,⟨Z3708,(R Z7270 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4192,Z7569,(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R Z5207 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1921 u117 117),Z5968,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6856,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4547,(R Z7798 u104 104),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R Z5393 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6208,Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z6973,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z489,(R Z4727 u127 127),Z489,Z489⟩,⟨(R Z1389 u92 92),(R Z5562 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2390 126),(R Z6512 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7114 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u79 79),Z4895,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u36 Z1723 36),(R Z5801 u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2623,Z6714,Z2623,Z2623⟩,⟨Z3763,Z7313,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u127 127),(R (R Z7641 u88 88) u116 116),(R u65 Z64 65)⟩,⟨Z943,(R Z5276 u127 127),Z943,Z943⟩,⟨(R Z1972 u104 104),(R Z6022 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2953 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4607 u117 117),(R Z7840 u116 116),(R u7 Z336 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5417 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2236 u108 108),Z6272,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6995 u92 92),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z543,Z4778,Z543,Z543⟩,⟨(R (R Z1470 u30 30) u61 61),Z5584,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2438,(R Z6560 u92 92),Z2438,Z2438⟩,⟨Z3569,(R Z7147 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z699,(R Z4936 u127 127),Z699,Z699⟩,⟨Z1763,(R Z5827 u127 127),Z1763,Z1763⟩,⟨Z2665,Z6752,Z2665,Z2665⟩,⟨Z3818,(R (R Z7357 u92 92) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R Z4311 u127 127),(R (R Z7690 u88 88) u92 92),Z141⟩,⟨Z1025,(R Z5303 u117 117),Z1025,Z1025⟩,⟨(R u71 Z2016 71),(R Z6082 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6905,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4659 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5472 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2253 36),Z6380,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3357,Z7026,Z3357,Z3357⟩⟩,⟨⟨Z562,Z4810,Z562,Z562⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5745,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z6622 u116 116),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3610,(R Z7204 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z759,Z5018,Z759,Z759⟩,⟨(R u36 Z1820 36),(R Z5843 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2812 126),(R Z6775 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3864,(R (R Z7451 u92 92) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R (R Z7520 u88 88) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z5053 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R Z5864 u117 117),Z1871,Z1871⟩,⟨(R (R Z2875 u117 117) u127 127),Z6826,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z287,Z4411,(R (R Z7750 u92 92) u108 108),Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5339 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R Z6154 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3088 64),Z6938,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z476,(R Z4708 u127 127),Z476,Z476⟩,⟨Z1349,(R Z5504 u117 117),Z1349,Z1349⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3451,Z7073,Z3451,Z3451⟩⟩,⟨⟨Z615,Z4874,Z615,Z615⟩,⟨(R u65 Z1689 65),Z5781,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6684 u104 104) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3715,(R (R Z7283 u104 104) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R (R Z7595 u92 92) u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z5220,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,(R Z5986 u88 88),Z1925,Z1925⟩,⟨(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128),Z6860,(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2930 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4560,(R (R Z7808 u104 104) u108 108),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5399 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u108 108),(R Z6220 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3206 126),(R Z6977 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,(R Z4732 u127 127),Z493,Z493⟩,⟨Z1393,Z5569,Z1393,Z1393⟩,⟨Z2401,(R (R Z6520 u88 88) u108 108),Z2401,Z2401⟩,⟨Z3530,(R Z7127 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z657,(R Z4899 u117 117),Z657,Z657⟩,⟨Z1729,Z5809,Z1729,Z1729⟩,⟨Z2634,(R Z6726 u104 104),Z2634,Z2634⟩,⟨Z3778,(R Z7333 u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,(R Z7646 u92 92),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z5287,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1976 u104 104),Z6036,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4620 u127 127),(R (R Z7849 u108 108) u116 116),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5428,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2240 u108 108),Z6284,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7000 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z548,Z4792,Z548,Z548⟩,⟨Z1487,Z5715,Z1487,Z1487⟩,⟨(R (R Z2452 u79 79) u127 127),Z6572,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3581,(R Z7156 u116 116),Z3581,Z3581⟩⟩,⟨⟨Z703,Z4949,Z703,Z703⟩,⟨(R u36 Z1773 36),(R Z5831 u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2672 36),(R Z6759 u104 104),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3830,Z7363,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4336,(R (R Z7707 u88 88) u104 104),(R Z189 u100 100)⟩,⟨Z1049,(R Z5307 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2022 71),(R Z6094 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),(R Z6915 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4664,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z5480 u127 127),Z1282,Z1282⟩,⟨(R u36 Z2257 36),(R Z6394 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3376,(R Z7031 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z566,Z4824,Z566,Z566⟩,⟨Z1553,Z5750,Z1553,Z1553⟩,⟨(R u57 Z2515 57),(R Z6636 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3656,(R Z7227 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u96 Z796 96),Z5027,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u36 Z1824 36),(R Z5848 u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2818 126),Z6803,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7482 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R Z7541 u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5193,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5868 u127 127),Z1893,Z1893⟩,⟨Z2884,(R (R Z6835 u88 88) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z292,(R Z4420 u127 127),(R (R Z7757 u92 92) u116 116),Z292⟩,⟨(R Z1124 u88 88),Z5375,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 Z2123 121),Z6176,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3095 u58 58),Z6953,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z481,(R Z4715 u117 117),Z481,Z481⟩,⟨Z1365,(R Z5508 u127 127),Z1365,Z1365⟩,⟨Z2346,(R Z6476 u104 104),Z2346,Z2346⟩,⟨Z3456,Z7083,Z3456,Z3456⟩⟩,⟨⟨Z631,(R Z4882 u127 127),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z5787 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),(R Z6692 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3722,Z7295,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R Z7608 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R Z5234 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6002,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z6865 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4575 u117 117),(R Z7815 u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5406,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z6240,Z2194,Z2194⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6982 u88 88) u92 92),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z515,Z4745,Z515,Z515⟩,⟨Z1410,(R Z5576 u127 127),Z1410,Z1410⟩,⟨Z2412,(R Z6532 u88 88),Z2412,Z2412⟩,⟨Z3545,(R Z7131 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4921,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,Z5814,Z1755,Z1755⟩,⟨Z2657,(R Z6738 u92 92),Z2657,Z2657⟩,⟨Z3784,Z7337,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4288,Z7659,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z5292,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),Z6052,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4636 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z5458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z6308 u88 88),Z2245,Z2245⟩,⟨Z3322,(R Z7011 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z552,Z4797,Z552,Z552⟩,⟨Z1498,Z5733,Z1498,Z1498⟩,⟨Z2463,(R Z6588 u108 108),Z2463,Z2463⟩,⟨Z3589,(R (R Z7168 u108 108) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),Z4963,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5835,Z1805,Z1805⟩,⟨(R u36 Z2680 36),Z6763,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3839,(R (R Z7393 u108 108) u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),(R (R (R Z7728 u88 88) u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R Z5311 u127 127),Z1070,Z1070⟩,⟨(R u36 Z2042 36),Z6116,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),(R Z6922 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4671 u127 127),Z440,Z440⟩,⟨(R (R Z1310 u30 30) u58 58),Z5488,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2261,(R Z6412 u92 92),Z2261,Z2261⟩,⟨Z3386,(R Z7048 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z577,Z4857,Z577,Z577⟩,⟨(R u96 Z1580 96),Z5755,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2535 121),(R Z6648 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z7246 u88 88) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u96 Z801 96),Z5036,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u36 Z1828 36),(R Z5852 u127 127),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2827,Z6811,Z2827,Z2827⟩,⟨Z4008,(R Z7502 u92 92),Z4008,Z4008⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,Z7509,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z5045,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1833 36),(R Z5857 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2849,Z6817,Z2849,Z2849⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4384,(R Z7740 u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5319,Z1076,Z1076⟩,⟨Z2083,(R Z6132 u92 92),Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z6928 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨(R Z1336 u92 92),Z5497,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6432 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4864 u117 117),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R Z5767 u127 127),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u92 92) 96) u128 128)⟩,⟨(R Z2556 u117 117),Z6664,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3679,Z7264,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R Z7561 u108 108),(R u65 Z29 65)⟩,⟨Z881,Z5203,Z881,Z881⟩,⟨Z1899,Z5954,Z1899,Z1899⟩,⟨(R u64 Z2896 64),(R (R Z6846 u92 92) u116 116),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z297,(R Z4540 u117 117),(R (R Z7765 u92 92) u108 108),Z297⟩,⟨Z1129,Z5388,Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6196 u92 92),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6958,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z486,Z4723,Z486,Z486⟩,⟨Z1385,Z5556,Z1385,Z1385⟩,⟨(R u126 Z2384 126),(R (R Z6496 u88 88) u92 92),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,(R Z7093 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z647 u79 79),Z4891,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1706,(R Z5798 u117 117),Z1706,Z1706⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,⟨Z3739,Z7308,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4247,(R (R Z7633 u88 88) u92 92),(R u1 Z45 1)⟩,⟨(R Z938 u20 20),Z5270,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,(R Z6014 u108 108),Z1957,Z1957⟩,⟨(R u121 Z2950 121),(R Z6870 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4595,(R (R Z7833 u104 104) u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),(R (R Z5414 u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨Z3231,(R (R Z6990 u88 88) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z535,Z4774,Z535,Z535⟩,⟨Z1461,(R Z5581 u117 117),Z1461,Z1461⟩,⟨Z2428,(R (R Z6552 u92 92) u104 104),Z2428,Z2428⟩,⟨Z3564,(R Z7136 u92 92),Z3564,Z3564⟩⟩,⟨⟨Z689,Z4931,Z689,Z689⟩,⟨(R Z1760 u100 100),(R Z5822 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2662 u116 116),Z6748,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,Z7342,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4304,(R (R Z7680 u104 104) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z5300,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z6076,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6900,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4648 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5464,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2250 36),(R Z6364 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3352,(R Z7022 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z557,Z4806,Z557,Z557⟩,⟨(R u126 Z1536 126),Z5738,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6612 u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3596,(R Z7198 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),Z5005,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1816 u100 100),Z5840,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6772,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3859,(R (R Z7442 u88 88) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4048 u127 127),(R Z7515 u88 88),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5049,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1837 36),(R Z5861 u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6823,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z269,Z4399,(R (R Z7744 u92 92) u108 108),Z269⟩,⟨Z1088,Z5325,Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z6148,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨Z470,Z4703,Z470,Z470⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2325,Z6448,Z2325,Z2325⟩,⟨Z3441,Z7068,Z3441,Z3441⟩⟩,⟨⟨Z603,Z4869,Z603,Z603⟩,⟨(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R Z5773 u127 127),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u92 92) 96) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6676 u104 104) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3710,(R Z7274 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4196,Z7577,(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5211,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1922 u117 117),Z5974,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2926 u88 88) u116 116) u128 128),Z6857,(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z2926 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4548,(R Z7799 u108 108),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5395,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨(R u126 Z3199 126),Z6974,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z490,(R Z4728 u127 127),Z490,Z490⟩,⟨(R Z1390 u92 92),Z5563,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2391 126),(R (R Z6514 u88 88) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,(R (R Z7118 u88 88) u92 92),Z3517,Z3517⟩⟩,⟨⟨Z652,Z4896,Z652,Z652⟩,⟨(R u36 Z1724 36),Z5804,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2626,Z6715,Z2626,Z2626⟩,⟨Z3773,(R Z7316 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4256,(R Z7642 u88 88),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),Z5278,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1973 u104 104),(R Z6024 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6878 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4608 u117 117),(R (R Z7843 u104 104) u108 108),(R u7 Z337 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5420,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2237 u108 108),(R Z6276 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6996 u92 92) u104 104),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4782,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5585 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2449 u79 79),(R (R Z6562 u92 92) u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3570,(R Z7148 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z700,Z4937,Z700,Z700⟩,⟨(R Z1764 u100 100),(R Z5828 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2667,(R Z6754 u92 92),Z2667,Z2667⟩,⟨Z3821,(R (R Z7358 u92 92) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4312 u127 127),(R (R (R Z7693 u88 88) u92 92) u108 108),(R Z162 u20 20)⟩,⟨Z1032,Z5304,Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z6084 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6906 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4660 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z6382 u104 104),Z2254,Z2254⟩,⟨Z3372,(R (R Z7027 u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z563,Z4811,Z563,Z563⟩,⟨(R u126 Z1544 126),(R Z5746 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z6628,Z2507,Z2507⟩,⟨Z3620,(R Z7211 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z771,Z5019,Z771,Z771⟩,⟨(R u36 Z1821 36),Z5845,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 Z2813 126),(R Z6783 u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R Z7464 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4080,(R (R Z7526 u92 92) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R Z5865 u117 117) u127 127),Z1879,Z1879⟩,⟨(R Z2876 u127 127),Z6828,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z288,Z4412,(R (R Z7752 u92 92) u116 116),Z288⟩,⟨(R (R Z1102 u30 30) u54 54),Z5366,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z6160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3089 64),(R Z6949 u92 92),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z478,(R Z4709 u117 117),Z478,Z478⟩,⟨Z1358,(R (R Z5505 u117 117) u127 127),Z1358,Z1358⟩,⟨Z2342,Z6464,Z2342,Z2342⟩,⟨Z3452,Z7074,Z3452,Z3452⟩⟩,⟨⟨Z621,(R Z4875 u127 127),Z621,Z621⟩,⟨(R u65 Z1692 65),(R Z5784 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2592,(R Z6686 u104 104),Z2592,Z2592⟩,⟨Z3716,(R (R Z7285 u104 104) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7602,(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R Z5221 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,(R Z5988 u88 88),Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z6861 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4563,(R (R Z7810 u104 104) u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z5401,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6224,Z2187,Z2187⟩,⟨(R u126 Z3207 126),(R Z6978 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z503,Z4734,Z503,Z503⟩,⟨Z1397,Z5570,Z1397,Z1397⟩,⟨Z2402,(R Z6524 u88 88),Z2402,Z2402⟩,⟨Z3531,(R Z7128 u92 92),Z3531,Z3531⟩⟩,⟨⟨Z663,Z4901,Z663,Z663⟩,⟨Z1743,(R Z5810 u127 127),Z1743,Z1743⟩,⟨Z2635,(R Z6727 u108 108),Z2635,Z2635⟩,⟨Z3780,Z7334,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4275,(R (R Z7648 u92 92) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z5288 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z6040,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6889,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4624,(R (R Z7851 u108 108) u116 116),(R u7 Z341 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5429,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2241,(R Z6288 u116 116),Z2241,Z2241⟩,⟨Z3318,Z7003,Z3318,Z3318⟩⟩,⟨⟨Z549,Z4793,Z549,Z549⟩,⟨Z1495,Z5719,Z1495,Z1495⟩,⟨(R (R Z2453 u79 79) u127 127),Z6576,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3583,(R Z7158 u104 104),Z3583,Z3583⟩⟩,⟨⟨Z704,Z4950,Z704,Z704⟩,⟨Z1791,(R Z5832 u117 117),Z1791,Z1791⟩,⟨(R u36 Z2674 36),(R Z6760 u108 108),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3833,(R Z7366 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z194,Z4340,(R (R Z7708 u88 88) u108 108),Z194⟩,⟨Z1050,(R Z5308 u117 117),Z1050,Z1050⟩,⟨(R u71 Z2023 71),Z6100,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z6918,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4666,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z5484 u117 117),Z1288,Z1288⟩,⟨Z2258,Z6400,Z2258,Z2258⟩,⟨Z3382,(R (R Z7032 u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z569,(R Z4825 u127 127),Z569,Z569⟩,⟨Z1566,(R Z5751 u127 127),Z1566,Z1566⟩,⟨(R u57 Z2518 57),(R Z6638 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7229,Z3663,Z3663⟩⟩,⟨⟨Z797,(R Z5028 u127 127),Z797,Z797⟩,⟨(R u36 Z1825 36),(R (R Z5849 u117 117) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2821 u117 117),Z6806,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3884,(R (R Z7484 u108 108) u116 116),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u117 117),(R Z7542 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z5197,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R Z5869 u117 117),Z1894,Z1894⟩,⟨Z2885,(R Z6840 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z293,Z4524,(R (R (R Z7759 u92 92) u104 104) u108 108),Z293⟩,⟨(R Z1125 u88 88),Z5376,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2125 121),Z6180,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6954 u104 104),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z482,(R Z4716 u117 117),Z482,Z482⟩,⟨Z1367,Z5540,Z1367,Z1367⟩,⟨Z2347,(R Z6480 u108 108),Z2347,Z2347⟩,⟨Z3458,(R Z7084 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z632,Z4883,Z632,Z632⟩,⟨(R u65 Z1700 65),(R Z5788 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),(R (R Z6694 u108 108) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3733,(R Z7297 u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4239 u117 117),Z7612,(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z5261,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6004,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z6866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4579,Z7822,(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5407 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6244,Z2207,Z2207⟩,⟨(R u64 Z3217 64),(R Z6985 u88 88),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z518,Z4748,Z518,Z518⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5577 u117 117),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2413,(R Z6538 u92 92),Z2413,Z2413⟩,⟨Z3546,(R (R Z7132 u92 92) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4922,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,(R Z5815 u127 127),Z1756,Z1756⟩,⟨Z2658,Z6740,Z2658,Z2658⟩,⟨Z3786,(R Z7338 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4291,Z7672,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5294 u117 117),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4639,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R Z5460 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2246,Z6316,Z2246,Z2246⟩,⟨Z3324,(R Z7012 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z553,(R Z4798 u127 127),Z553,Z553⟩,⟨Z1499,(R Z5734 u117 117),Z1499,Z1499⟩,⟨(R u64 Z2464 64),Z6592,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3591,(R Z7169 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),Z4964,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,(R Z5836 u127 127),Z1808,Z1808⟩,⟨(R u36 Z2683 36),Z6766,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3840,Z7399,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4359,(R (R Z7729 u88 88) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5312 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2043 36),Z6120,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u57 Z3034 57),Z6923,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z452,(R Z4672 u127 127),Z452,Z452⟩,⟨(R (R Z1311 u30 30) u58 58),Z5491,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u36 Z2262 36),Z6416,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3388,(R Z7049 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z583,(R Z4858 u127 127),Z583,Z583⟩,⟨(R u96 Z1581 96),(R Z5757 u117 117),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2541 121),Z6652,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3671,(R (R Z7252 u92 92) u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u96 Z803 96),(R Z5038 u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u36 Z1829 36),(R Z5853 u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2830,Z6812,Z2830,Z2830⟩,⟨Z4012,Z7505,Z4012,Z4012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4041,(R Z7510 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5046 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1834 36),(R Z5858 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2850,Z6820,Z2850,Z2850⟩⟩,⟨⟨Z247,Z4390,(R Z7741 u92 92),Z247⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6136,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6930 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z461,Z4688,Z461,Z461⟩,⟨(R Z1337 u92 92),(R Z5498 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6436 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4865,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),Z5768,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2560,(R Z6668 u116 116),Z2560,Z2560⟩,⟨Z3689,(R Z7267 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4120 u127 127),(R Z7563 u108 108),(R u65 Z30 65)⟩,⟨Z882,(R Z5204 u117 117),Z882,Z882⟩,⟨Z1908,Z5956,Z1908,Z1908⟩,⟨Z2897,Z6850,Z2897,Z2897⟩⟩,⟨⟨Z298,Z4543,(R (R Z7768 u92 92) u116 116),Z298⟩,⟨(R u7 Z1132 7),(R Z5389 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6200,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6965,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z487,Z4724,Z487,Z487⟩,⟨Z1386,Z5557,Z1386,Z1386⟩,⟨(R u126 Z2386 126),(R Z6500 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z7107 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u79 79),Z4892,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1712,Z5799,Z1712,Z1712⟩,⟨Z2619,(R Z6710 u116 116),Z2619,Z2619⟩,⟨Z3754,(R Z7309 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R Z7636 u88 88),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5271,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,(R Z6016 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z6871,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4596,(R Z7834 u104 104),Z334⟩,⟨(R Z1177 u88 88),Z5415,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2232,Z6264,Z2232,Z2232⟩,⟨(R Z3237 u61 61),(R Z6993 u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z540 u79 79),Z4775,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1464,(R Z5582 u117 117),Z1464,Z1464⟩,⟨Z2429,(R (R Z6554 u92 92) u108 108),Z2429,Z2429⟩,⟨Z3566,(R Z7141 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z692,Z4932,Z692,Z692⟩,⟨(R Z1761 u100 100),Z5825,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2663 u116 116),Z6749,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,(R (R Z7343 u88 88) u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4307,(R (R Z7683 u108 108) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z5301,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z6078,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6901,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4651,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5470,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2251 36),Z6368,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3353,Z7024,Z3353,Z3353⟩⟩,⟨⟨Z560,Z4807,Z560,Z560⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5741,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6614 u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3606,(R Z7200 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z5011 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1817,Z5841,Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z6773,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3861,(R Z7443 u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4060,(R Z7516 u88 88),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z5050 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1838 36),(R Z5862 u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6824 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4404,(R (R Z7746 u92 92) u116 116),Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z6150 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 Z3077 64),(R Z6936 u92 92),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z472,Z4704,Z472,Z472⟩,⟨Z1346,(R Z5502 u127 127),Z1346,Z1346⟩,⟨Z2334,(R Z6452 u88 88),Z2334,Z2334⟩,⟨Z3443,Z7070,Z3443,Z3443⟩⟩,⟨⟨Z605,(R Z4872 u117 117),Z605,Z605⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6680 u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3712,(R Z7276 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R (R Z7592 u92 92) u104 104),(R u65 Z34 65)⟩,⟨Z897,Z5216,Z897,Z897⟩,⟨(R Z1923 u117 117),Z5976,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2928 u88 88) u104 104) u128 128),(R Z6858 u104 104),(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z2928 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4551 u127 127),(R Z7801 u116 116),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5396 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u108 108),(R Z6216 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3204 126),Z6975,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z491,(R Z4729 u127 127),Z491,Z491⟩,⟨(R Z1391 u92 92),Z5564,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2393 126),(R (R Z6516 u88 88) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R Z7122 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z653,(R Z4897 u127 127),Z653,Z653⟩,⟨(R u36 Z1726 36),Z5805,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2631,Z6723,Z2631,Z2631⟩,⟨Z3775,Z7320,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,(R Z7643 u92 92),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z5283,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1974 u104 104),Z6026,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4615,(R (R (R Z7844 u104 104) u108 108) u116 116),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5423,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2238 u108 108),(R Z6278 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6997 u92 92) u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4783 u127 127),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5586 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6564 u92 92) u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3572,(R Z7150 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z701,Z4946,Z701,Z701⟩,⟨Z1765,Z5829,Z1765,Z1765⟩,⟨Z2668,Z6756,Z2668,Z2668⟩,⟨Z3823,(R Z7359 u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4316,(R (R (R Z7695 u88 88) u92 92) u116 116),(R u84 Z181 84)⟩,⟨Z1044,Z5305,Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z6086 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6910,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4662,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5475,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z6384 u104 104),Z2255,Z2255⟩,⟨Z3373,(R Z7028 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z4812 u127 127),Z564,Z564⟩,⟨(R u126 Z1545 126),(R Z5748 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),Z6632,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,Z7212,Z3645,Z3645⟩⟩,⟨⟨(R Z779 u32 32),(R Z5020 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1822 36),(R Z5846 u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2815 126),(R Z6789 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,(R Z7470 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R (R Z7527 u92 92) u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5055 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z5866,Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6831 u88 88),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,Z4415,(R (R Z7754 u92 92) u104 104),Z289⟩,⟨Z1108,Z5371,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6168,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3090 64),Z6951,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z479,(R Z4711 u117 117),Z479,Z479⟩,⟨Z1363,Z5506,Z1363,Z1363⟩,⟨Z2344,Z6468,Z2344,Z2344⟩,⟨Z3454,(R Z7077 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z623,(R Z4879 u117 117),Z623,Z623⟩,⟨(R u65 Z1694 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6688 u104 104),Z2596,Z2596⟩,⟨Z3718,(R (R Z7288 u108 108) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4228,Z7604,(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5230,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,(R Z5992 u92 92),Z1931,Z1931⟩,⟨(R u57 Z2940 57),Z6863,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4564,(R Z7812 u108 108),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z5402 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u108 108),(R Z6228 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3208 126),(R Z6980 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z509,Z4735,Z509,Z509⟩,⟨Z1398,(R Z5571 u127 127),Z1398,Z1398⟩,⟨Z2404,(R (R Z6526 u88 88) u116 116),Z2404,Z2404⟩,⟨Z3533,(R Z7129 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4902 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1744,(R Z5812 u117 117),Z1744,Z1744⟩,⟨Z2652,Z6728,Z2652,Z2652⟩,⟨Z3782,Z7335,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4276,(R (R Z7650 u92 92) u116 116),(R u65 Z70 65)⟩,⟨Z958,Z5290,Z958,Z958⟩,⟨(R u7 Z1981 7),Z6044,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z6891 u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4633 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5430 u127 127),Z1235,Z1235⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨Z3319,(R Z7005 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z550,(R Z4795 u117 117),Z550,Z550⟩,⟨Z1496,(R Z5724 u127 127),Z1496,Z1496⟩,⟨Z2454,Z6580,Z2454,Z2454⟩,⟨Z3585,(R Z7159 u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z707 7),(R Z4951 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1802,(R Z5833 u117 117),Z1802,Z1802⟩,⟨Z2677,Z6761,Z2677,Z2677⟩,⟨Z3835,(R Z7373 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4344,(R (R (R Z7723 u88 88) u104 104) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z5309 u117 117) u127 127),Z1054,Z1054⟩,⟨(R Z2024 u104 104),Z6104,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3031 57),Z6919,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4667,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,Z5486,Z1296,Z1296⟩,⟨(R u36 Z2259 36),Z6404,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3384,(R Z7043 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z573,(R Z4855 u117 117),Z573,Z573⟩,⟨(R Z1577 u32 32),(R Z5752 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u57 Z2524 57),Z6644,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,Z7235,Z3665,Z3665⟩⟩,⟨⟨(R u96 Z798 96),Z5034,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u36 Z1826 36),Z5850,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2825,Z6809,Z2825,Z2825⟩,⟨Z3976,(R Z7488 u116 116),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4111,Z7549,(R u65 Z26 65)⟩,⟨Z859,Z5198,Z859,Z859⟩,⟨Z1895,(R (R Z5870 u117 117) u127 127),Z1895,Z1895⟩,⟨(R u64 Z2886 64),(R Z6841 u92 92),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z294,Z4528,(R (R (R Z7761 u92 92) u104 104) u116 116),Z294⟩,⟨(R Z1126 u88 88),Z5379,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z6955 u108 108),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4719 u117 117) u127 127),Z483,Z483⟩,⟨Z1378,(R Z5547 u117 117),Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z6484,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,(R Z7085 u92 92),Z3471,Z3471⟩⟩,⟨⟨Z635,Z4886,Z635,Z635⟩,⟨(R u65 Z1701 65),Z5794,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R (R Z6696 u108 108) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3735,Z7298,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4240 u117 117),Z7622,(R u1 Z42 1)⟩,⟨Z910,Z5266,Z910,Z910⟩,⟨(R (R Z1949 u46 46) u54 54),Z6008,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z6867 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4583,(R (R Z7823 u104 104) u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z5410,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z6248,Z2210,Z2210⟩,⟨(R u64 Z3219 64),(R (R Z6987 u88 88) u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z519,Z4749,Z519,Z519⟩,⟨(R (R Z1419 u20 20) u32 32),Z5578,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨Z2417,(R Z6542 u92 92),Z2417,Z2417⟩,⟨Z3547,(R (R Z7133 u92 92) u108 108),Z3547,Z3547⟩⟩,⟨⟨Z679,Z4926,Z679,Z679⟩,⟨Z1757,(R Z5816 u127 127),Z1757,Z1757⟩,⟨Z2659,(R Z6743 u104 104),Z2659,Z2659⟩,⟨Z3801,(R Z7339 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4292,(R Z7673 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5295,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),(R Z6060 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z6896 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4640,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),Z5461,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2247 36),Z6348,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3325,Z7015,Z3325,Z3325⟩⟩,⟨⟨Z554,Z4802,Z554,Z554⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5735,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u64 Z2474 64),Z6600,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3593,Z7185,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R Z4965 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1813 u100 100),(R Z5837 u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2735,Z6767,Z2735,Z2735⟩,⟨Z3841,Z7403,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,(R (R Z7737 u92 92) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u117 117),Z5313,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,⟨(R u121 Z3046 121),Z6924,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z453,(R Z4679 u117 117),Z453,Z453⟩,⟨(R (R Z1313 u30 30) u58 58),Z5492,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2295,Z6420,Z2295,Z2295⟩,⟨Z3415,Z7054,Z3415,Z3415⟩⟩,⟨⟨(R Z593 u92 92),Z4859,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 Z1584 96),Z5759,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2542 121),(R Z6656 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,(R (R Z7253 u92 92) u108 108),Z3674,Z3674⟩⟩,⟨⟨(R u96 Z804 96),Z5040,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u36 Z1830 36),Z5854,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2836,(R Z6813 u104 104),Z2836,Z2836⟩,⟨Z4016,Z7506,Z4016,Z4016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4044,Z7511,(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R Z5047 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1835 36),(R (R Z5859 u117 117) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2857,Z6821,Z2857,Z2857⟩⟩,⟨⟨Z267,Z4392,(R Z7742 u92 92),Z267⟩,⟨Z1079,Z5321,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6138,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z6931,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z467,(R Z4691 u127 127),Z467,Z467⟩,⟨Z1339,(R Z5499 u117 117),Z1339,Z1339⟩,⟨(R (R Z2319 u46 46) u61 61),Z6440,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3428,(R Z7064 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z599,Z4866,Z599,Z599⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),(R Z5770 u117 117),(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2563,Z6672,Z2563,Z2563⟩,⟨Z3707,(R Z7268 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4191,(R Z7566 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z5206,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u117 117),Z5960,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u64 Z2898 64),Z6855,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4544,(R (R Z7792 u108 108) u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5391,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6204,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3197 126),(R Z6972 u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z488,(R Z4725 u127 127),Z488,Z488⟩,⟨(R Z1388 u92 92),(R Z5558 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2388 126),(R Z6508 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z7112,Z3503,Z3503⟩⟩,⟨⟨Z650,(R Z4893 u127 127),Z650,Z650⟩,⟨(R u36 Z1715 36),Z5800,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2620,(R Z6712 u116 116),Z2620,Z2620⟩,⟨Z3756,(R Z7310 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4251 u127 127),(R (R Z7639 u88 88) u108 108),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),Z5275,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1971 u104 104),Z6020,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z6874 u104 104) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4603,(R (R Z7838 u108 108) u116 116),(R u7 Z335 7)⟩,⟨Z1198,(R Z5416 u127 127),Z1198,Z1198⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6994 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4777,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5583 u117 117) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,(R (R Z6556 u92 92) u108 108),Z2432,Z2432⟩,⟨Z3568,Z7146,Z3568,Z3568⟩⟩,⟨⟨Z693,Z4935,Z693,Z693⟩,⟨(R Z1762 u100 100),Z5826,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2664 u116 116),Z6751,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3809,(R Z7356 u92 92),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4308,(R Z7685 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R Z5302 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6903,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4652,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5471,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z6376,Z2252,Z2252⟩,⟨Z3355,(R Z7025 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z561,(R Z4809 u117 117),Z561,Z561⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5742 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6620,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3608,Z7203,Z3608,Z3608⟩⟩,⟨⟨Z758,Z5015,Z758,Z758⟩,⟨(R u36 Z1819 36),(R Z5842 u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2809 126),(R Z6774 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3862,(R (R Z7449 u92 92) u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R (R Z7518 u88 88) u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5052 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1842 36),(R Z5863 u117 117),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2874 u117 117),(R Z6825 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z271,(R Z4408 u117 117),(R (R Z7749 u92 92) u104 104),Z271⟩,⟨(R (R Z1100 u30 30) u54 54),Z5338,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z6152 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3078 64),Z6937,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z473,(R Z4707 u127 127),Z473,Z473⟩,⟨Z1347,(R Z5503 u117 117),Z1347,Z1347⟩,⟨Z2336,(R Z6456 u92 92),Z2336,Z2336⟩,⟨Z3446,(R Z7072 u92 92),Z3446,Z3446⟩⟩,⟨⟨Z609,Z4873,Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5778 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6682 u104 104) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3713,Z7280,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,Z4211,(R (R Z7593 u92 92) u108 108),Z35⟩,⟨Z899,Z5219,Z899,Z899⟩,⟨Z1924,Z5984,Z1924,Z1924⟩,⟨(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128),(R Z6859 u108 108),(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2929 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4552 u127 127),(R Z7804 u108 108),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5397,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u108 108),(R Z6218 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3205 126),Z6976,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z492,(R Z4731 u127 127),Z492,Z492⟩,⟨(R Z1392 u92 92),(R Z5565 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2394 126),(R (R Z6518 u88 88) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,(R (R Z7124 u88 88) u108 108),Z3527,Z3527⟩⟩,⟨⟨Z654,(R Z4898 u117 117),Z654,Z654⟩,⟨(R u36 Z1728 36),(R Z5806 u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2632,Z6725,Z2632,Z2632⟩,⟨Z3776,Z7329,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4271,(R Z7645 u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z5284 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z6880 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4616,(R (R Z7845 u104 104) u108 108),(R u7 Z339 7)⟩,⟨(R Z1206 u32 32),Z5426,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2239 u108 108),(R Z6280 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6999 u92 92) u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z546,Z4790,Z546,Z546⟩,⟨Z1485,Z5714,Z1485,Z1485⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6566 u92 92),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3575,(R Z7154 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z702,Z4947,Z702,Z702⟩,⟨(R u36 Z1767 36),Z5830,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u36 Z2669 36),Z6758,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3824,(R (R Z7360 u92 92) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4332,(R (R Z7696 u88 88) u92 92),(R u84 Z184 84)⟩,⟨Z1046,(R Z5306 u127 127),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z6092,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z6913 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4663,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5479,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2256 36),(R Z6386 u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3375,(R (R Z7029 u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z565,(R Z4822 u117 117),Z565,Z565⟩,⟨(R u126 Z1546 126),(R (R Z5749 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z6634 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7213 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z780,(R Z5025 u117 117),Z780,Z780⟩,⟨(R u36 Z1823 36),(R Z5847 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2816 126),(R Z6791 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R (R Z7481 u104 104) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R (R Z7529 u92 92) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5056 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z5867 u127 127),Z1888,Z1888⟩,⟨Z2878,(R (R Z6834 u88 88) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z290,Z4416,(R (R Z7755 u92 92) u108 108),Z290⟩,⟨(R Z1123 u88 88),(R Z5372 u127 127),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 Z2121 121),Z6172,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3091,Z6952,Z3091,Z3091⟩⟩,⟨⟨Z480,(R Z4712 u117 117),Z480,Z480⟩,⟨Z1364,(R Z5507 u127 127),Z1364,Z1364⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3455,Z7081,Z3455,Z3455⟩⟩,⟨⟨Z625,Z4881,Z625,Z625⟩,⟨(R u65 Z1695 65),Z5786,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R Z6690 u108 108),Z2605,Z2605⟩,⟨Z3719,Z7293,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R Z7607 u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z5233,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z6864 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4567,(R (R Z7813 u108 108) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,⟨(R u126 Z3209 126),Z6981,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z514,Z4741,Z514,Z514⟩,⟨Z1404,Z5575,Z1404,Z1404⟩,⟨Z2407,(R (R Z6528 u88 88) u116 116),Z2407,Z2407⟩,⟨Z3534,(R Z7130 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4903 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1746,(R (R Z5813 u117 117) u127 127),Z1746,Z1746⟩,⟨Z2655,Z6731,Z2655,Z2655⟩,⟨Z3783,Z7336,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4283,(R Z7651 u92 92),(R u65 Z71 65)⟩,⟨Z969,(R Z5291 u127 127),Z969,Z969⟩,⟨(R u7 Z1984 7),Z6048,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6892,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4635 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2244 36),Z6304,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3320,Z7010,Z3320,Z3320⟩⟩,⟨⟨Z551,Z4796,Z551,Z551⟩,⟨Z1497,Z5730,Z1497,Z1497⟩,⟨(R u64 Z2462 64),(R Z6584 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3586,(R (R Z7163 u104 104) u108 108),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z710 7),Z4955,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1803,(R (R Z5834 u117 117) u127 127),Z1803,Z1803⟩,⟨(R u36 Z2678 36),(R Z6762 u116 116),(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3837,(R (R Z7388 u104 104) u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4352,(R (R (R Z7725 u88 88) u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,Z5310,Z1060,Z1060⟩,⟨(R u36 Z2041 36),Z6108,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z6920,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4668,Z436,Z436⟩,⟨Z1302,(R Z5487 u127 127),Z1302,Z1302⟩,⟨(R u36 Z2260 36),(R Z6408 u88 88),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3385,Z7046,Z3385,Z3385⟩⟩,⟨⟨Z574,Z4856,Z574,Z574⟩,⟨(R Z1578 u32 32),Z5754,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2530,(R Z6646 u116 116),Z2530,Z2530⟩,⟨Z3666,(R Z7236 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u96 Z800 96),(R Z5035 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u36 Z1827 36),(R Z5851 u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,Z6810,Z2826,Z2826⟩,⟨Z3988,Z7498,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R Z7553 u108 108),(R u65 Z27 65)⟩,⟨Z864,Z5201,Z864,Z864⟩,⟨Z1897,(R (R Z5871 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u64 Z2887 64),(R (R Z6843 u92 92) u104 104),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z295,Z4531,(R (R Z7763 u92 92) u108 108),Z295⟩,⟨Z1127,Z5380,Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6956,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4720 u117 117) u127 127),Z484,Z484⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨(R u126 Z2380 126),(R Z6488 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,Z7089,Z3472,Z3472⟩⟩,⟨⟨Z644,Z4887,Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z5795 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6698 u108 108),Z2611,Z2611⟩,⟨Z3737,Z7299,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4243,(R (R Z7623 u104 104) u108 108),(R u1 Z43 1)⟩,⟨Z915,(R Z5267 u127 127),Z915,Z915⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6010 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6868,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4584,(R (R Z7825 u104 104) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z5411 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R Z6252 u88 88),Z2212,Z2212⟩,⟨(R u64 Z3220 64),(R (R Z6988 u88 88) u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z522,(R Z4750 u127 127),Z522,Z522⟩,⟨(R (R Z1420 u20 20) u32 32),Z5579,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2425,(R Z6544 u92 92),Z2425,Z2425⟩,⟨Z3550,(R Z7134 u92 92),Z3550,Z3550⟩⟩,⟨⟨Z680,Z4927,Z680,Z680⟩,⟨Z1758,Z5820,Z1758,Z1758⟩,⟨(R Z2660 u116 116),(R Z6744 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,Z7340,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4299 u117 117),(R Z7674 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5296,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u7 Z1992 7),(R Z6064 u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R Z6897 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,Z4643,Z387,Z387⟩,⟨(R u121 Z1265 121),Z5462,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2248,Z6356,Z2248,Z2248⟩,⟨Z3326,Z7016,Z3326,Z3326⟩⟩,⟨⟨Z555,Z4803,Z555,Z555⟩,⟨(R u126 Z1533 126),Z5736,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2484,Z6604,Z2484,Z2484⟩,⟨Z3594,(R Z7186 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z4977,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1814 u100 100),Z5838,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6770,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3854,Z7428,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4368 u127 127),(R Z7738 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u117 117),Z5316,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u36 Z2047 36),(R Z6128 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3047 121),Z6925,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z456,Z4683,Z456,Z456⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5493 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨Z3422,Z7056,Z3422,Z3422⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4861,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5760 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6658 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,(R (R Z7255 u92 92) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z806 u79 79),(R Z5041 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u36 Z1831 36),Z5855,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2839,(R Z6814 u108 108),Z2839,Z2839⟩,⟨Z4024,(R Z7507 u104 104),Z4024,Z4024⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34263 ok34263)
