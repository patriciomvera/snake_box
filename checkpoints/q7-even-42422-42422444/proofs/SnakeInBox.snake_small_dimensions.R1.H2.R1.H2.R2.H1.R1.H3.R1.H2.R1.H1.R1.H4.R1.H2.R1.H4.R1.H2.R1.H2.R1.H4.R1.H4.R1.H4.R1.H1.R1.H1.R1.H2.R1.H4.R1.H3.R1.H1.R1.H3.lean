import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s28625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159514787904) (lf 57349) (lf 57349)) (node (lf 3288653861) (lf 1144031961552699456) (lf 3288653861) (lf 3288653861)) (node (lf 48933972254741) (lf 8781587004781436207116) (lf 48933972254741) (lf 48933972254741)) (lf 1007715)) (node (node (lf 1269899) (lf 10201071640) (lf 1269899) (lf 1269899)) (node (lf 16577405095) (lf 8412724220483030745172) (lf 16577405095) (lf 16577405095)) (node (lf 6510321749) (lf 909828289865531414) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 945840594210685075) (lf 14227767354) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 15369543813) (lf 9371972933313251541088) (lf 15369543813) (lf 15369543813)) (node (lf 15369789635) (lf 8191147093527231856678) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 6241296397) (lf 139653278580836) (lf 6241296397) (lf 6241296397)) (node (lf 114362968260748) (lf 747672311913824264) (lf 114362968260748) (lf 114362968260748)) (node (lf 7584194667) (lf 1071971067906162768) (lf 7584194667) (lf 7584194667)) (lf 3506553))) (node (node (node (lf 1204363) (lf 963886874261880843) (lf 1204363) (lf 1204363)) (node (lf 129204361715875) (lf 1144050653250650176) (lf 129204361715875) (lf 129204361715875)) (node (lf 103367511432038939215151174) (lf 6493974571253223391252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147479)) (node (node (lf 81605370723245044590002182) (lf 1143997876692058136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104751532957843482) (lf 9150639019429028773972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424664121374) (lf 7674566195271317061658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3227925)) (node (node (lf 10256777031044749778950) (lf 15704342592) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14027382981) (lf 9371999958209550696550) (lf 14027382981) (lf 14027382981)) (node (lf 15369781412) (lf 891806191687614506) (lf 15369781412) (lf 15369781412)) (lf 3473749)) (node (node (lf 10805829783) (lf 954875276826345530) (lf 10805829783) (lf 10805829783)) (node (lf 14966989007) (lf 5903624713299868942348) (lf 14966989007) (lf 14966989007)) (lf 69826438291503) (lf 3506559))) (node (node (node (lf 4630814725) (lf 1008923973604081750) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 8634058123372137234508) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882133) (lf 855765300040679444) (lf 66526426882133) (lf 66526426882133)) (lf 1693419988264583272)) (node (node (lf 1187857) (lf 9150539907251877609496) (lf 1187857) (lf 1187857)) (node (lf 175926222913568) (lf 8634103164865969160278) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612319) (lf 738678305724858400) (lf 140202699612319) (lf 140202699612319)) (lf 3244321)) (node (node (lf 18143619751945) (lf 123159530176596) (lf 18143619751945) (lf 18143619751945)) (node (lf 99740291233317385788735498) (lf 6493884492663606050824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 1071953475720118320) (lf 135805189808295) (lf 135805189808295)) (lf 3318163)) (node (node (lf 6510092321) (lf 1144031961552699450) (lf 6510092321) (lf 6510092321)) (node (lf 132505178595533) (lf 828744804203675660) (lf 132505178595533) (lf 132505178595533)) (lf 140203773485231) (lf 13691347020))) (node (node (node (lf 1237127) (lf 1117015862219309152) (lf 1237127) (lf 1237127)) (node (lf 7583834161) (lf 9372062994310682837068) (lf 7583834161) (lf 7583834161)) (node (lf 104576584825608357357961290) (lf 7305631311597431685142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 69826438225983)) (node (node (lf 11879456905) (lf 8855446045267516456984) (lf 11879456905) (lf 11879456905)) (node (lf 55531042086981) (lf 9371954915616207143002) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 6494001601647080685604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)) (node (node (lf 828746454143238280) (lf 125358956118106) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 51132727140427) (lf 6051252706886319079432) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121098345) (lf 1071971072872398928) (lf 8121098345) (lf 8121098345)) (lf 3457387)) (node (node (lf 11476967587) (lf 1144042956669141050) (lf 11476967587) (lf 11476967587)) (node (lf 5839167571) (lf 828753600296828940) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510992432) (lf 16107233392)))) (node (node (node (node (lf 155659) (lf 125351036977159) (lf 155659) (lf 155659)) (node (lf 7046832167) (lf 1053965465221333056) (lf 7046832167) (lf 7046832167)) (node (lf 102762974726248130400518164) (lf 6493929535256949604372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 679987)) (node (node (lf 112709673787525) (lf 123155503644696) (lf 112709673787525) (lf 112709673787525)) (node (lf 104465954029718) (lf 9150593983432754987092) (lf 104465954029718) (lf 104465954029718)) (node (lf 761941) (lf 855766399552307222) (lf 761941) (lf 761941)) (lf 3326217)) (node (node (lf 10268876947) (lf 15301640250) (lf 10268876947) (lf 10268876947)) (node (lf 1630279) (lf 9150639026026098540640) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 891813892429758502) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (node (lf 5436465227) (lf 8191147077034557440008) (lf 5436465227) (lf 5436465227)) (lf 7584194637) (lf 3375485))) (node (node (node (lf 1597587) (lf 1026937269984591879) (lf 1597587) (lf 1597587)) (node (lf 128654337392778) (lf 8486457149184428113996) (lf 128654337392778) (lf 128654337392778)) (node (lf 118211661586583) (lf 7674566191972782178324) (lf 118211661586583) (lf 118211661586583)) (lf 17114800375)) (node (node (lf 1433745) (lf 8265060162915189489688) (lf 1433745) (lf 1433745)) (node (lf 69823350956091) (lf 8412697199984778100822) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195727) (lf 765696606027989018) (lf 123710025195727) (lf 123710025195727)) (lf 3277079)) (node (node (lf 14429659287) (lf 116561923440716) (lf 14429659287) (lf 14429659287)) (node (lf 13960265924) (lf 9372063010803357253738) (lf 13960265924) (lf 13960265924)) (node (lf 1892455) (lf 855785096081817648) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 12819095707) (lf 1080976068271767610) (lf 12819095707) (lf 12819095707)) (node (lf 16040714443) (lf 6493920523659648335884) (lf 16040714443) (lf 16040714443)) (lf 140203907735787) (lf 10201686040))) (node (node (node (lf 13221568645) (lf 1144031962425442390) (lf 13221568645) (lf 13221568645)) (node (lf 16040468655) (lf 8486511192379956658252) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882073) (lf 936830093333495828) (lf 66526426882073) (lf 66526426882073)) (lf 16712122552)) (node (node (lf 5435957261) (lf 8486466127796380549144) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 9150621006130030886998) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 747685506053357600) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227943)) (node (node (lf 10330573015638421454868) (lf 131955623329876) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 120410282221763) (lf 6124985639985762959368) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 104465953390654) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490145)) (node (node (lf 123705863905425) (lf 1026943867054456890) (lf 123705863905425) (lf 123705863905425)) (node (lf 15101206733) (lf 828747003226963980) (lf 15101206733) (lf 15101206733)) (lf 9372026984762366017710) (lf 14630469643))) (node (node (node (lf 1677795333) (lf 1144039658134208519) (lf 1677795333) (lf 1677795333)) (node (lf 131953275027600) (lf 8486466160781729382484) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245066907) (lf 8191075027137100775446) (lf 122610245066907) (lf 122610245066907)) (lf 14093884496544365527102)) (node (node (lf 14027202705) (lf 8855464059666025971736) (lf 14027202705) (lf 14027202705)) (node (lf 11953940565910645915652) (lf 8855473103149164445786) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 123710025113761) (lf 8781397866791225835556) (lf 123710025113761) (lf 123710025113761)) (lf 3408193)) (node (node (lf 6107389979) (lf 136354072559706) (lf 6107389979) (lf 6107389979)) (node (lf 59928551710733) (lf 720650713075810312) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261609002) (lf 891817186803892286) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3309935)) (node (node (lf 15235113123) (lf 1117004865827602496) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 7453277316283856453644) (lf 14430150867) (lf 14430150867)) (lf 16175186128) (lf 16644137080)))) (node (node (node (node (lf 548883) (lf 139647305891904) (lf 548883) (lf 548883)) (node (lf 7046733833) (lf 1053967664244621376) (lf 7046733833) (lf 7046733833)) (node (lf 117112082825364) (lf 8191029990041315360788) (lf 117112082825364) (lf 117112082825364)) (lf 1859795)) (node (node (lf 112159649513604) (lf 136349643374616) (lf 112159649513604) (lf 112159649513604)) (node (lf 135252682260630) (lf 8855464092651374805076) (lf 135252682260630) (lf 135252682260630)) (node (lf 53332690034767) (lf 936831192845123606) (lf 53332690034767) (lf 53332690034767)) (lf 3326221)) (node (node (lf 117108257235077) (lf 17046683706) (lf 117108257235077) (lf 117108257235077)) (node (lf 12027736550504854511622) (lf 8855473108646722584676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 999900283486847014) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 6375612447) (lf 136355548954736) (lf 6375612447) (lf 6375612447)) (node (lf 5302214727) (lf 891813890416492552) (lf 5302214727) (lf 5302214727)) (lf 69826572574827) (lf 3473789))) (node (node (node (lf 1409359877) (lf 1053958868151468039) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 9371900864724097204300) (lf 3288719399) (lf 3288719399)) (node (lf 135804116066455) (lf 828753600833699860) (lf 135804116066455) (lf 135804116066455)) (lf 17114783975)) (node (node (lf 1695883) (lf 9371864807339775852568) (lf 1695883) (lf 1695883)) (node (lf 11732696719620923834398) (lf 9371927891819419615318) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862871) (lf 101165405372442) (lf 140202833862871) (lf 140202833862871)) (lf 3490073)) (node (node (lf 7895918115861830975622) (lf 125358016593996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13960265864) (lf 101166210785318) (lf 13960265864) (lf 13960265864)) (node (lf 61029808136231) (lf 855780692129726512) (lf 61029808136231) (lf 61029808136231)) (lf 3359067)) (node (node (lf 14966841503) (lf 1008922871206674490) (lf 14966841503) (lf 14966841503)) (node (lf 1712209) (lf 7305577262904345001996) (lf 1712209) (lf 1712209)) (lf 132507192058063) (lf 1143997876691730443))) (node (node (node (lf 11074183301) (lf 1026940571136852058) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 9371972922318135263308) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 5903651740395191353366) (lf 66526963769369) (lf 66526963769369)) (lf 1007723)) (node (node (lf 3288604689) (lf 9371909843336049639448) (lf 3288604689) (lf 3288604689)) (node (lf 15235326147) (lf 9371999949413457674326) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 936849888300892192) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457321)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (node (lf 129207314768067) (lf 666607518621007880) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500755045) (lf 108864000032838) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 123156108132496) (lf 1080989262411497530) (lf 123156108132496) (lf 123156108132496)) (node (lf 123709085556881) (lf 693631314334793740) (lf 123709085556881) (lf 123709085556881)) (lf 9372022478413690945710) (lf 15033524320))) (node (node (node (lf 10268844169) (lf 1080990363735162982) (lf 10268844169) (lf 10268844169)) (node (lf 1515685) (lf 9371909876321398472788) (lf 1515685) (lf 1515685)) (node (lf 122060489244826) (lf 6494001593950499291158) (lf 122060489244826) (lf 122060489244826)) (lf 140204243271870)) (node (node (lf 1812111379) (lf 9371981900930087698456) (lf 1812111379) (lf 1812111379)) (node (lf 15369543875) (lf 9150639022727563657306) (lf 15369543875) (lf 15369543875)) (node (lf 123709957996704) (lf 8781442902787499622436) (lf 123709957996704) (lf 123709957996704)) (lf 3178821)) (node (node (lf 981871590588432522) (lf 128657893703776) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 59928551661581) (lf 828752500516749320) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411962059) (lf 8781560015069509140550) (lf 131407411962059) (lf 131407411962059)) (lf 3482023)) (node (node (lf 15369281669) (lf 1008922871206674496) (lf 15369281669) (lf 15369281669)) (node (lf 14698602707) (lf 936849886958714892) (lf 14698602707) (lf 14698602707)) (lf 16174940336) (lf 119856096297018)))) (node (node (node (node (lf 1335429) (lf 1035940073810214988) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1080990361923141696) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 7305604288900155785236) (lf 52232775721031) (lf 52232775721031)) (lf 958549)) (node (node (lf 385035) (lf 963853888912883736) (lf 385035) (lf 385035)) (node (lf 34638576115755) (lf 8855473099850629562452) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701903) (lf 6493974574551758274586) (lf 69825498701903) (lf 69825498701903)) (lf 3260687)) (node (node (lf 1237015) (lf 14630469696) (lf 1237015) (lf 1237015)) (node (lf 14430101703) (lf 9150666049822886068324) (lf 14430101703) (lf 14430101703)) (node (lf 107598678076771388835266596) (lf 1071947978162110502) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342673)) (node (node (lf 4228112407) (lf 116553870213178) (lf 4228112407) (lf 4228112407)) (node (lf 7449731143) (lf 74773770731528) (lf 7449731143) (lf 7449731143)) (lf 69826572574767) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1144030862041055243) (lf 2483134469) (lf 2483134469)) (node (lf 4228243499) (lf 8855401037858544992332) (lf 4228243499) (lf 4228243499)) (node (lf 1108003719927611542) (lf 936849887495585812) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655)) (node (node (lf 1433759) (lf 8412670144302153367576) (lf 1433759) (lf 1433759)) (node (lf 139650795946142) (lf 8855446079352376918102) (lf 139650795946142) (lf 139650795946142)) (node (lf 122610245099727) (lf 999883785980543002) (lf 122610245099727) (lf 122610245099727)) (lf 3440925)) (node (node (lf 48929945346069) (lf 136353133035596) (lf 48929945346069) (lf 48929945346069)) (node (lf 58829979623499) (lf 12349038696) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 909823888732012592) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)) (node (node (lf 2214797329) (lf 1117009263874179130) (lf 2214797329) (lf 2214797329)) (node (lf 12396716473473078771728) (lf 8191020978444014092300) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140203773485287) (lf 1105984))) (node (node (node (lf 188423) (lf 1144034160575987723) (lf 188423) (lf 188423)) (node (lf 4362477615) (lf 9371981929517390020684) (lf 4362477615) (lf 4362477615)) (node (lf 12691900407449987481624) (lf 693636812966674454) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 1007709)) (node (node (lf 10805715085) (lf 9371927857734559154200) (lf 10805715085) (lf 10805715085)) (node (lf 14161633475) (lf 8412724223781565628506) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 7453376406470775062560) (lf 53332690018337) (lf 53332690018337)) (lf 3309867)) (node (node (lf 101715094446217) (lf 131955757547606) (lf 101715094446217) (lf 101715094446217)) (node (lf 8634058123378647646346) (lf 6493929528659879837704) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121032807) (lf 111063023288394) (lf 8121032807) (lf 8121032807)) (lf 3457383)) (node (node (lf 2885984291) (lf 1080990361923141690) (lf 2885984291) (lf 2885984291)) (node (lf 16174948497) (lf 7305631306099873546252) (lf 16174948497) (lf 16174948497)) (lf 62129856716849) (lf 15435874315))) (node (node (node (lf 221195) (lf 1117021359777448042) (lf 221195) (lf 221195)) (node (lf 12349374612) (lf 8634058127770183745620) (lf 12349374612) (lf 12349374612)) (node (lf 6510321755) (lf 792716003695263766) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 14161191059) (lf 9150666008041444212760) (lf 14161191059) (lf 14161191059)) (node (lf 15369609413) (lf 9372063002007264231514) (lf 15369609413) (lf 15369609413)) (node (lf 7181475939) (lf 1071946878650482724) (lf 7181475939) (lf 7181475939)) (lf 3162439)) (node (node (lf 2214813717) (lf 126459138850916) (lf 2214813717) (lf 2214813717)) (node (lf 112713566560397) (lf 6494001586253917896712) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857656139978) (lf 1071965570348154950) (lf 130857656139978) (lf 130857656139978)) (lf 3408249)) (node (node (lf 11745419427) (lf 981902372551442496) (lf 11745419427) (lf 11745419427)) (node (lf 14698569875) (lf 855760901994168332) (lf 14698569875) (lf 14698569875)) (lf 1007735) (lf 131948912001035))))) (node (node (node (node (node (lf 90117) (lf 116557561364544) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 1117012562409111616) (lf 2617548809) (lf 2617548809)) (node (lf 102762974726248130400632900) (lf 1071933684510949388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007699)) (node (node (lf 1400971) (lf 112160387203096) (lf 1400971) (lf 1400971)) (node (lf 16577405079) (lf 8486511196778003169364) (lf 16577405079) (lf 16577405079)) (node (lf 6510321741) (lf 936849887629803542) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 1220629) (lf 14362001466) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 8855473106447699329120) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 792724800862027814) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 1279072873855795220) (lf 128658296356966) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 112713499443340) (lf 8781397851398063046664) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315742821) (lf 122052770775128) (lf 7315742821) (lf 7315742821)) (lf 3539321))) (node (node (node (lf 1335435) (lf 963886877818667092) (lf 1335435) (lf 1335435)) (node (lf 95668988559498) (lf 8043735291414593568844) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511405016791359471638) (lf 828750302298767380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8523800679)) (node (node (lf 1187979) (lf 7822338305145354944536) (lf 1187979) (lf 1187979)) (node (lf 11585104749883086422042) (lf 9371999948313946046548) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424395685918) (lf 720660608680460314) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3162391)) (node (node (lf 10256777031044682629126) (lf 16107044928) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13356277897) (lf 9150666050922397696102) (lf 13356277897) (lf 13356277897)) (node (lf 125909249589412) (lf 909820589123387434) (lf 125909249589412) (lf 125909249589412)) (lf 3490133)) (node (node (lf 12819112095) (lf 981896874993221690) (lf 12819112095) (lf 12819112095)) (node (lf 16040730831) (lf 6051198665889813790732) (lf 16040730831) (lf 16040730831)) (lf 110620845065368920025317422) (lf 3539327))) (node (node (node (lf 9463472261) (lf 1053959969877868630) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 8855419052257054507084) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603545) (lf 7453376399873705295892) (lf 48934106603545) (lf 48934106603545)) (lf 1693419988264583256)) (node (node (lf 1140957193) (lf 8043744270026546003992) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 8855464093750886432854) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 6494001599448057430048) (lf 140202699579599) (lf 140202699579599)) (lf 3277089)) (node (node (lf 48930482233365) (lf 125358553464916) (lf 48930482233365) (lf 48930482233365)) (node (lf 113813212455107) (lf 630578721601978376) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846534) (lf 1071953475720249392) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342687)) (node (node (lf 53330676293657) (lf 1026940568519524410) (lf 53330676293657) (lf 53330676293657)) (node (lf 15101206735) (lf 7010438364923710062604) (lf 15101206735) (lf 15101206735)) (lf 140203773452495) (lf 14227767307))) (node (node (node (lf 1368199) (lf 1144037459110920203) (lf 1368199) (lf 1368199)) (node (lf 7583703057) (lf 8043744303011894837332) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825608357357961242) (lf 7453205264187376533526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14093884496544902529118)) (node (node (lf 14026940553) (lf 9150593950447406153752) (lf 14026940553) (lf 14026940553)) (node (lf 55531042021381) (lf 8634103167064992415834) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738600517664) (lf 828753601907441700) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277119)) (node (node (lf 828750302635278472) (lf 126458467762266) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 59928820162635) (lf 6125039683181291503624) (lf 59928820162635) (lf 59928820162635)) (node (lf 1925227) (lf 12348883032) (lf 1925227) (lf 1925227)) (lf 3506539)) (node (node (lf 15235063971) (lf 1117024657037197370) (lf 15235063971) (lf 15235063971)) (node (lf 6107603027) (lf 747674510937079820) (lf 6107603027) (lf 6107603027)) (lf 13577312605488510795824) (lf 16107266160)))) (node (node (node (node (lf 286731) (lf 126453166161984) (lf 286731) (lf 286731)) (node (lf 7046750217) (lf 1117015860944044096) (lf 7046750217) (lf 7046750217)) (node (lf 117112149942421) (lf 828744804740546580) (lf 117112149942421) (lf 117112149942421)) (lf 111830139851395718072385586)) (node (node (lf 79174300680324) (lf 125354526933016) (lf 79174300680324) (lf 79174300680324)) (node (lf 135252682408102) (lf 9371954912317672259668) (lf 135252682408102) (lf 135252682408102)) (node (lf 761933) (lf 8191246163922941165590) (lf 761933) (lf 761933)) (lf 3178765)) (node (node (lf 117108257235091) (lf 15704342586) (lf 117108257235091) (lf 117108257235091)) (node (lf 12027664488512300269574) (lf 9150666047623862812768) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772442819) (lf 909828290939273254) (lf 15772442819) (lf 15772442819)) (lf 3342667)) (node (node (lf 2214846491) (lf 131957099724906) (lf 2214846491) (lf 2214846491)) (node (lf 5436465223) (lf 792708308187611144) (lf 5436465223) (lf 5436465223)) (lf 7315693645) (lf 3391869))) (node (node (node (lf 1597603) (lf 1026937269984591883) (lf 1597603) (lf 1597603)) (node (lf 1053937981793255562) (lf 8634031101774372962380) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804653068487) (lf 720657310145576980) (lf 135804653068487) (lf 135804653068487)) (lf 16712130791)) (node (node (lf 1695889) (lf 8412634115505134338072) (lf 1695889) (lf 1695889)) (node (lf 69823350956079) (lf 8634058128869695373398) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862875) (lf 792718202718519322) (lf 140202833862875) (lf 140202833862875)) (lf 3293463)) (node (node (lf 10671546515) (lf 117661435084876) (lf 10671546515) (lf 10671546515)) (node (lf 114362498449544) (lf 9372063014101892137072) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029942616135) (lf 936849889374634032) (lf 61029942616135) (lf 61029942616135)) (lf 3178841)) (node (node (lf 14966579355) (lf 1117004865827602490) (lf 14966579355) (lf 14966579355)) (node (lf 14966972615) (lf 828743704692031500) (lf 14966972615) (lf 14966972615)) (lf 132507192090831) (lf 981868290979348504))) (node (node (node (lf 10000375941) (lf 1008926169741606919) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 9150593979034708475980) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 999880487445659668) (lf 66526963769429) (lf 66526963769429)) (lf 16712122552)) (node (node (lf 2214731785) (lf 8634040080386325397528) (lf 2214731785) (lf 2214731785)) (node (lf 13356277955) (lf 9371981935014948159574) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194654) (lf 792721501253402656) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260711)) (node (node (lf 10330573015638421454856) (lf 136353669906516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 129206375243971) (lf 6493920521460625080328) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108016365720617126) (lf 104465953521726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3514795)) (node (node (lf 88521290481808) (lf 1080987063388209210) (lf 88521290481808) (lf 88521290481808)) (node (lf 16174948557) (lf 7010456379322219577356) (lf 16174948557) (lf 16174948557)) (lf 8855513644349823500462) (lf 14630871130))) (node (node (node (lf 9739988966106397196292) (lf 1144039658134208523) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131953275027600) (lf 8634040113371674230868) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245001371) (lf 720658410730946582) (lf 122610245001371) (lf 122610245001371)) (lf 140204310388959)) (node (node (lf 7674638256168252833928) (lf 9150611964845915668504) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11953940565911115702276) (lf 9150621008329054142554) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101313232) (lf 828759099465662500) (lf 15101313232) (lf 15101313232)) (lf 3440961)) (node (node (lf 85232590957989897410068490) (lf 139652607492186) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535388872717) (lf 720650714149552136) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261412394) (lf 909831585313407038) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342703)) (node (node (lf 1017906985415508131) (lf 1144026463994478656) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14698586323) (lf 792710506137124876) (lf 14698586323) (lf 14698586323)) (lf 16175186096) (lf 17046683655)))) (node (node (node (node (lf 548899) (lf 954875280517398604) (lf 548899) (lf 548899)) (node (lf 7046832137) (lf 1080989262411497536) (lf 7046832137) (lf 7046832137)) (node (lf 117112082825364) (lf 675621314945531924) (lf 117112082825364) (lf 117112082825364)) (lf 16510632146)) (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (node (lf 1515673) (lf 9150611997831264501844) (lf 1515673) (lf 1515673)) (node (lf 69825498701915) (lf 82470352125974) (lf 69825498701915) (lf 69825498701915)) (lf 3162383)) (node (node (lf 14295441557) (lf 13690830912) (lf 14295441557) (lf 14295441557)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 101166210678822) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 2080595991) (lf 139654083887216) (lf 2080595991) (lf 2080595991)) (node (lf 6375989323) (lf 936849886690279432) (lf 6375989323) (lf 6375989323)) (lf 69826572574823) (lf 3506557))) (node (node (node (lf 2483101701) (lf 1053958868151468043) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 8043744298613848326220) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951430) (lf 747678908983590932) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114783959)) (node (node (lf 1302663) (lf 7896161310237346398232) (lf 1302663) (lf 1302663)) (node (lf 11732696719070832476190) (lf 8412724221582542372950) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025162911) (lf 7453340374375221149722) (lf 123710025162911) (lf 123710025162911)) (lf 3277083)) (node (node (lf 1253401) (lf 126457528238156) (lf 1253401) (lf 1253401)) (node (lf 13960249480) (lf 101166210834470) (lf 13960249480) (lf 13960249480)) (node (lf 108203214782563847118798918) (lf 855780693203468336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835)) (node (node (lf 1318945) (lf 1035944469373550650) (lf 1318945) (lf 1318945)) (node (lf 62128917192781) (lf 7453151215494289850380) (lf 62128917192781) (lf 62128917192781)) (lf 132507192058031) (lf 475143))) (node (node (node (lf 13221666949) (lf 1035947770391609434) (lf 13221666949) (lf 13221666949)) (node (lf 16040452263) (lf 8634112166567665778764) (lf 16040452263) (lf 16040452263)) (node (lf 12691792317210438565912) (lf 6493947550754970746902) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 1007707)) (node (node (lf 5436088337) (lf 8265123213309972791320) (lf 5436088337) (lf 5436088337)) (node (lf 13624729795) (lf 9150666042126304673878) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 101165807894560) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 88520954929289) (lf 125358687682646) (lf 88520954929289) (lf 88520954929289)) (node (lf 8043708269824413548682) (lf 5903633718300100444168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047274597) (lf 1071965575314260038) (lf 7047274597) (lf 7047274597)) (lf 3424613)) (node (node (lf 1008894837821472912) (lf 1117018059967332410) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 132505178579089) (lf 693631315408535564) (lf 132505178579089) (lf 132505178579089)) (lf 1974385) (lf 15301640199))) (node (node (node (lf 684626317392527492) (lf 1144040758518464614) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1515669) (lf 8265123246295321624660) (lf 1515669) (lf 1515669)) (node (lf 122060489179290) (lf 828753600967917590) (lf 122060489179290) (lf 122060489179290)) (lf 140204243140798)) (node (node (lf 1812127763) (lf 8855491081263790243864) (lf 1812127763) (lf 1812127763)) (node (lf 117111747289283) (lf 9371999951612480929882) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101198496) (lf 936849888569327652) (lf 15101198496) (lf 15101198496)) (lf 3195205)) (node (node (lf 119857371897994) (lf 131956428636256) (lf 119857371897994) (lf 119857371897994)) (node (lf 100344827939109294114947084) (lf 738665111585325064) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407411962027) (lf 936857581124190278) (lf 131407411962027) (lf 131407411962027)) (lf 3391859)) (node (node (lf 125355399856260) (lf 1026937269984591936) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430134467) (lf 101164465717260) (lf 14430134467) (lf 14430134467)) (lf 974965) (lf 125351036928011)))) (node (node (node (node (lf 1597573) (lf 1117004867103031372) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 1117019159478976576) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232775720983) (lf 7674539170375017906196) (lf 52232775720983) (lf 52232775720983)) (lf 2023543)) (node (node (lf 385055) (lf 1026904284635594776) (lf 385055) (lf 385055)) (node (lf 34638576050203) (lf 9150621005030519259220) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 828750302701420570) (lf 69825364451415) (lf 69825364451415)) (lf 3293455)) (node (node (lf 10256524826167014998022) (lf 15033172032) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15503843527) (lf 9372026978707803340900) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304034852) (lf 8781442906086034505770) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375445)) (node (node (lf 6375596055) (lf 123151745286202) (lf 6375596055) (lf 6375596055)) (node (lf 7449862223) (lf 1071931485487693832) (lf 7449862223) (lf 7449862223)) (lf 69826438324327) (lf 3408255))) (node (node (node (lf 4630618117) (lf 981902375571374166) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 9371909871923351961676) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553853078) (lf 101165002588180) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023639)) (node (node (lf 1695903) (lf 8486457120597125791768) (lf 1695903) (lf 1695903)) (node (lf 35738356162593) (lf 9150593984532266614870) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612375) (lf 84669375381530) (lf 140202699612375) (lf 140202699612375)) (lf 3490077)) (node (node (lf 18143619768329) (lf 139651667968076) (lf 18143619768329) (lf 18143619768329)) (node (lf 58829979639883) (lf 8255242328) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941383) (lf 936845485422542896) (lf 135805726941383) (lf 135805726941383)) (lf 3162463)) (node (node (lf 4362346521) (lf 1026938369496236090) (lf 4362346521) (lf 4362346521)) (node (lf 12396716473473078755344) (lf 666609717644263436) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 131407411994831) (lf 524299))) (node (node (node (lf 319495) (lf 1026943869671735392) (lf 319495) (lf 319495)) (node (lf 7583703087) (lf 8855491109851092566092) (lf 7583703087) (lf 7583703087)) (node (lf 1794139) (lf 6493974572352735019030) (lf 1794139) (lf 1794139)) (lf 893021)) (node (node (lf 11879456909) (lf 8412724187497681911832) (lf 11879456909) (lf 11879456909)) (node (lf 15235375299) (lf 8634085152666482901082) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 891800694129475616) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 101715631349897) (lf 136353804124246) (lf 101715631349897) (lf 101715631349897)) (node (lf 8634058124478159274122) (lf 828744803935240200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642341) (lf 114361558040656) (lf 66528037642341) (lf 66528037642341)) (lf 3359083)) (node (node (lf 2886000675) (lf 1117019159478976570) (lf 2886000675) (lf 2886000675)) (node (lf 132506252353681) (lf 7674566187574735667212) (lf 132506252353681) (lf 132506252353681)) (lf 62129722695761) (lf 15436177510))) (node (node (node (lf 352267) (lf 1144042956669141003) (lf 352267) (lf 352267)) (node (lf 12819308711) (lf 8855419056655101018196) (lf 12819308711) (lf 12819308711)) (node (lf 6241869909) (lf 792716004769005590) (lf 6241869909) (lf 6241869909)) (lf 3449251)) (node (node (lf 10403111059) (lf 9372026936926361485336) (lf 10403111059) (lf 10403111059)) (node (lf 13758931077) (lf 8486529217773582450784) (lf 13758931077) (lf 13758931077)) (node (lf 7181492323) (lf 828755801064947750) (lf 7181492323) (lf 7181492323)) (lf 3211591)) (node (node (lf 2214813709) (lf 128658162139236) (lf 2214813709) (lf 2214813709)) (node (lf 114912724033677) (lf 828753600028393480) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139946) (lf 936859780147445834) (lf 130857656139946) (lf 130857656139946)) (lf 3424633)) (node (node (lf 15503515811) (lf 1026938369496236096) (lf 15503515811) (lf 15503515811)) (node (lf 8043744303020015894674) (lf 7453376395475658784780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974947) (lf 131950724382778))))) (node (node (node (node (node (lf 155653) (lf 117657073008704) (lf 155653) (lf 155653)) (node (lf 7046750245) (lf 1026943867054456896) (lf 7046750245) (lf 7046750245)) (node (lf 102762974726248130400632852) (lf 5682272796012252938260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 811091)) (node (node (lf 1663115) (lf 116558433779736) (lf 1663115) (lf 1663115)) (node (lf 12819161239) (lf 8634085149367948017748) (lf 12819161239) (lf 12819161239)) (node (lf 794717) (lf 101165136805910) (lf 794717) (lf 794717)) (lf 3227913)) (node (node (lf 5704458261) (lf 14630469690) (lf 5704458261) (lf 5704458261)) (node (lf 125908377182341) (lf 9150621011627589025888) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 855785095410728998) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 1279072873855795212) (lf 131956831289446) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 114362968211596) (lf 828759097586614280) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315742797) (lf 130849266532440) (lf 7315742797) (lf 7315742797)) (lf 3187075))) (node (node (node (lf 1597579) (lf 981901276328181844) (lf 1597579) (lf 1597579)) (node (lf 1053937981793255562) (lf 8265096220299510841420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122609976631495) (lf 7305631310497920057364) (lf 122609976631495) (lf 122609976631495)) (lf 8523800663)) (node (node (lf 1187975) (lf 7896125281440327368728) (lf 1187975) (lf 1187975)) (node (lf 1564735) (lf 9150666041026793046100) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 8191075029336124031002) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211543)) (node (node (lf 10268893331) (lf 16643981376) (lf 10268893331) (lf 10268893331)) (node (lf 14027382921) (lf 9372063008604333998182) (lf 14027382921) (lf 14027382921)) (node (lf 125909249589412) (lf 909820590197129258) (lf 125909249589412) (lf 125909249589412)) (lf 3539285)) (node (node (lf 14966595743) (lf 1026932871938015290) (lf 14966595743) (lf 14966595743)) (node (lf 13893198023) (lf 6124985642184786214924) (lf 13893198023) (lf 13893198023)) (lf 110621361574202983892762670) (lf 10201653272))) (node (node (node (lf 10000343173) (lf 1117010364661170262) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 9150566957436944203852) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 891794097059708948) (lf 66526963769431) (lf 66526963769431)) (lf 1693419988130267224)) (node (node (lf 2214731789) (lf 8265105198911463276568) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 9150611998930776129622) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 828753601639006240) (lf 140202699579551) (lf 140202699579551)) (lf 3326241)) (node (node (lf 48929945329673) (lf 126458065109076) (lf 48929945329673) (lf 48929945329673)) (node (lf 120410416455883) (lf 5534689829625983565832) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365720846502) (lf 891817192172601406) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408225)) (node (node (lf 87046201075363972919787536) (lf 1117012562409111610) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 16174948559) (lf 675616916899020812) (lf 16174948559) (lf 16174948559)) (lf 140203773452463) (lf 14228217940))) (node (node (node (lf 1630343) (lf 1080989262411497479) (lf 1630343) (lf 1630343)) (node (lf 11879694480) (lf 8265105231896812109908) (lf 11879694480) (lf 11879694480)) (node (lf 104576584816600607743361050) (lf 7674566193072293806102) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14093884496544902529086)) (node (node (lf 11879587985) (lf 9371954879332323426328) (lf 11879587985) (lf 11879587985)) (node (lf 11953868503918561476612) (lf 9150612001129799385178) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600452128) (lf 747687704002871332) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309887)) (node (node (lf 828750302635262088) (lf 128657491050586) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 44535388921869) (lf 6493974564656153624584) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 122058139566174) (lf 61030076604459) (lf 61030076604459)) (lf 3162479)) (node (node (lf 11476983971) (lf 1144050653250650170) (lf 11476983971) (lf 11476983971)) (node (lf 5704933443) (lf 6494019602851450667020) (lf 5704933443) (lf 5704933443)) (lf 13577312604388730732592) (lf 16643981319)))) (node (node (node (node (lf 548875) (lf 131948912050187) (lf 548875) (lf 548875)) (node (lf 3288637449) (lf 1144037459110920256) (lf 3288637449) (lf 3288637449)) (node (lf 14295908548) (lf 7010438369321756573716) (lf 14295908548) (lf 14295908548)) (lf 2023651)) (node (node (lf 918813498284261508) (lf 126454038577176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135252682408086) (lf 8486529211176512684116) (lf 135252682408086) (lf 135252682408086)) (node (lf 1826911) (lf 891795196571336726) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 14295408787) (lf 16107044922) (lf 14295408787) (lf 14295408787)) (node (lf 12027736546106338197510) (lf 9372026976508780085344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442787) (lf 936849888703545382) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (node (lf 6376005711) (lf 8781442887394336833544) (lf 6376005711) (lf 6376005711)) (lf 1957999) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 1026937272601968724) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 8855392030659290234956) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 720657311219318804) (lf 122609976533143) (lf 122609976533143)) (lf 16712130775)) (node (node (lf 1302667) (lf 8633995044390051610648) (lf 1302667) (lf 1302667)) (node (lf 69823350956063) (lf 8855419057754612645974) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195679) (lf 792718203792261146) (lf 123710025195679) (lf 123710025195679)) (lf 3326231)) (node (node (lf 14429642899) (lf 119860458373196) (lf 14429642899) (lf 14429642899)) (node (lf 114362498449544) (lf 666609718919331852) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029942616103) (lf 101166881636400) (lf 61029942616103) (lf 61029942616103)) (lf 3277145)) (node (node (lf 12819095703) (lf 1144026463994478650) (lf 12819095703) (lf 12819095703)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (lf 132507192090799) (lf 1053925885017407512))) (node (node (node (lf 11074117765) (lf 1008926169741606923) (lf 11074117765) (lf 11074117765)) (node (lf 12819226795) (lf 9371954907919625748556) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 81370840498196) (lf 53332287332377) (lf 53332287332377)) (lf 2039992)) (node (node (lf 3288473609) (lf 8855401009271242670104) (lf 3288473609) (lf 3288473609)) (node (lf 13624713411) (lf 8855491115348650704982) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 8191147090228696973344) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3309863)) (node (node (lf 10330573015638421438472) (lf 139652204838996) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 129207314784459) (lf 828743704423596040) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870067985174806694) (lf 936856486981271620) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539297)) (node (node (lf 1008894837821472912) (lf 1117015860944044090) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027432081) (lf 7305604284502109274124) (lf 14027432081) (lf 14027432081)) (lf 9372026984762365821102) (lf 15033491552))) (node (node (node (lf 9731907717) (lf 1053968765970890854) (lf 9731907717) (lf 9731907717)) (node (lf 16107577488) (lf 8855401042256591503444) (lf 16107577488) (lf 16107577488)) (node (lf 120410684874907) (lf 6493992586751244533782) (lf 120410684874907) (lf 120410684874907)) (lf 140203773386943)) (node (node (lf 1204243) (lf 9371972893730832941080) (lf 1204243) (lf 1204243)) (node (lf 13758931139) (lf 9371981937213971415130) (lf 13758931139) (lf 13758931139)) (node (lf 15101313184) (lf 792723700276658212) (lf 15101313184) (lf 15101313184)) (lf 3522881)) (node (node (lf 120407194820755) (lf 125359358771296) (lf 120407194820755) (lf 120407194820755)) (node (lf 51132727140365) (lf 6125057697579801018376) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288167125515646877738) (lf 104460584681534) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408241)) (node (node (lf 1351717) (lf 963886874261880896) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 792710507210866700) (lf 14295916739) (lf 14295916739)) (lf 132507124760752) (lf 17046683659)))) (node (node (node (node (lf 1138821) (lf 981896878281670732) (lf 1138821) (lf 1138821)) (node (lf 1333122667527847944) (lf 1117018059967332416) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 14295793812) (lf 828747003763834900) (lf 14295793812) (lf 14295793812)) (lf 991349)) (node (node (lf 385041) (lf 1053925882802421784) (lf 385041) (lf 385041)) (node (lf 2039993) (lf 9371972926716181774420) (lf 2039993) (lf 2039993)) (node (lf 53332690034719) (lf 999881587628425238) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 14295408773) (lf 14227767360) (lf 14295408773) (lf 14295408773)) (node (lf 14430036163) (lf 9150639028225121796196) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280644) (lf 1071957877524906022) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260753)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (node (lf 7449731147) (lf 101164197281800) (lf 7449731147) (lf 7449731147)) (lf 62129856897071) (lf 3539325))) (node (node (node (lf 4630585349) (lf 1080980468130512980) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 8412679180088710447180) (lf 7449485359) (lf 7449485359)) (node (lf 999917328870719638) (lf 792714904183635988) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089207)) (node (node (lf 1433735) (lf 8043735262827291246616) (lf 1433735) (lf 1433735)) (node (lf 17114325167) (lf 8486511197877514797142) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 855768597501820954) (lf 140202833862863) (lf 140202833862863)) (lf 3293467)) (node (node (lf 18143619768341) (lf 128656551526476) (lf 18143619768341) (lf 18143619768341)) (node (lf 1663051) (lf 101166881873968) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 8781505959779352690736) (lf 131407143526599) (lf 131407143526599)) (lf 3473755)) (node (node (lf 2214846489) (lf 1053958868151468090) (lf 2214846489) (lf 2214846489)) (node (lf 12396644407632502292496) (lf 7674512144379207122956) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 140203907735759) (lf 475147))) (node (node (node (lf 13221798021) (lf 1080983766665396314) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 8855473095452583051340) (lf 16040583343) (lf 16040583343)) (node (lf 12691900403601495457816) (lf 828747003898052630) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 1007675)) (node (node (lf 5436219409) (lf 8634058094784834912280) (lf 5436219409) (lf 5436219409)) (node (lf 14161600707) (lf 9372026971011221946454) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 999900283084193824) (lf 53332690051161) (lf 53332690051161)) (lf 3195179)) (node (node (lf 101715094462601) (lf 126458199326806) (lf 101715094462601) (lf 101715094462601)) (node (lf 8634004080183119200394) (lf 6051207670890045292552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642343) (lf 936859785516154954) (lf 66528037642343) (lf 66528037642343)) (lf 3457381)) (node (node (lf 123156108083344) (lf 1144039658134208570) (lf 123156108083344) (lf 123156108083344)) (node (lf 16175079633) (lf 6493974566855176880140) (lf 16175079633) (lf 16175079633)) (lf 62129856913489) (lf 15301640203))) (node (node (node (lf 1138699) (lf 1080992562489983082) (lf 1138699) (lf 1138699)) (node (lf 12416491669) (lf 8412697198885266473044) (lf 12416491669) (lf 12416491669)) (node (lf 120410617757850) (lf 747680007421476886) (lf 120410617757850) (lf 120410617757850)) (lf 140203706269886)) (node (node (lf 10134659219) (lf 9150638986443679940632) (lf 10134659219) (lf 10134659219)) (node (lf 125908377182403) (lf 9150666044325327929434) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 101166076461092) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 119857170497674) (lf 136354475212896) (lf 119857170497674) (lf 119857170497674)) (node (lf 114912724082885) (lf 738665112659066888) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 108858631192646) (lf 131407411765419) (lf 131407411765419)) (lf 3252619)) (node (node (lf 1368103) (lf 1035944469373550656) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 101164465848332) (lf 14430134419) (lf 14430134419)) (lf 958563) (lf 128649974464523)))) (node (node (node (node (lf 1204359) (lf 1144026463994478603) (lf 1204359) (lf 1204359)) (node (lf 10994520702000933650442) (lf 1117021358502264896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48934106488855) (lf 693635712381304852) (lf 48934106488855) (lf 48934106488855)) (lf 8523817079)) (node (node (lf 647199) (lf 1053925882802470936) (lf 647199) (lf 647199)) (node (lf 11585104751532957909034) (lf 9371981933915436531796) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418639) (lf 7010483408616565243930) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)) (node (node (lf 84023517438318590189256710) (lf 15301640256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15503909063) (lf 8855491124144743727206) (lf 15503909063) (lf 15503909063)) (node (lf 125909316706469) (lf 936849888971980842) (lf 125909316706469) (lf 125909316706469)) (lf 3391829)) (node (node (lf 6375858207) (lf 125351036977210) (lf 6375858207) (lf 6375858207)) (node (lf 14027448523) (lf 5534689831825006821388) (lf 14027448523) (lf 14027448523)) (lf 61030076833839) (lf 3441023))) (node (node (node (lf 2483200005) (lf 981902375839809622) (lf 2483200005) (lf 2483200005)) (node (lf 4228243495) (lf 8265123241897275113548) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 101165002719252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 1695919) (lf 8634031073187070640152) (lf 1695919) (lf 1695919)) (node (lf 175926223028272) (lf 9371954913417183887446) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099679) (lf 6125057710773940551712) (lf 122610245099679) (lf 122610245099679)) (lf 3522845)) (node (node (lf 48930482233367) (lf 117661971955796) (lf 48930482233367) (lf 48930482233367)) (node (lf 99739700883462732043010058) (lf 5460866824533992112136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 936845486496284720) (lf 135805726941351) (lf 135805726941351)) (lf 3244383)) (node (node (lf 6509830169) (lf 1053959967663112250) (lf 6509830169) (lf 6509830169)) (node (lf 14027448525) (lf 8781316788803793485836) (lf 14027448525) (lf 14027448525)) (lf 131407411994799) (lf 1138752))) (node (node (node (lf 581639) (lf 1080987065200279648) (lf 581639) (lf 581639)) (node (lf 62126769446959) (lf 9150639015030982262860) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232909905995) (lf 828750302432985110) (lf 52232909905995) (lf 52232909905995)) (lf 1711434936395595868)) (node (node (lf 14026940557) (lf 8486511163792654336024) (lf 14026940557) (lf 14026940557)) (node (lf 8338874188302428700867) (lf 8855446081551400173658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 999887084515426336) (lf 53332555735073) (lf 53332555735073)) (lf 3391803)) (node (node (lf 6789122479188201341064) (lf 139652339056726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1679437) (lf 675614716802023432) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 999913478834339920) (lf 7584161893) (lf 7584161893)) (lf 3391851)) (node (node (lf 3422904355) (lf 1144040757645852730) (lf 3422904355) (lf 3422904355)) (node (lf 8855446076609906966672) (lf 720652912099065868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129454063665) (lf 15704612970))) (node (node (node (lf 614411) (lf 1144046255204073483) (lf 614411) (lf 614411)) (node (lf 12819308695) (lf 9150566961834990714964) (lf 12819308695) (lf 12819308695)) (node (lf 6241869901) (lf 8781442895090918227990) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 14161207443) (lf 524346) (lf 14161207443) (lf 14161207443)) (node (lf 15369674949) (lf 8855464099248444571744) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 828759099599880230) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 1812111373) (lf 131956697071716) (lf 1812111373) (lf 1812111373)) (node (lf 114362968260804) (lf 747672310840082440) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857655943338) (lf 111057654448202) (lf 130857655943338) (lf 130857655943338)) (lf 3449251)) (node (node (lf 15503581351) (lf 1035945568885194816) (lf 15503581351) (lf 15503581351)) (node (lf 1744981) (lf 891789699013197836) (lf 1744981) (lf 1744981)) (lf 974931) (lf 136348770959418))))) (node (node (node (node (node (lf 548869) (lf 119856096297024) (lf 548869) (lf 548869)) (node (lf 3288653833) (lf 1035951066443415616) (lf 3288653833) (lf 3288653833)) (node (lf 102762974726246480931749908) (lf 5903633724897170210836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 811059)) (node (node (lf 9887797105876965343236) (lf 117657945423896) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16577454247) (lf 8855446078252865290324) (lf 16577454247) (lf 16577454247)) (node (lf 6241820749) (lf 101165136936982) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 10182981044251920580612) (lf 15033172026) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412670172895966150788) (lf 9371981940512506298464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 882806693175001126) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 1279072873453092876) (lf 136354877866086) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1695823) (lf 792708307113869320) (lf 1695823) (lf 1695823)) (lf 7584194661) (lf 3219847))) (node (node (node (lf 1335443) (lf 1008922874092453972) (lf 1335443) (lf 1335443)) (node (lf 128654538793098) (lf 8412670172889455689804) (lf 128654538793098) (lf 128654538793098)) (node (lf 122609976631447) (lf 7453205263087864905748) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679)) (node (node (lf 1302673) (lf 8043699234030272217112) (lf 1302673) (lf 1302673)) (node (lf 35738356244511) (lf 9372062998708729348180) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195735) (lf 828753601236353050) (lf 123710025195735) (lf 123710025195735)) (lf 3227927)) (node (node (lf 10671562903) (lf 17046683712) (lf 10671562903) (lf 10671562903)) (node (lf 14027366537) (lf 9150666053121420951658) (lf 14027366537) (lf 14027366537)) (node (lf 15369535652) (lf 93465468403754) (lf 15369535652) (lf 15369535652)) (lf 3359063)) (node (node (lf 10671579287) (lf 1053954470104891450) (lf 10671579287) (lf 10671579287)) (node (lf 14966972619) (lf 6272559594774731063308) (lf 14966972619) (lf 14966972619)) (lf 132507192090855) (lf 10200743947))) (node (node (node (lf 11074084997) (lf 1144031961552699403) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8412724216084984234060) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348761) (lf 7674755343157132083220) (lf 53332287348761) (lf 53332287348761)) (lf 2040054)) (node (node (lf 3288473613) (lf 8412679151501408124952) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 9371972927815693402198) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194702) (lf 747685504979615776) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162407)) (node (node (lf 48930482233353) (lf 128657088397396) (lf 48930482233353) (lf 48930482233353)) (node (lf 129206509478091) (lf 5903624711100845686792) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071983720075411622) (lf 936853188446388286) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3440993)) (node (node (lf 123705863954585) (lf 1144034160575987770) (lf 123705863954585) (lf 123705863954585)) (node (lf 132506252353743) (lf 8781325796003048243212) (lf 132506252353743) (lf 132506252353743)) (lf 9372026984762366017742) (lf 14362001419))) (node (node (node (lf 1122313) (lf 1117018061242564708) (lf 1122313) (lf 1122313)) (node (lf 16107577518) (lf 8412679184486756958292) (lf 16107577518) (lf 16107577518)) (node (lf 122610245066955) (lf 720658409657204758) (lf 122610245066955) (lf 122610245066955)) (lf 14093884496544902398014)) (node (node (lf 14027071633) (lf 8634103130781108699160) (lf 14027071633) (lf 14027071633)) (node (lf 11953940561512599404548) (lf 9371972930014716657754) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944727638820388896) (lf 747687705076613156) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3350935)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (node (lf 42336231399437) (lf 828750301493461000) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609034) (lf 130854232637544) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3285391)) (node (node (lf 15235080355) (lf 1026932871938015296) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 7305703363693911605260) (lf 6107619411) (lf 6107619411)) (lf 132507191877809) (lf 16643981323)))) (node (node (node (node (lf 286739) (lf 136348770959424) (lf 286739) (lf 286739)) (node (lf 7046832165) (lf 1035953265466703936) (lf 7046832165) (lf 7046832165)) (node (lf 14295908500) (lf 675621313871790100) (lf 14295908500) (lf 14295908500)) (lf 2023635)) (node (node (lf 112159850864778) (lf 131951596797976) (lf 112159850864778) (lf 112159850864778)) (node (lf 135252279607446) (lf 8634103163766457532500) (lf 135252279607446) (lf 135252279607446)) (node (lf 53332690034775) (lf 909809595080851478) (lf 53332690034775) (lf 53332690034775)) (lf 3244301)) (node (node (lf 10268876933) (lf 16643981370) (lf 10268876933) (lf 10268876933)) (node (lf 12027736550504384708614) (lf 9372063005305799114848) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8634112179769926238370) (lf 101166210547750) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178833)) (node (node (lf 4228128799) (lf 139653681234026) (lf 4228128799) (lf 4228128799)) (node (lf 7449747535) (lf 855785093397463048) (lf 7449747535) (lf 7449747535)) (lf 62129856929895) (lf 3441021))) (node (node (node (lf 872488965) (lf 1035944469373550599) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068439) (lf 6494001592850987663380) (lf 135804653068439) (lf 135804653068439)) (lf 2040055)) (node (node (lf 1433739) (lf 9150503878454858579992) (lf 1433739) (lf 1433739)) (node (lf 11732417495893935505438) (lf 9150566962934502342742) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025162959) (lf 936849887898239002) (lf 123710025162959) (lf 123710025162959)) (lf 3424537)) (node (node (lf 14429708439) (lf 123158993305676) (lf 14429708439) (lf 14429708439)) (node (lf 13289160840) (lf 87968782811168) (lf 13289160840) (lf 13289160840)) (node (lf 57731273252903) (lf 101166881767472) (lf 57731273252903) (lf 57731273252903)) (lf 3342681)) (node (node (lf 14966579351) (lf 981901273039798330) (lf 14966579351) (lf 14966579351)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (lf 140203907735783) (lf 1116976279800709144))) (node (node (node (lf 13221601413) (lf 1008926172627337306) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 9150611993433217990732) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 999880488116797460) (lf 66526426865689) (lf 66526426865689)) (lf 1040507)) (node (node (lf 5435957257) (lf 9150548914451132366872) (lf 5435957257) (lf 5435957257)) (node (lf 14161584323) (lf 9150639020528540401750) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 792721502327144480) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3408169)) (node (node (lf 88520954929301) (lf 119861129461846) (lf 88520954929301) (lf 88520954929301)) (node (lf 129207314800843) (lf 666607517547266056) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454243941) (lf 936857586492899398) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)) (node (node (lf 123156108132504) (lf 1053967664244621370) (lf 123156108132504) (lf 123156108132504)) (node (lf 132506252353741) (lf 7674539165976971395084) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762097385646) (lf 15033171979))) (node (node (node (lf 10268778629) (lf 1080990363466727526) (lf 10268778629) (lf 10268778629)) (node (lf 3959840803) (lf 9150548947436481200212) (lf 3959840803) (lf 3959840803)) (node (lf 122060489244874) (lf 738672808166719510) (lf 122060489244874) (lf 122060489244874)) (lf 140204243271902)) (node (node (lf 1543675923) (lf 9150620972045170425880) (lf 1543675923) (lf 1543675923)) (node (lf 14295802051) (lf 8855491117547673960538) (lf 14295802051) (lf 14295802051)) (node (lf 123709957996704) (lf 792723701350400036) (lf 123709957996704) (lf 123709957996704)) (lf 3547567)) (node (node (lf 86871821664394) (lf 126458870415456) (lf 86871821664394) (lf 86871821664394)) (node (lf 59928820162573) (lf 6493992579054663139336) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288176132714901618730) (lf 909835983359918150) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457393)) (node (node (lf 15369281699) (lf 981901273039798336) (lf 15369281699) (lf 15369281699)) (node (lf 14295916691) (lf 8781442889593360089100) (lf 14295916691) (lf 14295916691)) (lf 132507124760752) (lf 17046790270)))) (node (node (node (node (lf 1204357) (lf 1008918476045942860) (lf 1204357) (lf 1204357)) (node (lf 1333122667527831560) (lf 1144039658134208576) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1761367) (lf 7010456383720266088468) (lf 1761367) (lf 1761367)) (lf 958565)) (node (node (lf 647185) (lf 954846689523925016) (lf 647185) (lf 647185)) (node (lf 16711622809) (lf 8634112170965712289876) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 1071939182069088278) (lf 69825498701911) (lf 69825498701911)) (lf 3244303)) (node (node (lf 954846693886673028) (lf 14362001472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15503777987) (lf 9371999957110039068772) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280612) (lf 91266445148198) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293521)) (node (node (lf 6375596059) (lf 112155286831162) (lf 6375596059) (lf 6375596059)) (node (lf 6375989319) (lf 101164197412872) (lf 6375989319) (lf 6375989319)) (lf 69826572574799) (lf 3359103))) (node (node (node (lf 1409392645) (lf 1117009265149542484) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 8634040108973627719756) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 792714905257377812) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577781975)) (node (node (lf 1695879) (lf 8265096191712208519192) (lf 1695879) (lf 1695879)) (node (lf 17114325151) (lf 8634085150467459645526) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 891797395594592282) (lf 140202833862815) (lf 140202833862815)) (lf 3375389)) (node (node (lf 13745439023113) (lf 131955086458956) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829174317131) (lf 101166881923120) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407143526567) (lf 891809490222497840) (lf 131407143526567) (lf 131407143526567)) (lf 3490139)) (node (node (lf 4362346527) (lf 1080980466318344250) (lf 4362346527) (lf 4362346527)) (node (lf 12396716465226540220432) (lf 666609716570521612) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140203907735727) (lf 1138746))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498008) (lf 7010456384819777716246) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 1007725)) (node (node (lf 9731940489) (lf 9150566928849641881624) (lf 9731940489) (lf 9731940489)) (node (lf 15235342531) (lf 9372062999808240975958) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018385) (lf 101165808025632) (lf 53332690018385) (lf 53332690018385)) (lf 3260715)) (node (node (lf 88520954912905) (lf 128657222615126) (lf 88520954912905) (lf 88520954912905)) (node (lf 8634058124478226456714) (lf 6124994647185017716744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584161895) (lf 111063023157322) (lf 7584161895) (lf 7584161895)) (lf 3506533)) (node (node (lf 2617548835) (lf 1053968763756265530) (lf 2617548835) (lf 2617548835)) (node (lf 15101206673) (lf 828750301761896460) (lf 15101206673) (lf 15101206673)) (lf 62129856913457) (lf 15301959780))) (node (node (node (lf 106507) (lf 1080992562758418538) (lf 106507) (lf 106507)) (node (lf 1351829) (lf 8486484175180238897236) (lf 1351829) (lf 1351829)) (node (lf 999919527894007962) (lf 765694407004733462) (lf 999919527894007962) (lf 999919527894007962)) (lf 1148553160883421374)) (node (node (lf 10403094675) (lf 9371999915328597213208) (lf 10403094675) (lf 10403094675)) (node (lf 14295867589) (lf 9372026973210245202010) (lf 14295867589) (lf 14295867589)) (node (lf 6913040483) (lf 90166933520420) (lf 6913040483) (lf 6913040483)) (lf 3260741)) (node (node (lf 981871590588432522) (lf 139653010145376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 114912724082829) (lf 8781388844198808289288) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 999907975907491910) (lf 129207851638955) (lf 129207851638955)) (lf 3375481)) (node (node (lf 10847144907794593103878) (lf 1117009263874179136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569923) (lf 855760900920426508) (lf 14698569923) (lf 14698569923)) (lf 958515) (lf 128652189450298)))) (node (node (node (node (lf 1597575) (lf 963886874261880839) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 1117024657037197376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641372183) (lf 693635713455046676) (lf 52232641372183) (lf 52232641372183)) (lf 8121147495)) (node (node (lf 647215) (lf 1116976278525181976) (lf 647215) (lf 647215)) (node (lf 11585104751532957909018) (lf 8855491114249139077204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105784551419033653416149022) (lf 7305631313796454940698) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195157)) (node (node (lf 10256777027746147745798) (lf 15435874368) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8486466157489704943750) (lf 9150639029324633423974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369781444) (lf 101166479114282) (lf 15369781444) (lf 15369781444)) (lf 3424597)) (node (node (lf 10805829787) (lf 136347495432250) (lf 10805829787) (lf 10805829787)) (node (lf 14027448519) (lf 5682263784414951669772) (lf 14027448519) (lf 14027448519)) (lf 69826438291535) (lf 3473791))) (node (node (node (lf 4630683653) (lf 1008923970718318599) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 8412697194487219961932) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 855765298966937620) (lf 53332287348821) (lf 53332287348821)) (lf 13872496543863466164312)) (node (node (lf 7600842271574581133446) (lf 8855392002071987912728) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 175926223028256) (lf 8486529212276024311894) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202699612367) (lf 6493992592248802672672) (lf 140202699612367) (lf 140202699612367)) (lf 3178785)) (node (node (lf 48929945346057) (lf 119860995244116) (lf 48929945346057) (lf 48929945346057)) (node (lf 99740291179273090748661770) (lf 6124949611188743929864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 96764003287088) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 4362346513) (lf 1117010363385823290) (lf 4362346513) (lf 4362346513)) (node (lf 123709085573325) (lf 6493929530858903093260) (lf 123709085573325) (lf 123709085573325)) (lf 140203773485263) (lf 13691314252))) (node (node (node (lf 1122439) (lf 1117015860944044039) (lf 1122439) (lf 1122439)) (node (lf 4362477585) (lf 9150666036628746534988) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 2089087)) (node (node (lf 10805715081) (lf 8634085116382599184408) (lf 10805715081) (lf 10805715081)) (node (lf 1613893) (lf 9150593986731289870426) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 87967910264864) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 828750302635278484) (lf 123159932829786) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 44535388921925) (lf 675614717875765256) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121032805) (lf 114361558171728) (lf 8121032805) (lf 8121032805)) (lf 3441003)) (node (node (lf 11208532131) (lf 1117021358502264890) (lf 11208532131) (lf 11208532131)) (node (lf 1728595) (lf 6494001588452941152268) (lf 1728595) (lf 1728595)) (lf 13577312605488510992464) (lf 16107044871))) (node (node (node (lf 1155211) (lf 10201022488) (lf 1155211) (lf 1155211)) (node (lf 12416508055) (lf 9371927890719907987540) (lf 12416508055) (lf 12416508055)) (node (lf 761947) (lf 891813891356016662) (lf 761947) (lf 761947)) (lf 3514795)) (node (node (lf 14161240211) (lf 13690830906) (lf 14161240211) (lf 14161240211)) (node (lf 14295801989) (lf 9150612004428334268512) (lf 14295801989) (lf 14295801989)) (node (lf 15772459235) (lf 792724799788285990) (lf 15772459235) (lf 15772459235)) (lf 3260743)) (node (node (lf 2214764557) (lf 136354743648356) (lf 2214764557) (lf 2214764557)) (node (lf 936861435992506508) (lf 8191102041038283653128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207784521898) (lf 114356189331536) (lf 129207784521898) (lf 129207784521898)) (lf 3473785)) (node (node (lf 1035923583015338118) (lf 1117010363385823296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51133264076869) (lf 936825695286984716) (lf 51133264076869) (lf 51133264076869)) (lf 974899) (lf 139647305891898))))))
set_option maxRecDepth 524288 in
private def p28625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a823a5c7850ee51c163c287648ddf1e1438246ed8dde1bb2370c6ef0dc11af637786bc8e931d2c3a447378e961cda394c74b0e511c8e3a587228e1b1d2c38646bb8e961aea3b0c7710ec11d663b887588eab1dc43aa475b8f321d6a373c6e70ed51d0e37387428e5f1b9c39747198dce1c623a0c7410ed11cfe3b3873e8e5b1d9c39646c38ece1b0a379c7870de519763ca865c8f271e4c32e478b8f1619723c4c7890cb91e463c8865c8f1f1e3c32e4e1b81e6016470d4e4181ae010c70b46678c9e199a324c05f1c8118b631686489bbf020c6ef4de1810637826edc0831bb50d4e0428352812301fc0484355810a0d521acc08506b107fe03181fe8447020c111422581060892113c083044d367e0418d9e8453020c114408d80fe0232047c07f011d04c6030813082e302040b8416f810205ba0bac08102e918ae31586469d5f095471f4ead8a1600b2755c1a10395022e03f808a9d5318b43234dc189d23702753c04d1d4b01fc06c808a863f019418f4ea3834a1342750c3f108e93a7e2d486748dcb1d043724e9d92be125c4a7470b8dce1c2a74dc0471bad01ce02280729d330f2c1be4e9781de04d408d4e9580520c1a749c08103563a22748c1a1017d3a3e0ef81f29b430c7421c469981063682050c69901413a360238db89d1703a41cf80be9d1303a4743c3a1017d1a2e345808680e705440394e1d80ae028402b8e1c9d0b01ec71c4e838df21a02360c6c103893a061648e6e9cff1bec383c7870e0d387e0418243017d0d5e04283568dfb198425246978142387c08e469381421a4c34b87850eea1a0437e806b000e0c2a1adc08506b539f60318245017d38ee71d81c49cf7065403c80f31c7139e601780869cef015c1864e758e1e0eda34ec69d014139ce13a828c9ce3015c09d811c9cdf15941a04e6d89b63982735c6850e251dce34980a08c171e343b9860a9cd30a4c1464e6780ae00d40354e6589b60ee2371c7670dc51b663a086d88457020c1154e638492174237ac7750de91c0e37387028d171a2c05046958d2a02826d7c0a11b5e0ed2730c0a1077236be6d786929cbf09242f44e5d9c9e0b0272dc6850d1d087614d821c9cb3123c5804e57848e0ae272ac07b0439391e30a8e469ca70aa415e46dd8f1a1b72360c6a70d81394638c86e70d2138ce03f80db1c65393e3bd86ea9c9b1904725c65d0ef21e343c546d18ee21b42711c0a70166388a321c61507c6113c23d86428cff19fc3914e498e8e138a723c61d0c8139163cd87338f1a1cca3bdc77d0ef51a6e34d80a08e3b1e3438e46678c4a125c3334e4381b238323cbc7990f2e37ba720c0df02a601ca71fc3a3017d38f606b8e2e9c2b037c0e546d5843e028470a86d48da71e1436946c98eea1b2271dc6c10d0b1dd43424e3980b2028470f81228db71e6436d468d8f0e1a3271bcda30ccd38d630a8def1b4719746d187969c6701340454e318f0e1b52345c6930f0a1a2a717c07f0086022a716c697014138ae050830d0d2e38a63ba86fc9c4f0e9c2684e258592107c1894e23808a01ca710ce1d01411a9e3ba86a69c3f1a9c3ba86969c3b1a646e8811a9c1b01fc70646a38f0a1a8a707c0a11c1e1a02359c7670d65386e0c9811a9c33094414746c78f0a1b1a70bc05f00e508ae0f0822a8df31e1437c4e158f0e1a52709c0a11c1e1afa0b9c08102e51b2e05382648d531aa43b386ca9c231a8c3c286808d3f1e1c34f4dc981063842366c0851b9119e633c86cc8ebb1e343ae4e11849a089a0bbc08101f605da707c7850d253836025808a9c17018c12881df03fd1dbe2f0867d8cfa1dba704c61d0cca381e6c8863e9c0b02040bb4e03875613426c9c61d1b2538062d786709bff0bdc2064dfd83ce184a321c4050e46190c33fc67f0f0137ee24281bd09c537e6094828e830705a40c14def8c3a37b233dc77b0cf61bac15e44e58cba13946f7878a9bef18bc14ac2950c9137d66e5802c9be709844be4df189c21c746f7c78d0e8937b632786669bd718543214de98d721c7e3be871e8d6319fc35847318f321cc26f3c0e504c91c9e3cc87269bcb184c6f1c0270052143a6f0c24d0445377e12582249bbb0d341be47478ef61df43a34ddb83c2088a6ecc42d084a04026ebc05f01c201ca21dc2d30875375604283a505a60d6a6e7cdbf1b9e10e26e9c6ff1ba31d9c3544dcf834a36fc31984cc816f02c405b802c9b9b19743a9877d0f1d372e0f186129b930e9c1ad4dc781be06840a981ca9b8b0ebc05f4dc381f20fea6e0c3a11b7f06942644dbd8c56192a6ddc0df0342054c0e64db981be017c0ad80728e771e1439d41d5829e03d408b41cf83aa029c0e74db78c5219226dac0b903a136ce1da8db18df236be3c2870e887702141d28352886b10ec30784349b570c8421a44cb810a0b346d544c7899602ec2634dad874213326d5c375073a0d4a6d4c65d057a1e2c3c686e89b4f07c40f7802c9b4b118432e87311b471e643c44da1849e089a6cfc1e50445367630a86410a2e366e3bc87518f1a1d426ccc60f034e06a41464d978ca611f419c84649b2b0f0c1eb80be9b2719043328d918eee363e3cc87969b1b185431084490c850a5e14b864882e303fc0b84d8b9b162a1c2208ab89b1711142258a6c9b130fb41f7802c9b0f11e4329848f07ce118231fc6150c7d) (ReplayFast.packedGroup 6 0x1f72808c48b08fe20526d0c6371b41403e042807f079e0e02725c6151c95403627c8516a017021404084ab08e5392e7258f7aa0130f8c2025005810a02048024c05980a2e740bd8c06a00f0f842218404a00b0fac23a50038f2219f42ef476f8ede1e42800c7911fff1d5428a4ffd9b46199223bc08501020fc425d84769ff702140418ee29ff31f742c087e29fef124c2314ff5810a02047504e5b805e01ac72d87689fe719fc2024bcf82fe05e45e74f619ec21e3a7c6cf8d08053fc630a863f0ef2305e3a887650c02145a5e5cff1182e05fc5e54ff182f205ec5d64fef82fa2f727f6c24b03ca07fa708ce671c22046a7f5c2451fc93fa60f486129fcf1ccc3a284e29fcb077c0ff4fe3872a0b2429883129fc314c41884fdf9f320d6a7eec07d07261d2a7edc2131a253f6626b84a29faf188c3324fd581ca3f4e0d180be9fa303947e7c1a5017d3f361218dda9f9700a47d38d89022d3f2606f8ebe9f8f161c7cf47978f2e1dda7e2cd9b0c813f0e18a802c9f7301847dc4fc189f214627dfc5e11f7b19f43bf4f1f9e3e0c2a7ddcbb7027e2e72722ce4508c53ee603284349f6f039c06c8bb49f6b117c19e4fb38e921e4a7d8c083049a02fa7d7c4cb17653eb620084529f5703bc0798b9e8d2f016434b4fa980aa00b27d3c507043f18e430941d9845e076410f4fa5873214ac1864fa3848a09a2136c0db0119099e13680a904cd3e862c985570bc13e7e27b85169f3b0f8421f84049f3718743214f9987e211c27cbc2f708293e5617e840d0c22147a7c9c3eb1bfd3e461f5840c9f1f093c6ed4f8d8e461e4a7c5c49308f2138a7c4c3eb081d3e1e1a68f128adb160c2b64f858e3a1d4428a8605080515ae2c0856a9f070fac20942a185520a827bbc61d09fe0d342378f770af110f631d843c9f0318ec1464f7f85fa0fa42084f7d85fa10527bdc5610c813de61ea84f29eef163424686629eeb0fa42074f73860614927b8c0f702dd3dbe1e784f29edb18ec094828c8ad716442b54f6b89fe15e27b4c34d08dd3d9e35d87929ecb1c8c7b1c7811bd53d8638f84049ebf18746f54f5d849a0ae21b9c3b30b120dca7adc5030a0200b27acc3eb08dd3d5e03e807b0b0215aa0c2c185036613b27aac1a902dd3cc623d8f309ea716dc05f4f519c9e0afa7a7c3cf09d53d361ea84ea9e970ec47a4c1b309dd3d1e12a85ca9e8b11047a1ce4b1bd53d0616f837c9e7f06a47864f3d8642103279dc65d0bf237aa79cc4ff0a413cde725863e8adb01f403d856c9e6b1dec3af456d89f215b2799c3a90b953cc61f184649e5f18cc33b4f2d80fe036405f4f2b809e0232159c29b05650d5e1ab835b059a0e1275dc0e71d753ca60cf81709e4f06940738e868f0f016420f87871ba6048a792c5050af13c8e06383670076021a790c035061a3c7e741806a9e3b010c0464f1b8492179c1d185ca897312e41f8846e9e33069c234c0fb02dd05c623481709e2f175429585a29e2b066408d4f1387e2129c2374f1181ee3c3e0cf816e9e1b05bc0b980ff08dd3c2e0d081d29d5b14347564f0984923c0229dc5350a76184a783c50f0c253c1607281ca9e0702e40e54f018bce09aa77fc6350cdd3bf607281cb0172099277dc2d705aa184a77cc3e908193bde2da866e8d9702e43654ef581c20992779c3ab063d3bc61c6874a9ddf01840d680be9ddb00bc0354eeb89d2074a774c633096219ca773c5bf0cdd056607081589dcb13fc28f4ee38b5215f20acc04502b13b860aa8e9a9d2301847484edf847638b276ec03300d53b6e12381b11d113b660d88dc49daf173c2e685050afd3b561f48dfe9da7137c1da4ed1858a0c2a2d5c5ab017d3b3e12382649d5f06b40308eae8027004c1864ec5875e3b126e2c2551b893b3627f857e9d8b19b47624ecb8c660c742dc854a9d93372c0f94ec7883e048a73ac74b1ce93b1612a85ce82b3056470b4ec385960c7a760c4170a520c7a75fc0471c2d3af6162830c9d7713a40e84eb9873e0c7a75bc6330cdd3ad61ea85f09d670eb405f4eb1879617c274bc5870ec93a2e38783b49d0303741bd808c9cf7197473cc6ed057d0b4616882cf0c2539de0cb874a9ce318cc258866e9cdf037c732c1571c6f011470b4e358276386a712c0dd01151b8e026808a855f1b5c37182ae8d1701dc3454e098c9e38da10ec07b0439364e06783b48f330e34732479580fa39ba3c6c07d1d011bf61cd86fc8f1708f473d4787872638923c2c64f1c691df63278d928eeb063474b477380ca3a2a3b8c18d1ce11dae1c58e768ed301dc73c47678c9e3822035c05700d515be328856e8ad719442b5456d8ca215b22b4c6510ad1159e328856688c3194c23045198c2e1462043c077010d087e03d821e82d701e40b5430f80ba0c3a186c05d06190cfe03e833e86170174185431380ba0c4a188c05d062107de02d81f682470164091411d80b2047208fc059023d048602c81208237016408d433d80fa0cf2204c6190811101e30c8406880b1864202434180fa0d02320c6150c81198e3278662853b195414e44658ca61192231c65308c50a8e32a82a285431954150429f8caa0a7a322c6150c89100e30c84028ccb193c33246698c9e19a228dc6170a35145630b85148a2f185c28b407380c201ca357c77d0d5d1d4e3be87528ecb1e343c546a18eea)) (q (ReplayFast.packedGroup 6 0x416e310905aa22306a415c43cd879a02fa887c3f30059397672e8deaa21b04a421a51018c6e10ca305c65109f6187c3059100a2171c8c3ab510985b60b3428f50e18aaa43ec3ced0e10f39441e308860d0865441617c902882ef069c0bb51038e92139a86ec64f21b944063bc8640a1ff1d943bc864490eb21d41ad50fd89ee153c2c39000a1f7188c2c98662a1f3124c24b8a62a1ef370c30950f587ea184a879c3f5025a10f2878c493211543be2c18a048c87041432147478e8e1912876c7971bd543ae27d859b0add43a624b84e2a1cf1c8c3c0902ca1cb0be429250e3879a0bec1c250e18ef6391a7ebc5931fad437e0cf80bea1bb1d943bc8e46a1b718746ce4f358ef218fa44dc1bd113515ae79a856aa1b3070450f48b3888a22ca86bc19f03a1435612785cca0b711147a14107807e041a6efc3a91bbd414e0679052a0830b1c8204cc9a0b633227ecc38d1fb11e1e0cd8786856708e41594f1787323c5a651c5831945371603f8dc4807300e40434a5b832e296a7f0c3991fc13f561238fd4843b08e410e479981a61e623cac3950f291e361c8878c8dfb067437e477d8c2a1df27efc3891fbd17260d585c8a1a706ac5ec486f834221ba7e0c5831f813cf63198f3ca04716048114fa381c23e8a7e3c54f1f8d3e762408f9c9d77069475d477580b21dd23b4c0c30ed143461268dda8fff19543ff4171835605c26cfc24b1b3d433e05e8354a19b0ebc865c24f017d432633f8d8c820f100408346938d26000c0068f1e861f0b1418750c781ba023a862c3a9049e15d42e550c3875e06c433684cc8ff7076c3fd50c189763e627f7cd591ace159468f4ca385c23f025e8cbd11fde328a313c6270c42189459250bf8c7213f42a150bd81c209aa52bca9b05c2295a701c4251c05371602f80d71b8942ee26f83b89e3b035c78e50b9808a03d40a88116a16f07840f950b587d611c2859c1ab1ee1060e23f8182a163184c16890af8a1200b2703c61d1c0e198a7efc2c706be0cf26efc5751fbd07960f28ddea15b010428982e6a1573bfc15c45c9874e11ac26645c78b8e02f42e450a9848a07fa853c2331cc303542ee8e60a14b013c04550a38886111c2248a88a143162c28a509f823a1a9434f8106a13b11ec1f18402a137198c6c88dea8cf719ec3224fb39f66139a84cc3fb0c252f460bf817917a13d8e30782908e53066c20f811c8843188421087291ec5425e31d8290a12b18442094f49891a3d22849c77f0c89424624f87430d59423e3568743094542363108deaa1171e5c72346478c52191a844c13d031a071205ac0b5014a09aa804c47b2011421e2ba8224a10b1bfc7148dd11c5a002408e508389f2160c28b508189fa148283fc6110c1a10e25c5c0b5014a09925c0cb8b1701327e27e852497b311ac702454b89ee14522a3c54b0c1a151a5e6cbcd193e05f45ec4bcd82fe05e45e6507d8c3a198a83dc34d0af1418e3189062a0f30aa46f7507785920cf283ac66d052141ce2c3901ca0e30f84201506f84c20b02790c2c51e4141b61008203170d31d6031806100be2df463a813b198d41ae5ca813d16b541a60fb86a90245419e05a80b300c6018415c8288a0cb0af43d1c6ed0f452e2e1008b8aa0c7019403185af0a95418682d905f96c608245b2505d816a0294780505b8416084c6614b4b986e2d2c1058c2e9be337c42015059840e080c675505780c60184147505589fa1522829c6870dfe0c2c003806aa09f15d42bb8542a09718440f5401f8036007c012802b208b3624208504187120d7c19e82e50dea1c22664cccf040e33227dcc5bb0a0a150a577c2cd06a52ba631a867094b7117c0b54877832603cc091487587e621c616d861290df053c09847fb846e07da3f0c19902451b7e7a88644830b41047748e71096209540c287fb056e0da62758fb91b2906168208ee91ce2095430f887510e21f8415b886f163a16fc05f904b15d2413c15284b10bfe17f42fc861502d20a7c36f86e10d761cdc32e8465066a06141b48a5490eb41047748e710fc20adc825904f054a17fc2fe85f90c2a170c2dc8aef02d20a7c36f86e10d761cdc32e8465066a3ba4738825510ea21dc05f84b1030a296c1b4c3d109de3cb41c0418586d206123f0d0411ce2187c3f085c313091f863f1861b20823ba42588e7104aa412c2b182b70b96414c30a904f0b1a1f844b39045126d1f8682a83d10fc202fa82ac4ef07021f84796505386b6141c828c3f30c25413e820861b1e7a411c825d0410c360fc4258904b1f3141361d4857105b60d52825c4b120933c6421b4f3d896213ac1f48f3d0865411e23f848914f541162fc85fb06721614821c7910ec2159a820c62112b11cd63b08734a07f04c4148503d80c204c401080bea077018c0ff8023017d40e62d790378c6219ba81ac61f0c7d40ce1f490318c76184a75cc32f1d720cca817c4f90a2940b630e863e9f1f13fc7668f8f0af140ae1a68382a05313f428f50278c7610ca812c47909261182811c58f09f6159a810c2f1060200b274ac0171d29407e02780908fff193c32887ff1ff61fda602c1051809401e2448105200d38063188e00a03b3ecc271501b879213ca80cc7230805405e2438f4298470ce46c34785891a1e1260acc23182a05ec5d5501587920e02809c0850106162c2c287d71d9a) (ReplayFast.packedGroup 6 0x90c1115245834e04c2921c0550a3d49069148ece981f02ac132422983c208a25aec2cd00592d3e5ae8c2b169e04ec607523f80121d2a91ec0ef02392d7691e8b5d0282319a91ec135026e2da291dc2d906a548e6147828b035a04c291bd031238343d48e04d2d972a34b41038d0ea3f3029c8fc5235825237e47c0923384a207fa87fc61521fd48c615482bea3eb13fc7b5857f03c2489a8add1b308e941668fa915b14f9225e44b8b7120b2338a917c9f7055226e2916c28f245703f430952298152029c15c52278afe16b41114e81809e3a0287cc1af02c5340605480ab0ba12e164bb896b091e257244bc89717092e262e885ec96ff2e24680821316fd2e26104820b1711364612981fe93b718746c846639a4e35b414d8cba8c47198c334862313b60aa450d509b8c3a426a557c497155d29ce87c8a72a44b12042418a30912f08341008b7a86af225c1ab5223972e34bc1038d12a1eb18ec87a5097a186133426381af212d37e631d8df8a3a70aa414e4a7394ca126c53948d3a3a6234c24d88c491b3236424788d0970b33f482c8b848d270174349443d825e10f2910c0f90c25487e0d284cea43b068c15c521ba43233f41058b849597187c56552198412084c5bd50178c2a110480b52178b12392a3cec79d20f90d5e1ab89f6912f225c2208897089e2262907d20f0882113c461521587ee0d52909c24904d10ffe30e86171f8a0ffc86e521187560cc2905d20b0882113c465489793da112444b520f916a1124531520d954a23e42218ad286af27fc221889e86870e041ab83430d9924f649e8441089e221a49ec93d08922212905ca6b089222f2904c3e308f646ea903c94b12b6110c44852058662447470b52038c3a188456a52018c1e10328ffce6f065547f627c8566955b0f8c1f08aac9547193c3288aa2a3f70f8c1f089f8a37746ec3c451f9815613428fbc79b0cc947d61f183e714dd47ce1e883bf017d1cd639a8d96a3e31114533505b8c2a416a8cac65108fa46528f7c6370c2642be28390ae9d330bdc74c5175a2ea00b28f6c49b12a147ae22488e48d8b1c6436251e981a639d2876c61d21d9424e8498516a3cf1114225893c9b37160c6cd51e580aa3b228f1c31d065147862c1898ca3bf16bc81c85eb1db617a2849c755212540362c189469b3718fc6cd900ca3bb113c22088c4a3b7028439f849ea3b30c742a34e458c4a0f9c24d8e451bd93f9e3a98fc69b0f11e42238fe71b0d475e130855d0bc1444e88985810b0625f28eac493092e2ab28e9c493092e230a8e8c4f90ad1473e3288dcd205d4736329865112c90d1625f834508e5472e261831908690f361de83cc9d671cd42b3406580ca3aca8e4c02b07f544ce203910b205d44c68989132a38f3bec18f511b8c2e446a80cc2e12031471621b8439075613328e1c0ab099d36466f58d910cc947061f98da6a37f18c43384fbd87e644622f2cfbd0bc946f62c891829e830cd47a051bb8e62118a87dc49721f546e613085e0a36f1d943cd8662a36b193c3288b28a3670e9c1aa51b18ca21d928d7c4fd22a546b62da83c50bd146ae18e8330a32f07848cb5153863a44827a2c6211e8928968a98a24a35324a42c28946a34f0f8c6cb4a25944a120c23c8a22944b289423e8a72a34b13f410f4af38ca22bca8aac48d22a93fde1f18ff6a34725c42c2892ea343194c3288a78a33f120423d8adea33b11e453e4f438c2a3d0a8cdc891088e256a8ccc0ab09912296465833911493cee3c18f3aa22b44541c15197848608928cac7890e62365a8c9c2cd06a946464c785851275463e4c78581132524d649a85850b0224da8c6c9670b0225928c5c98d0b0a24e28c4c5c71ac1461e8328664a30b16044b951839f7e391a8c0c5930aaa177a703c497088a381a8bfc2530b9945f62c885670bf61992579c64f0ca62bca8bdce3d065945e616d851ea16318c4858498b892e37ea49ac935131545de1668358926b162449a51139316161c4bd4a4b8926444a522ca4508fa11e45254a4595be120c52251758c7245ce2848612a2e3126c2498abaa2df121423f8ade9e6f185479b4ab389362aca724ce491bd545b630f8b0694b3187430f8a58a2d718dc30951698b0624728b3c48b090a292a8b2c4850916291a8b1c639216145861f5805500a2104a8afc47f090a29ca7e2c5831f8a40ba80cd02f0eaf40643ab515d87c6456e1f08aaea2b311ec2438a3ea2af1d0438051558b36188c331515388f6121c2408a3ca2a30f542f6514f87aa13c2894d1290ead453624b8662a2971d64299513d8b1a44f272fce5f0be1398e73185f0a29318e4147514787e2409a7c6c6191f1945161e785e8a28718dc18e8432a2830f2c2f45127a24e0d5289fc04d012144f612b85ec90e30b64438513b8882112c55951318b0644c2893c0bd0156449a89cc5e90bd609140748264a26f0f542f45135876217c2899c97b0b1624d2898c5851261449e1329126a25f1224242848b144944b6026808ca257070473d51298e461022893c39d075217ba892c39d06a9448e57f843f1589448631b8542a23f0b4c1d28354a23b0ca40248330a237194427c85832087373428b4c038ca213e42c19042980330045f785dd180544663198612a22f07040dd88da8a9b18dc2a6501d891e407288ac35b073a0e12889c4971551))) (q (q (ReplayFast.packedGroup 6 0x27c2570c48515c14c4604180851d992b6e242847f15b53ade25d8eb6a61f18542aa876ea61b12143b2530b85c240ba984c4a709d54c1e077811ea60b1be43955303a2ae0c42741ce8325514c061c58db325510376197833101ba0dec79552ff819e399a97ec1c7096613b28e7c583239d130e2618ef687b70f6c47252fb9506114445d52f98896113c46e48e18896113c47052f799ce17a297ac3d90be1037606e80d706614a961eb88e5839213ca46cc03f2549234e46988d911c94bce31c8290a5e31414977c5b90af54bb607b90d2a5d706c426452e98caa36a2973c2b702614b9616c846706b54b8e910802ca5c30a2c14781ad245a40cc09852df87d6103c7c2c475216611ba79acf851e694b762dc8542a4ff099c6974d0386061032677d0f50059339e1d7927e898b18cc2628672970318c42dc854496eb339c5c08b7499cf339c103820319dd339e673820d1a0532560c9819719294b6e0c9818b032e31a296cc3e90c7604a421c52d7892641f2967cf7500a6103292cc3af18f1326e282925897934b3c64d8bc8a5ab03dc07c8470a5a70f3c1be52d18b4e3c92967c17f17914b36307828a995301ec03c8ca89e3f107478f517d831e034c34e479f8b8e172c1d786728beb19442c0879f0ec2159c8be85f51b451e7e3cf87910be61992675cceb19ea34bc1008d1299d733ac107820519f933ae675820919c541ae27580e709d9309630c84890ec930762ad91ce97af2f5c5d84c19976e30740bd8c2a97af30940bd8c1897932f5c0bc8bc8993705f464d4b11a0d615642af8561162141ae8358b190aae2c4a835c5530aba2c8a5f1c20717c531e612a85cc98df41ac0a3813b19092d665ac8147027631e25acd2cd16b12d565aa814718dd4b3609e8b8696ab2dcc09e8b54a59707fc1408dfca59303cc08e4fe99fd2088a963c3a708d62bba627cc4f083e3112962cfe91bc1315e0c78c56a587107422952c185920e4418652bf873a464a95ec1ab02dd1b060c686c102354aee19384f29b5b06bc6d6524581f6491295cc0df03a52bee57d8a8d08962c4a832c3a505a60c7a7ebcfd704c24192506c497113307040de889891434ae450681bd11414ae60e081bb11c94ade16d847508e2148c16691b2a2af455c2d145a58736169292ec34d08e9481e2558470a1cf113c2448f429cab04a40b1467f8cfe42323dfc389076d1026244810508110a5614a8df712710a562ac89330c721efc49582951272157c498902905be0bf44948489088241c439187811caa363444147bf8c721efc14a89388f7f1efc3e085590abe24cc49884fd246e420272ac5590ac224cc72a8936a0470f8422090e708093d5e149925d2469395614986390f7e1f042af8931205242041788da7024a0424147828d02be07f48ef921c910b185c7f885fb0bf2410a3acc61d0c9e3d0a16dc61108e211d416d91b28c170e9c1a9445d88ba222422588848a67252c4ba844d11211176228844f12810d8649e9206855f14142a2429987ea10e212dc47f0ec907762c8861d0c2a13ec723877d0f3a460c3bc877f033a098412d82630eba1d6433e8f57204615a4299918107260174164869d03ba1c2c30590dd08ba0d8419e41dd853207741578e54a56b01545ae5235852648d2947c441251e3d7a959c5310a5a3542856c35f21594ac614091c6a55f066c20d923ca55b0e5c76852ab871610747684e8781c6017c0d88e86a5530e44164830a83d3089c11181e90af14a9e07d90d29d8f066c76352a5858a4a8e20082e4a54313fc2bd529f8b5217aa94ec5a90af531be09d8c6ea5371a1c03547a38f4648c294cc4830ec94a5e19a8578a52b15d41aa529385fa147a6e6cdcd21413926240844b1c914a4609b813516d53fce7f9863ea51f1de438e9070a12b4254292528d84c23efa945c2fd205147f629f8d90856706541594f1f826a3c7a8e8c58323f9457e2c191d0a10b12248af502f8b0640ba6e2c1b11b8900e6063803893c3193c4e3486f8c9e2782317c0f510dd0a5e31782969f9700ac7e550738c2e41ca710c0591c41414e02c9084807b00f4162851308020ba278fc18d24791dc609d90531ba21dc400880051e3d37d60238df4982f185c60b5289837637a2943c6310b8a19c22f2c5e51ef54a161308da8a50718a414b528181ce38fa7a8cf510c813d4e2da8f529bd311fc1f18105080a37a40c1527f84923f4293ec4ab09dd398e0e0848509c530ee73185e894bb30ec593858914b930ee2c0858514bd2e5661d8b95026e32123cbc797205949ee05c80bb0b9949e603f8085070549de040808508e949d6096907ea4e704b414752718726117c83b526f824a0a3a936c60f02010bd628082f50a3d49ae23d8487102949a6306828ca4cf14f43095265891a13b2931c1b10571498631c8548a4bf120c82d517187d60fbc7024adf833e3812557d171155e2b7a828c5030a412b2e31d90508c4f189c5654b9999ee2e641018d16a4bb077c6fc42838506184a7ccc4a71f31496e8cd897493c3195432889e0938f194c32a89c6803f0bd400f52598b4e15ea92bcc0f0bd937b62ff8deca44b34042f64a8ba44a2a2c2438a4c96bb02145ae525585520a7a929c3a1099d494624084e6a49f028c0578264a49b0fc48184c0f817a303a925c243049215ea924c4ff2102169c7e6857aa48f) (ReplayFast.packedGroup 6 0x2cf411d8235174e2ea47e69354a6b72ed4074820d17514d669258b9ca6af0eb418f535584222e8a991c23304822ea45de80e9074639f2953c1992685488e0698be317be1c64356481981c220628fec0e51d21469e031861305a203f46c483fa9f470e24163833e9e4f0b241864f0997564a9c5ce8fa31762056c82f8bad177611d406f805f1d1a36e48d38ba326460064107922317522ed41228f091e4e07fc1408bbd176e10d45dc8677217e10743308ac69f47056c5dd8bab1d1a36e45d18019064a083c8fe8ba90bd23e8a953d13502b72e945dd92a71752056c74d8205174541a60cc8059001638b471c86c9001e07da005c009001641a29a9c22d048a2e940ed81f70d5221da9a8c18d031e2e741428bac9cdb0e34736534f976a038c9a6cb3d2697084c5dd534980be038405f5347831e08cc3a5534582de2e7a9a1c07b047238b29a0c20717494ce61058bba9f530b447d45337975609fc5ce47bf81aa1c4c3df85dd17754cd60d78130a65310645db5327871e2ef2974cba325cb083c5d452bf81c22ea41078bba9d0f0e5c7438bb8a54f2eac74682011745492e20e8bb6a447084459e83090762469c194415b82b62eaa8d3c0491b722eaa8cac0d50bba0ee28b5c57503c944d613f8baaa1770e9c97250a7824e0a3282fc27b1755405e1ba92be9d0f0e441c58bb3176a02147434f5581f63d5280ac2091775404607e821e9f334a9c5cf4f179fda2e9a373c2350bb203541c5805d042608241078b3d17562e945d18e8d04f62e845d6818f1f323e94161800d05921a748538e7517661b9c26d835d1e2e2ee42b191b29f33083c5d18213167a2eac7468ba104122e9413d8bad031e035411a838b00ba1c0471487411c5a3c5c03d856303ca2e9a7a9cbbb040a2e8c7708baa9daf05545d54ea1817e3d4c77b83a10bdd396e4768a9513aa37a45734df18b1624ea670c58b11053056227845115012f265e48c1499a710942158dfc98cb319426b8c6896cf334c5b3813f18b933264ca897708962532603c13f028a051c6034cb3922a246c22589248a6711742994c478c7610da619cc33188e0d9c5da4c3386d60d7c5d94c2f8276048260cc2c51f492c4e1d691fd0a7e00ac18f4a5794ae2c4a5f1c18d083a04825efc38b21752de626c8ab496eb01ec76b4b71896a3bda5b7c055060d2db60618e5a96d70d7c3df856516971c44383833e8f7f0d7c3df4b49819e0ee4735806a968708e473a42af8b4e0aba5a0c69720a62cfe008830a90bb217467a8d1304062e5a42ec85d041608145b8485d99c608445bd4855838e13b2429c85310aa2d041048b3e90ab082c1098bde90a72fb45f18b42909f486c91148419992417c5b5482d840a082c5bb4819848a0992409c1a503a520165a5880516a2081c6194805985e08245a4480396ea2014670880316ea20146708b6e901707fc148480596ea083c108820516f1200e1048b6c8faf492c3e8c5ad0bd51ede1388f388f0b12242458a288ab70aa497444758f6e204c3eb933508ea1e142c2855b0f13404440c4785a6221f7223ac7d726221f743eb933508ea201440987da88eb02bc05682b90fde11d499a93270fa2194c30a87890db61cc43b2879b10261f5c30e878502d211d23c2c785105a202c9458802905b021404082a9054219942b28cb28f0b469c798878505520a842b28664902f16148ca48138ab24c9a408c1c10305201627e85af0c624ca42a1480187d245aa3ffc3210a3d1f4622d884e8f970be4293478590024414405455ba20a0a5223ac475200a4c9c2af855910a24a2c4294475814602bc1328475266e4cd43ff93271026156c3e8808501021f2c3db900b0fde11cc15487848fa3020440388031002402c7cc8811100a187480b47c583da1d1614982788ab711d499a88130ffe4cdc99386150eca1d143e287bd0fa2112c0e0913509cd11d6042807f0102210460c881708ea0f7c239848d264a20b46f890150ab52106993808501022104750882701020214239807f070213a480d484198324c9c99c88550aaa4414429455b8ab64c9a3fbc6550ca21fda413c8270882112c420482790461114413485b8ca23eca2adc85d0ab6216a99fc3b309cd4cae1f08441080920d61f18105080920b699388350ab620b23ebd3270abe1f5a808c3cb26553066042807f07960e025e8cbd11831204e244848b090a204c8078826909f121423f9011201e213a99ec31f06514cee1819278a6734c9c42a855b10a1205e993856110a9205617e8ef88fe3194c32a87f088f34ce440b847910294ce623e8483109d4cde8098294a4d749ac412847d10254cd699385610fc54cce3d78861200a20dc22680ad0146008400a880f03a6070c08b8c2b820a30aa998c1131ef94cbe0898f74a65b172c3374eb3867216147598460a657021403f82f906fd4ca681483210bd137c6240808500fe0e0493c83b105be37c276bc2391c4130be1058213185d32662d7913698433b5c2be4bd598422f540be8c9899c3082c109821119c14c9e6fb87e8a64b0be493c4bd7979a2f5a991cba30a262eba990c0c906ca0eda98fc085010615fa715c05d019238aa98ece2906194b76318850525b94c6e05780ad05714c661e582f9070a149c7198eb0a62f19442c2848b0ec945ce3189172a62b00a41fb931388ea4af423749f1890a)) (q (ReplayFast.packedGroup 6 0x65400e8021001e10b45dc8bb70cc21bf47ec845b08be2ed45d983cd0875075e07d8b9f00f2027c0ca9135174a016c36b869b0e8219e40eb8bb90b4a14b45dd45a58cc244d45d2809f004e16942b182250ff62e9a0ebc6d700523bcc5d89135174a14c402d80fb173e01e404f81950d3619e43fd81f7174e075c80a8ba31f9a2ea236bc0fb07360e641ca8bb917622ecc6ec90648d2b18e45de80fb173e065489a8ba500b603f401386130a0a08945d381db0536087403c809f01da1b5c71886b30d2a05ac1cc839508b62ec46ea8bb28a8314e42a0861298672ed407480e31ccd027e7d78bbd20a62ec478b8c33013e03b400790c50a5214dc2dc85bb1d8a43d407e83f9173a13445dc935f1d8d4316619822d215b009c0ff4faf84823ebc5d6505398664d9c78b8c330052090411c8bbd174e14fc2b990f526ad3ebe82f8c329f57048c6e992a89e2f30cc1168027044a2e9c11c93669d8b14dc9334c33974a08f45d68237174e009c6f04c2f8cde18342bc4b4b871e0ec45d98c331c7e15941638b4a8ed7064473640338c7207ec2a24009871e0e641ca8bb517622ecc0428772800f4d2c5d44005833201646ef813b000a001c34086850df21a8c617811b082e002400883bb177a2c4c5d8838b0ed64d0c2948f16800f377c0354005833201646ef8003000e0014019811b17461ab43538feb0e0614a43b58bb10a7e2ef41ddc38f048238b2141c703175e137c6ef800f07762ec402e838b17be0b149558ed11da6174c2ec830d173a105c20c835d177a14a45dc904d218a3b145d38bad00f6063c15d93470d7e07140998131175603f414143bb89be0eec5dc838d085746545dd43bb85a6137c6ef8bbb0bba46541dd838f06ba2ef4826843b08ce10ac29d9356885710ac3094e3f9bbe0ec45d98c3307120ed2708c3ad001e09249a48b2d88ea2eea360c2491c7d0c3e80a8ba8847f032c118c14700d50816829830a82b7003c116823526922ea204cc6790ff5003e5db8205176a003c1c68bb903622eb40d78b9d034a2e840d58fab04622ec41c48bb305a60e3c5de8ddf09be04f478a86c10d5a3ebc38c85d307760d7488f843b0b4e12f49ab400f840a2ed46ef8e11174a0624596830f02b62e8404c800f175a06b40d481b1173a3eac5dc84db26c62edc20d8697023a08fc35687190e5e1d0c3cc83b508ae114c7ec8589184a18748fb400f840a2ed46ef830f0132056c5d08e11174a016c0c4823d01421b0c0078b9d035e2ee426d8e6d0ba63ebc9ae81c49f5f029c05c82bb1c39003e7088ba500b608145da8ddf0132062411e8e2d0d9207dc00793631c4102661028bb51bbe38445d2807901322e7c0d381a903562e745d68bb920d23b8620d8bb682b708145da8ddf1c222e940c4815b0342067c0d18b3d173a2e7c7d58bad00f208f47d78e209bbf033c0699368861f14a41188bb1040a2ed47088ba5017602e49b68b3d1e122e841918bbb175e2edc29684df177a0c3c1188bb1040a2ed47088ba500b606247709065082e377c050874b0e7e1c3c1da835d0876116c25e849f1771377e1188bb105a638445d2823d046e2eb45d381a90362377a770c205176a38445d2805b031202e45d98c33058e0ed438987110e1e1bd4383874b215a0cfc11b8ba30ac608ac5d3430f80f601f403c8ba717662e7c8328575035213142e84231840a2ed41c58231173a069c5cf8079031238445d2805b03422e8406981ad175a08f4050873f1c5a38a40d78bb9017602e473685d3176e10647ec83111fc2197c29485cf177908c65db8205176a0e2c7088ba5083a08c45d0815b033e068c59e8b9f175a033c3c54231883a08145da838b1c222e9402d8189165a034c26f813d17c61ab435387030e321cbc18583111fc20ed45ef845308ae00342c484871c5a08c498742059c222e949b68b3d1e122e845dd9373175208145d58ba31dc22edc192830f173a2ec437f8dd117c704f45f1430f97764db459e8e11174a0c941938bb717622ebc297830f083210749b78bb8a6e72eec708937184122e929b7c1af17394db65dd8e1126d7082c5d25087a10e2eca066c0d1019a4da65d08f0916794d9e82f8baca6c30e5c7804ed79dae385a708d361167a3ebc70853658d5a1c0c1885361814e4d829b1c13d176d4d865dd88191752083c5d58ba3008e0a4c70b4e1197762cf405c821317562ea413f827b173a38446f38ba0a6bf1ab43818f00a6bb2edc7d78b3d1e122e8409e8b9d17564d7413f8ba4a6bb3ebc59e8133014e385c0238ba3040a2eea9aac419255a128c91fc73f0dfd3ebe5db8fbb028e06845d04f01883e0c4270ec26b17510c4e0068ba7062614a47f64e11967a032c5d68189016602b470e8bbd1cce08445d18bab03be3fac9ae82810a5214dc5d886131e022ee40d58b9f1f5638d470886ad1ba22ebc38186871f5201ac1fc80070ed60c345da83911f5d399e7338b3c9c3b2cf470e8e6784262ea270ecb3d019638745cf81ab17720e6c9aa8bad031202cc056805704222e8c5d581df1e023fac1408bb10a72184c07f8fa9175e399c708923f0d014d7605c853f1fc93c060658189014e02e420f83970d261dc41208233176a2ef47808ba89c3b4d5459e935d17620e6470e535d81e64d5459e8e1d071e2ed40c48b3d1c220c845d74e1d81e601e40c48e1ca6ab) (ReplayFast.packedGroup 6 0x1bfc6e8812081432cf406686b2813f003c0608ddf176a11d40668ba90d822ef43b980bf17620e747d282c9176502660c88fdc803b03a43604013967a0074009905d17510076596800f0d2a0924744401380c64d02005c02905062ec40098b9f01fe002c1c38399072e0e441c58bbd17722ecc5da846b06b60d4c2b886130cd60f242e4400b80162ee404c80a1043a004c5cf82831762075c5ce809f01da005c00e8021001e092c5d48e93176a0a6c5d0818d0ee22cf49a480e1074e385c5d9813300fa1a5a14dc09900162ee400e824b175200846078fd08497092c143d0151749026610e824b174a0a0c5d881d7173a027c04c8287177a14c48348bad048e0c3a04cc21d04962e941418bb103ae2e740768093019a2ea4124824302462ef45d386ab0a620262143c21d03ae2e7404f80ed04aa093c5d68ba703323a12125c1d7173a0a0c5d8924b050e09145d480cd03ae2e741288bad0332092c5d3807b013e03b471c4287843a0a0c5d881d7173a03b4856852906221bfc6e887e126cd08761418bb103ae4d620b5cbbb10321b9c5d440a1803a008400780c11bbe02fc1d08bb48017002c5d280a104a2075c5ce819b05062ec420f8013173e03fc04f80ed02d638e403d807d174e2ecc0f28577050e184a0b5c02702d502860058ba5004e02840668ba9048a05ae35a852903fd02865d6816b05062ec407681d7173a3b1c353800b174a066c20f8059013e38e49a18ba7049602845de828d1f0218d4330884682d70a0c5d880ed03ae2e7476386ad0e061a9c0058ba50336107c02c809f02d638e49a1831282d7004c5cf80ff019a2ea412292cb0a521ad2005d01517520a0c5d8816b177a14c410e81d7173a066c20f809f01da1ad40058e38843b0a0c5d881d7173a03b41218ba70d523b1a0b5d0151752075c5ce819b05062ec420f809f01da09242d28e390143009c03d807d210e2e9a009c0a100262ef40eb8b9d032601e41418bb1013e03b400e8021001e09242d2816b017e4d2407280e9167a2e845da813b071638820b5c013177a075c5ce819300f20a0c5d88059013e0e1c1d483af0d3a2ecc5dc87030592107c18540a1975205ac0508ba505062ec410e8bad05363a1c36b429b97520334159421d82d603340508ba503ae2e741418bb1043a492c3c5421d85062ec400e8021001e0e1c1c580bf176a038c36b416b819a004c5de80a1174a075c0b3926d173a064c1418bb101da00a400780bd04aa093c5d68ba705360874159816b072e0e4422d8bb917660d6c2e0829909a1004e0508ba5061e004c1418bb101422e9429881d7173a090c5d3924b26a5004e1418bb1073202845d2853103ae2e740c9807900b2027c35a869b0d3a19e4381801303ed1ad61418bb103ae2e74076801d0042003c0608ddf017e2ed41d0839d17721e1c5d940a1804e028435a80cd21522ea235ac2b305062ec400e8021001e0e1c1cc839707162ef45dc8bb504a63a2405f80e30d29028682f80a08cbf19b48fc40a181422eea159c2831762075c5ce8079032603b404f924b1c7102865d6816705062ec40eb801d0042003c35a825301420e1c1c58c33017d02860eb828302ce1ad412985a50a6e14a45ce819300f22ec402c809f01da003c34d869d01421b943818dd11d8e21dc5dc8417075e0c341648bb30566197c26883f9043d0ace159916b174d1ad693685430c220402359cba9048a4daa34ad34d17510a0e0eb8b9d013e03b4141838707560e941cf8bb917662ed40cd807d1bbe3b8471c428385062cf435a8ba5000e009c0078695048a1aca35ac22505071ad435687191e120c941918ba1176a2ebc5db84df1c7e0a0c5d486951c224c9a35ac1d7173a1c2c5d686d9013a063434a8ba117523c2459e934104a21ad236cc1d7173a03b436c470b83ae2e7407681990db3046c36c8fbb16791b66784936317411a560eb8b9d00b2027c07680290db20924122824704862ef45d28bad174e066403d86951c5a377c5da8bbb0a5a1fec33c83250d562cf47dd8f148d531aa43fd46d983ae2e7404f80ed003a008400780bf269203040728b3d174204ec0c6811b1c423744001929a8d6b075c5ce8027033606340c98bb917422e7c794854103fd1ace0048bbd0a7e07fa34ac6a70d92048c76087fa843b1ad436c821c83af075c34a8ba9048a2e947a982248d2b4d340eb80a9002e3b5a1a0c7411749075e0eb8bad04fa2eaa112d3391679075e89a8ba500b603ec5cf8079013e03b4013819503ae169434a86b31bb20e1c1d683af07521a745d88bb917661c2c22f8a5b05920a6c11283409bb344d45d280210e832eec37ec00f0412082c5d49349167908760ed821c8d2b075c2d280fb173e065489a8ba500b601e407e809f003a008400780a1070e02fc34a8bb90dfa0e2c1c48bb1176610b429d90648dfb075c07d8b9f032a01e404f9135174a016c2d280a1004200740078387017e1a545dc8bb51d12038c5d486d7840e2cf234ac38d176a03a49a78ba88b4b0074010800f0182377c05f83a31769075e07d8b9f226a2e9400e8021001e2ef40eb80c11bbe02fc5da839f07420e745d88bb91766117c99485a4844b158c1128ba68b4b3f8c91f86fc83af2ef407d8b9f032a44d45d2805b00f2027c34a86d7014238b439f8e2903ae105c2d28fe11761169620b80fb173e)))) (q (q (q (ReplayFast.packedGroup 6 0x385c2278d2c86d316342e285c306d2188441d883d0d8219b415b906b017d1b063108aab0b02186c33984b70d824a3432246c18c4220ec41e8d95017e13cc0e48f2d241e188455585810bf218549458343155228cc245900318060d7c60e43698c4227e42588ee9056e201c1b446a989121aa235acee9056e12c41b446b38c3e258a355c61f0ac206142d789628d5304147b0469b8c3e16e44b14185830a2b721d9c99112ea0ecc49c4577a14615dc227845114c91a5697c92fa8cf302141d38fce8cd7123c6c34577a14615dc55d45a587920e122bbd0a3089a29ba2b8cc831872128e09b8b928857123c56a43db95ba475457b43bb833e4ae21c1c38311c6230421f88ce870f2e541c38c0b028a2d6a1c3c13f02722d321c1c38323ba22da1c1c44b11650d06307828c862736442bd430d96e20f6c05f42d780c6089216acc6f16cd0b0e79c92b685370f84170848708050a1e2af8b00850706c4267424b869a15fa121c489090a2a22105d19f233a2a220edc37d1c4a0e0a0ebc6530c3248220adc60d051503361c6819d0e95027e12a8fd2802703dc702400f98aa05ec5e0400b81a63bc2004c5c70b9e0ea42bf4007868e3c92002c09f015602a40518341000e2e84002809f0146033459e800f20be2eb4119932303ae2ea2003c09f01ca056c5d44005800a027c05580a901460d0404f80cd167a001c5d1935b00122ec40668b3d071a0e3c5dc8bbd0a7e0a0a004c0cd07160e641cb8bb5177a004c5dc400783be027c05480cd167a07fc003809f0152003c0748009176a2ef41c5853f176100160ed8ba520be2eb40ed8ba5000a01e45cf800b001e05ba002c20b173a066404f80c1019a2cf402b8e2d0d4e090c00280068487082c5ce809f019a2cf4005800f1f6e2e8471a9344800b027c0668b3d01ca001210ec4db0945082e04f80cd167a082c0ed821d174908960ef8fa88417033459e8ba9226a4d020edc0cd0449027e04f815b819a4d3204fcba9013e2eea002c0051741027e04f852902b501961248064813f033459e809f00c64daa04fc475019a2cf4005800f041608440ad8ba517462eac73e81df050209fc1c3809f1f522ebc18d8bb11e4204cc1258f05174105ae6fe81fe82b7033459e820b04222e947f58ba2819b003c02f8bbb08ea03345de81db0586056c5d48249048616c405f415b858603345de8bbb08ea017c007816b176a0e8c0ad416b8586076c294816b176203345de8bbb08ea017c007838b050e094c05f83a905362ecc38982c926390b0e0ed852902d62ec40668bbd177611d402f800b01c2038c5d48bb507160b545d2853d041e2e8c02381df005a3b147d482c305b22ebc1868bb31c521efa16acbbb015602a423a86fc83b72eec23a81db174a0b5405480ab0df90b560b58bb11776076c5d2852f019a2ef423a8f091742017c00782d5050e2ea400e824908562ed405f8bb307160ebc1648bb9061a36c43cc42d59776076c5d285d3048608245d44243819a484c5de41f78092385a0edc0cd177a2eec23a8f091742017c00782531fda3f949a88ba717464afc05f83a3176a076c2e985dd1c39076e7848ba1019a2ef41d18bb5075e2ee46ef807b02d62ec402e8e6d045e303c5d4416b977603345de8e1117520b5c0ed8bbb019a2ef47088ba902d602a47f2937083b72eec0668bbd1c222ea429f937082d703345de8e1117520eb45dd847500be003c0adc0bf04a64dc2066cbbb08ea017c00580cd0a5214b42958ba517623fb45d38325176a377c1c785d502b62e8c02381df005a0b0c16582d3175e2dac5d9415ba57e2eec06685290a562ec41928bb50a5a2e947f68ba708ea3c245d0800f06462ebc5db84df16960e9473e92e4819b056c5da81db17620e641938baf058a0c343808679019a2e940718bbb00be003c3fd8209174e2ea470f824302d5033616a87d903b62ec41cc8bbb02b62ed41938baf058a0c3438180e300ba11d47848ba1001e3fb45d3823b26a21a7406681f717510b5e1078ba285ab076c5dd858d08ea017c005854705aa011c0ef802d0a0e18e42a142d58b1a076c2a38bbb02b62ed40718475001e4ba40fbce7d048a05ae1e2826882b72edc0b587d903b62ec45dd85d51bbe0e6402e84751e122e845ef87130e3238a418683110592106420e8bb317722e7418983a702b61a720b5c1db176216340b5854683b7076c18d81db17760e7c5da85d51e122e841d58bb909b607dc2788b0283ef16340ed839f0bd1076e5dd847500be002c0ed8ba90412083c5d28ba31756011c0ef802d05aa0b5c2a086130c764ac20edcbbb08ea056c7848ba100be003c0708e1f269239f45d38247174a01ec0ed8bad00b6063c1928bb503ee377c36483ba8a630e2c0e286c523290c3e1c5818d027a1074187800d16810c3e09e830e88570ea4124934886272e840c8818b1f322ee2187c18d083a0812159c38b1d790a6e7848ba107160ebc5dc84db08550a0e00783ab000e091410e903a849704ec99b421d81ca2e8407481d7976a00165d5827f04f62e740028bac814313fc292409f88ea03345d48ddf176a003c03380a10ee62ec45ce924b08ea03345d48ddf176a003c03380a1013e2ee474483a100c61bf45d2409f9f762e7423a80cd1752377c5da800f00ce02843b98bb1012e024c0eb809f1e02018c2978ba483af) (ReplayFast.packedGroup 6 0x2ace5598b0097e3017c02292e297270124183470987e210da254c1a303a10d3e1a784a88dc70fac1fc81168d4336042eb8d3a895312a42394571885a0caa251c6a11a5615c42518ea71c7a33cc1068b928d4315c471982788ae309e425185711a5603941338e5f04c915c661c8bf100ee320c06386a103c2376c6f0824f017208b46a38d61033215c40be8cae8ae3128c61c8c8301de05cc2b88e21072a0e6c37146a197e2031c12b8c39006e128c6418d1d02fa32bc787819f01fe05cc22d85710d421a3c384808706ba334406f81d11f1213ac23584ab1aaa3c8c6a68e95064617c4766851d1a9e1e3410f918899a32e4c1098d5e8dc735742358d548d432fc434286a11d0a2e4a350c6a101de38a40cf80df03a2356c275810708d635346aa83231a9e10749544571826638542b844a398723344251817f17e1128e13c804d011603646688c390946320c78c8179195d128e61c80d7172600c425180ef0dc6030406c806b19a21a040c686a302352ca66e98d86964b2ca45924e7f9d8239fc9544faf879e17c41c080db1bf53dce24382e122521bf26fdc381214a0df25a1c97f0b1624e23a6d1e112fd159e1f381690acd1ae61ea8f79170613aa35bc635095619ca357c34d1e49176e68186111ee512560de844d1bd1124630b858715750d8e30b91ce854706ac0b9429f8b0e1e3a0c1c2f91dc9052e0de84510caa18540b48183105a1ae435b86bd0ef61abc39886db0e9a37ac322814b029a37ec27385fd0bfe176c06784950922119414f82a300fa0d8c5a14fa3889640227cdc02d0a1a40ca7ccc61f0ab219027b6c2a91c9d3d9e54f858514593d861d483529bdb1ce439b86e10f4237b25a2cc07028604f45a24e4f857e393c7234f538c22040609681009e8b038c70b4f3b868209446744f3580f2117c1c991da9c3318ec70c8f809c730e5471c4f29a0d6072c2764f21820a3e6a78bc48522553c561548ded9bda4952786cb2b04c22882784c1c1246131ae616929118d53c0e6f2816e93e312244f84f01945616045164a09a1de2822779c4a71e9d3bc61f884bb218218cc8244eef8a820a3a479ceef11d2160c4794eef8b0e1604473423d847a08e467d489d913a28240dd88de9ddb43645854eeba4520742770c32120fd3ade15490ec95f316a475b4ab18c4218745584111955e2be2085c10b022200b25d9c0e7176520d623d8834861f034c1874bdf81a62f7a76bc62522990d261a493149d8f06947754ddf9bbe3802761c2071fb53b061c890769d7b0d7c7d1418589a60612749c0471d1d3a1e3369258970314145c04e8581863bb273ec139255d39b620c92ac8c4f18f431344c38c66130a733c3e9259d38fe0128fca87ff160c1ff4df580be37d2311d07d0c4538d630c8f449c630ebc84b4e1d8b064062708c583226537e630a8f3a9bbf418c8ef46278c3a189a1b9c48306e5376623d8ff6811302248714db1a12248f21d6c5790afe0eb48654d9d81b23caa6c6c0d90119361e0c992c89a33093c2ba822a99d3183c1474cc3879232fe17c837c8a2b13dc2a884410a2922760de81c1113932f624182e108963cd23a3c4510e8e37ea637c483267d0a6e27b829b0a9e442c37e4c5583fe3fac82844bf897e3bda28ac51520e130ce1998ec306612ef627e90550a86094c5de4c1d83f607aa605c6191ec1300e23f816923752f067df8640977b0ebc2e64bbb8b261df2354c6190d5110ce18e863707d210ca5dcc1051fe52ede30a90dc976b3e4480b8f5897670e8c04f4515a21614525d8c489020a43249954baf83763634727923086070c0c8144bad87d645847644b2996522c8c2cd8b26965316442c98b1e964b2c94595858f16512eae31b84389753160c4904ba78322063c3cb4ba59e1a11ca5d1c5b91e492e8631a828b25ce0a3a5cfc2f90a3d2e761a68f8507f2045c029804b20552e562bf8579049e173a5c1d2f70be11b5603d86d496cf02ac0548ec50b9d05ae146828f04a205aa5b2ccc518e604ec5bd473584c234ba2b3c3390e6a159a5b1c4931bf52d8632a890e96b70fc47b4414b80b2015c0a54b4d888a42325a5c1af099d0a6e21f829a8ccf0aa43334b3d8c6212d42e1866e965b311c813812d1f852bde00c8027022d2b7e0548f02957719543b24aab872e136420c830b260a114a544c6310ce5025e37d86830616025c0354a65873a0d4a52dc3931f6927e605180ad03a122ce2908b10908f1e3c3008514907b03e4887483b9f4e45d2416cf670305209607b8ade900f012c04647e187f20fdc6d347bf8b1625823d5caaf161d1e2e1a68ee28f0f1e1c3c58b650406330a3c5c20d04022d8a3c3ccbf16c2081c65e4773804e005c0f94771898e06c470047418e82346467c820317351d064168b83042233a2385c5a90ce11c069688c9b0876413a2d5c5ad0b551bf617090a0860b18440f883050a491b9e3008d9c8db30a4c087827886d30a4c7b6418586d206147388621129d1b5e0dd86de8d9317f42fc84891ec1052632281490d621e02362c6b303fa1b061498f6d25fa0ae2359c2931bf106160c283688d5707ec87a8fa88d370c7482a45c5a4523bba1b4c61d12d5061634d86ab0d6616bc0c2836912bd0d6e1c28381059a0d6a1b4c5c50b8616bc1b484b11e7a3ba418e843502520a1413e906b1dde09ac00a88250f56)) (q (ReplayFast.packedGroup 6 0x1aac076813301262f14642811f0332206471080c917d5047e3558bcf1a61024e35580ed0bda04cc64e84d302e6116c352878d01260ee438987111c521c1c08f8c8118fe0b247608fa506ca2f1a08fc11f033210746a2478d82361aac6408c7f00ba01f473082c900fa31f45df852b1c551a9635586a50d5a1c1c38c9195077203245f48be517de1e345f34bf383be017c091847509520a5c1938d91215217b458890210c922fca5fcc67109a12fce0848e1289531924038812308ea0c8c19381df008e017c31c8bd31d2612a48104a2d8912122c51642818502046a5edc5dd18a61774604817918b512a61498109051a057c76c84eb09512f4e85f8e8e979f321440c8d48978b01ec03e8d229033066402c80d51cea2fcc1b28d568d570e2c1c783891ae103ee07d926c8c93048c23a81df008e017c0f981252041001607d83271f9239040028bcf0c9119e631c907f0d551926650817d17b514f60c98c408947011c31c805f044a03f48d28e8e800b3f247208327183630a40bd800481f73a4c29e80fb064e0a4c251453d83be017c0918475204203fc28e80471c2e02a410f8fe48473284c2af8a1e81f7048c23a81df008e017c07d4123864e048c11c853d192103ee07d8d808a7b0c9c13f8d5e8473011c7478bfd04a6077c6c885370a7a09dc091804700be0bc417c82390106408487a8d1d17fe469c6098c5902fa3c745e2423985fa0bc45fe8819179a0c8c13b81230cf2307c040807f0472304c62c817d178908e602380a31c2e00840ef8d910a521924142827f02523b141fd845b1a3e2fe46678d391a66034c11c8bd297f303541178d5917a701fc03a80810716017479386fb1c521c1c7168ec106ca2fe40ca8bd2983f2ff40ef8d910a6e20645e68323024619e4023805f2042404481082f11b2214dc2948253071601746478c7b18ee43d468e8bff00fa3c9c06a822f18b238a47168189192a06541d784d10cda32225fec819179a048c193804703be017c2f68d5d1fda07fc05780a91c2e07cc14b851d05fa4a8481090f5024a324c6478c7b192e31dc2b285d9164e2b342208a9e979b2d745e64b75859a2dd25e6c2cd03be011c6ae8fed03fe02f40f98b7585f24a841aa4b5d808e017c0ef8b5d19e60be47474679991a09fc6a841e5871e17641dc412384ee0c8c193804703be017c0918c491afe35cc09c841d260e07cc35682f105f21c0c9548d7b16ba079467990bf2542433c0ff41238646077c023805f024642a47f681ff2466364405780a9017a385c09981f305e20be4950902106aa03b433c8d791a6e34846b4838f01aa1dd60cc8b748cf319e408f811b083a06646b646798716016435686a70e061dd420e92a91a4a34e433c8d6a8eeb016469f8d271ada19e606a92a68247048c02f852903fa1dd41c58bcd0d5a1c0c69e93610622107466f8d8301be19e25e6cd5d0a6e048c13b804703be017c5e68bfd1f9204cc0f98c1f260e10745ff8cba983f2ffc60f4bfd985a337c0778139083a047a5e6ce1b10ee04cc20e8fc919bd1dd66ae853703fa14a409182770646011c0ef805f19b635d462280df1d1a04e40f982f105f22f345ff8cb7186e064c70d86ad0e321c0c6b783890afe03bc6ba813900be1dd420d8bfc986f02141d48d1d06a51dd60778d750272017c2bf8d6f0eea2ff66bb83af186e06947968d7d01922ff261bcdc51d0e2ff42e993208eeb04e43ba4bff8102408407f821e979b0be417881390c7204640418cd12042087c6b7828d01fe0e2476c8cb7192a35dc20d877588be135c6d8412384ee0c8c5ff81231fda14a46ae8537179a1dd43568703186e05fc7114c378a520e2c69e9361062215d420e821f2176360a5e6cc4d188a0e2c5f18281883a4d92091c32317fe06cc08c827703be011c1408fe50a5235740918e9b026607cc0af82f105f209ec85e85d30b6249241aa8bcd189a488c6224bcd81a606340778e1482470a047f2832706462ffc6ae85370c7214a40d9811904ee011c0ef805f1d260be478e8e131c2e028c7628fa901fe03b4679857f186e17c474381230d5a1c0c69e8bcd1889048e0c68775189e048a61bc0d3031a30dc09a8e158eea374c6be4e138526057a6becd3d1a4235a46b7838916e934f61c58e1485030c9c1918bff01a606340d9811904ee011c02f80a9045a094c12882451c2e34f461b81330502384c0778d7d1aea349c6b6839116e9384e069818d00b2137c1878d211ad235e403d82bb071e384c8444bff864e0c8c6b98d7f083a09dc6248f1f0d5a1c0c9548d7b03660464023805f050239040bf8bfe8503077c5ae81f302be147417c828103ca33cc30992a107f245da711ce3d17f938561888f27083a35f26c0d0211d1d34f669e8d369ac3054407a8e23026134f669e830f1a7d35766ae8e92988310747d54c37988231346248c45186e08cc1874d5da17e0c8c8144d5b89e606942754d558816370a6a7c47d09f6163c7594d4d9ef20f548ff4bb38ce613b45d984ea9a8f193c32a89e4993b362c5858ad3087e2a9262bcc57032606340cc8c9c98af315c0c5819518bd315e62b8c509a77367c6e4828a9a5718547264d1d80c600b40ff83f9234933ce1d48d9115de0fe47624cd187524a520f2cfed0c72413c0f24caf81064332641c0791ced30e620d8d8681330e2406980991d15) (ReplayFast.packedGroup 6 0x30de15a9286985f1a646e48676985b070c1484c298c4234aa613c0db011d017e02f9044983f017c657473580be1cd2298c05f0a61066602f81988247017c0914bb380be2eca049c05f0125306e02f8f9a8217017c08546b980be1ae21d6c05f07592e0e02f8b828fc3017c3f0483d80be20f2608c05f215d303602f91ee965b017c596483b80be20ea186c05f061916ae02f85aa9813017c7d44c0780be4ad200ec05f0039027e02f809e980b017c7504c0380be3d6a600c05f25012ffe02f8ce697fb017c8e04bfb80be48da5fbc05f23e50f3602f83cc97e7017c8584bef80be458a5f6c05f20412fa602f8e1e97cf017c71f4be580be3f425edc05f1f612f6602f8fd497af017c7964bd380be3b625e7c05f1db52f0e02f8e889717017c6d340bf80be02fa5c3c05f1b2900b602f802c8f73017c6c4478b838241ba3b0c1bb05811d5e2858fbc8e6312ac903921508e509362d4834d0f1641ec0f4860d049a1c2a392c63515111c862d48efe8a2b0b8428a471ba082177a36dcf8d0bfa3d0a366c48705c22df42fd85fd0eae428235ec1ed020609e2345d24f0bd50b8e6fd82e301150cee1e78f4f09e60d0c06c8ea51bf60b8e00d86cc853b0a7412681e916b24b1214ecee30f724a7210dd29f036a17a20dcc05f0b5217a494f8ffb185e15e476d860d0e1506d602f863515d23b6c337418787c611ec0828e1105c605a48048de90e421c6c39281b9036a1d8439886db0d7a1194231818706761234345821b05392dd601391c896d34b7421d8ba296b3183c91d86ab1dcd2d5e2e0822294e70b845394b558122407c02680a0968f184c5a2c05f1d592a2602f84ab20162ecc3e64853839249f23e6c4ab0cdd1ee6285860a8f4b16e481b4569897610da14ec631151219bc152858d053a181c2b447878ca636922a5c2f30819074e07a8130838748ac098413d858a0b9205ac5f90c063fca059c3e1181502962478c0280c70f8c35440618aa6152a02fc7a5179e2f0c05980a500c2017c09e806304ea072c5a74063827a2f3c059805f00c62dcc5ba80b5170d018e0318bcf0166081c5e980b59e0a02d2031c13d0f4a2f3c059806318ea33947828b7519fd04f65e780b3014a072c3d28bc300c2017c09e8275168a2d1a09ec0b50f4a018c030805f0f0e2d640a3813d16aa08045ab40b583863de405a41c38f4a2f3c3dc80b3014a018c02f87cd03a6070c5b48b4710a62e2c3c34b698f721e943e681c301662f3c05281d300c2017c5b48b4f18ea214c1018cc097a71e940318bd3027e33b41018cfe97a7018c0308c6d040631c2429c27517852106420817f10a51e965e787a497830e2c1854b538aaa2f025a3c06100be301c5a98139168d2dd6031805f16e92f0630f8bc0979f0a4c5e14bc18b02163c5e04b7d8b1632f233fc4410cfe12245be4bcd8b1613dc6e64bc39786419a5e3c4f71ffd2f1620e8d0e978718d482b4bbfa0f618447b44b7d888241c25bac20116bb08345be4b4182263e22565c3eb05ee104a539c61721f9206628181df0a41131615b84c48f1b479c4a8844112811dd62ea85dd1a811cd604090de8e2f147c0f942059682003410246e581ee2f62355c467074e48ea352d3650239026626d80988cf3158439a465f82d239122fac5910be919266678bed02f632b2315c399062114c683f8092895309844c844a38c2e1864549438387120d941da8e51010d0ba656a82611401024e5658cee801f15dc1c14005800a011c04982e9001e077c023805f03fe04940f980af1eb6147a174c09305d2077c9198005008e07cc14992690a3d0ba60028047001d0b6631c8e688577100455542b1a4660a5e6c88ae885030f9c4f74225880200fc17441998c26048e1fc83f70059047e16c8fa68127011c70b80a91fca0014007d0291d1d0016023805f024611d40498e1701523f9431c82250c92047c04980471c2e02a47f2812308ea017c0ef8e411f92128c0028e8f0a3a2ffc0078c5c800b048c23a80470126385c0548fe50946001408f863900be0c8c74d8225018202ac0538e411f920c9c33c8199179a0a045e98ec507f213cc264428184f60a046068c5f02fe2f0a140c4f104f62f4c76280ff07f2315c5ed828105620a5c5e842b198a605e4604429789be0aec14b8c111916050c2984297857608cc3cc87170e2a1b9436182b1038a3014539428198b631846338c6318d23144119805d18ca106479a419980be011c091847503be3624207411f8126011c70b80a91fca12a402380931c2e02a47f283230246017c23a86390d4a001408c822501da39047e485430c2643d45ae80ff07f2047c146865f052e066414042978232063496d819b19490a06720852906462f441408bd6823f048c04980471c2e02a402f84751fca18e4112811f0d4a43d430983ef01fe18ac13d8e4106c232d45fb817d187d0a0614b82808d4b011c70b80a91fca18e423a805f044a192691084a989fa3a3a140c281083a04f47d58c26852f04e4140419987120e2c6218bfb02fe336208fc093008e385c15280a91fca18e408c80fb84e20a32049c12308ea0c8c193804703be017c0998649095242a47f681ff246636442f68297017202f41168b1116ea147417c82fd204243d40768bf31d1a39bc14680fb24da1aac6c680930baa17746008d1b18fa34d406487748127))) (q (q (ReplayFast.packedGroup 6 0x319c23a8119025e0f6414181151c2e1044219832f087a2c4c757853984e60a3a208c475022a043460882ef064231d43544283825e027c20a863908ea0c8417f82830c2649840fd87b8878b18e423a8115021a30442058612825f319c81c8119248217c208cc639013e046421983c518ce11d4309812f0f7207ec14881c30d9617c21e2c09f08ea0a0e2848c9c82570fac309411988ea319c14185b308ba027c31c812b0c260fb408c86a903f609cc97041198c72027c63383c50506169c5da84750b66117409590390866179c2c683d507b214e400c81fb1c2e0a4408c8e910822418229cc09f0c72319c14184750b66117409586130f720bfc20a4411900a2dfc0a188d2825718e430885090a0e14dc3548291082204ac17f8bee8a6b1aa4209428388ea18e404f828303f6328421ec4750c720a0c0fd831706421aa420a428388ea15142a386110a12141c3548282857305a440b428386421042097c2ff0666011420a409f98ce11d404f812f05060ae40d8843d0b5e0ad422e85e8887b0ae40d884750a6a16c421e4535857206c429a9139191114d689b84ce85730a4c31c84751c0239a414581af03fa0ae42d89138887b16cc15cc4cf09a202fc0e484ec850f0a4c21e87448507319c04f812f050640e46568539054a1c047a68deb0ef21c743938535227216344ed8ca505720a1c2408f9d20e2040c16f87450ee30014196472798ce027c81c87010bd216cc64b470198ce027c0978539054a0a0c81c8cad07aa0f2c1ec8701227216344ed85a70e4d1c06149863908ea0a3c93781ad1d5e07442a2854718220c9408781648a730a4c31c84751cd20a2c09381fd08ba14d4198800502a21d1229acb13227111761e283d9017d10f6002815c85073d34141415585160554148442186620c5c31c82910a7604941fd42b98abe2a52141c2830abe0abe8f88a808507157c89d412f8c720c7409488e51901027e6338c8f013e0abc14181fb025e18e46338475084214e415c85af1626131c88e81988843027c31e82af001e0a0c0fe812f091a18e4633847507960f6454580bf1c021dc40d58cad084210f42c685a721361c9a21ecc770a851086184854107be1082157c283055e10f418e81fb08ea4474049443d855e0a0c63385370bd10abe14181fd025e027c31c8c6708ea0f2c1ec80bf098a12f4380845d08790a0e097809f18ce11d4157853505062a2c2d78c0c95170a0c0d882b5017d14d631c8e0116960a42157cc6708ea0c742a392610b5e16cc64580bf07b20abc93192f2855f0c7423a812d223a3042097c63918ce04bc1e285b10636322429c8542825f04bc633863908ea333c15781fb0a720ae42d38b1306620ca488e8e4103320b441ad8b92857317a463342af98ce40e4097809f0c7a003c66c85b30b1a333c29a8119054a276c15c86cb18ce40e431c82af195a18f40078eb10e4f2a2c65a4119995a18e43098deb0eee1c9c08c8ca5195e276c154855f137514d629a8331223a336e70b80e10be133666338ccf0bd114e629c8537066244746eb85ec999f18e46338ccf1937326c6cf82ae999f319c1e58c67207221bc0978cad013e18f40079131225e3d0a65ec77307f532de6e18b4f11a532d643791311e8504be633812f191f0f142d885e8887b21bc30a843d0ef23d7c450855f1cb510f651291310ec904be6478c67087a14dc0fd81fd025d10f618e81fd08ea4484308843d017e30361ec85e8825f0c7423a8435025e024c60680be991f0c748839260981b0f6488e409f98ce303465a85af0b62027c65b8b13191d32de04f8c67196a16cc2d885af181a18e49318291035e04c407e853b191d027e6338c0d013e32d264ac01b17cd027e2d985b107aa11d483584f1196e3a4404f8b1325e5323e60683d5191e0cc4194911d17263a541668e17059e029c64a4cb787aa41ac9024cad8c3a32b265ad13718cd108665a855f084227ea65ac4210abe329475b89ba995f157c4fd4cad8c4232962af8ac6981b0f5423a831d06620ca488e8c8f17263a541f98c0c9943150c64ec6110a0e1aa42074c97852618e4145828f035a0ae2354c1150d51042e28486110a0e042c2074c95a6261342649c49712a5109630884250a85324615c8290878f0f1c92b4c8f88ea32361e78f4f17063dba645c4b3097a38c2644c5b10636151a55ecc89157a11444684c89888a47aa642c1050d9132066d0910d20fe0fc42a190c306d1319e2af8c6698ff3a3c62e4c7d81ee05d21d7c3af049202fa63dc4a7228d239609484751b420c74308910d24c212cc25781fd017e2e1c03891aa85db0bb41be46a9821a00b232fc3e10d5112de25b8b8711c913b627984ed095a2e1a211c47f0cbd046631c83df0c22498414883090232108a63bc50505b531d60fd926098e3048c41d4c6d8c9e3ff2634c64f0ca22c5a633c56112f931963288f1698c719444e74c61824a058262fc0f517a13176916923898b70c7496c4c5981ee045a5dcc44f17711c26253870898af16ec2de80be98a716ec7dc83a51e49215630b90008f3f121469544b7896e2152335c3390cd50a76385829d0cdd1d6e3cf86708e9f1d3c3ad915e91cb239405f4c518f72103a3e2c1130f892ece5d9866e989f18c460886129893044c3a24c45815236d2621c675034642aa620c0ab0176072a61fc4b70ce5) (ReplayFast.packedGroup 6 0x15842ac8a188a4715642918b1d0b0a29522dbc2b50b6e2ba2521c4831b463b5a506c2df251d23861969065238e0dfc055808a917f3c4c88f8c7a914316044c145238b021624529415f91c22a1c22888be82bb027c7ca815f1142158404f815f02ba42040f881ef17ba148c27e851f0c72441423a819905be2c0c4a4815f24062ab45068f65213a100c2438a428a470bd42914b03813e13f429081f103de0a4c31c851f17ba32240848c609453375419445238c720c7429190bf20aa0f0c8bf4a0d8882113c2774a0784ea017a48fc5610ab22c0c2258a98919b3dfc0868bee84d302e4053826891771834308816b01ea04c405c81ad18cd05760ae815f114315842ac89848f6f099c4274771825a2fba3accc8b0a3d1736293809e890315842ac8a9909022c0a0aec09f25160572277c5611199057631c815f013e2264180815d09de385c1918c89015202ac85f8f390b9913be04f815f09de148c0ae84fd0c720cc418d87590a8a31743db863924f631e40e192f28eb3027c44c830108ea0bc40fd815f09de148c0ae82d9005a441456c8c9682bb027c44c84fd0c720574644852085b315846c5415d88ea027c44c830105e2057c277863902ba0b64210c29324de2e2a16cc63920aa13f42a2853b0636148c23a8f3921aa31e482581990841057631c809f09fa226418082f108ea07ec016812524421d640ae82d903460a1a291c4fd0c7211d418e905503f6148c5f682f5177a43ca291c7710a452266814809e8eb3420404f44ef813e057c31e910509fa18e423a90810a3e4a2c3ff8c8906020bc485f9055074607ec0fe85cd07ba2f740cc82f5014e039c0858b67234e0574910800f196e03fc65c8cdd02f2312a0aecb8b024a0a4c0848e691dd605721d6cc4109dd057e04f875902be44dc75a83d51cbe099468084ff01c21b2c79c847517f60eb23acc09f02be3ad41ea8e5f04ca03846f38475205218e484084fd060207bc0cc91ab23f213ba311d2631f01133677085ec85eb13fc87a4295836213320afc09f08ea057c17e929305ea184428185348413303c61d415f813e2eac0af82951e7211d427f8bfb03de3b945f681f1050632040e7809117121d6404f82951e722eac0af84ff03de0c4c23a8bfb0506073c79c91f520ca0cc474d85ed0b1a188c45082088c47189c6f587771b1e073c31e86230ab22264104ccc70412332a44cca0d11ba281a3acc759013e2eac0af81cf052a3ce423a84ff17f6189c77282df050632045148327169e37ac3bc871d0ab222ec83888c88eb3027c14a8f391756057c27f81ef062611d45fd827505121d6444c43ad88ea30cc19880ab0759226679c91f5245241949024759813e2eac14a84ff1e7207bc18982891dca0c9c920884e86273fb41894295813e22640f88c8101222eac0af81cf0eb2189c1418a2910de247c14a8f429713491462f4759813e2eac31d889903e207bc5ee812d02be0a0c6408a2910de247c3ac83b1192202ec5c4491f8ab2237448f4bdd88ea292244cc86f013e2eac0af8c9d0c4e149c18081cf05be32041418a2901223d0c8d1919123524a3c44c829597ba1d641b78294993b027c5d58caf20a204b429085271dc2183464880bb1939057e23a8293194a07c40f78c8b0a3e2fb4092810902bd329614985210db2322a524cbed1806147a514ca490ab228a2524cca5090e156452447598c2a1d648c88fb319591d667af87590f02440c8d14c91987602f40ff8c90995f11d4293905117d932b68b68f42993b11d429385211e720c046018c3b025a3b82633c50303fe056a0afc15f18ce311464e4ca58ab22a0a650c55914d132760af921d05112e2605c86cb1711322e23a8c0d024a300a5d5c63d013e320423a902921020bc45c58c8b2516407c5d5800f192f073c27e8639234a4884647c0ff17a1322e04f84fd0b6640a417890810c7211d41498b8b021204940af921d1cd116ce31c85b303fa1512644c323000a4152640c2f91dca0f2c3e5910503e20e140458e33244923760dd81c111b931de0f886d898cf07fc0028c4502b9318e23a8c031812147a61fcd91227130363068be697df2e2c2808bfa97cf0a3c5f3828c848b091496543c187a60f0405f4be7903248ca5dac0ab017607425d5c4fd08ea2fea5bfcde324412d2e31a82b7187d2b6680f8f1d06652ace5598a69089222ea559c44f08822322545c005065d28a624084831451086e23a85a90435276e04880ea91cb378c87a48db91b6112c45c48178b164a621d6d06507591c9e7c490b525aa3c647878162813f027c2af855912f11c062ac8afa8b8b00ac00d81f28b63122c513443d8caa318a1e3cab315b10f1685a83a702310a0e2ac8694825f07a42be411987d63e12085c0a72385027e31c8c6708ea027c08c811305261d143b98ddf0216103c20a8c0905ae00cc644828b19d216cc2e24119813e18e46338475023204bc08a810d182204ac1e38283078a0c741f48bab07aa36b21e3c475022a043460885af17ce00cc35443c588ea04540868c110c7204ac14183c523c504be08c809f18ce11d409783c71c02104615b82b508b90f1e31c841102560f1a208c4750c22104c19082ff1f12304493a8282825f046404f863918ce04bc09583c70b5e17a21e3cf750507131c7bc8ea30b620f1a097c09f0c22103a08cc09f0c72)) (q (ReplayFast.packedGroup 6 0x22aa637c1bd1235319e27e880098c7081c6944b7f96fe045a630c5811245226e2c28912875b0eb40588a548c6f445c44d8a04884b18dc21246cd88961b320f2c0d503c9195e2fc8656843b0e3410e4c5581a631520eec58103b900ce284803297fb06a40b942cf859e3552073c0e71d8d128e30a84a2908f185c423482d8caa20b25b5c38916d51b262f986c88dcf18445fe46578cae1b9a005c191001508760c8821c98bf0e5c9aa4c5587163b4a0eec55903b9314e2438e1c941322742c1911711362822626c09f21fe02d48d04c4b891622b21e2c11906aa02ec7b883c4944b027c8e68a2521fd180e30190fe988f0b44611c053060d305617f840c97cf141c7de4a85890a2a12570c47f15c1298e23f8a62977332ec626817919bd27b6279800e85030a044f648958912250a301c09f0caa17e43018651136a2ee444a4a4188fe122c52042ff85fe0bbc3548c5093b3103420a83ed0d511dd67a283288d431dd4350455193b215444e84bdd8c2a32148734bbd8c6206621e1c3ed17150eb62588a5507860eb25c4c3c905ee3e4c5c483289757157c548435789160d5a5c4cdd506f92d9e1f884a722852c7616f867e960719440594ad98912122c525c47f14450f0e1e18a4b14a92a762448485150528ae244848b14552a1e0e08c6e950312242428a8694ab3ba47a38e7094970f5c18e8ee9096239c4757843494732a442208ac2945328e42c28acc9433122c4554a1185ee0e124edc5470a8a0c8490043c794960f1a4b7c325000a151a4aac551118d11f68ac8a2708fa29d22d8c4890b610abe89d82ae91c32fb428f488d911a11444b748dd952a113c47648db953a113c47848bda0ca45ea45acc1511b51c062af863d0e01228e0d881ad08692286244848b146122661ea8eb51cbe379c7bc4759975245a450846db80a200b234dd00d1285173631b869a8b6b122c4f34535890a1224540452387960bdc74c8f93145112068638ad886af11fc51f415d98221512075c0f52669027e04f815d01d6247c17e863508ea07bc0f887b90c26140429a42878b6e18d45a5830c82ab1954328890a81f70adc85340eb82ba18d404f847501d6228c14380eb02ba2d2c2408635013e03ec1ab81550a3a070c45a415581d6057404f828701f60d5c24081f10c6a147c2da86110a46057424080eb013e055407d8357239a295445086db1e86188430f89548b6b0f242d28e4111c1148e31a9207248a22d21abc1ef0c6a11d414983570a3a30249158be686af07c43ac40fb81d6055404f87cb0a4605742408ca514aa0a1c30a85cd05be1c948e686db0f1e1dec2da908d194103ae143815d0c6a027c59e80eb174616e477287cd05f22bba075c09f02ba469423a863d090242043f091cd050e2d2c61b8b8709fa18d459e80bf02aa099c0f89105117a070c44c8c8901f60a9449a861501221b6c07581b311ba39ec1ab48dd813e057431a8481210222646448287169611d461b8b8702aa099c59e80bf220a07c404880eb036646943f086db09fa22f40e180fb054a24d446e40fb8c6a03ea46ecb1d171122f603881c913b5228e27f8f391dca184c0f782f105f230243f0831301fa0a446f092a11d9a13be2df8352850f027c0ae863509020a1c27788a30c2607c40f78bdd01fa22d61388be6914707c4280851d0eb23ae470b80e301564cf23acc2930eb113be0aa82670902027c1438ca514320b6446e81cf1982083c665428782ba18d404f8475234a0a1c5d18f391dca314c08f87e105f20d4a143c09f234a11d45818287144a1f848404421a442045a143c09f02ba469423a848121021f845b391cd054a07c40f78155160624d41ef82d90c6a18548148bdd05be0bc46448d5501fa2eac3c98f8d0e6e2c740d98287169e13bc44488bd1146308c45a428788ea0a1c2104bab82aa11d424082d9013e4694581893521021f845c4d1cd17561de45c44bab8c2a1d925c4d08d122d2d9e04f815d234a42040f881ef0c6a2f7407e80fa9607441404f4ab381fa0a32556cf010b123d9a52ac5591565233625b84b517651b6e2b08a2c8b6b122436d41558902057431a809f08ea377c2db81b50b6a2c0c0f781f1187e318c0148421155a11d46ef8635036a16d48e385b70ce629540aa81af207a117446692f49607057423a81b50b6a16dc6ef848116062ab615b8411155a17c2581c475013e05740da85211bbe140c61f8ca50b6a16dc24086350ce60a440d7903d08ba4bd4556d3491865055631a851d08ea184c0da85b50b6e377c3398a5501fa06bc09882d708ba05546194a559fca0a42466d349065906d623a85e9036a17aa240c09f090211d4466891e930b1474049491f85fa149a450c5591141120623a809f09022ab45f7812d17f609c460648a191422612240c09f08ea17341808481025a300c290448188ea05745568a55013e3ce435a8ca50902247c3e5852314322c0c15288dd163b39e46fc48dd8ab22372581c15d155a295404f8f3914a718d43ad8a530ce12956556815d013e11d426285b708ba17c462a8b0314aa05742db8475098a11742f884c3017e03841994b0388ea16dc262845d0bd218d42908caf0c2204b4148866d188d2ab60ae8635013e11d427e831d21ea41540fd8bed17f6327a52ac51d17f5057e34a855502bd294e12982908d6b3ba415a86b49433) (ReplayFast.packedGroup 6 0x18d414693350ce519ae448918b148a473449281bb0cd6185c54347af8f5e1ff4407881b10ce215c24581bb105913be5ae84ef0afd230656288eb16be110c5494519915e23bc53988c089ef14647e084f7163d0f9e47c88af11de233c46b88e311ea0f9c2478d4e950f256c4b4897523364072541c1cf0c2e18dc5974a4f9526113457f466b949e2b945628b150cd62bfa42dc6550ca2277a1d9d18b131a0ecc42d897494d31a646e48670913f227c4cf8a0313ee1254505454f9272261c4a5854f12fd26ce4d98e7a94970ecc80149f58446378405c80bd0b822fe433b49d1913e286c4f48d0113ed272600d80190b8216fc11183530afd09f6213827d0ce506a60b981a9035619ca4d9c1bb112120f6016883d01ea10da4d8c6151e6e18fc515848914961de23c9ccc721fd1c8e16890988d7744c48978a850bf6188430f8cd7157d154630a87931e6e1aec39185fd0c3e15424d0d12f1e6d267628790f682b74c6c0ad499b9be226023edc5a90fb626dc2f7860d248e4a723eec4c91d3d1f6e4db8a6518d513b62ef87dd0b1e1f6a0e3c0bf038e13b24cbc109132e09e235bc6351512003c25d83f108ee2cb234acb4b09623ca20afd0850d2a15cc35b861f02bd266631a8a891de2003a4cbc12524de00140b042f3968a00b4438857916ae15fa0edc2f310e2076a35bc6150d6d20468028d548d9322144e190fe8d7b17ec66b45699ae219122a8d085080a29dc4fa89b310222a0a28bc09f0c2a154481a863f0bf617e4310878f157e29a43a985170d7a1b222a8c09f0c2a1de43b286550bf202d42b48908816b18543bc87650caa027c2a880b51336265c4ce86cd133115462fc86550aa2274205ac6150ef21d9432a87810e92027c4d080b5020609e40f68c17134a2a1c4e449a193622a1c4d04a7f891229fa660c5df076233026b8c6b71adf122423f893e974b191430a897d15b21ade3bd86330f1d12ae35b8b4b0956330c15a8f331749322e645837c9a8325f489787648ad318fc7f8856903da0b7c6ee902b1c4a012c13c4b7d96fa25b4225894296fb161c58c844b1291272e4848587121918ce329865512090a762d4863315f20a724dbc5a9053926a62dc8d408aa326a44e589b70aa22df26b6c485111135ae4918d698b0e24726aec5a70a0a454a545c3d51515355e2c589129aab2d140954d538b1624ba097cdfb0152173c0974d49891a16345df406395ae018a0afcdeb02be19026a2c05306593506282857b1b3e15125e3c2ef0d512d7e4758a9315ca274c9448a1496a326442c3897e908321045af8b5086c71e445e383629633161c4b94b0b87ae13ca545cd5b039613ca2b9cb191615150e5a2857301062d72283cefb016e471a1b1c363163d0b7628382dd0a85173e05480ab0b9d15ce2e38b450ae602bc54541c98392058a69ec64f236d24a64a1858b125134e65528591154d34de244847f14f927be24489ee98d718346354d358c9e195448847c1a0261f02699c57f049e15e2698c643152130560de81bb14151ee63dc8c149a5313dc66b4d278152022a679c8e30382227a51ec4851479335e30b904298d7489c2bc435180520d42609d15d18152c8e329865513892c662c3888b1212250c4b0849512d92c2e447890d129225cc24a89669387194c32a89c2950b2a1479b48619cb22b9a413c827106e218421f884494df088c004456794fa26e4517856714dd0d461a8931295eb2a9447c8af51bd2278a545c50b16ba02dc2e74549862e0b44545854895af23bc54d844d1609018e4778a9b00c62baa557ca5f16322c8c6798aa4950b14d46cd8a8482772e5c66b813b190d275632a89d492fb25f42c48587126125f64be858b126d1eae5528af513c623e424a8b0a82232abc3d58111091e2b5a416c6171059210663581410276304a402c841100933fe077909e99db141440048bb89fa22ea5afd29116bd339628185248a5f02bc7f242dd8c1e0b7209fcd0f027e31ca296cce50a5a14bc6a94ce59a1214ac68a4b73a16e2d72004c0090af5093e127822296bb15ec2be80851689081e5ae906d16e6081c6764b5d99fe2d746724d2380a61082690c0290036045a586c0bd17f12ae606581c4940f07bc0f88a0688571a846c28d3f0bb235fa1edc42b15722c3424d83da8857475421583da9a3b09242e54d1b9aa634542978d669a0304142a7c54f19e713dc7b947098c7604a43844a4ba62e292a53fc47f14fd33be2458928999f3d3c1e792d31ab6389a4f9cccf13e5339e20a840d07aa3d346a68d5b1c0533767c988be99b32b1c22488ec999f11044fd4cc7891611fc49647cd89162692398cb4b0c6a12ac3e68ba507520d54398802902dd330e31a87cc93df11fc4f74cc18ea21d748178f4123a129d6244847f14e932ee2448a6690a72d2c59e8c3717ee214c05f4851a00a11fc4284cb98c6a19ca652c4a71e260fc465243d19c86022c1e884f2950b12245424cb7891211fc4a38b4112c932d632085698ef21dec3a8884686870fc4319856885c73dbc1e78ef31e9e07241718342995f027c6954cad8b1a095c2f54ca5a23e4402650c94d0882257264ec1131f2d325e54a8441158d2ef627e8bbc9923161447f4479a00a11e245ed10505f2330c1e488bd0b49322e832832a850347ec1404c858b0634aa63dc3eb22b642d263cc5830b0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9419d8267100639044fa9114965f163c4164abf809218d45978dcb157d2d5e8498242957f171455f4b2f8036012420789ff1606003c59185b7165e3bd47588b22965f18d4024801b081e27fc581800f164609342db81cf164e1b2c1328f0301b62f42593c00f040d093612687dc96472c44133820096071c945a58f29160616dc19d900f15e217ba581cb1104ce2b2e1b0820093ff18d46fe89b59b2220b2443c16f01760d523edd17303e6011c3b98ba10fb60a1440747db8c6a09c4777832e8037006c31a86130092103c3ed88870b6e40e470082b7118249dc6ef48c195ca132413280b11809221e897800f0946141489881551a821de444383b3013e19121d9c92503760eca443c88902aa224482d88868fb7103c31a8613003614140248b4b186e3ca457889b5030f1c941b081868eeb09c491c401b8c6a184c024840f0fb627fc460850f00363bec3ba832e91831f6c31a86130092103c4ff88c10536006401591ad1d72471c5658e1693ff0b4418380190a1d1f6e02488c1081e0a6c00781cf0c6a184c0f4850d0a161f6c2d48ee30e4227fc2358bd0853744bc0078b1104ce25f459d8d3f21fe12a414d48c1809218d420788c11b9627462e281f316de011c75c48c1881e2d2c39280490c6a184c13c8f290a3216dc4db8af11bc604c48a892cb20e914661b085188fb71f6c28c4187830e027c47c855d1181061e8988ba51182416447a8891030e252a28ccad909462c444be8ba511f22c8c46089d10a321d9454986e90ec12b960539198905b09e413d8ae88b1f3b146c840498c6a184c8d28503056218d43098501234a012428e81f108573ae470b80ab01c62c0a024c0490a4d0f5e4c3858f1059012631a8613081e0f5c27f91a508562b94024832719b52b968d286350c2613fc1eb840f085616dc40186cb249e303c572442b801e099c1038049064e385c3e580a90156055449a85cb085625cc49b895924be264258ac267039e06a41038e4117a10f5e31a86130a0646941eb8b059b222856919867087af18d42808a150a3a07c475c8e1701560f5c581d1c7065128565a58f29142a2bfe2db8eb515e3493c7828bc309e5285613c82670a4e200c4fac0491b724aea4d7c36115e1266656c90fe83d307a431a8a6883d3367c31a85c10c2207a40f08ddb1bc202e461641e98b82367c57f89af07d626640f482670f4a2c44100cd3f1a2e080467b47a58f4a119c5d141e98b6e093439085a90d5607a24d7c63513ea26bc2d49145136d27d66cf85c10c2218d44fa802b004e0fec5c08221003206a40418b111f2e2d644be81e91606073c5418a15159e385c05381c305220a944a88b23124a45bc4d94b038c6a2d2c5d981c320e92bfe2e08a1d8c22148250acb1104ce024450a8925112212a40dd8bd4942b25f44e7ccc7134d170631a92c51fd2170457442398486128c3a68a15143a15744e782391dda194473d4aeb931a24944c8865125092b3e1338802942b285457f4a2fa2362b3a50ac74d142a319458a4a1da236305c50e86e9145d17be2d4845d0bdd2b9622e8c32953726344ad8b0312952a4e254892494fb0424087802c8e9f1d3c8414a5d80e202fa517c2bf038225d24ebcdcb1e0d274e2e085bf017d273e2ae8b268c6329f45528a9b145e353c550426d809a09b228ac6310b721e94338851525d527361e585ee91d7267c78b89cc8f57027c24ac7ab137a157457f8ae51526125447548ef95d623bc54d8495160927161f484ff223126f64f1855d13a51f968028f91178e3e2232fc94b12b6197c448418798a61f944b48187121d1dbe30a876e936b16bc8a849a78c6643fa2b3c4fd025514561d38ba2891f297454d8aa50b1e159a21fc9b5139e269c4eb85151379082e8918a9283af2c8c84289c5137e274c4e689b913c6123c21f8587041641cc0bc81d69613154c1708bcc959f2b3c584843f15412c660f78a48961704540868c0325252bd61338cea8097012c1c2495192a21144222888682b3345c67b8b990402056469f4a0b95fe070450a4a039cde2c2c70b49ff984e431c2f749f79d762e0a4e1c5a909fe4a843eb8ddb20a2088a3eec5a907961f742f749af8b524a7c3eec5e9181e1b2c0748ecf0fb9268e13086488c03331c69542818c8234ac3bc86530c0219544e18751135e1bf44d140a59646280c4fb89ff133e282c1408619014920b655b882c95e3099c1034adf8ee62dca565c3d90651159e2b38aa0956f24e42c4899092a32224224895091bf2adc22488de959317bc7198fcd070a01545ae405f85fa017a00fc01f0b89238601580290b8a14044704abf83e62a1e02380551d7129ce02a841490a7402c66188530b721cc252bc3eb159640148b986a8949f2c644b64a4b97ee0e02105cb230416304a07dc63501f526766908af7133929164228837104e02ca50dc7230a4923e650f920d11f206ec57a406389462d445918d370f56277c0318fe70f1d277e4758a4f16bd0f467cb82f707a2169247aca1d13be2bc4550928911e9219e620886691af3fec28682f290cf2b7c2e58c4290af484461941c7a54a071a1b1c61706c513de251885b22621e443aa897f09ee295c7e38b2714be328c5524567953613ec2b3429b943e285450d89e913fe282c14d89f6905b2d84525481b95922a6c21f8b0482330f144388118901f) (ReplayFast.packedGroup 6 0x6c0488af7020618d40e1801703d224d409d8a890d6e089e897820185362a6a09dc93506c204ea0f4c6350036070c9108267012213fc5888aca8387006c0488117008a26ba09dd1cd15b23134609848e814b02e40e940918036045431a813b012237fc30880a504ea31fa052c6350036029464a809114ae070c1008dff0816184460e92790d51070e05286351351024600d80a5192a04ec048863503d218441f585150402070c0fd8c1d04ea31720e1c1c30d51080634c82271b9230bc05c8b0c83d3029409d80910036045408686350c26313c28281c38fd225440e140a58276024400d8115021a2c440f48dff014907a608a863507da102c21540a58eea029209dc091039e006c086863503ae04ec64a84fd040209d45c58c5d015a001409881e88403006c08681d7027646942058c9e83af340c2ed933b078504ee00d8115021a18d409d8811023104ee00d810d0c6a04ec30983ed03ae09d45c5852f18b9075e00d86350276184c16785248277024400d8115021a18d428185011806141c05b80a31c2e0f7417e832a8123006c08a83d10036024464a8115140604345a581310e4a18d40eb861116d229a41398277183a1aa40518475039604ea0f4c2d50f51075e08a8a03021a10345f980a308ea072c139813b82761ea2048c01b022a280c5a58f29096a043409887250c6a471c04882cf065d070e80283b2804b008c012850e814b25f40818635014a055408c87930cd502964be86350c262d1440884790fe243fc3d740918c6a09cc0b5404da23623d200dc0910036197c048801b0b6e01348d68eb10d96493c9a4404d8036024431a91ad0796471c198401b8122006c31a8305014a3e5c0eb83f9040201340e180811e3205c40b782b70cee0a4429f800505ae0cba0e1c00f10cd013610081ed060a18d40f4801b0122029430892ef04963e5c0079113039e38f4026808b1d1e029c0e18b4f052222241528485053608e2100c1d7060a18d40f4801b0122029430892ef04963e5c00781cf04f23074100882d04f607f429f867302e213045dc847502460f3488e41d7803602441258f970c620c1431a81e900360244052861125de092c7cb9085001e444c13c820104f60a6c0d487ab0cc6075a125c0a5220a0242052c305039e099c048801b0c2207a4052800f06fe2c4459d8cdf1a7e18dc1f3824b2226227427c843f03da2d5c88d443f84f22c8c13f827b14a50f9e0078573210a43fc549437f8122006c30890e506fe4c943f0437f8036184404890e503e20c14052863507ce0dfc014843f011602a40558ae5265910fe17c911486ff146430890e503e207bc31a83fb0e46141c438843f0386294c15a83cd22f60dfa21fc63501720adc3ad43e78036184404890e503de18d418983e6860b024400d861103d21c945a58f29096a0c149778c372176029421f8519804200941fd443f97ee292c5eb84f2860b1c94048801b014a0c14318801b0e4a2dd404889b516050c1631a86111696070c4e490e4814b3e5c048c01b014a184431a8091207216bc0b8843f060a073c0078519105a44fc5e845198b5e151221fc0a50122380415b90390b6e006c31a83eb1182029404883059c020adc2d790390b6e2bc48a8429b813e180a048c29b060a003c0e7809103d2006c05292f10c6a0ecc1fc848117a205c40b782b70ce50c160f480a525e20a6c0488186853707a400d80a525e202441f5829b0eea0eca14dc01b0122184431a8415053609c402a8c7e8537105431a801b0c222d2c0e181e9014a09e460e89f505fe028c23a81cb10821ea2048c29b0122003c0e780a50036420489f83050fc202045e84305814a0a6c0489081227e006c00781cf0c2218d42a48c8f07f5024600d830501220fac1f781750536073c3ba8bd08537029464c8f7d21020d8489f82670e4a18d40d4829b152630d45f5817d19550a6e0f480a525e21c9404f8998814b146405288f9225e003c00d861103d20a6c94e9131087e26ce0e78925112206ec615894a887f027c87f86550ca210fa3edc09f0fb523e628c8775082a407c00d83eb07de05d428c8867839e2f423bac95124b5029628c801b0c2218d4052812b001e44bc3ba87e108ea4ccc3e093110c051dd650e801a814b006c3088635014a16dc2908fe507cf09c462e40a583d2006c5978f7d0a3224d4133800f039e28941f380a509521a860dd8cca8a332d2c7948aff0a3118c62e28cbc8a331a8431887250a311a8631a801b0c222d2c0e181e907de3ca4355857f14a61dd45a58f290c6a006c30881c303d21aac2bf8a530cda105413c882d13ea2b3a318c2670c6a006c3088b4b03861c941ef81e91efa2cbc52982a5056a0d844e78631170e027c43388f90cda1a82247c48f154118c649a91cd15b2273c5c38867091a43fc49289b30c61219e43384f0965f2d647664999926a47344cc4abf8b724a823bace0b0ee9273e49a91cd08ea1e4c3f449c983de09c44e449b38c3226ca4e4c61118ba3cec0ff43b38766027c4bf855d13210ece4e4916712fe224430b83b29393444c4e747dba39a44c43c940498af62724277401b80922afc8b9801b03e6015413887da80372afc8b986350c26141400d840f00922cbc5af82010cbf16bc8a04201801e099c88981550402027c32f4b5f957e45cc59782791f4e18d430985050036)) (q (ReplayFast.packedGroup 6 0x3bc40268ecb222618d413882270515037631a8c6707d2399c76440638092006c03180b78b5e4762031c01b1de2006c024804d1d96018c12587ab0a6602868429113016d024671e880280c7006c02490330a122f9c02581150d52028c9278e171005013602485cd0035012600d8635009a024402481ed03be3f947058d91015e02e42db8ee91e5e12ec0b980a11622018a050cbef17f604b47398f52809302440268fed0036012405084c50b6e130c81d81ff0146079c57b924d253a09e413d8ee91972334c0e183c106b638f406e40a180920244026801b1622057c0818af7246636447748f2f097642142b98533014218cc2a8415f80922c44048804d003618d44ff827907e209ec0d48ee9039e14cc5dc4049809a01242db8159a0a207fa024c091009a006c31a804915ee2c12024cfed0c6a27fc41682790c220fc41f983f504a609ec87280490eb50246026801b0c6a40cc1f481e70b1e2852026c04d04ee01340af8af71a420564048801b0c6a076c5bf850f002a0114029903104fa104419941db82be013400d863504e60a3c096811700a6149a0afc91f02b2024400d84c30b6e1314026827302be493c9a4885c82bf18d4139828b00360fa4819840d02be0b44011850e82bf10442f84159803602442db84c5009a18d43ab8ffb0e16086c2d48af9054a39c4337848d023217bc12b8533047219ec0f44119a06614343544091809a09dc00d8091075a3bc40af811900363b54026809100360eb4778815f02b22c445419113239a331c0ed820193220f5c4c641db9a56187c4464159962205646b1415f8122076c00d83ad0f9614cc0af41db902a006a048c01b1de2006c02687570122076c34a81198a6604620edc10d022a306c0518e17159d057e49a8a250141046658890850ae602de4d380a182322492048c01b0c6a2714050404d8096006c31a80b702be07b4778809109461714125824d13ae09f415282010e9a277c02691cd03b501368e69085009a34a456b404da10a0132100c09f0a66080213ec635259a09f4148424d80361dcc26285b7053a3fec2d483c11591092e34a801a8123006c2628ef102be07c404880a3249e072c70b807f100908068e6908504021d6487f420184021b7a11cc89f023304644b441e991021d1c48d415f803602dc26185b7098a012c31a8ef102be1a540e181e910ea08e423a8eb1078202fc06d835a8473473484282390e9a277c1e5837d05be0d8a11cd0850a6647340e78cdf0403282487f41e9809602dc00d8ef10d2a073c2628173098616dc7fd85ef017e036c2998bd08387006c14e8533038626ca0edc8eb0aa623ba0e1d1311449057e3e5801b00961a54299801b0d2a073c2628ef102e612045e84119921e252c9448890816f012c00d80b703da04645888ef10d2a018e2998062823302dc00d8119068611dc3b84119816e012c00d809101624c4452a8533003602dc04880b12622295408c40638ae6018c84286c8823302dc025801b210a024423a8ff9134e1fa2048cbef01222fea05bc2670096006c31a8ef1035202dc5888695039e15cc08c8acf152639043244119a10a057c4d340b78c6a006c778804b0a4213fc1d685331629024631a8f53025a05cc15b829080973dd400dc01b04ee02442db801b016e2bdc02581ff014b16bc3458dde8097006c04886350096380415b81c2809707a400d80b7012218d405283cb0f9609345bf80530095029631a801b016e2bdc05281e9012204640ed870b253a0adc308827303a605aa0edc01b1a42308c2db863516fe267402284bf164e471c13280e90655046600d8635023222ec62e411984e6006a05bc0910b6e006c31a810d022a02dc13981db1742203c6cf82b7050a0464100903914ae2302100c635022a076c13985b702d607fc12683eb0816008c88a83c1030f38f464541198c6a076c807802d03ce04ac94e833a816f006c08a810d012218d40c38119040240e47008c95056e08e40fd86a9016e028c54584c88403006c31a8091030e046408685b7047207fc6fe840b19ca092c15882a50eea0802158c273101d092e31a8b71238e353211cc6350036043413992388403473489887db12fe25d430b8f171249061e08a810d102226da048c01b04ee024209dc3cd0661024631a801b012204ec0c382390562040c125800f039e099c1008a8113e209843508d6c8403003c88982008497092c0c3813b003602446908b4b1ee20b546e182cf0a820f244f68e6f06610b565a581fd15ee348431a8cc32016481c37185370a7e2fc45fb8d44859f006c0c38635012204ec15882392226092c6908dc31d8a46fc113c2a5044d0ac66908505173a43da125c6350036024409d81871702099c0f4800f164e35841489105054a128c889824b048627c46b6809f0dad092e14d8aea83d307a400d42278946089c69b8aea844f027c2b44187830e04ec048801b0206367c9788935044e04ec0c38d9f25e2006c0488d210e62370c8d2854118460cbc0228a02847313f46918524830f04ec00d809115ee040c31a80a525e224d40c38227801e089a0c3cd210e62370c8d28186814b088c6f080a48277006c13b813a82b32c440ac413b8036024457b82b10276006c04881e9001e1f2c59141e98c6a2d2c0e1c1d30a7102960528290814313fc69180a08277006c0488af70562) (ReplayFast.packedGroup 6 0x90c42d874d0f221d544bf911b1f3e2c7a06ec43d0a6a43fa05bc7590dbe07044b8858312d9018e31a801f004a12fc8e385b700360a4c07d8063207602dc03883d9065502de31a8063003e16dc0ff802b0046009425f801b052603ec81d8745009a044c8e381c71845018e00d82930c6a007c0128745097e471c1478151065e006c3a2863505260a3c0a8801f004a013408984bf05a2308c1e58c32809316a446b87210af2119c3094025809a007c00d8635004a1dcc2e2804900c60fec6e589d70fba2742031c01b003e013401280490c6a0a4c2db80fb0226230420a866f1dee01540f98023017e01c420a805503e6008c0b28de7180217c2024c5b7050e00540244025803e16dc00d829301f618d43a2815f051e053c0a88f7911823bdc8e3832f0c6a007c00d829301f616dc026874502be0a3c0a781511ef2230477b91c70cde16a4084811305a21c8c611802502750136031801f009a18d400d82930b6e3f9493780fb266209dc0b781f1016e2c62031c01f0c6a006c14985b701f60c349278eb4809b007c00d85b7009a05643a2810902261b641498635051e054406e89c31a76018c60181eb0331037631a8a1b1806018e9278827040d013600f85b702b2006c1498745003e18d4147814f1ef1007e00f801b009a04a41b48da1063a1844886866d22410136026801b052618d40aa800500c63a3c087805502c20cbc1428b130ce1018e0268155000a367c00f81fb0c6a006c03180dd10a646940f88bbd157e0f7c23a8ff90fee27e40ae8103023e4c94897415d852605920aac01b003e099c149914902aa05444274155809a006c14980fb0c6a49bc0b7801f05160ad403180dd04ce214c05b884f008e05742e18a5c824b28bc10540dd8ace2eb2031c04d04ee013406e8005003e006c0928ec502aa18c406e801f0036013431a829302aa265c03141559efa29cc747412585262ba4142816081bb037413b804c81bb006c149863524de013400f80dd00c617141fd8125002a3b22092c01f00360a4c31a926f01ba013403185c507f6099c6fa884e80c713f4031851e81bb013406e8023002a3df40f940dd80360a4c026801f0c6a0a2c15a926f04ce03ec06e9261063606a405f40dd8c2214246048412809b007c00d82930e8a1b64084826701ba01340fd81c318e1047e4138a4518163cdc3108822809b006c42982930e8a042408986d90c6a0a2c8a48151023e0134608883b03d6048a08fcdc90f4a170206ec01b0526007c36c87450226042407d863501ba07ec0fe812503b6304453e8723023e3bec16e85c302a9076e05885190992163c337412580360a4c133812503871f8c3f486790f79049600d801f01ba2cf40fe84b681bb006c1498af4816b38f47218e54803f006c149801f265e3d5c3598635025205ac1f892350046079c4598369054a206435a8d63210a128c79d80fb239640ec0388e55036632cc05a86331cf502d65be8b50803f007c05a8e0b03be0a5a05ac01f00360a4c07d86350e8a3dc40af80b506920d1406e91c72076028c0e340b58036007c0af8725052604943a28113094603ec7b88b110c6a44bc0e182db0c260f7c05a878d0401070e092801b0e8a18d40898c47003e0a4c08486d91fda03ec5ae82531b222c4c2df802302ab297419740b582062c444be912f0386145c05a8155206a302c4a241c38a9e2aba0afc745022618d40af82850ce236445ba8dfc82bf0a4c734816b16ea48ca092c01f00360a4c07d863502be382c0f78fe503e239a46c880af017a049433b8b8b18062fe41fb861282bf006c00f87450db20424050852081bb02bc0fc8a7c8143079c60180af03fd007e31a801b05260a3c00f81510f6d01364138d2c803f006c14980fb0c6a49bc0b7828b056a1d1400f804d0b8a03740af80a103860d148e38a8703e6008c05f81c780e204ea0e1cb1103da055489784f70f1a1aea050c01b05261d1413380a1009a006c3a2829301f6099c0f98adf0046274c0d4c071109d057e15a84ab069e402c0e340dd80361d1402685c5003e0a4c133863524de0fec76480a1808e213a026c01f00360a4c3a2863501f649bc0b781ef03e2013405084ab016e300c0cc40b780fe27e44138bd0814318d400d829324de1d140f781f1009a141c00f8063239a1d140f881ef0e2e300c23a8ff924f21fa493586150f2219f419483b109da1f8a031c51d0e45013698882f2803f006c3a28635003e04ac5d6851d1f05007e00d874514e63df400d82930e8a18d414582b501f649bc0b78049003e19bc572804b811607445e4401f80360a4c07d863505160ad43a28f7d003e0124937816f0b9602ac5da808b179101260f980230c6a233200fc01b0e8a3df40f981e30c6a0a4c00f828b056a376c9378f9709dd006e02480a500363bc405b824b0a6602dc125801b0092013402580a100c502de133804d009601240fd801b17ce3cf435481cf010201fc23a87bd13461f8a050c63509fa319c2108d2303e21492025c01b1de2092c0258533009602841258049009a018e6cf92f100c50286025804d0092006c8d283f11b3e2afc8e690810dce11d47fc87e3014242148d7858d0fd21ef4130876e814339c477484b10a7e0a1421a404d8036012405b804c80c74214889829b092a0282026c24b0036012403180dd0a66006c024806301ba))) (q (q (ReplayFast.packedGroup 6 0x40e7d18dd902f23e2a07dc58b09160772026c63d004603ec08c89e7009a291c0e0801b14a2027c7b689a4809b008c07d811913ce18f400d8a51013e391c3c186ed009a16c462488ab037648c43e6404d804603ec08c863d0036294404f8bb72262046401180fb0c7a006c528809f13ce2edc0818a2718920a6c02641038232008c07d863d0036294404f8bb71c8e1de438e81a9146a4cac5d881030e8a22aa0d4c119004603ec31e801b14a218740a582511156190c51f41198916027c01180fb0c7a006c0d48119176e2b1c31082431a5506a631e801b023203ec011891d1336013630e80fb013e008c4a98909175e06a46248745020601320edc7770f06363c3768665195a0af208cc11903b60a5c01180fb050e0d5c66e9164852f03ec01185b1050e076e14b811981f6008c0ed829d050e40cc285885102310a7607d80230b620a1e04f863d0036094e5db898083b718f400d81db01f6008c1298c49053618dc04f863d0036008c143898085370fa4818850d0a1633b47ba8e67023204342a180a31515094e129809f0c7a006c0ed80fb004625b44c081c1050f3db448442538c7a006c07d802302960944494898112c23c84445425182de25f2121c64f13a9076e01180fb1239052e1b4824304a21aca07dc63d0036052c49d81db01f631240a5809f176e244c47f8f6d0376094a08cc1191ee9076e31e801b0046266c143814b013e391c3c186ed053503ee07d912f0c7a006c04f829d176e076a14ec63d0036008c4cd809f1c8e1e0c37680fb02960a6e6ab88ff1e12354a14bc023226103ee0a582870c7a006c04f8291146222844d686551a5638d407d8a5914761b14458429184962eda143c14b0c7a006c011899b1aae027c72387830dda008c47f897d0552394c3be827984ae0a6a0a5c48b050e0a442c5809f04f2052c16f863d0036312404f8bb710de43fc77c8abc8297162c04f827905be2edc1488287189218f400d829713c234ac87f861f157a1054676810315da2c1c4ee814b11e10a5e2c5809f04f20b7c7c8828685230a1c148848b052d0a6e2c69150852f18f400d858b013e09e416f8ef9176e18544378d2b1f2217f43108ab113820ae4568429189160a1c624863d0036162c04f827905be3be45db86151f222784695865d0c42189c37688d11402018c1748760850f122c31e801b0b16027c5db827905c22532140c505043d09f65db8926843308648e942798c2a32d42fd85f92001094e2458882849b16e4738424b891233ba121c21b0d8108e68078c8c844f0fb42a5421ba506006a0a5c4850295065e0cb8f34840f034c3b54201858e2daa0ffc245052107ae31e801a83d3237c22284511195079e38d91d0803f007c47d41dd8cae1af469541db92ee24ec366894c838f3e4467341c38c2a2edc4e3876483533384445416f87aa4c2205ec0bd1275057e31d812d07ea47120aec12d02d5043e08784411559056e064838282b3162448941558b1a4a5a09dc89b12410496327865115a1043e08785810b1228da08fc1fb0521043e55684411451042696f8f891f220b341e240dd981a1482004c1f9001102f62c48992815b0d3483d8b950b9e0e8c6fd40a584c22d4a011d0810c7a006c01180dd0a41008e29380ad0c7a006c04f830105f202f479c886f004614848288611014a0d840848bb7225e22fc66341098f8246a4596844b13ee3de48d140a58c7a006c46d88a123220292011c63d0036008c49a810f11b6029630f80a4817b0be4178830105be02b431e801b013e3ce443781550a42042405e861d205a1de438e8125117e26843e08c03025a3b8489384b91875042604f80ad05f23ce40aa852105e20b7c31e801b0c4e1844437863f224e1de436e871d021204ec092865b016a46a408f82db20e218240b39255122d055631e801b004624d414d413ba05a1ddc6c7861d176e26c4515878522aa11ba05ec63d003602f2092c9b123524274496858512c9047e32d84032351043e31e801b004624d45db40bd90de228405e41099142464479b40fb889e2f7206ec5030a020a4c3a286d9021229f4050815a815b0bf464f82fd1df2312417e9095022a043431e801b0a4a183460180a1015a4c6c81f40bda32243fa05bcd5d12f102d6648890a814b34ac7a1855911b501c6223898a809b391c3bc871d0cb624a402690230c0a24ac20382e112a5018e2d39136809b190481187790ea2254c37e892a80934a847b58223017a2bba012c8ff0b122432011c785114228b40ee8a2a803f112456a401b803e029400d8025003e130c09486b3052616dc07d8635246a3d5c7f6903b02d6079c3a283f1253a008c1e980b506b5008e00d8293003e009499786b3246a3d5c094863502d61d140118fed03ce4a741f886b520a242148e6810307be0124026897f1272128c4c38b0912950136842809f2262128c8e6879105021d5430f8afb128a260c9858932809344c484291cd0092302c4a54049a10a473404f8550804b007c052801f0b6e006c14980fb0c6a009425f80631fca0a2c0248475017e10440388c328093018c31a804d0092006c00f8025052616dc7f2872505160a945d681ed016e1e341218124816f128c08780b701ba221432c8a9d0c3e2a12024c01b003e009402680630ee618d414985b701f63fec02485ef04ee011c6f38164821f) (ReplayFast.packedGroup 6 0xb241b292a914b60cf420f80cd994e116c0bb8c72807303a468680a90aea033401c822b19c503361ae836b19a20b34683409b832201b42c680e91a1a0e3406080ab16622ccc04c87130e7a0ed41ae836506da0dbc1b58d0b1a0e0b345778cd108b608f4250849f0c4a3ff204cc02f0d0a0fe2036c05d01d234341c680c11a2a01b467e80e501c233145bd809b1a160b241b283b501321c4c38880cd0e0e0cfa04dcd1500da33f40708b7b01ca331402e80e91a1a029c04d80d90f321c4c3878685019a1cec74285a1043a04cc5b28141082e074a06cc06d19fa0394662819101c22dec0748d0d071a030405585950b320acc68380cd0e261cf41da84a106ba116c57740cd814e38a4342862b26c23a1420b8c73026605040e9409b96f600bc662807701d23434005868107f101b603b805d01d234341c680c1046a0794387874b019a320c0cd8d050786329a006c0011a12017468880e91a1a036c06c8cfd198a0034685807d00da345411a85d9040d01b668582c901b2331406d8cfd01ae2dec02e80e91a1a34441c680c10b1a01b4683901f06ba0ed404c871104661c1c68292711e7e329a036c03506fe0d7c38987110132486410686f50e0e08bc173874f1d79003606d8cfd01d234341c6806d01b2331406b8b7b00ba03a4686838d01821c4c3878e2903c2002c0018c83001a04cc5b28ca70616105c92240019a22000418a8d0b01362f840f0c0d701b633f411a822f1a2a33ec68c8896813734440748d0d071a026c34786910d0a1c641188cfd01ca0384208409b9a22000418a8d0b05a6028c04d8b7b01c2037c67e8cc5046a08bc68a8cfb19a215d41ae8dd5007205fc6718c3125aa078436d409b862a342c1eb8cfd01ca026a1ebc2d3046a08bc68a8cfb19a20d743b4409b862a342c04d80e91a1a0e340608cc507ae1a04344873b0e320ed41dc835d0876116c24f84a1082e16648328d150a7611b4201c17b194d0f5e2018cc4862b03a4686838d062a1c4c38886850e0e0f5c67e80db01ca03845f08411998a2dec201c02f07f308fc68743d781d234341198d0507ae341c76183f386462dea1ebcfdf08b6117c5fe8ca6862b03a468680c1076a0d945f080db00da33f2000c0e91a1a34441c6800117c2035c06d80d919fa01b45bd8cc501d2343406083c70007015c389870f0d0a002c001806a846303a40368d0c800303a46868d11071a030403b800118e601640cd874b0d3a1c3c3a183b506ba0d94685843b08b6127c20d8d0e800302ac05480a30002331406f91fd16f63b0c67e406da32a344a000c07701d23434688838d036601b420b82310016000418a815b1a150c56074906509e2344c6de809f10bd08c60748d0d01821a0438783b506d6341c687832316f600bc118406d9a22064403b80e91a1a0e34060806d0e96476c387845b076a0d741b283d680db06cc07480a300ae2dec070832300da13c441f8ceb23c60c5421884291b9600b21f3cc3107b30f4c68543d78876342a1e9c17b0dca329a1e8d0d3194d03a607180e9109d0f367b88ca6878f051c68743c39eaa31ca0e9c1d318610f065c58022877f033474543558af60d521d9c01b16490eb6235860a875306f424284e686b301ec76f433f8b3a0cfa1a9c7a30ccd0b7613880228587027c86d42658b02027c8de411f9be62472085c60f023d02ee042816d2212042c1ac8353015602ec16e410b82da17c4085846d234a09940858f191fd60eca132c16d0a4241342f441ff8c1a07fc934410b84ca1484042810b0fc211c2132d1090c2213fc8d98470821711ac35582c3075a05b41d480850bd2397c826851f059a184c13b8b8b04ca49b4217810a875b021435c416d810a0e741e084ff1e723b94577816d0fc2184a0b6c3c109fe3b9479c83ad03de183c1ce8aef010a301c238816d077d0f06892901722f10eb61d684ff010a0efe3eb845c875b3ce405c81af075a17ac2d380b91fca0ece1388288875b3ce427f85e71bb615ea1d4c3a90e1618a400d43a9a2120d548d983a90ce90cb61d6851f0a0213fc892832c875b3b9488f43839426070457e436192da070448e431386c20f1c5634229813e1874695422383c2088c7e687d104510ace1b58db3056505563bc87770e66363c0aa40099fda0024189437f87120d7c6c943638d461be420f8397167e1ca21b0c3c710c10d6e4408261111d0d3e26c88c4856b356c15a84ea8693015c02e8b90868f34241cb8d10868b027c3be434388ea02141a0c0831fde21e20aec1ef03e20574049425584aa4a8219dc1c124a105763088501005b18ec0ae802c863718ec939430d9566184a0acc15912450b3e1e484eb1712356c16784d0856b47e415a4305a0ca3d62179c64f0ca62b9a0efc1df06250ba6630892085bb16ac2f441c983922c4216dc617102d0b5e1548493053a05a46f642d59b3245c2168c63919350a362428489128104c691c8e0b1fca0a3405c8130859f02ac1a383bf1bf50ade245847f14790ad67138dfa82030fd408041fb87e600b20e4c129063a368488683f10682430c212406f8252368418e834119d23cec88688a303f612bc29880bf00de0722158c5870b22330214ec1691bb10a6e3b38d490f2d0a5e2468bbe850f1bbc74541c785ee071a128c0d51b5d055696b81552049077623f848515b906a623f848512bd)) (q (ReplayFast.packedGroup 6 0x1c3c2b08798801702ac62c84028007064468680d3071a343c26b80991a0e004c000807316f6015c0018799076a174c1ae8f2b17c201dc0178e85001a1a0409f800a8007064406980130e261c5400186850d863a1476e8ab917c209646718e3319f902666878d0d0026000404c8d1109ae0e3404d8cc5026a31cc0398b7b02b74bfc344871902b504d60c880d3071a135c20d801301ca0ed438986a70241026e68680991a220e3468784d70026000404d8c73083604d40cd8ca7104a067c22d81cd093e055c39e8b7b0d0a4bfa09ac0991a22343c686809b18e6106c26b82df0156004c61c86ad1ba21cbc343845725fe2dec0ab88c51a26478c141409b8002053c785409981363314737800105be026c66281b918e60694686801316f64bfc0e686810d461bbc04c8ca71b0e105c01e8134837318bc03985708137343468784df01a603940da8ca701ee06ac869809b1c0906d6000817b0281056e0728d92828f3a145f0884f028b38cc42e40e580020d74072414396f6004c0008dd10d0e3a140a0ce0d17c104fe116825d04d633f209ac4c708b6004c5bd92ff0d021bbc7ef8d0b074e487c87c84ce8267004c1bd837517c2038468540eb9e562f82074c4df09ae331468883ab1b7d02ae0898d131a1e02ac6868013000203a409a813f01d60c8c099814109be135c66288131a21050604f88e2826736dc6de813310ae0c12075cd131a1e004c68480eb0c9a027c46740eb8832107468880eb18e504fe05580e9026a344c68783fd000248140008f2b17c2105c009832316f63a1434381398e5a027c22a41359a1e34340098d0706663e44194843b1a160d7c45484df09ae331468881a5257103a66ff8ed51f26183c099864b003503961b580db900e2f82055c11301ca03a46858ef91f22343c68380db002604cc0558db7026a04e45f0836711521114457413981b600044034135914a230a055cd0f026636dc00980011a263b940dc8b8107ba02ac1d0839f1a22106468441338026131c4698d1081d3036c1ce80e51f2248ec20640e581b6004c000840b0642343c684832705fa344c07284cb202e0e741ee864d01d2045c05c81331a2242d439a81a70e4e33146d5834e8267004c0d281af097a058c463855f119d045e2e9856308ea342400080bf0b5608b468a852d07324c0a074c4750002105c20e841918e634440d792530b5606d2072c0db00020c846848d0b0592344c1938d0f07fa004c04f80e507ba0e841d18d111a2a10647d2930508a9039607285e7109d0396689864d0a8e14b404f898681b7036c68482f7073e089c000840d0c220fa418f8d1313b611d46748eaf2599036e68783fd0026036c66282f71a0e10347c882c507d22aac68883bd099206c40d7828881b70bdc06d40e19d063a1206dcd0f0026341c2068f9107d23704412862f1a22329c639841b165239b2055c8c912aa233a01ecdb70035004e000813301b6331400980ab16f5004e0098d0d01b6331407084e91a22343c09983271a0e0c946898d091cda1bec3798e6f1f9230c401e8ce281c3036c66280e11cde30c2070cd0f01b6331409c8dbb18e5004e06d8cc5026600040e580130266390406d8cc5034231cc0098b7b026e390c618401381c2004c09f8b7a8027004c6838133000207da070c0db198a04cc06fc0011d5502ae755813e8027004c09980db1dfa3312009c0df16f62f8405586f501be2f841b5803b0026021468582c702b60b942268d0e81570dac347876880272dec1b5803b01b6331444b80ab1862014407080e51a1204fc317863b002610a46e58efb107903966188133027a0ff408b40e1986203d409f40df97c2037c00a8047008a338c6188d130a2633ac1b5803b01b6331407080e50dea0bac2008d0e81cb0dac06480db198a04cc38983b502fa134c1dd8ca681bf04cc06f40e1871e0e3468a8bff1a21036e0998001078e2dec06d8c73026a38dc61840df8002385a06dc0db1862050c68740db878e2dec000807281af0d941da40c182fe3312055c1451a1d00e60bf8038814f05e46534099904a116c2358fdf1a15004e216813e801b137c0a38e3b047d00060098001001a2f82036c3891a15000600080a3015602a404c8cc517ca33f4009806c8133004c5bd802f1a1e00040748d0d09be08fc344871902f6329c06b8d07014e0d741b28098814f03a468680c1014e05fc1da8c3107120f6206bc01316f6343c017823f0d121c640748d0d09be0004053837f02fe0f9a01cc3d31861004e687800101d2343406080a701ae037c5f08cc509be00e4683836b02fe05ec6188ca707a6004c04dcd0b08b60e241438fde807300e41918d088073035c5f080df198a343c00080e91a1a026c683803906ba0d9468582cd075a100a01cc0e91a1a037c6628d0f00023154388870701ae2f8406f8cc502fe30c4053803901b305ec22d8013194d026e06f8cc501ae2f840748d0d06d600ec62a87131c521bd4955813d11b231cc1fe90b9186102669638d0a8073029c0bf8ec107cd003606d884e800303a46868d110002135c68740019a220004684800d17c200e466280e519fa037c036cec316f500e603b805d01d234341c680c1032200e41038e2d01322dec0708cfd0bba344a01cc06d01d234341c6809b16f6038467e822f19f608c438987111c521c1c34680391a16) (ReplayFast.packedGroup 6 0x31ca036cd0f00ee0e740428003000201b406180c716f633f400e8be917b23454682866118be341c16684cb202e0dd47c492a1172501b620c839700ba38b48ed8e2908b639b42658d0680cb000c0bf8c3080a7000c0be8c3080a31064687404586ba0d94075403b88ea00041dc91950baa33f40328d148073000c61881a5035600be0538cc480574bfc735837e801b2dec97f86830d3e041a001c00100060034683802b18e600bc68680e5007642e401c403b9df218bc279402f8002000c1e4880717c200ac639802f198a05ec78c8ca6805f06840a784e91e5100ae0158ca7005e06d4662402f801a341c0018001005e34442748d0d01ca39bc01ccb7b008a0502017c02b194e343c009800118723744343802f1cca2dea017c013005d00ae78890b31a22066c687841b005634240068d070006004c66284f1064a2dec01a86810d46048201ac035047d00ae0068d0f0006134c009802b07fa103407c803918e61074961872b0df21a8c1b192a91b0e34441e88d0a807300ac006840d01f23e4477c83fd1a0e0b146878013000218bc0bb8cc5194e2aac688933502a22dec01a80cb00d61a0c379813d02f60d7406d402b8002050401c800300560f2468640399a1e003468380130002201c5f080391a160d9c01d8c7321722dec74280e10d02105c20c86ef0c5e34447608cc5035e036201dc0391a160e44000880717c2003468383671a1e004c20e8ed11cfe1bfc22d8dd11b0e31f465340398002201c5f0802b1a1a0c24001803918e600ec1a384e9198a05ec9768ca6807300ac6868d0f001a341c001801321722dec74286810df239b468884e9035e00e4662403b9a1e0034683800309a6004c20e8ed10dfe374439f8d87194e03dc8698d11033600ec24f402b9a1e0034683800309a600041c580e5019200ac1da8b7b0e2601cc71492ab18e5003668780030026003468480511a1a3a045f080531a1601b45bd80e1083210746888c7309d206bc662817b079901b602883271a19014e0288d0d064e2dec1668375202e02147408be1001a34240298d0f00263a1434086870d461cb403683fd060e3ce45c580f501ee31cc653841d1b0d01b6687800309a6004c961845318e6105c20c80f50c5e3444869806c80a300341d88051066101b6653817b198901461d88003000238dc0ab84f2805f3a1404c400d87e600341908d0c801b00345f0802f0596000c26980131d0a1a2438c804506ba0d946858085074a10ec88f80511692174c0368d150baa344a036c4d30002344c8ca8cfd049209a405f405180020e341c78d111a2a129c2568c57063d01160098b6c807b2f841918d13028a486a01dc45b02e900ae00184d30026056a005c35d06f201b41da4003807a000c000800b06ee201a005c003007a002c683800117c201445bd83251a26342471b8157198a03140158ce30a2600ec1e585270c9a0134505403b99c6144c1628be100760e7400083dd06ba0b9c37a868f010d00ae0288b7b000202ac71b8157198a000c1928d091a1e01cc639841d1a2600f41ce800b00560f7402282d9023a2b4c2ae8557158a441440d411d9b7a192c306851f023a04cc0e08ab48267154c2ab8382823b27f42a989fa808b18b483f851f039100ae001805116f60c946848d0f000201cc639841d1a2639bc662804519fa179c015896f0a5a344421a8b78808b00040288b7b00e631cc7378cc517c2031400183251a1e00ac0c68d09083a004c688834706c6136410286bf04b20712015c05116f639bc6628003064a3424687800100e631cc20e8d13008a2f8401e839d0056045c0d5840280570f2c0429125005600a452485c480a3344c5f080131d0a1a0437c8067109e21741338051007a002c683800307960cb42f38d151832342456f911e81af0e741e585e706a900f601e8099801a2f8201ec001007a01cc0058b7b1a0e342c009836716d900f6687803d008a014442e403d98e6000c0558099082e106c20e8d111a120e8419280d702c600f490f40d79a42003c6de831e813331cc68580990026000c1928d0925521bfc6e88d87194e02ac62c815717c6331204dc35d06ce3c745f0409998e602ac00980110d021a8c6c38ca718b23c440b1401196f6004c0a3400b800602ac0098053064e0c846878b7b1a12002c639841d0022342c0708e8117c100465bd8d091a1e31cc20e81331a26000480b82cd073a0c1c1ee816d0c9a045c0d188a302c6003a005cf190156000c04c8cc5194e3a040bd8be0800734340058d0f09be331400180111a21026602981d48017000c688800b0023069400081d0801702646838d0f1a1a004c0008cc500160c8c0398d091a2631cc20e838b061e063411680110e1e2f7c8ca85d3217a33f2008c6f90d460c2c008811c8017343466280d30006344404c8d0700a6004c5bd800d17c2002c74281630d1206bc38c83d31a160e2406b400d80023832001cd0d071a343c26b848d0132341c02980ab0026000c66281d518e6106c04d800d16f60c8c0ab84351189003620d8013001a344a04dc41b0336004c351873b1872127c653845b10490036067838d09ae1c3c39583b90ac2115a001cd0d1a1e135c24680991a0e014c0558013000631cc20d800d118a316421a8ca70646050c61c400d9a1e31cc20d81b309ae004c0b183231a12344c1b1872b08ae)))) (q (q (q (ReplayFast.packedGroup 6 0xe40058cc5003a00346858d090592000c6188013000236ec5bd80311a1e03845f092a9012e3a0437f86f31a0e1cb446c840106ba115489681188073002c662801d034200040e88d091a1e1064688800b198a00740068d0b0722134c2748d0d00562dec0a9802e8057002c662800d1a16000c61880130062033c015806b1a0e1a2438c83b506ba0d946ce8be0805f002c06f8cc4803b34246398bc5001a342c6848c732552000c61880130dfe3744983400b803a00bc68684db01a600346858393000630c40058d07007e0b1c1af83b50e261bd49518d0e8017002c68480650079002e017806517c2007468684db01a600346858001059200e46838d0f08322f04714800a8073003468582c9003a00bc68684db01a60e4c1af83b50e26013c7148bc080171c4c005402f9a1e0034685807d0072341c00e8393032200bc01a8b7b000630c420082c700260c945558d08805f0074021802f00762dea027c051003900ee192804e805f010c116801d007600bc027c0511a1100be0018c3100020e7c6878d131cfa11d4639802f017d010e04a804316f6000c61880391a0e00fc00e801300d61a1c3968d0f09b23eb2021c00d1a1600e468382c7003a000c6188013064a342415d8d0e807737443438095000630c401c8d07007e026201cc00300a630c200ec00d1a1600e41c883891a12343400e83211a0d0076688800d1a1600e41c48d0d072a34546878003186200ec5bd8031047e1a0c37986810da6000420082c705ca0d741b3833717c205e403f8ca70356307c00e8cfb19fa07648968ce2807700346858039072234241c483251a1900e60218d15007634140c78d0f1a220034685807d000630c4000805716f600c4065804f047a00e460f4057800201947178be08087010c0328be0809f015c027404380763414120818f1a1e0034685807d000630c40218b7b00ae00c4065804f9c1e08fa021c04f1a0e00ec68282411a1e0c8c684805d00863a046864043801a342c03e800101a6137c021917c8017002c795404f80763414120818f1a1e0034685807d000630c4200803516f6013c02c8c7302fe2f84046800d1a160b1c0018c31007e0b9437886ef067a116c0bc8177194d013e0068d0b00fa343c01d8d05031e090401a8b7b009e034c06280d11a1a2f8467e8d1300da1bc437c8c19010d01b60068d0b058e000c6188401007e0894172851306ba09b4671404f801a342c03e818f048200d45bd82c7000630c4200803f1c5a1bd404d82e4806b015c0658e0f006900ee6878d11001a342c0018c31000206c401d83a117b633ec0368d07007e1004163804f16f6015c06580350d021a0c34286ef0de60b941b38be100fe2f4c68a83590f2a062c0c680cc809f000c6188d1100e634546e2804e80e7000c0368d110362000401d83a117b606cc0398bcf010201fc5e4408d86ba3c72039ccfd19f608ec0068d0b0aca341c68985d7010e3064295915680db000c618803b00a73a04027c17f17c100ee687800d1a16000c61880130002343403280d309be2f8401d8b7b006200ac11f8d070d12010e02787190016023201dcd0f1a1a0004688806517c201fc5e98d1501a600ec684800d1a160b2468985d51f4a38a43898bde8077000403f8bd31a2a06c40068d0b075602fc5ed824719f633f42ec82010646341a01bc475000217742ea8cfd075e3452006c003186200dc5f0805306f2341c1bb8d0d0076329c07880010116000c6188d0f0026010c0064053806e2f84000808e807702ac0298d0d006e2f8419a8e3d16f6033c01d4053806e2f841bb90c6806f000c61880c1066a00dc0368d11034a014c653846b02e500de01b8325006e0e946878003186234340be8ca71b8e31cc05580c9071a106c05340379a12343c0018c31002601cc1d883271a0e344c200803718e6027468884191cda04e437f409d82a6039a01bcd09058a000c6188401036600dc0098b311666107406c80db1da2027467f40db880200dc37d86ff0de61cb4172845309060dc427240d99cfa374c73640739a12343c0018c3100263434064817d0302329c6e38c7301b2036c68884d700e5036e23583a702e2373a06cc0031862004c26980730157344423582a280e71074077838b03360d8c35280730e1e1cac1dc83b508ae15542c48bb680db2dec061803b9a1601b45bd8d0f1a1a000c6188013006201ac34086a31cfa31cc01786890e32135c1c683310076344a017c003186206840d3802e80db1234687800318622dec018801300020e7403680ab07ba01ac34086870df21a8c382872d1cfa31cc06c9017064234241a38d130832045c1888189035a14b43498d050aea08f206cc39d00020f7468780031862004c683832d080239b4684911f08763e2406c8cc502ca136445b40d99a26158c2e9808500260004748822d0b5a34541cd85a30a52419420b870108a902ae0018c3100020ddc5f0817f02fa331486b8ca680db0f245bd80d9109e2174190826d1a122f8403680aa81b3134c6878003186200c40098d07082a100403586810d0e1be43968e6d08b2342488f83d51a263b942b08baa818f3a0c03540ab80a6329a053c077000630c4009800101de066c34b822d0e6a030204cc01300d5021e1928d0880e703bc20f908f0e5101b61ce84d300020194662819f0e6a08b4036819b08d2) (ReplayFast.packedGroup 6 0x18f43ba893d014a226406080410ca200c404f80c5003e1604695928b0c4d031649e80a5113200c404f8bb705fa10341f781d7126902960608041014a24f4018809f19b22edc2c080c7038e0312063cc790b0a112451a40c591d211245614041927a029402082fd081a0fbc1f68023018e112406240c78f5a2e2a062c8431715029649e8031013e02940f480c1018a11245688bb70b0e162c56681c7146d0316288809f11ee2edc479858b038e22b2052c09f006203042c1865101332edc69580658c422572029c09f176d0106560844911cd00c6062809f0082014c032809908821884052803105be030404c86210c821de43bf867d15b229fc66782b1208d029623f8a7880cb014c02080c500ca112423f80a51482327446a40a5813e188432087790ea2420c0f68b890099019602080c5091611fc5c48a3280a701040298099091611fc5198065155102662448a6280a7014c02080c508921104245847f013229d45119105113227bc53b80a514f502665c4847f09160d5c99888a680cb089c99d8d0307de0f02029c041018a290423f88bd15c5010604c84490c4201047c48f911f260b7c17e80530062044c50c40539682312a020c09908820314392894d0132010412584410c42014c0628659018e0324415882900ca032e11c8a38819322648828a99105e1f6403240c7813e166c27d862100ba1e743bf84192295014e06286590cb6027c5478a2b106220cc44c835d220a2a7c0298a968083026406287250192010465b920a808301743bf867d0ef21d743a880c50c42110422d865b013e00c48418041047225242c881e681330314392809f0132031c65d80c90196033c1ff80cd047229b2067c48914d5033632c83ff1042207c03240cb891229c2064c65b009a28ac45081ed09f20b0a063c0c7018a03241e49105030e0e12064c0990495031e04c82f90495031606380c10189031e04c828c818b0314570809f0f3a2b6c15b828d0b22148c0ee40c5851a2bcc26a82b715c22b6c23f884d1096019429183da81872cd46d440c18c8e006a055c0ab1102070444440ab837631ba053c6171d2d028617f89d8813b162c3a8848705c2211a04dc09f0c8102661f58dff021101962c0809f1c8e18742c8826504521dfc3cf877d0f3a08cc245867d00ca177a04bc26104c9025659b878e811f188431f87810e921ddc6c790e91c0e43ec24b8ba70b42167c8f484e0811b0fdc1a840878a1231d2003c5bb000d020623c828c80e7193c521406d84361b12035c1f11631016e36e821880a7391c3bf867d0b261df4870805323021e7c02d406581aa0e341df405d813e391a02dc19d071a08cc12840598be6461a02bc2f1205100de76a803680a7164c2aa918280a32cac1548a1e809f0d7408c404989fe4a4a023c24f00910116130855a8087183c1f78130807f490c290403d98c62e3a01dc90f132a0aa449240399442070458740379f260b3a018c09f1f8900be00d8b2a8057161c2e981eb130218747bd87830dda35a46f98e531395007615483448023027c614400da30a25c2005c01d0b9a004c0ae801d0002002c20b8081010601d403f808508ea2fd45cb8d1f1ab232c40618237001a00446438d67032603cc71c400d8252002c00e85cd0056000404184751a3e08dc5cb807f17ea030c0408cb1010a3564988805b1d52105c008800d06863fbc21687ad1ac63594228819680234c4405880af003a173475480108057021423a8d5900fe2fd498880b1010621b44278fef1a3a3c6c3c483651abd00760058417003a14a418e834900560204041807f010a11d45fa8b971a3e35646a88cb101864b041c886ff1c52374443b8c87050a352c0ca93428057007427e8bfb002500760098fe5015e0572009c00b0a4e148484083010026217406e812d0141004e00985210a064204293800b003a200c6c8827f09990076015801d1d52008c84089870a42184479c800b048a00bc05780b110f217442cd8740805f004c84085211e72149c180801d180604b47708208805700740118ea913290076754801a802742040098f391d52008c1d940139d523ce40058267002600740158b9b041a33e2015c213041e2dda00ecd43171a0844678400b8016149c29083230602007493a8c02803b002c0118ea90fd1004600d85d08017004400540138036171a008c0050d65002e00580471c2e028c601851f0016011c70b80a305e22e2a006d2b31a35002e00282710635000e0af82950172202a000c001001a342c00e80111a0e0c846868045002600ac5bd8003186200c400e80111a0e0c8468680cf00d61a2438c800d1a160e246898d0f001633141da83b709ae34440d28036802300ac0178683002100be0018c311a1e10040158b7b001a342c16380311a26084467180010de60b941ae8367225a2f82015c01d0646343c0158d0d003a003468580031862004c683803f058e0d7c20082e520821bdc22d872d1a26027c22c845509a6105c074402b864a007601c801d1a12002c662800d1a16000c6188013005e34340158dbb16f600c406780c6805700bc68680391a12003468584d3005638f45f080c906ca4c02015c02f1a1a00346858d09072200ac5bd402f80720074684800b198a003468580031862004c01d84d31a1e00bc0a98b7b01c22f849548e810dfe341c3968fac8077)) (q (ReplayFast.packedGroup 6 0x1c640194077855e082a03ac499007d019611980d5007d009e222802680bb37846cf8f6280af24342c0890a80a7194c12d404f85ba002a025c0410ef2027c0e140418182010404f8e4700ca026a020c09b0c3e027c723804100963cf402788731df2399c7ba83e90c3617f430a810d1daa0bbc5a383c513ba25ac52c82b91641013e0208ed50082012c79e809f1c8e2d9c4b58433091a11fc020804b1e7a027c723804f16ce25ac4cd8ef905be0fa404d85fd0bf217ec30a88550f0e294419c8281162d013e40a80408097027c72380c112ee012c0608041013e1914723845118b6224a025c0c1013e026c30f8e471311010604f86451c8e18f40608cc90182010404d861f013e1914723814b11b50106060809f0c8a391c4a687ef089e224c149806e804f009c0474035804e00d201fc0271ce900ce013869c801713f428f863921023224178800b08ea469404f84fd1b7a012c5c5400b89fa148402784fd007e49840058d51006601048828529000a2e5c02b83a320520bf46b191931b7a356496087030d12014c03f8845106e2fd42218e8480a700fc6a885290066015c1d1804f220a40a48c98d5925821bfc6e884fd24c200145cb80870c722fb4029821e80af13f401f9261000a0cc2027c03f009e3ce201fc03309fa18e418b853f245a00fc9888b8b1e7100fe814852906462e5c019853f000201041018cf505fa358c6de831d09fa00fc44c85b30aee08ac4278d1f1c661fec5fa86c70d023a1201fcdbd04ce2a4c6974033808213f431c90bf006600fc3ff8056807f13f488293111ed600fc10f81230875015e882911f20520c8c27e8dbd06660d0410f8bed009703f4910838702c22242020c0410096358a029c0ed01fa03fc9108c87196230f40c981370235013e27e8087220a18e49888ee5007e015c5f68199061a434400b404b89fa49840058023000a354404391050c720044197833126220bc4180821f17da066407680fd01fe29946438cb10a7a3562020c00b008213f40118639062e14fc9168d6300224c445c5404189fa008c88286390a8a42fc01980050082358c008833326223dac1808199087501061908d631dca0042018c99304c2249a016cb37018500a602581cf1526099c6664027806200a43bc809b0c3e1f64310809f0c8a017401387ed0f8e09343e7844b08a21f0c62d87a6805303043da86dd0f7601e403d82a10fd9009e0148031013e01e403e80270ada1d7c3b1877b0ea61cdc02e809b0c8a40bc00882df1df200b402788391e62113c0c287090f6100b6018802d08960304431402780f201ec060887b0f76009c018402980621eec014807900f6030443d802780ba1de436e802680530304018809f00f201f403b80290ebe1d8c3bd870d0e6e017404d864510d617f430f80110fb2441440e80751b2e21f442c8373194a218a014c0c1005201043f6402980621eec06080830fb201e403d8053005201d4435805d0ef21b7415087f280eb13f484085b30062027c03e807b045634946549111017500a601880c10051014e01880c100a600a643e805d0ef21b7401440538062030404187d900ea01e403e805309ea17ec302860701361de436e8733010a0c0c44c9081051a119410f87e10f9102163dd807b10d6474c3f940538182020c3ec807d00f615bc2c687d50c7201d427e9081205200fc01990bf0642066402991970bd9020e03e807b21d61fb202ac5812361014e018809f00fa01ec6ea8d24809f00c404f8645002201d435a4041806201f403d856b00b900c66fb87e6805b030441c402980f201ec3fc82a11019009e15087f48043013c0f68021013e03ea010c35d018245944b68981123a0d84327861d0042047c0138f091211009e30a86e90dd64c5c3bd897b1f322d344bc8d5d12a500861ae86150582397437486eb088a4c5c3b2877b12a625ec4be8f99016d007e0418085015e02c461040178af63d842bf40139fda163c2be400380063dd409683f50006004c00b863b05320c8400f84371d2a3b24010801702020fd4014812d1b42009c01688e5012606ac02980310be201040ff40539f0e05ca018c12d07ea368408080c10b9204ba00fc3230531004e00980170042009c4c24003825a18ec00183f5086e12c40184003825a18ec1fa8da1000609d40b54003825a18ec0108017004e007c1fa8da1086e03dc01480c10d52004c74a8de524ba000a025cc1519e500c61398030808303040d8827b1cae200a018c12d1c32188a00fc319053207ec21c401b958e26ec15489fa8023012c00f80110182006c02080310046044c63b81ef18a100c601880531582161c56640538b06160456140318096007c018809f176e2b4456387c52235010644c804080370104018809f1092210c5db858111322562008c04b003e00c431e801b16822bcc008811326623e5c898404b8c7a006c02986210882012c020809f0c2a19043bc805513e62a3c64b9317012e032c513405580a6110402080a50c4200c404f8c8500a611044a3405392ae015431e801b006232842c1805280ab254c025c0550096010444c810f0062027c31e801b024a026202ac4410082029444c804b021e0152052caa30e4a468202ac621006232ba025c8bd008318f400d801f0f1a044c99882931892103c16a860f082a015474792cd051e48a4093804a803f) (ReplayFast.packedGroup 6 0x189c01180410ef2185413b886f1efa0a343b2813b232224d405a82a903b5014e020877f0da2004401181ed013e019c10b825703de01bc06080a301c617c413b803118a2014a00ec011003a2264060804f0062263c4c98b531311007644c809f0c9e187400e8083126a1802041c01d00220be42d283c9197e38f4041401d8022008c0088899011e00740f787e5117a014a047c06f0021014e04f8935052100761f8863b1b96129c7fa83f11659004600880c1005201342e28053003a31ea029c015013e00a4898835704a500760088029009a1dcc95e8011005201342e28773226201043bc801d110e3d6200ec61500a5004600880c1002a027c00e848904a5007600a89428023004434d809f002a03044c08e470ef21c7400e87830dda24243ac8085802a021200ed11322620054171888b089e20d40b780368023030400a808f002244c488983cf1212260400e87588023004400a8c69013e43fc00a8894811f0a3400a801118d2027c87f8015130201043c186ed002a1d6448480859e1225b2034c44b0c8a1e043a486b10ef21c7424280150e8e06f441a81050812401c1d4814d029210141c6806903360f9417384a50e761bc203fc44b1ebe1e043a487790e661c74081407d891a2d6c01b4075851a2c2c02f406f83e2008a019c033076901963c186ed0f021d2422581c11cc60cec15f82c1071a0674032401d80821e0c3768e53227a0072021c3c906960bb201fc60d0c6a02b200cc0410eee363c04f83451bde43c42c68084802b01d40608d3500fa005426980410ef21e043c182db0e921bb4021801900520a34053803e8087005426980750abe03042888d6b124e01bc0218bb680fb01d42af80c10a2224344e588fd1222098430e8e470bca2edc3c186ed20de137400a40758a22174c00a804109a61e043c187490dda0304010807d0f6623f448888ff0382187401482c1057e2404119825f055a112c19d80751c9101f600a84d30a22008406080410f061bb43c087490ef21ccc38e809f0ba618f430a8485157600fc5d4892700de00a41e5891519660a7401b829b1bba0a9416f84090cfe22041b48916807f1214269863d1e1207043f5893b05820afc014825904be0a9c4a68cc9067600fc045406f9236010469a891305b61de200cc8ff12760aa403e4015812e1444060806f002a00a400c804d216e07b40f1808f0b1601fa047c0410ef21d4404f86150a360b7c7c8805380a600da03fc5111aae44c46f8857b11fe163400e406f80de0274060809f00fe092c24483c9129a2404154808e80ff030469a809d00821dec3bc85110c2a01fc3b2858b0b0602944a6899b131e3e1c1e4895d163a3772052c0410f061bb405291130152242a052c0ab1202243447f816f07aa029448140ab80821e0c37687771b1e007483c8e530b1a123412b8bbf22a225f204ec0c100821dec3bc809f0c2a245424488fd124e124404e8abb1246244c5d4816f07aa245c052ca0d1bb901be060809f0a2200dc4f0847f00de02943ac827c814b11fc06080410ef61de430a807f00a6160c48580a5131d02a600e82791ca501be0608037013e144423f80a9013224541ea80ab0c3a2edc3218d57110201bc80d40ab8182249a054c03708fe03044f080410ef21ccc3bd851100fe012c2c580a91222266c4c9894d02d23cc419a8fae8153030401b85630c3a0294480890d11fe190c1e7887f1ef201be03782b4814b01043c186ed0eee363c3bc86dd013e05a400e8f6d20f2394c92a82a10b1a0e6c11a81b7037e095c13791510fbe1b5204bc0410f061bb43bc877b013e241c48d80a501820a344bb80970922007472989730b1a095c4e640a580821de430a80a5006e014c0148d52814b027c5a0891b120e02ac7b680c112ed02666b58099122902864be804a813700dc5c2849323d90266060845b08f6012a04bc941013a24ba00ac029014200540f9804c811f393c7a4908a80fb01f415e406f8182025c1498369011e4c6c03740978182311490e8368811f1acc91a836903f24872045c44b09c5021614b803680ff185c14f404380520a32007c63d001e073c04f8cde80533e4c6fb807f07920f2c0608ed5098e32740e78037008602ac0148615008202143bc8cd506260f6c2c38052810b09cc7cb4029898e00a2021c2f72676010c50385da8087441464e82f71daa103402185da81073754195407f85ee32745088e41066500a60888028802f13fc00b407d84c224da035c0230fc23dda023cf39227e4a842c684ff03be030444c80bb051a0a9402380d7249a027c1a2862717ea2ce46958d5f06de01f2023cee50be20c9c4274017802e011c1108dda806f37dc4b480410f061bb43bb8d8f006e03044b58905123248c483c8f09036612348a7895e806f03044b5864f006e01ac8c6822880d7259c03580c1003e00dc4b5861d0c9e392c2c38961004607c40f784ff220a0be453789630152438404585a517f63a7203dca6f1a4e169201bc0c1006d01ae663806b0182012a035c07b00d6241203dc65b018225ac30e864f12ce485c496406b80821e0c376807b11321f04060896b00d604ec78491a2806f06a466380371add00fe1c6803e80d7008c27f80c112d6226428f806b00922e7c16f82b7127e4a3c17a894e80fb027c4f58a4d03823d4203dc7bf125901e62aa8bba8067))) (q (q (ReplayFast.packedGroup 6 0x1dc030861305f6000c5a2407180560f8c060801f0022196c02881691e9e12340384027a632009a028c02b00220b5c01240278102009a007c051001d020601180c1003e0204034803b1fad02062e980630b0e01f6882800080c301e41be4049902a37dc00083e91eea04546fb8029009a0434060807d0092007441d806080fb0fa47ba81151bee043403e903080ff030400f406180d2185c01e878f0ea63be416f806080fb00745a2407b80a636a2018c0310b22006201bc473006d01e61a6803680ef0fc401b40758b0e475a038c4630e721cdc37087a11e2900f6245803d00521224015406f8382008a036c129063a44740438530800300044bf406b80022242028c00100a100be000802e8077000401d4039800200e2034c001130d019e00084a880cb00044de406380022ada02fc0011a7101760008b5080af00046a3405380022a4a027c0011e1901360008b42809700049174049800246d2023c0012315010e00089be808300044cf403f8002287a01ec001127100ce00089e88063000452f402b8002252a013c0011321009600089748047000449240218002263200fc0011329007600087e88037000451040198002298200bc00113c900560008aa6802700044d540118002243a007c00113c5003600089b8801300043fe40078002256a002caa50003004400780c100821e0c37680010526001405e8159004a394c91881bb06b500160068005001e01340f79311018201bc3dc80410ef6185400b88a11a6a1e3a000c00501820034003801109fe003c02681ef26220024537801304ce01bc3dc8b5500821e0c376877b0c2a0a240008f19002a005c01888a10129005e002800d262201bc007804d03de1ee404f8290802b02f40ac802524620aa45e540018182001c0028011001a13fc004800f009a07bc9888a6f00260a24000826700de1ee407a90b9078200f40468ad9009602f40ac82a90049004e05c8f5d04a9003600680110182005400780410ef21854121897d0ec90036008800f009a027c00a85b5001a37cc13a927e8023003c0268007000a22641388011262213fc28f8f8f0092238400b8223008d004600a80211261003e00888990022174c014835d0082030400a8c81001e2a54434897700ca285a007c0050022003c0608c8100520a341ae80410f021d2404f8007002a18f40098019054a0da403b801b003a125c731401d802a006c5078809004d004e00880c1190201043c186ed002a241c0428a04801f0044014835d013e030400280151902004c4b680150052030464088b500821e043a4809f001e22e4038874716c601f4533400f802a00a40608c81116a0a3402087810e9218dc0458f8b00fa003a009c015152a23b403489768023004400280c1030600544c04011800a030400f80410eee363c00380150022004c03589788027193c00380110c2a01043bc802900260a343b28037003a0054546807f149d00760c180048027001c01480050182004a008c005018200a400380110027004c00e84ff004601bc0f782f900f5007601b82670c3a027c0608015023e29d40258d2f052600ac69888e88027001413383c90182007c02087771b1e001c056806b069a00fc6ee86110a1a004c1c091e50121004632780050182007c014835d00821ddc6c78779000e005430a8011015a01ac1a6861108de12348708afd10ca2a4498680651ad5004630e802900821ddc6c780c1006e00742c990e100f24b5c04d82a512820da4008401d806e0014014801503062bf403f8a90802301fc3218888801b16c47c48356800f013c0068007000a141431c8015018225f402087790c2a090c3b28015002204ac2d84011802a0d5c050400d85a20012003c007000a141431c861307be01043bc8733009e005401480c10022169c96880630d5e0cd4146800c802300a40608005000e141431c861300821ddc6c7804f002a004402180330b1a260400e907c806714142bd86af16ea0fec07e805c803b123400883c909a6013c0608015000a001c4c0801d1586126c01b834d1bba0e0417d8ea509e100761a2819d06ba01043bf867d013e005401587d312a617842ef849d04c608cc0194011809e030400a800700821ddc6c780050a0a004483d858d130241f4649896c802300a414680c1000a001c28286390c260f7c02087790e66013c00a803716ea0c4c23083351a65003601b831308c1001e00285051002493401b804f0182005417986390c260f7c00e80530c3a027c6ae8007051a293c6954007800a0c740068d5d0a0a013c00a8011000e4c7c08f83c9249a00dc40086390c2601043c186ed01320af416082a5036613c42598427017e042c044809280a70014060809f009e00545808a9508f601b403188dd163600ac87f401d800a141401b80c10082055400280410f061bb402780151aba285c3c58b1a80230014282924d10020304027801508fa3574050400d8a0a16f40fe854c800b004402087830dda1de4060801d0c2a00140148c81051a21bc3b2800d231e0ba47848056800b004401181ef00de01043bc80c1003a185413b886f000a24d43b2808100be0a32002c011004609c400580c110de00140f7806f00821e0c3768779003a18540298c3f109e1d9412b813b2322394c05a4053810201d2002c01100460074060800500a63afc14986b30016) (ReplayFast.packedGroup 4 0xaa403f4019807a030402b807a802700f400e8003020a01ac060829304ce014c01d802c80130304010801300360024019802b0c3200740018591007a01543b680530bc2155c2ae807d00d1004e00e80090056008430c803d00aa1ba40098591006241bc0d9901b0071004e01e801d00aa1db437486510006004c00c804f250a41bc3b08075054a00e4035800106d222f2009c03d00aa1db400e8003006e004c01391b8806f00f400186510cba1b8402a879b055217d46368669066a17fc246925502ce05a401b402b803a00ac01040098042002400e802b802a017c00fc915007a000c006804b04c201640224009804200f40018619003e1644015804100120154374876d008e09843b085e10bc601ac2ab83b100da01a2023c0030c3200f402a86e90b221db4021862500e634f4483848d04c241bc7a585e280830104015c01f0c32008c01e80030089009e0328557220a01a200ec02b00fe000c011864f113200f430c87650dd2004478480248007000c0608063009a011c44c801f0022007400384ff0046014403b9030803b226402e80248007030400180270002160c010801d000e0184008801f0076108c03c8fae80c3007c00180250022001c02ec02300de0d4a00ec02700b9000e013805d0046009c000801d079618ec2c1802100e2)) (q (ReplayFast.packedGroup 2 0x36a2004c009007a000c005891501820054130800d003e0114729858d0bee128c374805b2541002e01180130182186401e801d0006015c612878f0d9e1ba43b6871f00320a94130876120de01ac0db829306d2006c00b804305560f8405984071f4201a431c800b0516000403281f500ea08542cb80348037) (q (ReplayFast.packedGroup 1 0xa400140018c9e013401e80010c2e000c0248023000e39ec3128f170366382493280248007000c00e803d0012001401f861900ce0304017864f001e) (ReplayFast.packedGroup 0 0x37dc0008f9500050006011807f000a00041548010800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28625 : (runProg 6 (evenMask 217) (s28625,get4 s28625 0) p28625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h64 h84 h90 h91 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s28625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4428 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z971 20),(R Z5624 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2151,Z7030,Z2151,Z2151⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4771 u22 22) u86 86) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1376 91),Z5768,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u62 Z2360 62),(R Z7251 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3351⟩,⟨⟨(R Z436 u89 89),(R (R (R Z5225 u22 22) u86 86) u93 93),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u100 Z1754 100),Z5842,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2541 121),Z7585,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R u14 Z670 14),(R (R Z5302 u22 22) u86 86),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6816 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),(R Z7845 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4555,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1062,(R Z5652 u96 96),Z1062,Z1062⟩,⟨Z2210,Z7071,Z2210,Z2210⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z317 7),(R Z4837 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1471 u30 30),Z5784,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2425,Z7302,Z2425,Z2425⟩,Z3415⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5243 u22 22) u86 86) u96 96),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u100 Z1845 100),Z5865,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7671 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3712⟩,⟨⟨(R u71 Z736 71),(R Z5532 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2012 71),Z6886,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2843,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),Z5728,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2245,(R Z7143 u116 116),Z2245,Z2245⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z334,Z4866,Z334,Z334⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5803,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2443,(R Z7407 u108 108),Z2443,Z2443⟩,Z3471⟩,⟨⟨Z557,(R (R Z5270 u22 22) u86 86),Z557,Z557⟩,⟨Z1897,Z6720,Z1897,Z1897⟩,⟨Z2659,(R Z7729 u108 108),Z2659,Z2659⟩,Z3756⟩,⟨⟨(R u14 Z774 14),(R Z5558 u93 93),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z2059,(R Z6907 u28 28),Z2059,Z2059⟩,Z2866,(R (R Z4212 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4668,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z1200 20),Z5752,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2316,Z7195,Z2316,Z2316⟩,Z3231⟩,⟨⟨(R u71 Z366 71),Z4886,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1729,Z5822,Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z7490,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3596⟩,⟨⟨(R Z596 u108 108),(R (R Z5286 u22 22) u86 86),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1926,Z6779,Z1926,Z1926⟩,⟨(R u20 Z2684 20),(R Z7762 u28 28),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3806⟩,⟨⟨(R u65 Z843 65),(R Z5583 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2086 57),(R Z6961 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2900 u64 64),(R (R Z4242 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4445 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z977 20),(R Z5634 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2162,Z7042,Z2162,Z2162⟩,(R u57 Z2947 57)⟩,⟨⟨Z286,(R (R Z4777 u22 22) u86 86),Z286,Z286⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5772,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7263 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3359⟩,⟨⟨(R u90 Z469 90),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z7590 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨Z705,(R (R Z5306 u22 22) u86 86),Z705,Z705⟩,⟨(R u7 Z1981 7),Z6836,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2786 62),Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4565,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5712,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2230,Z7077,Z2230,Z2230⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z321 71),Z4852,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1557,Z5790,Z1557,Z1557⟩,⟨Z2429,(R Z7341 u116 116),Z2429,Z2429⟩,Z3427⟩,⟨⟨(R u91 Z529 91),(R (R Z5258 u22 22) u86 86),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5871,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2613,(R Z7688 u28 28),Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u71 Z745 71),(R Z5539 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2019 71),Z6890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2853,(R (R Z3984 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1165 71),Z5733,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2252,(R Z7165 u116 116),Z2252,Z2252⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z338 7),Z4871,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),Z5809,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,(R Z7421 u116 116),Z2449,Z2449⟩,Z3501⟩,⟨⟨(R Z569 u28 28),(R (R Z5274 u22 22) u86 86),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1902,Z6735,Z1902,Z1902⟩,⟨(R Z2663 u116 116),(R (R Z7737 u28 28) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3762⟩,⟨⟨Z802,(R Z5566 u93 93),Z802,Z802⟩,⟨(R u100 Z2067 100),(R Z6922 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2873,(R (R Z4223 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4689,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5756,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2334,Z7199,Z2334,Z2334⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4891,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1736 u36 36),Z5829,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2489,Z7500,Z2489,Z2489⟩,Z3615⟩,⟨⟨(R u14 Z609 14),(R (R Z5290 u22 22) u86 86),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1934,(R Z6789 u108 108),Z1934,Z1934⟩,⟨Z2741,(R Z7780 u116 116),Z2741,Z2741⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5606 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),Z6986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4248 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4468 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z986 20),(R Z5639 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7050,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4782 u22 22) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5776,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2403,(R Z7285 u116 116),Z2403,Z2403⟩,Z3380⟩,⟨⟨Z481,(R (R (R Z5234 u22 22) u86 86) u93 93),Z481,Z481⟩,⟨(R Z1790 u36 36),Z5854,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2560,(R Z7594 u28 28),Z2560,Z2560⟩,Z3690⟩,⟨⟨(R u7 Z714 7),(R (R Z5310 u22 22) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1990 7),(R Z6841 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2827,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4573,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),Z5716,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2235,(R Z7097 u28 28),Z2235,Z2235⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z326 71),Z4858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1578 u27 27),Z5795,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2433,(R (R Z7360 u28 28) u116 116),Z2433,Z2433⟩,Z3437⟩,⟨⟨Z541,(R (R Z5262 u22 22) u86 86),Z541,Z541⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z6409 u28 28),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨Z2632,(R Z7701 u108 108),Z2632,Z2632⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R Z5544 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2030,Z6894,Z2030,Z2030⟩,Z2857,Z4047⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4628,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1172 71),Z5742,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,Z7173,Z2261,Z2261⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z342 7),Z4875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1695 65),Z5813,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,(R Z7448 u28 28),Z2453,Z2453⟩,Z3512⟩,⟨⟨Z574,(R (R Z5278 u22 22) u86 86),Z574,Z574⟩,⟨Z1914,(R Z6746 u116 116),Z1914,Z1914⟩,⟨Z2668,(R (R Z7752 u28 28) u116 116),Z2668,Z2668⟩,Z3776⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5574 u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z2071,(R Z6928 u108 108),Z2071,Z2071⟩,Z2877,(R (R Z4228 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4700,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5760,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7216,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4897,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1741 100),Z5833,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7521,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3632⟩,⟨⟨(R Z647 u78 78),(R (R Z5294 u22 22) u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1943,(R Z6796 u28 28),Z1943,Z1943⟩,⟨Z2757,Z7822,Z2757,Z2757⟩,Z3830⟩,⟨⟨(R u90 Z910 90),(R Z5610 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2121 121),(R Z6996 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4536,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5644 u96 96),Z1023,Z1023⟩,⟨Z2194,Z7061,Z2194,Z2194⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z309 7),(R Z4829 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1458,Z5780,Z1458,Z1458⟩,⟨Z2409,Z7296,Z2409,Z2409⟩,Z3386⟩,⟨⟨Z493,(R (R (R Z5239 u22 22) u86 86) u96 96),Z493,Z493⟩,⟨(R u100 Z1796 100),Z5860,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2585,(R Z7632 u116 116),Z2585,Z2585⟩,Z3696⟩,⟨⟨(R u7 Z722 7),(R (R Z5511 u93 93) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1996 7),(R (R Z6879 u108 108) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2834,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4587,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1143 7),Z5722,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2239 u108 108),(R Z7132 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z330 71),Z4862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5799,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2438,(R Z7392 u108 108),Z2438,Z2438⟩,Z3454⟩,⟨⟨Z550,(R (R Z5266 u22 22) u86 86),Z550,Z550⟩,⟨Z1879,(R (R Z6563 u28 28) u116 116),Z1879,Z1879⟩,⟨Z2655,(R Z7721 u116 116),Z2655,Z2655⟩,Z3741⟩,⟨⟨(R u14 Z769 14),(R Z5549 u93 93),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R Z2055 u36 36),Z6898,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2862,(R (R (R Z4202 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4647,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1187 20),Z5746,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2268 u36 36),(R Z7186 u116 116),(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z362 71),Z4882,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1703 65),Z5817,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z7468,Z2461,Z2461⟩,Z3524⟩,⟨⟨Z586,(R (R Z5282 u22 22) u86 86),Z586,Z586⟩,⟨Z1922,Z6753,Z1922,Z1922⟩,⟨(R u20 Z2675 20),(R (R Z7757 u28 28) u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3789⟩,⟨⟨(R u1 Z817 1),(R Z5578 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z2075 100),Z6939,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2888,(R (R Z4235 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4716,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5764,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u62 Z2351 62),(R Z7244 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),Z4901,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1750 100),Z5837,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2512 57),(R Z7566 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3642⟩,⟨⟨(R u14 Z653 14),(R (R Z5298 u22 22) u86 86),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1957,Z6807,Z1957,Z1957⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7832 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3859⟩,⟨⟨(R u91 Z954 91),(R Z5617 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u121 Z2128 121),(R Z7007 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2938 57),(R Z4411 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4432 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R Z5630 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2157,(R Z7036 u116 116),Z2157,Z2157⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4773 u22 22) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1377 91),Z5769,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u62 Z2362 62),(R Z7252 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3352⟩,⟨⟨Z440,(R (R (R Z5226 u22 22) u86 86) u93 93),Z440,Z440⟩,⟨Z1755,Z5844,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z7586 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5303 u22 22) u86 86),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6817,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2777 62),(R (R Z7849 u108 108) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4556,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5709,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2213,(R Z7072 u28 28),Z2213,Z2213⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z318 71),Z4849,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u30 30),Z5785,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2426,(R Z7303 u108 108),Z2426,Z2426⟩,Z3422⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5244 u22 22) u86 86) u96 96),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u100 Z1848 100),Z5866,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7674 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3713⟩,⟨⟨(R u71 Z739 71),(R Z5534 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2013 71),Z6887,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2848,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z5729,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2246,Z7152,Z2246,Z2246⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z335 7),Z4868,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,Z5804,Z1659,Z1659⟩,⟨Z2444,Z7412,Z2444,Z2444⟩,Z3472⟩,⟨⟨Z559,(R (R Z5271 u22 22) u86 86),Z559,Z559⟩,⟨Z1898,(R Z6729 u116 116),Z1898,Z1898⟩,⟨(R Z2660 u116 116),(R Z7732 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3757⟩,⟨⟨Z777,(R Z5560 u93 93),Z777,Z777⟩,⟨(R u100 Z2061 100),Z6908,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2868,(R (R Z4215 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4671,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1201 20),Z5753,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2318,Z7196,Z2318,Z2318⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4887,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1732,Z5824,Z1732,Z1732⟩,⟨(R Z2477 u64 64),(R Z7491 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3610⟩,⟨⟨(R Z597 u108 108),(R (R Z5287 u22 22) u86 86),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1927,Z6780,Z1927,Z1927⟩,⟨Z2719,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2719,Z2719⟩,Z3808⟩,⟨⟨(R u65 Z847 65),(R Z5584 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2089 57),(R Z6969 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2902 u64 64),(R (R Z4244 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4452 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z980 20),(R Z5636 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2171,(R Z7043 u28 28),Z2171,Z2171⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4778 u22 22) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5773,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7275,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3372⟩,⟨⟨Z470,(R (R (R Z5231 u22 22) u86 86) u93 93),Z470,Z470⟩,⟨(R Z1787 u36 36),Z5850,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2550 121),(R Z7591 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R Z5307 u22 22) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1984 7),(R Z6837 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2789 62),Z3874⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4567,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1075 u93 93),Z5713,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2232,(R Z7078 u108 108),Z2232,Z2232⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z322 71),Z4853,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1562,Z5792,Z1562,Z1562⟩,⟨Z2430,(R Z7349 u108 108),Z2430,Z2430⟩,Z3428⟩,⟨⟨(R u91 Z531 91),(R (R Z5259 u22 22) u86 86),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5872,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2619,(R Z7692 u28 28),Z2619,Z2619⟩,Z3725⟩,⟨⟨(R u71 Z746 71),(R Z5540 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2021 71),(R Z6891 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2854,Z4020⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4621,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1167 71),Z5736,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z7167 u108 108),Z2254,Z2254⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R u7 Z339 7),Z4872,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1689 65),Z5810,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2450,(R Z7440 u108 108),Z2450,Z2450⟩,Z3503⟩,⟨⟨(R Z571 u28 28),(R (R Z5275 u22 22) u86 86),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1903,Z6737,Z1903,Z1903⟩,⟨(R Z2664 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3763⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5569 u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u100 Z2068 100),Z6923,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2874,(R (R Z4224 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4691,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5757,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2336,(R Z7200 u116 116),Z2336,Z2336⟩,Z3254⟩,⟨⟨Z386,Z4892,Z386,Z386⟩,⟨(R Z1738 u36 36),Z5830,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7512 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3616⟩,⟨⟨Z625,(R (R Z5291 u22 22) u86 86),Z625,Z625⟩,⟨Z1937,(R Z6791 u116 116),Z1937,Z1937⟩,⟨Z2743,(R Z7785 u116 116),Z2743,Z2743⟩,Z3825⟩,⟨⟨(R Z859 u89 89),(R Z5607 u96 96),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u121 Z2115 121),(R Z6988 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z4249 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4516,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z989 20),(R Z5640 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7051 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z304 7),(R (R Z4783 u22 22) u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5777,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2404,(R (R Z7288 u108 108) u116 116),Z2404,Z2404⟩,Z3382⟩,⟨⟨(R u90 Z482 90),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨Z2576,(R (R Z7595 u28 28) u116 116),Z2576,Z2576⟩,Z3691⟩,⟨⟨(R u7 Z716 7),(R (R Z5311 u22 22) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1992 7),(R Z6843 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2830,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),Z5717,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2236 u108 108),(R Z7105 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z327 71),Z4859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1579 u27 27),Z5796,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2434,Z7364,Z2434,Z2434⟩,Z3446⟩,⟨⟨Z546,(R (R Z5263 u22 22) u86 86),Z546,Z546⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z6411 u28 28),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨Z2634,(R Z7703 u116 116),Z2634,Z2634⟩,Z3735⟩,⟨⟨Z758,(R Z5546 u93 93),Z758,Z758⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,Z2858,(R (R (R Z4197 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1174 71),Z5743,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2264 u36 36),Z7177,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z343 7),Z4876,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1698 65),Z5814,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R (R Z7449 u28 28) u108 108),Z2454,Z2454⟩,Z3517⟩,⟨⟨Z577,(R (R Z5279 u22 22) u86 86),Z577,Z577⟩,⟨Z1919,Z6749,Z1919,Z1919⟩,⟨(R u20 Z2670 20),(R Z7753 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3778⟩,⟨⟨(R Z809 u96 96),(R Z5575 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2072,(R Z6930 u116 116),Z2072,Z2072⟩,Z2878,(R (R Z4229 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4708,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5761,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7217 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4898,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1743,Z5834,Z1743,Z1743⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7526 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3633⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5295 u22 22) u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1948,(R Z6802 u108 108),Z1948,Z1948⟩,⟨Z2758,(R Z7825 u116 116),Z2758,Z2758⟩,Z3835⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5611 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 Z2123 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2933 57),(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,(R Z5645 u96 96),Z1038,Z1038⟩,⟨Z2196,Z7063,Z2196,Z2196⟩,Z3018⟩,⟨⟨(R u7 Z314 7),(R Z4832 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1461,Z5781,Z1461,Z1461⟩,⟨Z2413,(R Z7297 u28 28),Z2413,Z2413⟩,Z3388⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5240 u22 22) u86 86) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u100 Z1797 100),Z5861,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2586,Z7642,Z2586,Z2586⟩,Z3707⟩,⟨⟨(R u7 Z723 7),(R (R Z5514 u93 93) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1997 7),(R Z6883 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2836,Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4590,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1145 7),Z5724,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2240 u108 108),(R (R Z7133 u28 28) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u71 Z331 71),Z4863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1614,Z5800,Z1614,Z1614⟩,⟨Z2439,(R (R Z7393 u108 108) u116 116),Z2439,Z2439⟩,Z3456⟩,⟨⟨Z551,(R (R Z5267 u22 22) u86 86),Z551,Z551⟩,⟨Z1885,(R (R Z6695 u108 108) u116 116),Z1885,Z1885⟩,⟨Z2656,(R Z7723 u108 108),Z2656,Z2656⟩,Z3750⟩,⟨⟨(R u14 Z770 14),(R Z5553 u93 93),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z2056 u36 36),(R Z6899 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2863,(R (R (R Z4203 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4652,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1189 20),Z5747,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2295,Z7191,Z2295,Z2295⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z363 71),Z4883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1704 65),Z5819,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,(R Z7472 u116 116),Z2463,Z2463⟩,Z3589⟩,⟨⟨Z589,(R (R Z5283 u22 22) u86 86),Z589,Z589⟩,⟨Z1923,(R Z6754 u28 28),Z1923,Z1923⟩,⟨Z2677,(R (R Z7759 u28 28) u108 108),Z2677,Z2677⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R Z5579 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2076,Z6941,Z2076,Z2076⟩,Z2890,(R (R Z4236 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4719,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u91 Z1372 91),Z5765,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2354 62),(R Z7246 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3333⟩,⟨⟨(R u65 Z424 65),Z4902,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1751 100),Z5838,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2518 57),(R Z7568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩,⟨⟨(R u14 Z654 14),(R (R Z5299 u22 22) u86 86),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1963,(R Z6808 u28 28),Z1963,Z1963⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7835 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3860⟩,⟨⟨(R u91 Z958 91),(R Z5619 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2131,Z7016,Z2131,Z2131⟩,(R u57 Z2939 57),(R Z4412 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4436 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z974 20),(R Z5632 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2159,Z7037,Z2159,Z2159⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4774 u22 22) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1384 91),Z5770,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z7253 u28 28) u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3353⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1758,Z5845,Z1758,Z1758⟩,⟨(R u121 Z2544 121),(R Z7588 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5304 u22 22) u86 86),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6829 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2780 62),(R (R Z7851 u108 108) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),Z5710,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2226,Z7075,Z2226,Z2226⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z319 71),Z4850,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1553,Z5786,Z1553,Z1553⟩,⟨Z2427,Z7304,Z2427,Z2427⟩,Z3424⟩,⟨⟨(R u91 Z522 91),(R (R (R Z5245 u22 22) u86 86) u96 96),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u100 Z1851 100),Z5868,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7676 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3715⟩,⟨⟨(R u71 Z740 71),(R Z5536 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2016 71),Z6888,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2851,(R (R Z3982 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1161 71),Z5730,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R Z7156 u116 116),Z2248,Z2248⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4869,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),Z5805,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,(R Z7413 u28 28),Z2446,Z2446⟩,Z3475⟩,⟨⟨Z561,(R (R Z5272 u22 22) u86 86),Z561,Z561⟩,⟨Z1899,Z6731,Z1899,Z1899⟩,⟨(R Z2661 u116 116),(R Z7734 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3759⟩,⟨⟨Z783,(R Z5564 u93 93),Z783,Z783⟩,⟨(R u100 Z2062 100),(R Z6915 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2869,(R (R Z4216 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4681,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5754,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2320,Z7197,Z2320,Z2320⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4888,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1734 u36 36),Z5826,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2478 u64 64),(R Z7497 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3611⟩,⟨⟨(R Z598 u108 108),(R (R Z5288 u22 22) u86 86),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1928,Z6782,Z1928,Z1928⟩,⟨Z2735,(R (R Z7766 u28 28) u116 116),Z2735,Z2735⟩,Z3818⟩,⟨⟨(R u65 Z849 65),(R Z5586 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2091 57),Z6971,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z2904 u64 64),(R (R Z4245 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4459 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z982 20),(R Z5637 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7044,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z295 u78 78),(R (R Z4779 u22 22) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5774,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2401,(R Z7276 u116 116),Z2401,Z2401⟩,Z3373⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1788 u36 36),Z5851,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2551 121),(R Z7592 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨(R u7 Z710 7),(R (R Z5308 u22 22) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1986 7),Z6838,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4568,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z5714,Z1129,Z1129⟩,⟨Z2233,(R Z7080 u116 116),Z2233,Z2233⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z324 71),Z4855,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1563,Z5793,Z1563,Z1563⟩,⟨Z2431,(R Z7351 u116 116),Z2431,Z2431⟩,Z3430⟩,⟨⟨(R u91 Z535 91),(R (R Z5260 u22 22) u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6031,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2620,(R (R Z7693 u28 28) u108 108),Z2620,Z2620⟩,Z3729⟩,⟨⟨(R u71 Z748 71),(R Z5541 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2855,Z4036⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4623,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1169 71),Z5737,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,(R (R Z7168 u108 108) u116 116),Z2255,Z2255⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z340 7),Z4873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1692 65),Z5811,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,Z7441,Z2451,Z2451⟩,Z3505⟩,⟨⟨(R Z572 u28 28),(R (R Z5276 u22 22) u86 86),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1905,(R Z6738 u28 28),Z1905,Z1905⟩,⟨Z2665,(R Z7743 u28 28),Z2665,Z2665⟩,Z3764⟩,⟨⟨(R Z806 u78 78),(R Z5570 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z2069 100),Z6925,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2875,(R (R Z4226 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4696,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5758,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2339,Z7204,Z2339,Z2339⟩,Z3257⟩,⟨⟨Z387,Z4893,Z387,Z387⟩,⟨(R u100 Z1739 100),Z5831,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7518 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3619⟩,⟨⟨Z638,(R (R Z5292 u22 22) u86 86),Z638,Z638⟩,⟨Z1939,Z6793,Z1939,Z1939⟩,⟨Z2744,(R (R Z7792 u108 108) u116 116),Z2744,Z2744⟩,Z3827⟩,⟨⟨Z864,(R Z5608 u96 96),Z864,Z864⟩,⟨(R u121 Z2117 121),(R Z6990 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2927 u116 116) u118 118),(R (R Z4251 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5641 u96 96),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7058 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z305 7),(R Z4822 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5778,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2405,(R Z7290 u116 116),Z2405,Z2405⟩,Z3384⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5237 u22 22) u86 86) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u100 Z1793 100),Z5858,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2581,(R Z7596 u28 28),Z2581,Z2581⟩,Z3692⟩,⟨⟨(R u7 Z719 7),(R (R Z5312 u22 22) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1993 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2832,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4580,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z5719,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2237 u108 108),(R Z7124 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨(R u71 Z328 71),Z4860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1597 91),Z5797,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R Z7366 u108 108),Z2435,Z2435⟩,Z3447⟩,⟨⟨Z547,(R (R Z5264 u22 22) u86 86),Z547,Z547⟩,⟨Z1871,(R Z6493 u28 28),Z1871,Z1871⟩,⟨Z2651,Z7704,Z2651,Z2651⟩,Z3738⟩,⟨⟨(R u14 Z759 14),(R Z5547 u93 93),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R Z2052 u36 36),Z6896,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2859,(R (R (R Z4199 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4640,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),Z5744,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2266 u36 36),(R Z7178 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z344 7),Z4879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1700 65),Z5815,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,(R Z7450 u28 28),Z2455,Z2455⟩,Z3519⟩,⟨⟨Z580,(R (R Z5280 u22 22) u86 86),Z580,Z580⟩,⟨Z1920,Z6750,Z1920,Z1920⟩,⟨Z2671,(R Z7754 u28 28),Z2671,Z2671⟩,Z3780⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5576 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u100 Z2073 100),Z6935,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2884,(R (R Z4231 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,Z4710,Z194,Z194⟩,⟨(R u90 Z1328 90),Z5762,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7223 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z4899,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1746,Z5835,Z1746,Z1746⟩,⟨Z2507,(R (R Z7529 u28 28) u116 116),Z2507,Z2507⟩,Z3635⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5296 u22 22) u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1951,(R Z6804 u116 116),Z1951,Z1951⟩,⟨Z2761,(R (R Z7828 u108 108) u116 116),Z2761,Z2761⟩,Z3854⟩,⟨⟨Z917,(R Z5612 u96 96),Z917,Z917⟩,⟨(R u121 Z2125 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2935 57),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),(R Z5648 u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2198,(R Z7064 u108 108),Z2198,Z2198⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z315 7),(R Z4834 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1469 u30 30),Z5782,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2418,Z7298,Z2418,Z2418⟩,Z3390⟩,⟨⟨Z515,(R (R (R Z5241 u22 22) u86 86) u96 96),Z515,Z515⟩,⟨(R u100 Z1799 100),Z5863,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2596,(R Z7647 u28 28),Z2596,Z2596⟩,Z3708⟩,⟨⟨(R u7 Z725 7),(R (R Z5515 u93 93) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2007 71),Z6884,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2838,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4592,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1146 7),Z5725,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R (R Z7135 u28 28) u116 116),Z2241,Z2241⟩,Z3071⟩,⟨⟨(R u71 Z332 71),Z4864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5801,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z7398,Z2440,Z2440⟩,Z3458⟩,⟨⟨Z553,(R (R Z5268 u22 22) u86 86),Z553,Z553⟩,⟨Z1893,Z6713,Z1893,Z1893⟩,⟨Z2657,(R Z7725 u116 116),Z2657,Z2657⟩,Z3753⟩,⟨⟨(R u14 Z771 14),(R Z5555 u93 93),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u100 Z2057 100),Z6900,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2864,(R (R (R Z4204 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4664,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1191,Z5748,Z1191,Z1191⟩,⟨Z2306,(R Z7192 u28 28),Z2306,Z2306⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4884,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1706,Z5820,Z1706,Z1706⟩,⟨Z2469,(R Z7483 u108 108),Z2469,Z2469⟩,Z3591⟩,⟨⟨Z593,(R (R Z5284 u22 22) u86 86),Z593,Z593⟩,⟨Z1924,(R Z6760 u108 108),Z1924,Z1924⟩,⟨(R u20 Z2679 20),(R Z7760 u28 28),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3803⟩,⟨⟨(R u1 Z828 1),(R Z5580 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2080,(R Z6942 u108 108),Z2080,Z2080⟩,Z2897,(R (R Z4240 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4727,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1373 91),Z5766,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2356 62),Z7247,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3335⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u100 Z1752 100),Z5840,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),(R Z7578 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨(R u14 Z657 14),(R (R Z5300 u22 22) u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6814 u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7838 u108 108) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3861⟩,⟨⟨(R u91 Z961 91),(R Z5620 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2136,(R Z7020 u116 116),Z2136,Z2136⟩,(R u57 Z2940 57),(R Z4416 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4440 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z976 20),(R Z5633 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2161,Z7038,Z2161,Z2161⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z270 u22 22),(R (R Z4775 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u91 Z1385 91),Z5771,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u62 Z2365 62),(R (R Z7255 u28 28) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3355⟩,⟨⟨(R Z464 u26 26),(R (R (R Z5228 u22 22) u86 86) u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1763,Z5846,Z1763,Z1763⟩,⟨(R u121 Z2547 121),(R Z7589 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5305 u22 22) u86 86),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1977,(R Z6835 u108 108),Z1977,Z1977⟩,(R u62 Z2783 62),Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z5711,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2228,Z7076,Z2228,Z2228⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z320 71),Z4851,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1556,Z5788,Z1556,Z1556⟩,⟨Z2428,(R Z7322 u28 28),Z2428,Z2428⟩,Z3425⟩,⟨⟨(R u91 Z525 91),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u100 Z1857 100),Z5869,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7683 u108 108) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R Z5538 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2018 71),Z6889,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2852,(R (R Z3983 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),Z5732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2249,Z7158,Z2249,Z2249⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z337 7),Z4870,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),Z5806,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2448,(R Z7419 u108 108),Z2448,Z2448⟩,Z3498⟩,⟨⟨Z564,(R (R Z5273 u22 22) u86 86),Z564,Z564⟩,⟨Z1900,Z6733,Z1900,Z1900⟩,⟨(R Z2662 u116 116),(R Z7736 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3760⟩,⟨⟨Z791,(R Z5565 u93 93),Z791,Z791⟩,⟨Z2064,Z6916,Z2064,Z2064⟩,Z2872,(R (R Z4219 u22 22) u86 86)⟩⟩,⟨⟨⟨Z141,Z4688,Z141,Z141⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5755,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2332,(R Z7198 u108 108),Z2332,Z2332⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4890,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1735 u36 36),Z5827,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2480 u64 64),(R Z7499 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3613⟩,⟨⟨Z599,(R (R Z5289 u22 22) u86 86),Z599,Z599⟩,⟨Z1931,(R Z6783 u28 28),Z1931,Z1931⟩,⟨Z2740,(R (R Z7768 u28 28) u116 116),Z2740,Z2740⟩,Z3823⟩,⟨⟨(R u65 Z853 65),(R Z5602 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2095 57),Z6985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2914,(R (R Z4247 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4464 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z983 20),(R Z5638 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7049 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4781 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5775,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2402,(R Z7281 u116 116),Z2402,Z2402⟩,Z3375⟩,⟨⟨(R u90 Z480 90),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1789 u36 36),Z5852,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2556,(R (R Z7593 u28 28) u108 108),Z2556,Z2556⟩,Z3689⟩,⟨⟨(R u7 Z713 7),(R (R Z5309 u22 22) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1987 7),(R Z6839 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2826,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4569,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2234,Z7096,Z2234,Z2234⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z325 71),Z4857,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1574 u27 27),Z5794,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2432,(R Z7357 u28 28),Z2432,Z2432⟩,Z3434⟩,⟨⟨(R u91 Z538 91),(R (R Z5261 u22 22) u86 86),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6341 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2623,(R (R Z7695 u28 28) u116 116),Z2623,Z2623⟩,Z3732⟩,⟨⟨(R u71 Z749 71),(R Z5543 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2856,Z4044⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4624,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1171 71),Z5741,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,(R Z7170 u116 116),Z2258,Z2258⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z341 7),Z4874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1694 65),Z5812,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,(R Z7442 u116 116),Z2452,Z2452⟩,Z3509⟩,⟨⟨Z573,(R (R Z5277 u22 22) u86 86),Z573,Z573⟩,⟨Z1911,(R Z6744 u108 108),Z1911,Z1911⟩,⟨Z2667,(R Z7749 u28 28),Z2667,Z2667⟩,Z3775⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5573 u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z2070,Z6927,Z2070,Z2070⟩,Z2876,(R (R Z4227 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4698,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u57 Z1253 57),Z5759,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7211 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4896,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1740 100),Z5832,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7520 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3620⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5293 u22 22) u86 86),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1940,Z6795,Z1940,Z1940⟩,⟨Z2745,(R Z7821 u116 116),Z2745,Z2745⟩,Z3829⟩,⟨⟨(R u90 Z899 90),(R Z5609 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2119 121),Z6991,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4252 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5642 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2189,Z7059,Z2189,Z2189⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z306 7),(R Z4828 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1430 91),Z5779,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R Z7292 u116 116),Z2407,Z2407⟩,Z3385⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5238 u22 22) u86 86) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u100 Z1794 100),Z5859,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2582,(R (R Z7628 u108 108) u116 116),Z2582,Z2582⟩,Z3694⟩,⟨⟨(R u7 Z720 7),(R (R Z5510 u93 93) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1995 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2833,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4584,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),Z5721,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u108 108),(R Z7126 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z329 71),Z4861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1598 91),Z5798,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,(R Z7381 u116 116),Z2437,Z2437⟩,Z3451⟩,⟨⟨Z548,(R (R Z5265 u22 22) u86 86),Z548,Z548⟩,⟨Z1874,(R Z6495 u28 28),Z1874,Z1874⟩,⟨Z2652,(R Z7716 u116 116),Z2652,Z2652⟩,Z3739⟩,⟨⟨(R u14 Z761 14),(R Z5548 u93 93),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R Z2053 u36 36),(R Z6897 u108 108),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2860,(R (R (R Z4200 u22 22) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z5745,Z1182,Z1182⟩,⟨(R Z2267 u36 36),Z7179,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z361 71),Z4881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1701 65),Z5816,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2459,(R (R Z7451 u28 28) u116 116),Z2459,Z2459⟩,Z3522⟩,⟨⟨Z583,(R (R Z5281 u22 22) u86 86),Z583,Z583⟩,⟨Z1921,Z6751,Z1921,Z1921⟩,⟨(R u20 Z2673 20),(R (R Z7755 u28 28) u108 108),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),(R Z5577 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z2074 100),(R Z6936 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2885,(R (R Z4232 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4712,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5763,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2347 u125 125),(R Z7236 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z418 65),Z4900,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u100 Z1749 100),Z5836,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2509 57),(R (R Z7562 u108 108) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3637⟩,⟨⟨(R Z651 u93 93),(R (R Z5297 u22 22) u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1954,Z6805,Z1954,Z1954⟩,⟨Z2764,(R Z7830 u116 116),Z2764,Z2764⟩,Z3858⟩,⟨⟨(R Z943 u27 27),(R Z5615 u96 96),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u121 Z2126 121),(R Z7005 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2937 57),(R Z4408 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4553,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R Z5650 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2207,(R Z7066 u116 116),Z2207,Z2207⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z316 7),(R Z4836 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1470 u30 30),Z5783,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2423,Z7300,Z2423,Z2423⟩,Z3413⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5242 u22 22) u86 86) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1817,Z5864,Z1817,Z1817⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7650 u28 28) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3710⟩,⟨⟨(R u71 Z733 71),(R (R Z5519 u93 93) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2010 71),Z6885,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2842,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4593,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z5726,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,(R Z7141 u108 108),Z2243,Z2243⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z333 71),Z4865,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5802,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z7400,Z2441,Z2441⟩,Z3469⟩,⟨⟨Z555,(R (R Z5269 u22 22) u86 86),Z555,Z555⟩,⟨Z1894,Z6718,Z1894,Z1894⟩,⟨Z2658,(R (R Z7728 u108 108) u116 116),Z2658,Z2658⟩,Z3754⟩,⟨⟨(R u14 Z772 14),(R Z5557 u93 93),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z2058,Z6906,Z2058,Z2058⟩,Z2865,(R (R Z4210 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4665,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z1199 20),Z5750,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3211⟩,⟨⟨(R u71 Z365 71),Z4885,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨Z2472,(R (R Z7484 u108 108) u116 116),Z2472,Z2472⟩,Z3595⟩,⟨⟨(R Z595 u108 108),(R (R Z5285 u22 22) u86 86),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1925,(R Z6762 u116 116),Z1925,Z1925⟩,⟨(R u20 Z2681 20),(R (R Z7761 u28 28) u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3805⟩,⟨⟨(R u65 Z840 65),(R Z5582 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2083,Z6960,Z2083,Z2083⟩,(R Z2899 u64 64),(R (R Z4241 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4770 u22 22) u86 86) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z1375 91),Z5767,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7250 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1753 100),Z5841,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2538 121),(R Z7584 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩,⟨⟨(R u14 Z663 14),(R (R Z5301 u22 22) u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1973 u118 118),Z6815,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7844 u108 108) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3862⟩,⟨⟨(R Z966 u84 84),(R Z5623 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2147,(R Z7029 u116 116),Z2147,Z2147⟩,(R u57 Z2941 57),(R Z4420 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28625 ok28625)
