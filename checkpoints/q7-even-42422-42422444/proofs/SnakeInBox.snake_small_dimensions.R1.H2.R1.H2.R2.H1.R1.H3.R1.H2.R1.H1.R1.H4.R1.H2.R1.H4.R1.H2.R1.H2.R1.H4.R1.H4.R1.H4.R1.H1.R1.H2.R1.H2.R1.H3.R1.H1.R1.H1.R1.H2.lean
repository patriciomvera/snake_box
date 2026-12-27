import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34903 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 7231844337501482516506) (lf 90117)) (node (lf 88858040197222780681601030) (lf 136351656640566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 963864884029227052) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 9150621005030519259220) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 352267) (lf 756690508633669660) (lf 855775195645329446) (lf 352267)) (node (lf 7449485359) (lf 125359358771296) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 918834384642506806) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 5460866824533992112136) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 1144014370239397942) (lf 8191327250706466537534) (lf 10403094675)) (node (lf 105015642742935) (lf 1008892084880932892) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 8412724206189379584058) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204243140798) (lf 891787500392595464) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86322065875085) (lf 117658213859356) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 9371756729744811786280) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 1053959967663112264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326257) (lf 909804097522712588) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204359) (lf 3473779) (lf 855768598978215962) (lf 1204359)) (node (lf 1384489) (lf 15301640256) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 9371972904725949218860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755045) (lf 9150611998930776129622) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 92368305389608) (lf 855777395071238186) (lf 7526974222789667537028)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 9371864823832450269238) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 7969669054559328321544) (lf 2023651) (lf 2023651))) (node (node (lf 117110136348821) (lf 136348770959424) (lf 7969930297422576746566) (lf 117110136348821)) (node (lf 8120705077) (lf 8412634117704157593628) (lf 8120705077) (lf 8120705077)) (node (lf 53332287348809) (lf 1008918473160097856) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 6272559594774731063308) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 117659019165736) (lf 6375596055) (lf 6375596055)) (node (lf 46734412128323) (lf 1026913080728617000) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699612367) (lf 1117024657037197384) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277119) (lf 7231844334202947633172) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 792721502327144480) (lf 9463472261)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 963869282075672628) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 9150621008329054142554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 855780693606121520) (lf 1695889)) (node (lf 1080961229026328744) (lf 6715425576528734748700) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14698602707) (lf 8412724203990356328502) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7969741112153366380552) (lf 7986798647) (lf 7986798647))) (node (node (lf 117657878806662) (lf 1080981567642140758) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911211163) (lf 8855401011470265925660) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007636) (lf 1008926169741606976) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025113761) (lf 8634085144969901506636) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244363) (lf 8191264177221939052564) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 1138760) (lf 936836690403262496) (lf 1368199)) (node (lf 1417261) (lf 139652204838996) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 9150539922645040398388) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 9372026976508780085344) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 1116991672695062580) (lf 882809987549134910) (lf 5436219409)) (node (lf 1482805) (lf 8855256896282189807644) (lf 1482805) (lf 1482805)) (node (lf 118761551593620) (lf 1008908577555349562) (lf 118761551593620) (lf 118761551593620)) (node (lf 16712122584) (lf 7453340364479616499720) (lf 16712122584) (lf 16712122584))) (node (node (lf 981870491076804746) (lf 1117019160754192486) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 8634112140179386712092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794715) (lf 1117024657037197376) (lf 794715) (lf 794715)) (node (lf 3260711) (lf 7010528436916257636364) (lf 3260711) (lf 3260711))) (node (node (lf 12148121769) (lf 128654940913716) (lf 12148121769) (lf 12148121769)) (node (lf 963883583311200390) (lf 9372062974519473537064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15772475619) (lf 8412697198885266473044) (lf 15772475619) (lf 15772475619)) (node (lf 3342687) (lf 7453250300183650320406) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 7010510430214329516058) (lf 155659)) (node (lf 100616656707747) (lf 117660227125306) (lf 100616656707747) (lf 100616656707747)) (node (lf 57729259970569) (lf 8043735273822407524396) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 9371999948313946046548) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 954848892238331932) (lf 7674755353052736733222) (lf 1400971)) (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 1008906378532094006) (lf 62128917192783) (lf 62128917192783)) (node (lf 1657386792259289136) (lf 7010393326728413020168) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013723795) (lf 1026922978950807610) (lf 104460987465790) (lf 12013723795)) (node (lf 855784546461073558) (lf 1080949679992602652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 9150620990736868098106) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 909801898499457032) (lf 3227907) (lf 3227907))) (node (node (lf 10805813397) (lf 126454307012636) (lf 10805813397) (lf 10805813397)) (node (lf 13624713411) (lf 8264961092519480180776) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418591) (lf 1117012562409111624) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227961) (lf 5682272796012252938260) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3408249) (lf 7969903251635556663322) (lf 1335435)) (node (lf 2751782921) (lf 16643981376) (lf 2751782921) (lf 2751782921)) (node (lf 120410282221763) (lf 9372062976718496792620) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 9150666042126304673878) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 139275) (lf 1053934681110429736) (lf 891806192090267690) (lf 139275)) (node (lf 62125695639569) (lf 756690504137375772) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080978823360118928) (lf 8486457137089800208438) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1859763) (lf 7010456377123196321800) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248530) (lf 125353386082376) (lf 972886378143219782) (lf 954862087519248530)) (node (lf 1405189058732671016) (lf 9150503880653881835548) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 66526963769429) (lf 1144026463994478656) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 126455112319016) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1144006672785080360) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621479630) (lf 8412670172889455689804) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522881) (lf 7453232284685629177876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 11274616843) (lf 7969849211738563002400) (lf 10000375941)) (node (lf 58827831861283) (lf 125358016593996) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 1053941275965259828) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487591464) (lf 8486529217773582450784) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1695879) (lf 837768496066019380) (lf 7674755358550294872112) (lf 1695879)) (node (lf 1466419) (lf 8043591149838238384156) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 9150593966940080570422) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 7010528434717234380808) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 1026940571136852058) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532061) (lf 8634058096983858167836) (lf 1532061) (lf 1532061)) (node (lf 6107521051) (lf 1026943867054456896) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 7969687071156861091852) (lf 3195163) (lf 3195163))) (node (node (lf 1466531) (lf 139649520484396) (lf 1466531) (lf 1466531)) (node (lf 56630151028807) (lf 9371900844932887904296) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709957996704) (lf 9150611993433217990732) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178833) (lf 972858890352525332) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 15033171975) (lf 87968313049120) (lf 9740205138888510980100)) (node (lf 164929965760524) (lf 126458199326806) (lf 164929965760524) (lf 164929965760524)) (node (lf 6375989323) (lf 8265123228703135580212) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897103) (lf 9371981942711529554020) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14026940557) (lf 100064618348598) (lf 7969885257028256448574) (lf 14026940557)) (node (lf 1482901) (lf 7822257242551085383708) (lf 1482901) (lf 1482901)) (node (lf 52232641372183) (lf 8486421110491804434490) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040024) (lf 855758702970912776) (lf 2040024) (lf 2040024))) (node (node (lf 1286173) (lf 1144042957541720170) (lf 1286173) (lf 1286173)) (node (lf 105015844192430) (lf 9371999917527620468764) (lf 105015844192430) (lf 105015844192430)) (node (lf 794709) (lf 981896874993221704) (lf 794709) (lf 794709)) (node (lf 3195179) (lf 792710507613519884) (lf 3195179) (lf 3195179))) (node (node (lf 15369412777) (lf 102266795671606) (lf 15369412777) (lf 15369412777)) (node (lf 8486466157489704943750) (lf 9150395803058917769260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442787) (lf 8412724220483030745172) (lf 15772442787) (lf 15772442787)) (node (lf 3424613) (lf 7453340372176197894166) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 765696606430642202) (lf 548883)) (node (lf 127005875314855) (lf 136351925076026) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745161) (lf 8634031084182186917932) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805189808295) (lf 8412697199984778100822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 1035913685531148316) (lf 8191327237512327004198) (lf 42334217805837)) (node (lf 11879702695) (lf 131956697071716) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 1080963973643763766) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174940336) (lf 5903624711100845686792) (lf 16174940336) (lf 16174940336))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 7969903274725300846660) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 954848888547246108) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571222) (lf 116553870278720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 8191327221019652587528) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 139648446742556) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 9371765736944066543656) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 1144037459110920264) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391803) (lf 7231817312605183361044) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3187075) (lf 8191327230915257237530) (lf 1597603)) (node (lf 7046832169) (lf 14362001480) (lf 7046832169) (lf 7046832169)) (node (lf 129206509461699) (lf 8264961099116549947444) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731273269289) (lf 8486511200076538052698) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 253963) (lf 1144006673658003496) (lf 909820590197129258) (lf 253963)) (node (lf 97318524526761) (lf 8412471988117571960860) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 9371900852629469298742) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 7231844327605877866504) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 131950724382792) (lf 108859033976902) (lf 1237015)) (node (lf 1414164371814629418) (lf 8265096193911231774748) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762043093) (lf 1026937269984591936) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293455) (lf 8191020978444014092300) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225552) (lf 98967589650476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377247941) (lf 1053934678895558696) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338081) (lf 9150539935839179931724) (lf 6510338081) (lf 6510338081)) (node (lf 3211591) (lf 7453340371076686266388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 12080734260) (lf 7453367399271520305184) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 117661971955796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1080962874132201524) (lf 114912724033677) (lf 114912724033677)) (node (lf 1630363545429098538) (lf 8634112177562782056544) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 98965375221812) (lf 909823889134665776) (lf 1140957193)) (node (lf 12148170915) (lf 7527091322972686172188) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 8855464076158700388406) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 7010555456314998652936) (lf 17114783927) (lf 17114783927))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102266662387868) (lf 8486511165991677591580) (lf 102266662387868) (lf 102266662387868)) (node (lf 122610245066907) (lf 1144037459110920256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 6493974566855176880140) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 12080185396) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 9371954888128416448552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6913040483) (lf 9372062994310682837068) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 7010483406417541988374) (lf 3359063) (lf 3359063)))) (node (node (node (lf 756683911430455428) (lf 15301959780) (lf 765703203500408870) (lf 756683911430455428)) (node (lf 1450157) (lf 139652339056726) (lf 1450157) (lf 1450157)) (node (lf 7449862223) (lf 9150666023434607001652) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567834670) (lf 9372026978707803340900) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 7674755366246876266558) (lf 11879587985)) (node (lf 3691405335) (lf 8486340029205837201436) (lf 3691405335) (lf 3691405335)) (node (lf 119311441748167) (lf 8265096210403906191418) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 7674728314962298044424) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15944730714125) (lf 94568469331996) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196298414) (lf 6715425583125804515368) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 696349) (lf 1144026463994478664) (lf 696349) (lf 696349)) (node (lf 3326251) (lf 8191210129628363997196) (lf 3326251) (lf 3326251))) (node (node (lf 810742502202294404) (lf 116560447045686) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 40136939708425) (lf 8412553061706957799468) (lf 40136939708425) (lf 40136939708425)) (node (lf 195720049893474) (lf 9150593983432754987092) (lf 195720049893474) (lf 195720049893474)) (node (lf 3359079) (lf 891795196571336726) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 7231979445490303877146) (lf 1204357)) (node (lf 8486285992611741450374) (lf 14227767360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979639883) (lf 8265123224305089069100) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108012517094375590) (lf 9371927891819419615318) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112710479126669) (lf 810740301231980584) (lf 7305766430581369323562) (lf 112710479126669)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 7822338321638029361206) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 7010438362724686807048) (lf 974899) (lf 974899))) (node (node (lf 10182981046450943836164) (lf 126453166161984) (lf 7969903275824812474438) (lf 10182981046450943836164)) (node (lf 4362526761) (lf 1116978477548503068) (lf 4362526761) (lf 4362526761)) (node (lf 1777753) (lf 131948912115776) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 5534689831825006821388) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 11274813480) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 8633913988392851816488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862871) (lf 1053968763756265544) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522875) (lf 6125039689778361270292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 7453250305681208459296) (lf 1409359877)) (node (lf 11342766217) (lf 15435874376) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 7822257255745224917044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 8634103167064992415834) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 94567328710700) (lf 93465871188010) (lf 81605370723245044590002182)) (node (lf 132503030833321) (lf 6715389547731715719196) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 8855401025763917086774) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 6494001586253917896712) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044239291965446) (lf 1117004867103031372) (lf 114356592115792) (lf 10256777044239291965446)) (node (lf 12819325099) (lf 8855392004271011168284) (lf 12819325099) (lf 12819325099)) (node (lf 123159866687700) (lf 1117009263874179136) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227925) (lf 5903633720499123699724) (lf 3227925) (lf 3227925))) (node (node (lf 123156108116112) (lf 116559775957036) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026937276964839618) (lf 8265060171711282511912) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510223393) (lf 8265123241897275113548) (lf 6510223393) (lf 6510223393)) (node (lf 3342663) (lf 7453367392674450538516) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 1105984) (lf 7674755349754201849888) (lf 319495)) (node (lf 8633859947400709554314) (lf 126458065109076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713499443340) (lf 8265060178308352278580) (lf 112713499443340) (lf 112713499443340)) (node (lf 15772434602) (lf 8855491120846208843872) (lf 15772434602) (lf 15772434602))) (node (node (lf 3288473609) (lf 1008905281906409524) (lf 7305793463174249873470) (lf 3288473609)) (node (lf 12282388627) (lf 8264961085922410414108) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 9150666024534118629430) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372063017957162926262) (lf 792708308187611144) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120407060603027) (lf 1117018061242564708) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956087) (lf 9371954881531346681884) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489244826) (lf 1144039658134208576) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293473) (lf 7453205258689818394636) (lf 3293473) (lf 3293473))) (node (node (lf 12148088995) (lf 119858847760436) (lf 12148088995) (lf 12148088995)) (node (lf 98531217821735768159698950) (lf 8855473075661373751336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 8634040113371674230868) (lf 15504023779) (lf 15504023779)) (node (lf 3178845) (lf 7453232285785140805654) (lf 3178845) (lf 3178845)))) (node (node (node (lf 92368641532038) (lf 15704612970) (lf 792724801264680998) (lf 92368641532038)) (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8412553067204515938358) (lf 13893198023) (lf 13893198023)) (node (lf 110621361574202983892762670) (lf 9372063008604333998182) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1543675923) (lf 1053942377691824182) (lf 909831585716060222) (lf 1543675923)) (node (lf 34638307581975) (lf 918820090991345692) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 9150539925943575281722) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114775774) (lf 7674737322161552801800) (lf 17114775774) (lf 17114775774))) (node (node (lf 2214830093) (lf 10469507100) (lf 2214830093) (lf 2214830093)) (node (lf 4362477601) (lf 8412526037910170271784) (lf 4362477601) (lf 4362477601)) (node (lf 53332690034775) (lf 1117009263874179144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7453376395475658784780) (lf 3178801) (lf 3178801))) (node (node (lf 1026919682631024772) (lf 125356540198966) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 57730333745223) (lf 1008900880973955116) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369789637) (lf 9150611997831264501844) (lf 15369789637) (lf 15369789637)) (node (lf 3228009) (lf 6125039693076896153626) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 7305631313796454940698) (lf 155653)) (node (lf 88859811084653856798556166) (lf 139650191573046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 8486421102795223040044) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 9371981933915436531796) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 810733704162213916) (lf 7453367402570055188518) (lf 614411)) (node (lf 3154468903) (lf 126458870415456) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434573) (lf 954863182198341686) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 5534653800828964536328) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 102263910039610) (lf 972881980096708670) (lf 12013707411)) (node (lf 135802505322663) (lf 1026906483658850332) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 9150611983537613340730) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 7674755336560062316552) (lf 3162371) (lf 3162371))) (node (node (lf 10537361557) (lf 119857237147676) (lf 10537361557) (lf 10537361557)) (node (lf 5033746499) (lf 819747495453573160) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701855) (lf 1117010363385823304) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391797) (lf 909804097925365772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3506547) (lf 891797395594592282) (lf 1335431)) (node (lf 3288670247) (lf 15435874368) (lf 3288670247) (lf 3288670247)) (node (lf 113813212455107) (lf 8855473077860397006892) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273498697) (lf 8855473100950141190230) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 92368037019688) (lf 7453367404769078444074) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 139654620758136) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 8043735279319965663286) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 8191029983444245594120) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 139647305891904) (lf 936857581124190278) (lf 117110136283269)) (node (lf 8120606761) (lf 8486421093999130017820) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769431) (lf 1026932871938015296) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 6493920523659648335884) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1035920280117575720) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699579599) (lf 1144050653250650184) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309887) (lf 7305631310497920057364) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 792721502729797664) (lf 10000343173)) (node (lf 58827026571307) (lf 117661435084876) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 1008905279020466228) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 9371981937213971415130) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1433739) (lf 1144008872681259052) (lf 7453367408067613327408) (lf 1433739)) (node (lf 1080961229026328720) (lf 810733699129049116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134467) (lf 8486511180285328752694) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 747672311913824264) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 1117010364661170262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 9150548916650155622428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794139) (lf 1026940568519524416) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 7231817308207136849932) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 8634031081983163662376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709622460577) (lf 9150593979034708475980) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260747) (lf 909808495569223700) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1630343) (lf 14228185172) (lf 936836690805915680) (lf 1630343)) (node (lf 26941055131661) (lf 119861129461846) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 9371900851529957670964) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 9372063005305799114848) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 1116991672963498036) (lf 882809987951788094) (lf 9731940489)) (node (lf 169328347856916) (lf 9150404801462079504412) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 1026922976333267002) (lf 1761367) (lf 1761367)) (node (lf 2040054) (lf 7674701293364533772296) (lf 2040054) (lf 2040054))) (node (node (lf 981886983818403978) (lf 1144040758518464614) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96114251522628260181950494) (lf 9150620974244193681436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 745557) (lf 1144050653250650176) (lf 745557) (lf 745557)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 11611218053) (lf 131953475846196) (lf 11611218053) (lf 11611218053)) (node (lf 1035941177349128326) (lf 7822230229749414133804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15504007363) (lf 8634058127770183745620) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 7453277321781414592534) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3260783) (lf 7453232287984164061210) (lf 286731)) (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (node (lf 57730333810761) (lf 8265096202707324796972) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214755541699262988326) (lf 9150666041026793046100) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 981870490002604060) (lf 8191264187117543702566) (lf 1663115)) (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 1026920777310011446) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974480) (lf 7453115184498247565320) (lf 1974480) (lf 1974480))) (node (node (lf 14161207443) (lf 1035930178205564986) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 1107989974220161190) (lf 1116978477548437532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068439) (lf 9150639005135377612858) (lf 135804653068439) (lf 135804653068439)) (node (lf 3252619) (lf 909801898902110216) (lf 3252619) (lf 3252619))) (node (node (lf 10805813389) (lf 128653330300956) (lf 10805813389) (lf 10805813389)) (node (lf 14161584323) (lf 8486322021404397453352) (lf 14161584323) (lf 14161584323)) (node (lf 105785658228184424664121374) (lf 1144034160575987784) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277113) (lf 6125012668180596998164) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3424633) (lf 8191264180520473935898) (lf 1597579)) (node (lf 7046766631) (lf 17046683712) (lf 7046766631) (lf 7046766631)) (node (lf 129206375243971) (lf 819754092523339828) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243881) (lf 9372026971011221946454) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 253969) (lf 1080956277062172679) (lf 7674755355251759988778) (lf 253969)) (node (lf 91880723694654925561987088) (lf 7527028272577902870556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1080987069898670224) (lf 8634031089679745056822) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1728691) (lf 7305604282303086018568) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 125353654517832) (lf 972886378545872966) (lf 954862087049461892)) (node (lf 1531963) (lf 9371864809538799108124) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 963886874261880896) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808796176) (lf 131952670539816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 918826688061177896) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144037465621446862) (lf 8486457149184428113996) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 11275427880) (lf 8191210140623480274976) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 128656551526476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 1080962874132135988) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 8634103170363527299168) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 98965106720820) (lf 7969903263730184568880) (lf 1695919)) (node (lf 3959857203) (lf 8264952078723155656732) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 9371954895824997842998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 1035947770391609434) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482925) (lf 9150566931048665137180) (lf 1482925) (lf 1482925)) (node (lf 52232909840411) (lf 1035951066443415616) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 693631315811188748) (lf 3244315) (lf 3244315))) (node (node (lf 1859747) (lf 100067638165556) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 8265123222106065813544) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013431976446263456) (lf 9150621000632472748108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244369) (lf 5903651740395191353366) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 15033491552) (lf 7305676356389798494246) (lf 79791760605864921497911300)) (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (node (lf 7449731147) (lf 8486511179185817124916) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324327) (lf 9150639028225121796196) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10805715081) (lf 100064886784054) (lf 8191246185913173721150) (lf 10805715081)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 8633995063081749282874) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 855758703373565960) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1117024658312331376) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796044470) (lf 9150666010240467468316) (lf 139650796044470) (lf 139650796044470)) (node (lf 794701) (lf 1008918473160097864) (lf 794701) (lf 794701)) (node (lf 3244331) (lf 7231979437793722482700) (lf 3244331) (lf 3244331))) (node (node (lf 15369314437) (lf 12214337590) (lf 15369314437) (lf 15369314437)) (node (lf 44535120453701) (lf 7822239236948668891180) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 8486511196778003169364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457381) (lf 8191210135125922136086) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 7453277323980437848090) (lf 548899)) (node (lf 127005875298467) (lf 139650460008506) (lf 127005875298467) (lf 127005875298467)) (node (lf 99135754527527676485877828) (lf 8855392013067104190508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135255434215622) (lf 8486484176279750525014) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 80999653353768227677749252) (lf 1080949681804935196) (lf 91266847932454) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 1116992771199598646) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16174940336) (lf 7453151213295266594824) (lf 16174940336) (lf 16174940336))) (node (node (lf 1220629) (lf 1144016569262653498) (lf 7969930296323065118788) (lf 1220629)) (node (lf 4362526773) (lf 981870486714122268) (lf 4362526773) (lf 4362526773)) (node (lf 9076770979996205891734) (lf 123151745351744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 972852293282758664) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 98967321215016) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 837761893963087912) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 1035953265466703944) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 7305604288900155785236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 972862188887408666) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 14630469704) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 8855256909476329340980) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 8634085152666482901082) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647179) (lf 810742500255236140) (lf 909820590599782442) (lf 647179)) (node (lf 132503030849709) (lf 8486258964412544385052) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 8265105215404137693238) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 7305631303900850290696) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856606773254) (lf 136348770959432) (lf 8191327257303536304202) (lf 10256632915856606773254)) (node (lf 1414164371814629402) (lf 8412670146501176623132) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930391) (lf 1035944469373550656) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326223) (lf 666609717644263436) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516209168) (lf 11543248940) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 117111747289221) (lf 1080956277062434856) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690018385) (lf 9371900864724097204300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 7969849205141493235732) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1613957) (lf 12214919222) (lf 7453376406470775062560) (lf 1613957)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260804) (lf 1116991671688036404) (lf 114362968260804) (lf 114362968260804)) (node (lf 1630361895557480490) (lf 8855473106447699329120) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 918833289358835764) (lf 936845486898937904) (lf 2214731789)) (node (lf 12148170899) (lf 7822239228152575868956) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 9371972910223507357750) (lf 5704818709) (lf 5704818709)) (node (lf 16577781975) (lf 7305703361494888349704) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8634085118581622439964) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1035953265466703936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7010483400919983849484) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 112162266251316) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 8486529186987256873000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181475939) (lf 8043744303011894837332) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 7453205264187376533526) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 15436144742) (lf 7453277330577507614758) (lf 79174032212100)) (node (lf 11879686285) (lf 123159932829786) (lf 11879686285) (lf 11879686285)) (node (lf 14027448523) (lf 9372062981116543303732) (lf 14027448523) (lf 14027448523)) (node (lf 110620845065368920025317422) (lf 8855491124144743727206) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027071633) (lf 981884783653765174) (lf 7969903271426765963326) (lf 14027071633)) (node (lf 4228309031) (lf 9150422815860589019164) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748119) (lf 8412670162993851039802) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563509310) (lf 7969876220142187741192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378253) (lf 98966515908636) (lf 1946378253) (lf 1946378253)) (node (lf 4362592305) (lf 810740296198815784) (lf 4362592305) (lf 4362592305)) (node (lf 630813) (lf 981901273039798344) (lf 630813) (lf 630813)) (node (lf 3375405) (lf 855760901994168332) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682631073954) (lf 117659958689846) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 48933703852103) (lf 918828887084367916) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603338648727339076) (lf 9371954912317672259668) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408231) (lf 7674755344256643710998) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 7305766421785276301338) (lf 1335429)) (node (lf 8486322021408760414342) (lf 14362001472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 9150566939844758159404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255433986214) (lf 8412724221582542372950) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 112710479093893) (lf 819747500218302504) (lf 7453340383171314171946) (lf 112710479093893)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 8265060179407863906358) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 7231799291609604079624) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 128652189450304) (lf 8191264204709729747014) (lf 117108525670547)) (node (lf 8120705079) (lf 1144000075715379228) (lf 8120705079) (lf 8120705079)) (node (lf 53332287348821) (lf 136347495497792) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 5682263784414951669772) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 11274879016) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 92363809095720) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 1080990361923141704) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162431) (lf 6272613642368306118676) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 7453277327278972731424) (lf 4630585349)) (node (lf 97318121824393) (lf 15704342600) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478226456714) (lf 8264979113515059462196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500738601) (lf 9150612001129799385178) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 981879286095626284) (lf 7453340386469849055280) (lf 1187979)) (node (lf 132503030833297) (lf 6862963500321660567580) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 9371909859828724056118) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 7010510420318724866056) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 1008922874092453972) (lf 999917871512141912) (lf 84023517546408279781031942)) (node (lf 12819325083) (lf 9150539909450900865052) (lf 12819325083) (lf 12819325083)) (node (lf 1117015867454570708) (lf 1144030862041055296) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162391) (lf 7453160222693544607756) (lf 3162391) (lf 3162391))) (node (node (lf 15033704604) (lf 117659287601196) (lf 15033704604) (lf 15033704604)) (node (lf 954875284410613892) (lf 8486421100596199784488) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 53332287299617) (lf 8412697194487219961932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490121) (lf 7453376399873705295892) (lf 3490121) (lf 3490121)))) (node (node (node (lf 581639) (lf 524299) (lf 7969903254934091546656) (lf 581639)) (node (lf 8633913991695816810634) (lf 128657088397396) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114362968211596) (lf 8043735278220454035508) (lf 114362968211596) (lf 114362968211596)) (node (lf 15772237994) (lf 9150639026026098540640) (lf 15772237994) (lf 15772237994))) (node (node (lf 5435957257) (lf 1035926879670681652) (lf 7453367415764194721854) (lf 5435957257)) (node (lf 12550824099) (lf 8412535038512355262492) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708356) (lf 9372062982216054931510) (lf 118761551708356) (lf 118761551708356)) (node (lf 2039929) (lf 792708308590264328) (lf 2039929) (lf 2039929))) (node (node (lf 120409073885339) (lf 1144039659006836836) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956063) (lf 8634103132980131954716) (lf 69823350956063) (lf 69823350956063)) (node (lf 122060489179290) (lf 1117019159478976576) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162407) (lf 7969714092754625363980) (lf 3162407) (lf 3162407))) (node (node (lf 15369314467) (lf 123157382692916) (lf 15369314467) (lf 15369314467)) (node (lf 127007486173379) (lf 9150620980841263448104) (lf 127007486173379) (lf 127007486173379)) (node (lf 15772459235) (lf 8855401042256591503444) (lf 15772459235) (lf 15772459235)) (node (lf 3277149) (lf 8191102048734865047574) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1138699) (lf 16644104312) (lf 7305766428382346068006) (lf 1138699)) (node (lf 3288719403) (lf 131956025983066) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8633913996089433210934) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 9150666053121420951658) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 1080963975456096310) (lf 7969930293024530235454) (lf 1812111379)) (node (lf 105015642841255) (lf 954848888547180572) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 9371900854828492554298) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114775742) (lf 7969885227341442498568) (lf 17114775742) (lf 17114775742))) (node (node (lf 88521223397525) (lf 10469572636) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 8486313014205142695976) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034767) (lf 1144030862041055304) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211569) (lf 7674755338759085572108) (lf 3211569) (lf 3211569))) (node (node (lf 1026919682631073924) (lf 126456051843126) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 48933166964745) (lf 1026915279751872556) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369781444) (lf 9371972926716181774420) (lf 15369781444) (lf 15369781444)) (node (lf 3309929) (lf 6272613645666841002010) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 7453205266386399789082) (lf 286725)) (node (lf 88859811120685952419553286) (lf 12482773050) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745221) (lf 9371864818334892130348) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808136231) (lf 8855491114249139077204) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155211) (lf 85771235688476) (lf 7453376409769309945894) (lf 1155211)) (node (lf 4228243499) (lf 128657893703776) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 963870381587300406) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657386792662138960) (lf 5682227753418909384712) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161191059) (lf 102263910105146) (lf 999903577860980798) (lf 14161191059)) (node (lf 135802505322647) (lf 1035913683047809052) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 9371972912422530613306) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 7969903241739952013320) (lf 3187075) (lf 3187075))) (node (node (lf 10537361549) (lf 123155772080156) (lf 10537361549) (lf 10537361549)) (node (lf 97322144410151951708749891) (lf 819747495990444072) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364451415) (lf 1144031961552699464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 8191327223218675843084) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3252619) (lf 891797395997245466) (lf 1597575)) (node (lf 26940786663433) (lf 15704342592) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 9150620983040286703660) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498665) (lf 9150621006130030886998) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046286980976582794) (lf 963862688562855976) (lf 7453376411968333201450) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 6715371533333206204444) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670284) (lf 8265096208204882935862) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2023603) (lf 675614717875765256) (lf 2023603) (lf 2023603))) (node (node (lf 810733704834072708) (lf 112159514787912) (lf 936857581526843462) (lf 810733704834072708)) (node (lf 8120705065) (lf 8633995046589074866204) (lf 8120705065) (lf 8120705065)) (node (lf 66526426882121) (lf 1053954470104891456) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 123156577386536) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1080956277062369320) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708973774) (lf 8043735291414593568844) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3350935) (lf 7453205263087864905748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 136348770959367) (lf 7231979448788838760480) (lf 1122437)) (node (lf 58827831877675) (lf 119860458373196) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1026919677798383668) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 9150666044325327929434) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695883) (lf 819754097288069172) (lf 7453376415266868084784) (lf 1695883)) (node (lf 1080961229026295952) (lf 7527082315773431414812) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 8634085132875273601078) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 747672312316477448) (lf 17114800375) (lf 17114800375))) (node (node (lf 117659959222406) (lf 1144031961552699403) (lf 117659959222406) (lf 117659959222406)) (node (lf 1532085) (lf 8265123215508996046876) (lf 1532085) (lf 1532085)) (node (lf 6376087627) (lf 1053962166686400576) (lf 6376087627) (lf 6376087627)) (node (lf 3326231) (lf 7305604284502109274124) (lf 3326231) (lf 3326231))) (node (node (lf 1368227) (lf 131952938975276) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8855392010868080934952) (lf 1630279) (lf 1630279)) (node (lf 123709958062288) (lf 9371954907919625748556) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293515) (lf 909808495971876884) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 14362435670) (lf 8191327234213792120864) (lf 1122313)) (node (lf 164929965760554) (lf 123159664394326) (lf 164929965760554) (lf 164929965760554)) (node (lf 7449747535) (lf 8486466143189543338036) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929871) (lf 8855473108646722584676) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805715085) (lf 1144013270727770164) (lf 7453376422963449479230) (lf 10805715085)) (node (lf 1482931) (lf 9371765730346996776988) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 1053944574500143162) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122584) (lf 7969849198544423469064) (lf 16712122584) (lf 16712122584))) (node (node (lf 8043618171440365453450) (lf 1080992562758418538) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866551) (lf 9371981903129110954012) (lf 140200551866551) (lf 140200551866551)) (node (lf 745549) (lf 954875276826345544) (lf 745549) (lf 745549)) (node (lf 3326247) (lf 7453277316283856453644) (lf 3326247) (lf 3326247))) (node (node (lf 15369347241) (lf 136351522422836) (lf 15369347241) (lf 15369347241)) (node (lf 1035945575395639430) (lf 8043591158634331406380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007331) (lf 9150566961834990714964) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 792716004769005590) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 7010528444612839030810) (lf 548875)) (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 8412670155297269645356) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118569510) (lf 9372026969911710318676) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155085) (lf 1008892087766876188) (lf 909818391173873702) (lf 1155085)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1035927976698970166) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974448) (lf 5534689829625983565832) (lf 1974448) (lf 1974448))) (node (node (lf 12013756563) (lf 1053944576715079738) (lf 7969885260326791331908) (lf 12013756563)) (node (lf 1107989974220161174) (lf 1144000075715313692) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571270) (lf 9150666026733141884986) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 7969930263337716285448) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 131951865233436) (lf 10537312397) (lf 10537312397)) (node (lf 15235326147) (lf 8855256902879259574312) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424395685918) (lf 1053965465221333064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309881) (lf 6272586620770541846548) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3449251) (lf 909811794104107034) (lf 1335443)) (node (lf 57727112241161) (lf 13690830920) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 819754093060210740) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755017) (lf 9372062999808240975958) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385041) (lf 1080956277062172683) (lf 7969903260431649685546) (lf 385041)) (node (lf 91882494582086001678942224) (lf 7822176177757792567324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080987069898653840) (lf 8855392018564662329398) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 135255098540210) (lf 7453178234893030866952) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7822230220957683957892) (lf 126452897726536) (lf 999907975907491910) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 7896161312436369653788) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 981901273039798336) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 136350717116456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 1026913080728682536) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144036915530088654) (lf 8634031101774372962380) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3457347) (lf 7453277320681902964756) (lf 3457347) (lf 3457347)))) (node (node (node (lf 13221601413) (lf 12080701492) (lf 855771897110446112) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 136353133035596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1116991671687970868) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 9150612004428334268512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837190414745734) (lf 98965375156276) (lf 8191264192615101841456) (lf 927837190414745734)) (node (lf 3959873587) (lf 6863008536317934354460) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8486529194683838267446) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 7453250292487068925960) (lf 17114783975) (lf 17114783975))) (node (node (lf 32437673615379) (lf 1053962168901124186) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482909) (lf 9371927859933582409756) (lf 1482909) (lf 1482909)) (node (lf 12765570287405265141786) (lf 1053965465221333056) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 6125039685380314759180) (lf 3277083) (lf 3277083))) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 9150566937645734903848) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709555343520) (lf 9150639015030982262860) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293521) (lf 7010456384819777716246) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205152082650513412) (lf 15033171979) (lf 7453250308979743342630) (lf 9740205152082650513412)) (node (lf 1417387) (lf 131955757547606) (lf 1417387) (lf 1417387)) (node (lf 6375989319) (lf 9150593965840568942644) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324303) (lf 9371999957110039068772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456905) (lf 100064618414134) (lf 891817186803892286) (lf 11879456905)) (node (lf 4228309043) (lf 8264979100320919928860) (lf 4228309043) (lf 4228309043)) (node (lf 103367511432038939215151126) (lf 9371864826031473524794) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7305793433487435923464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1144050654123114616) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 9372062967922403770396) (lf 139650796044462) (lf 139650796044462)) (node (lf 794653) (lf 1035940071326974024) (lf 794653) (lf 794653)) (node (lf 3260715) (lf 7453340366678639755276) (lf 3260715) (lf 3260715))) (node (node (lf 15369412781) (lf 12214403126) (lf 15369412781) (lf 15369412781)) (node (lf 48933166964805) (lf 8264961094718503436332) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 8634085149367948017748) (lf 1876069) (lf 1876069)) (node (lf 3506533) (lf 855766399552307222) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 792718203792261146) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 589888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 9150539918246993887276) (lf 1663051) (lf 1663051)) (node (lf 135255434215590) (lf 8855419057754612645974) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 81000833945388945089052676) (lf 1116978478823964700) (lf 7010555475006696325162) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 1144014369366474806) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 117657073008704) (lf 936856481612562500) (lf 46732801187861)) (node (lf 3691421737) (lf 1008892084880998428) (lf 3691421737) (lf 3691421737)) (node (lf 9076798002144061472918) (lf 125351037042752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 999873891047030792) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 100066832859176) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 7822257249148155150376) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 1080989262411497544) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473723) (lf 7453178241490100633620) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3416479) (lf 7453232291282698944544) (lf 1089541)) (node (lf 7046766601) (lf 15033172040) (lf 7046766601) (lf 7046766601)) (node (lf 129207314768067) (lf 9150404814656219037748) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454227529) (lf 9150593986731289870426) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647199) (lf 819749699509993516) (lf 8191327239711350259754) (lf 647199)) (node (lf 132503030849705) (lf 8855193845887406506012) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 8412679167994082541622) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 7453205256490795139080) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044682629126) (lf 954875280517398604) (lf 111058057232458) (lf 10256777031044682629126)) (node (lf 1414164371814563866) (lf 8486457122796149047324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136904298930389) (lf 1053958868151468096) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178773) (lf 666609718046916620) (lf 3178773) (lf 3178773))) (node (node (lf 123705863938193) (lf 11543314476) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1116985074618269736) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018337) (lf 8855401037858544992332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 8191210134026410508308) (lf 3260743) (lf 3260743)))) (node (node (node (lf 73735) (lf 12214255627) (lf 8191246169420499304480) (lf 73735)) (node (lf 129205167022243) (lf 123159530176596) (lf 129205167022243) (lf 129205167022243)) (node (lf 936861435992506508) (lf 7822338320538517733428) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207851638955) (lf 9150621011627589025888) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 963869285632622644) (lf 972874283515314224) (lf 3288473613)) (node (lf 12550856883) (lf 7896026204447548293148) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 9371981917422762115126) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7453277314084833198088) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897477251082) (lf 1053967666459263076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 8855446047466539712540) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 1053967664244621376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 7231844329804901122060) (lf 3244321) (lf 3244321))) (node (node (lf 15235113123) (lf 116560312827956) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 8855464068462118993960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 8265105231896812109908) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 720658410730946582) (lf 3490135) (lf 3490135)))) (node (node (node (lf 756683911430455428) (lf 15435874315) (lf 7969786164642314584102) (lf 756683911430455428)) (node (lf 11879686285) (lf 125358956118106) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 7822257256844736544822) (lf 14027448519) (lf 14027448519)) (node (lf 110621361578709332567638062) (lf 9150639029324633423974) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027202705) (lf 1026920779659116598) (lf 8191264200311683235902) (lf 14027202705)) (node (lf 4228309015) (lf 9371783744745506291740) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881991) (lf 8486457139288823463994) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720444884026638398) (lf 882780300735184904) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888187405) (lf 100066027552796) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 810740296735686696) (lf 4362592289) (lf 4362592289)) (node (lf 12839366270349736509468) (lf 1008922871206674504) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3391789) (lf 855760902396821516) (lf 3391789) (lf 3391789))) (node (node (lf 1026915284316078212) (lf 119858981978166) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 57729796874311) (lf 954857684640202796) (lf 57729796874311) (lf 57729796874311)) (node (lf 195719848542276) (lf 8486529211176512684116) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 909809595080851478) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 7453340374375221149722) (lf 1597573)) (node (lf 8486322024707362447494) (lf 14630469696) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 9150593961442522431532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108012517094375590) (lf 8486511197877514797142) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552966797) (lf 819747500486737960) (lf 8191210146121038413866) (lf 112711552966797)) (node (lf 35737416605737) (lf 139653412798566) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353741) (lf 8412634131997808754742) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 7305586267904576503816) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 131948912050183) (lf 909835983359918150) (lf 117110136283283)) (node (lf 8120623145) (lf 7822338307344378200092) (lf 8120623145) (lf 8120623145)) (node (lf 48934106603593) (lf 954875276826345536) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 5903624713299868942348) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 112161460944936) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 954855485616947240) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610245099727) (lf 1117019159478976584) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211583) (lf 6493974571253223391252) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 7674638256163890004000) (lf 1409392645)) (node (lf 11879653513) (lf 16107044936) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 98960878862388) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 57731139051561) (lf 9371972930014716657754) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 1035922481624170540) (lf 7969849220534656024624) (lf 1187975)) (node (lf 132503030800529) (lf 9150359765465805717532) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916739) (lf 8265123229802647207990) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 7305658325498614562824) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 1117009265149542484) (lf 999917871914795096) (lf 118209782145171)) (node (lf 12550824107) (lf 9371900838335818137628) (lf 12550824107) (lf 12550824107)) (node (lf 136354006221012) (lf 1035945568885194816) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211543) (lf 6125012663782550487052) (lf 3211543) (lf 3211543))) (node (node (lf 123156108116112) (lf 119858310889516) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026932878448541828) (lf 9150503887250951602216) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179345) (lf 9150566957436944203852) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162443) (lf 7674755343157132083220) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122439) (lf 1138752) (lf 909815092638990368) (lf 1122439)) (node (lf 8633913990596238000266) (lf 131955623329876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1695823) (lf 8265096207105371308084) (lf 1695823) (lf 1695823)) (node (lf 129207784521898) (lf 9371999954911015813216) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 3288604689) (lf 1053941278180196404) (lf 7674728344649111994430) (lf 3288604689)) (node (lf 12550824083) (lf 8486322014807327686684) (lf 12550824083) (lf 12550824083)) (node (lf 118761551708308) (lf 918836583665762362) (lf 118761551708308) (lf 118761551708308)) (node (lf 8121032793) (lf 7231979435594699227144) (lf 8121032793) (lf 8121032793))) (node (node (lf 120409073868947) (lf 1053968765970890854) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148511) (lf 9150611967044938924060) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410617757850) (lf 1117021358502264896) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 8191075021639542636556) (lf 3211559) (lf 3211559))) (node (node (lf 15369347235) (lf 125356405981236) (lf 15369347235) (lf 15369347235)) (node (lf 127008023044291) (lf 9150638995239772962856) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 9150548947436481200212) (lf 15369789635) (lf 15369789635)) (node (lf 3277151) (lf 747680008495218710) (lf 3277151) (lf 3277151)))) (node (node (node (lf 106507) (lf 16644137080) (lf 7453340380972290916390) (lf 106507)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 9150422830154240180278) (lf 14966972615) (lf 14966972615)) (node (lf 62129856913489) (lf 9372063010803357253738) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 8191291221909447508030) (lf 1812127763)) (node (lf 105015642841239) (lf 963856087936139292) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 8855401027962940342330) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204243140798) (lf 8191246156226359771144) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397517) (lf 112160655638556) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 8855247895680004816936) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 981902372551442504) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 7969903243938975268876) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1116987273641459756) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 8634112170965712289876) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 6493974574551758274586) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 7969714100451206758426) (lf 548869)) (node (lf 88859811120685952352403462) (lf 116560715481146) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 7896161321232462676012) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798918) (lf 9150639019429028773972) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269899) (lf 918820095219302428) (lf 8191246172719034187814) (lf 1269899)) (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 981884780365217846) (lf 62127843434569) (lf 62127843434569)) (node (lf 1657386792662138928) (lf 5903588682303826657288) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10403111059) (lf 981886982677020730) (lf 999903578263633982) (lf 10403111059)) (node (lf 135801968320663) (lf 1053928081825726492) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 8855473085556978401338) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 8191264170624869285896) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 125354795368476) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 7822239234749645635624) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 1008926169741606984) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 972854492306014220) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3375481) (lf 7674755346455666966554) (lf 1204363)) (node (lf 57727649128487) (lf 16107044928) (lf 57727649128487) (lf 57727649128487)) (node (lf 129206509478091) (lf 9150666019036560490540) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 9371981935014948159574) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980775231620) (lf 981877087072370728) (lf 891806191687614506) (lf 7527046286980775231620)) (node (lf 62126769446953) (lf 756690503600504860) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322190992) (lf 8412670160794827784246) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859795) (lf 5903651732698609958920) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 119856096297032) (lf 8191327255104513048646) (lf 954848892909928580)) (node (lf 1405158271735988264) (lf 8855355975473992138780) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332287332425) (lf 1117004865827602496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777233) (lf 125355600674856) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042054213) (lf 1116985074618204200) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144037465621479638) (lf 8265096220299510841420) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3473729) (lf 7969714097152671875092) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 7453340377673756033056) (lf 13221568645)) (node (lf 58827831894059) (lf 123158993305676) (lf 58827831894059) (lf 58827831894059)) (node (lf 5167996997) (lf 1035926877187342388) (lf 5167996997) (lf 5167996997)) (node (lf 108807456308923179341512744) (lf 9372063002007264231514) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1433735) (lf 819754097556504628) (lf 891809490625151024) (lf 1433735)) (node (lf 1080961228892078224) (lf 7822230220953321111580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 8855446061760190873654) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 6494019600652427411464) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 1269787) (lf 1269787)) (node (lf 1532077) (lf 8412697168098940895260) (lf 1532077) (lf 1532077)) (node (lf 6376087579) (lf 1117012562409111616) (lf 6376087579) (lf 6376087579)) (node (lf 3162395) (lf 7453178237092054122508) (lf 3162395) (lf 3162395))) (node (node (lf 1400995) (lf 136350985551916) (lf 1400995) (lf 1400995)) (node (lf 56629748359235) (lf 9150539916047970631720) (lf 56629748359235) (lf 56629748359235)) (node (lf 123709958062240) (lf 8486529206778466173004) (lf 123709958062240) (lf 123709958062240)) (node (lf 3342667) (lf 8191327227616722354196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061023700435124228) (lf 14630871130) (lf 972865487422292000) (lf 9740061023700435124228)) (node (lf 164929764409356) (lf 125358687682646) (lf 164929764409356) (lf 164929764409356)) (node (lf 5302214727) (lf 9371909858729212428340) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 9150621013826612281444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456909) (lf 837769595577647158) (lf 7674737351848366751806) (lf 11879456909)) (node (lf 12148170901) (lf 837755296893321244) (lf 12148170901) (lf 12148170901)) (node (lf 48934106488855) (lf 1116994970222854202) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122584) (lf 8191210127429340741640) (lf 16712122584) (lf 16712122584))) (node (node (lf 981886983751221386) (lf 1117021359777448042) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551833775) (lf 9150638988642703196188) (lf 140200551833775) (lf 140200551833775)) (node (lf 745501) (lf 963882476215304264) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 792710507210866700) (lf 3162411) (lf 3162411))) (node (node (lf 12148088965) (lf 139650057355316) (lf 12148088965) (lf 12148088965)) (node (lf 1035945575865442438) (lf 8264952087519248678956) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772442819) (lf 9371927890719907987540) (lf 15772442819) (lf 15772442819)) (node (lf 3391845) (lf 7305766419586253045782) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 7453250302382673575962) (lf 286739)) (node (lf 127005338443943) (lf 125356808634426) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 8486457131592242069548) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008828350631) (lf 9372062998708729348180) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42333143932933) (lf 1026906486276390940) (lf 909818391576526886) (lf 42333143932933)) (node (lf 11879702699) (lf 128658162139236) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 1053942375476887606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16174940336) (lf 5682263782215928414216) (lf 16174940336) (lf 16174940336))) (node (node (lf 14161240211) (lf 1080966174479351866) (lf 891820485338775620) (lf 14161240211)) (node (lf 1107986125593821334) (lf 918820090991411228) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8191327264458147414166) (lf 9372062984415078187066) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 936823496263729160) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 136349911810076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 9150404808059149271080) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 1117015860944044104) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3359035) (lf 7010456383720266088468) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3473785) (lf 909811794506760218) (lf 1597587)) (node (lf 3288670217) (lf 14227767368) (lf 3288670217) (lf 3288670217)) (node (lf 120410416439491) (lf 7822239241346715402292) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500754985) (lf 8412724223781565628506) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647185) (lf 1116985075893731368) (lf 8191264189316566958122) (lf 647185)) (node (lf 91882494649641645491159056) (lf 8264898035527627112476) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1728595) (lf 9150539923744552026166) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8191047997842755108872) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248516) (lf 128652189450312) (lf 999907976310145094) (lf 954862087519248516)) (node (lf 32439015923739) (lf 8043735265026314502172) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509781) (lf 1008922871206674496) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 7969660049559096819724) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 139649252048936) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 1035920280117641256) (lf 125908377182403) (lf 125908377182403)) (node (lf 1843297) (lf 8855392030659290234956) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 7231979442191768993812) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1220741) (lf 12080021515) (lf 7305793446681575456800) (lf 1220741)) (node (lf 90068884532267570048622602) (lf 139651667968076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1144013269854847028) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545429098570) (lf 9371972933313251541088) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 98965106786356) (lf 909823888732012592) (lf 1187857)) (node (lf 12282405043) (lf 819740898383806492) (lf 12282405043) (lf 12282405043)) (node (lf 5973385285) (lf 8634103147273783115830) (lf 5973385285) (lf 5973385285)) (node (lf 17114783959) (lf 765686710423339016) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738740763) (lf 1080983766665396314) (lf 50031738740763) (lf 50031738740763)) (node (lf 1417373) (lf 8412724189696705167388) (lf 1417373) (lf 1417373)) (node (lf 122610245066955) (lf 1117015860944044096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 6272613637970259607564) (lf 3293467) (lf 3293467))) (node (node (lf 12013854883) (lf 12080119860) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 9150593959243499175976) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859683) (lf 9150666036628746534988) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 7453178242589612261398) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205152083120300038) (lf 15033524320) (lf 765703203097755686) (lf 9740205152083120300038)) (node (lf 11611234445) (lf 136353804124246) (lf 11611234445) (lf 11611234445)) (node (lf 7449731143) (lf 9371954894725486215220) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 9150666049822886068324) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940553) (lf 954863185621057590) (lf 891817187206545470) (lf 14026940553)) (node (lf 3691405351) (lf 8412553052910864777244) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215052822) (lf 8043735281518988918842) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884563640414) (lf 7453367386077380771848) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830107) (lf 92369446043676) (lf 2214830107) (lf 2214830107)) (node (lf 139650796011694) (lf 9150359772062875484200) (lf 139650796011694) (lf 139650796011694)) (node (lf 696397) (lf 1117004865827602504) (lf 696397) (lf 696397)) (node (lf 3309867) (lf 7969849200743446724620) (lf 3309867) (lf 3309867))) (node (node (lf 15369412741) (lf 112162400469046) (lf 15369412741) (lf 15369412741)) (node (lf 57729259987013) (lf 7822257251347178405932) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727339076) (lf 8855446078252865290324) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3539301) (lf 8191246163922941165590) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 792718204194914330) (lf 1138821)) (node (lf 6715398561535624495238) (lf 13690830912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979623499) (lf 9371900847131911159852) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008761233574) (lf 9150566962934502342742) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 81000834017453136398098442) (lf 774711504212951080) (lf 7453277332776530870314) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 1116992771199664182) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 6124994647185017716744) (lf 974931) (lf 974931))) (node (node (lf 10182836931262867980292) (lf 119856096297024) (lf 972885278631592004) (lf 10182836931262867980292)) (node (lf 8120623157) (lf 1035913683047874588) (lf 8120623157) (lf 8120623157)) (node (lf 9076798001593970114710) (lf 126450682888256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 74774173515784) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 102265856147496) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 8264979106917989695528) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162959) (lf 1117018059967332424) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506491) (lf 7969687075554907602964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3359103) (lf 7010528447911373914144) (lf 872488965)) (node (lf 11879653543) (lf 15301640264) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 837768491032854580) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454227497) (lf 9371954915616207143002) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647215) (lf 94567328645164) (lf 972870984980430890) (lf 647215)) (node (lf 97318390276241) (lf 9150341751067296202780) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107586627) (lf 8486466144289054965814) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 6272640657369000624136) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238822162438) (lf 981896878281670732) (lf 972891875701358672) (lf 10256777044238822162438)) (node (lf 1414162721943142426) (lf 8634031075386093895708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1117015867454570708) (lf 1080980466318344256) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195157) (lf 5682272791614206427148) (lf 3195157) (lf 3195157))) (node (node (lf 10805805200) (lf 112161729380396) (lf 10805805200) (lf 10805805200)) (node (lf 125908377182341) (lf 7822338313941447966760) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332689952801) (lf 9150548943038434689100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 855765300040679444) (lf 3293511) (lf 3293511)))) (node (node (node (lf 188423) (lf 12214951990) (lf 891800694129475616) (lf 188423)) (node (lf 6862972516324592599178) (lf 125358553464916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362968260748) (lf 8043699249423435006004) (lf 114362968260748) (lf 114362968260748)) (node (lf 15772434634) (lf 9371981940512506298464) (lf 15772434634) (lf 15772434634))) (node (node (lf 2214731785) (lf 981883684142137396) (lf 96764406071344) (lf 2214731785)) (node (lf 12282388643) (lf 8043600157037493141532) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 9371999931821271629878) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 7969786148149640167432) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 1080989264223535204) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 9150593952646429409308) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244874) (lf 1080989262411497536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 7305631306099873546252) (lf 3277089) (lf 3277089))) (node (node (lf 11611218083) (lf 117659824472116) (lf 11611218083) (lf 11611218083)) (node (lf 98531217821735768226848774) (lf 9150611973642008690728) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913024067) (lf 8486466160781729382484) (lf 6913024067) (lf 6913024067)) (node (lf 3490139) (lf 7305658333195195957270) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92368171745412) (lf 15436177510) (lf 792724800862027814) (lf 92368171745412)) (node (lf 1417357) (lf 126458467762266) (lf 1417357) (lf 1417357)) (node (lf 14966989007) (lf 8264979114614571089974) (lf 14966989007) (lf 14966989007)) (node (lf 110621361578709332299202606) (lf 9150666050922397696102) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 1035927979182309430) (lf 909831585313407038) (lf 1204243)) (node (lf 3691307031) (lf 85766739329052) (lf 3691307031) (lf 3691307031)) (node (lf 135804653084887) (lf 8855392020763685584954) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204310257855) (lf 7453376393276635529224) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830101) (lf 102265050841116) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 7896017203845363302440) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1053958868151468104) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 7453367388276404027404) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682362589316) (lf 123157516910646) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 44535120453641) (lf 981879282807078956) (lf 44535120453641) (lf 44535120453641)) (node (lf 195720049893444) (lf 8855464092651374805076) (lf 195720049893444) (lf 195720049893444)) (node (lf 3457383) (lf 8191327228716233981974) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 7969849208440028119066) (lf 1138823)) (node (lf 8486322024707295297670) (lf 15033172032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 9150611975841031946284) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454243941) (lf 9150593984532266614870) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 837761898996252712) (lf 855777394668585002) (lf 6346382602072256233604)) (node (lf 26941055115281) (lf 136355146301546) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 8633995060882726027318) (lf 123709085556881) (lf 123709085556881)) (node (lf 1666396739890462770) (lf 7453160220494521352200) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 136348502523968) (lf 909835983762571334) (lf 117108525670533)) (node (lf 4362510377) (lf 8265060165114212745244) (lf 4362510377) (lf 4362510377)) (node (lf 66526426882133) (lf 981896874993221696) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 6124985642184786214924) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 116559507521576) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 963862685005905960) (lf 55530236715075) (lf 55530236715075)) (node (lf 140202699612375) (lf 1117021358502264904) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244351) (lf 7010483405318030360596) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 7969786161343779700768) (lf 4630618117)) (node (lf 96768366002312) (lf 16643981384) (lf 96768366002312) (lf 96768366002312)) (node (lf 8634058124478159274122) (lf 954862082686713908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 8634112174264247173210) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433745) (lf 1080958477897957420) (lf 855780693203468336) (lf 1433745)) (node (lf 797232803100295312) (lf 9371720694350722990108) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 8412697182392592056374) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7453232278088559411208) (lf 7986798679) (lf 7986798679))) (node (node (lf 100065692762246) (lf 1080981567373705302) (lf 100065692762246) (lf 100065692762246)) (node (lf 12550758555) (lf 8486466129995403804700) (lf 12550758555) (lf 12550758555)) (node (lf 136354476007638) (lf 1144031961552699456) (lf 136354476007638) (lf 136354476007638)) (node (lf 3227927) (lf 6272586616372495335436) (lf 3227927) (lf 3227927))) (node (node (lf 15033704592) (lf 123156845821996) (lf 15033704592) (lf 15033704592)) (node (lf 1026937276495052932) (lf 8043735271623384268840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123710025179297) (lf 8412724216084984234060) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 7969903248337021779988) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 1105992) (lf 909815093041643552) (lf 1237127)) (node (lf 8633913991695749628042) (lf 136353669906516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 8486457135990288580660) (lf 5436465227) (lf 5436465227)) (node (lf 129207784521898) (lf 9150666047623862812768) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5436088337) (lf 1080962875944468532) (lf 7969876249829001691198) (lf 5436088337)) (node (lf 6863008549520194945170) (lf 8633895967397272535068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112082825364) (lf 954865381221597242) (lf 117112082825364) (lf 117112082825364)) (node (lf 1693419988264484952) (lf 7305766411889671651336) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 837755303000948874) (lf 1080990363735162982) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 69823216705591) (lf 9371972895929856196636) (lf 69823216705591) (lf 69823216705591)) (node (lf 999919527894007962) (lf 1144042956669141056) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227943) (lf 7453232280287582666764) (lf 3227943) (lf 3227943))) (node (node (lf 15369412771) (lf 126455917625396) (lf 15369412771) (lf 15369412771)) (node (lf 127008023109831) (lf 9150666016837537234984) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 8265123246295321624660) (lf 15369789603) (lf 15369789603)) (node (lf 3318163) (lf 7305676347593705472022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 221195) (lf 17046757502) (lf 8191210143922015158310) (lf 221195)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 100060390490166) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 9372063014101892137072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 936853183077679166) (lf 10134659219)) (node (lf 100617327796375) (lf 981870486714056732) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 8265123232001670463546) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114579134) (lf 891787499989942280) (lf 17114579134) (lf 17114579134))) (node (node (lf 10805813403) (lf 116558702215196) (lf 10805813403) (lf 10805813403)) (node (lf 4765294659) (lf 9150395800859894513704) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001999) (lf 1008923970718318664) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 8191264172823892541452) (lf 3309873) (lf 3309873))) (node (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852101) (lf 954857684640268332) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 8855473099850629562452) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359083) (lf 7010483408616565243930) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p34903 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x85a96cc7af0e254b5e0b481b6a5ab098415552d387064a9a968c00500cd482690480b8a59f0a0c8e852cd9c860f2c6c552cb8f621efe41987bea593022414780cc8877022c21d52c785e6081a962c05501721ca4418871300d6001494e42bb85760332961c6ed0b1d484605c921102691ece05c87290e5a20c441287130f6601a400383d0887f022c21f4ce98cd633a2960c0610522033295fc06f249a06c295ec2f323a14aee17c8762a57309440078150a56f492c3b552a581b2119c95252b388be01541c192b2a56b0154959c3f707a54ab695680b8a5631f2424852af89420332956c72d249601aa399c73301714aae3768362a553015409a52a78c9a10828b3c5b722cd4a9611983fd0e17015438552a38e5202e2950c0b90e5220c43bc929f86f20aba94ed1d30405207e41a881f0d3d4a6e1968360a5330e1c1f0529781ae089413e8762a52b0ddc15752938b6e12528f2c67b05891d8e02a921b0fbe1d8c100800f000a479290dc0550e361d0c90d5209a41208123d0c80d0f414a462db91eb817247ac0d8528f81fa0664040832d05f2054493f92130e9547de00a80b923ee1c1a946c7df0edd4a2e06584aaa513017c27c8140a50f066c03f92868f731e943dc528786c205443d187df0e9d4a1639580b8a2cf02e424a91670e514a0e92681aaa50307140f8527f81fa04ca125c32d0495471e03091c6a4fb0a4c1b6527b8102092a93cc83b0f2320d43c8527780aa035c0c981ab026649d69098754a4e720343b65271849a49be049926d8ede1f7c393526b81ce09cc15f5269810a039c1399236a4cf0a4410b51c78522471a932d2130ed520ae416882a8e631cc405c52638faa1f8c420518d8ece46341555261841a0c2a92fc6bb0b021bca92ec04101c645c292dc2cd06be0cca8e5c0e5239520de41c8837237149660218076a4af038c3875255817247dc3b4525390621d9a928c1c30c0a081a927c8250ebd49363aa924b904a1c5a921c059044a490a924c0570172484409d524781c202e23c7c8390f1d491607985c3037d490e01c8066a48320cc390523fa39e0ab291ec7290ece02e40a78250a477452c3f251dd8d3e47743f2523981d248de025809ea46b020402c81c3245209343ae920f90661da2904d20f0ebd1d6e02c92288e1f0214020809e8e0b1d6c3b187050e1e1c4c3db9208a4671cb405c470b81721ca439687050e161c4c3d99209a41201aa918c8250f6548be2d4850ca45b1d6c914522b88f616b2914c1c30405489e0c381b69a0f09146835225870613a41ec522380ae488601b80d12399487e0219172a43b015c06c822f01721ca439687050e161c4c39f921b80ce000c099521981260aac390921790661dea038c04300e1485604584730199483690680b8a427209439f52118e7e483e412872ca41b1cbc905d18102651dfe387877ea413001c1e951cb810a061c8e5520790621cea8e6c067017247343895205901a1d328f0d1e10eb5480e0cc8132a4030de415551ff90621d6a8fec05d00e147ee41987488f5f20c43d751f981721d248fbc8330e5547d638291f38ea206b28f8c08104f60de406e91eca3df01641118379040206ac3ad88310ea147b60d580b923d747343a84163810e058a8f4c0ff027d479e3a0880d0ec14796099806723c71cec8f0c8310e25477e4198736a3bb20e440e41fb811207ea8edc04100e545e60459178a3b31c3c3b151d785320c3a8eac83b100320d440051d38ec602e4387873083f70a5c12d41f383e6006c0fd51d1838608028e7c0b90ef247364188728a397012404f51c980c20a648e3c1c5042d01de02e80769033018414c81c504311c463888818a29b1ac4378914d0dbd471600e803103e1470e23f845282cf021c0b351c188fa16b28dfc47d0b89074629886e4839f073c0e886aca37b026422d51bb8d6618b436f51b98d621bca3c1c8350f0546de35f83cb09d546d636586e4a36745f401951b1809607d28d7c6bd0de546b609084dca24b199c1e59124a357128434851a98d8a1bea8d3c10d0d59469636386e28fa320e43e84785905a1e128d1c02d005e17aa8d0c29704ad467e14a8258a33b0ec4229519b885a114a8ccc6ef0d0a12b641b88391025129625280c10959465e00c802f077509b60e3826d04ad4656284850102210b9e1738103024945961c79164a327022c23c838f087d46468c88f0d07ea3bea8c8d1891e1e0fe477c518f855a1d6c8c6c8310ef1462e23e85090b491e6e418879a837303040dc518988160fcc77f518780c60f8c36983e0a30b03ac03951838f6a46064068740a2ff03140648032a2fb07240e586ac8a1f1b4c287806308f20f8a8bdc06308f20f828bcc47b087d45de07581b6a2eb11dc2d2517381d645c602e8072a2df03fc093516d8d8a1b928b5c5c108ee12aa8b4c6c70dc901d602e80ed047a01d28b3c8310f9145960458479086d145628a86a30a1d458e288850f0da645828abc08b0712455a8b0c47522bf018c1c383e2a2bb170423b85a8a2b7017423a83e2a2b301740778072a2af11342398436a2ab11d41f0515383de077c0195151839a095a8a7c8290fcf20d43f3514d904e452e41c8836a293043c0b05147897a12fc019514585461a228a1c2cd06aa0cc2883d10721d6181483f5141839a0a5410f513f85460992209c3cb0825) (ReplayFast.packedGroup 6 0x42ec13e877b1f6204fc7b680d504c600f40b89270827f1dec7d8901d078e3b8401c90bb01b203ec84d81c300fe09f402c805f027e05140168019021604248ed81690aba1c8405a819d21ea142c35692430e261c5441888330ece48f439b824d14f2045c13085db05c207e2390c03901b203ec03f92430e261c5441888330e8e1cdc0a984838ac604621e3c0e5257902e639f90db078e1d7c13f80b90906402c7568f47201e4014112807d04c6070c126920b24e9120e0cd848300b21c847668f6320720364112803706ee05b43b7d28300cd1c8603f827f065a070c1288721044a49fa394cf7d09fa3de2390c27f1d6a1dbc745448380fe09fc8368ebf206a3d7c19680d902da00dc1319184817348a48078f630ef63eac0b8906d1d9a089406c8059033601fc01c827f24861c4c38a8717106220cc41287290e421df405c809509064c0415744838882117433d8483261642aa914c77b04fe02049148f9520163ab47a381c304c609343b588250e2e4bda914c0810ef609fc0cd832d2452070c128876b104a4c3a91cce9302e23a2a914c0811ebe3ea413180fb02e2093c3a68150878f436c1e3875fa02641cc395d09700fe0cb414481c30e550f1e1e3875ea3d316ec20692bea3a3179c019477b81fe48da3b4c45109511d7e836930125f50f1e86d873f25360f1a395c2510ed620948e843c7a6320f1c98390048e130ddc0ca822501b2070c02c808104fe021492187130e2e20c441287290ece1d543be80b9049a06c40d5929504c212240b49239204d0f1e02f83c723d21dea1e3c27f0102070c19682510ed220cc395876b104a1d7c38b87090336016407d921702d63ad406c8225007202e4914801500d611742fe837d078e0f8c829477b84fe02040e1832d04a21da4419877b0e561dac412875f033601647498fa501b2089405c9229252a19a47e2531984fe017c75f900b206a03640cd832d06ee4c5c8f48fa8a62f05ac988c74903554c3e13f91d18ebe016417992f923a14bde06c9242a537062c8edc0e5036d436e39f90db2026476c839523780be04fa8edd097051201fc0e1832d04a21da4419879d0336476c17992f72535476e02f9177027e05a407b9216a1b71cfc8ed923721b640e4983c37725f70bcc4f552bd808201ca91bc27f0102070c86d80e3246e3d1c8028263049a1da4419877b044649d23b7c0d504c605b43b752b9a57205b40b58f2aa5733d640b88fa48edf020419682510ede1f7c39392170006024a93ac27f24e948de0e1808100b209fc19682510ed620943af82f3246d49fe3b588250ebe016413f92bca4eb03741bb82aaa4df09343b787df0e4e4b5c04952178102066c196930f02a1476e13f906d201602040cd832d21b640d406e80e31ebe098c0b6824f0ede1f7c393874f260d038e02f80e323b51d2604087570ea62034419876d0e924ae2905d2170ed1436e02f813f0032436a8c2d26f049d436e02f91848e7f436c39f907d2176426c7f4901d01fa066413e805905ee088c8e8920b0ec11cfe93a901320e6425c7f1807f065a0a240e182510ed6209439f922ca4eb497497d927f201e3f847b180d5253240e41bb816d033648b493a81aaa53301148b9527f84fe02040e1929924fe3f3a983c0930006054294cc1c30102016413f82f9260e0be40e1808100b209fc196929904a14c1e7a38263049a4a6694c876aa5f709fc836900b1fb23d7c040819b065a03f4131824f0ede1f7c3a7815102da05c481a921f1f514bce0209172a5cb0abc31390b0a53320943af92368e1f020407187550ed606ac126816904c21c3a93fc32d04a21dac412875f00b209fc97a923784464742916c19b00b20be493f51758b8245d286dd237260e4072249c0d900ce00ec86d806f010a0984051844108a243c424983f7081a43d487290f300c611f427a929887d3016494c83e90e2617f4418922c825b00c401781f9233a04b294cc06700764a6486d4493a5ca118c2db872910621d443e481b10546124a968c021005e0f8a91bd2f320e641b475f900b1fb24bd439d4741810202141278261246d1cee0cd80d900aa0cb4040827f24fe1cec3a0873f10622034412871325a21db43cf824f053a4a6a968c0550102486c3ef876f25a20942979d2f505124bec75690131f9e036411292f2a5f70a2402c807f03364c4419681c304a21dac3b4882510661d7c3ce91d125f64a6a988d311212d4c562df81baa627018c1f453118512066c7f08ecd26130894984530f8e9a0942986c5a90b5649ce260855c8e9b49cc3a6530b81e612a23d1c7df0f454c2606c8762a5f3088c97c5307a0fa42ec7708fe904fa0364112930583324c0e17b8762a6030dcc84b52ff8512066c19691d106c64bf63af88250f3d4bee1b992f984523b5297bc37306ea40ea97ac2f305ea3f62979c19f0ec51f1e3d287c6a48f20c43a351f581ba020c92385bb23ea1ca2978c02f07814bbe04392dea5db03b48fe52eb820200ca5fbc04500e92f965f28c1b06422fda974c1c503e9495692a8250a5cf011c8ac52c780b24b1a972c0e108c602e2971c62923311cbe39780b8a48f117c923528f80b24a3a970c0f508ea033296fc0f525b711dc0664acd959a0d64573407380be01ca396c05501720154394872d10622094389873f00ce4b6c09952dd8d02124296dc22105d6)) (q (ReplayFast.packedGroup 6 0x8bc75f43c7871a0e2c35641af80ce478c8a4412d8d9e166437c40b9817204b41e381af2176404c84b8f65050a0cb40cd81c304a21db494692050e4e1cec81d816d01a6055441c80030f391cee85d81c309263eb4142832d05d609443b5924f0402088497c80eb008647f2249c171062106be1e3812d01720bac8f78493201e426c7b1903903360ddc0b68223035e3b3401b876e835f3d8c81c900f02da03540cd807f008a06bc39d816d0446035413e8005001e066c102875d248247ec407473b84460ddc0d587550eb21e243bf90b10652189c41841af84460ddc13e805904021d848ec91ff22e21d5c398877901de06bc39d8830a3df04b411180b9025a124c80783c71ec6035494c8ecd006e47bc8ec871b00cd47be84d8f6306123b3413e82eb0402003c8f7874f82d205c43a78faaa3df00dc06a819b00ce1c4c38a92472482203e0a9879d8aca02523a0c04522e11cae0b49176892704b413e83c701720bac0e184931e8e098c395824c8927070c13e84930e571dac927822304011c26927915089270944126832d04c63db21e3c12d24ba0f1c85d872b20250f1e92e812d01720f1c807909b1d9a066c94d903906ee45547d582eb101e3f8484d8377044a09f43848201000a124c3b7470985d6203c7f0909b06ee03643b0875723dd124e0b4874e890b4bdc0718faa878f04b413e925d00b202e4175808103861d043848ee1203a411c11280d9101e06441e391511fd23ec43ae876123b2483c3ab871b0e620934024874f02d20364249806f035a03a424290f08e13070c13e82eb0e12089475a8ead06ee0cb48b58251241e1e72384c1c304fa0bac8a8875d0ec2483c3ab8251065a3ab480280d90e120ddc40781951f2a3f3c8f7c74f02d206aa3a7c0ff05ce1d2e0a086d706151d060e1827d05d61d04770822522a21d748ec920f0e36093413091cb25ee3ec23a0c2eb25f2070c13e91510eba4764907871b04a2093419682611d5a472c97b8f948e771224855431181f620e2184c3090d4a0c42127c6dd065104b605c82eb201641f48369073065a0a140968f5f04c6093c3b687a106e645aa096d00b20fa066c8368285065a41cc05c82eb010a497475f80d90e763f6402f874b206a0ddc1b091ef0f3e1e747d48789241e012407f8251049e0704007826100664a1c0b48741014e03a409682e1045e0c9a3a5d1db0e96061c7d4474ba0160cb40cd91db02d20a1407d874b02a24a1c3a7829d251a093a3a5c039201603ec06c819b065a05a40a8874b2407492c033449380aa124a396c0610e5947be0c89316a3d303748f751a180aa47a2285c27b0a1504b600e812ca33f01f490c518d80b24a728c4c059241146160219170a2f7020c952470580b61c128b9c07d2445143e287851090730a1490b483580b24bfa125c081049520ce2319292906309fc94a482d81064a9a412c08325a5208e23892c29043016c928481d88d2489240dc06325c120460c992a8901f064c94b480d88c24ad2403c28324692016206918880d70154035406780aa019a036c05500d901a602a806880df0154037415180fe0542100c05904010936040824c82a701fc0a9415780fe055a1eac05b07a90f4e02d83d2812701f4049441d810610721e8c05b07a10f6602d83d887af016c1eb415580fe0552103c059040d080e02c8202840b0164102413b80ae04ea09ac057026904de02b81368273015c09c413380ae04ca20dc0830835107e041841e812b01f404a409780fa025a128c08104a110860418420849f0204127407180be01c23fac82d0fe91fa641687e88eeb20d43ba47f9904a1fe23c4c8250f111ce641287388fc720c4951470390621c0a3dec831100d1eae41887bc8f531eac3d447998f561e623bbc7ab0eed1f5e3f187d68fab1f8c3ea47bb8fc61eea1c2c81b07091ffe40d88048fef206c3fb47eb90361faa3d6c8390f591ff641c87fe8fe320e43f847a58f4a20423fdc7a50ff91f863d287e08f9f1e943e747df8fbe203a3eec7df0ff51e363ef878c8e1b203438647db901a1f723c5c80d0f151d5e40687568e0f20cc383469f90461a7a3ecc8210d3d1eb640e869e8aeb1f642ba470d8fb615d21c2c7ad0709005638680148e0f1c1c00a47038e0600523b7c0d700aa1dba8b5c32d03360a141b0515580aa064406c8225007205ac3b7515180b24b3a8a4c0fd00ae480a8a0c06124cd074636481d0a1b702248cf4a7981124682173c04f05cd09b6044826c8ecf018c8aa475f81e645aa21bc08b086d029e04280a681470214051421780c2085a21cc08b087110f6045843c843f018410f421b80c2086a10cc06104310876030821c84bf022412f42578112095a12cc08904b1096e044825a8e8f02248a8425d811209721f1c06307c5051602f814480f3017403c40a1810a028204fc085013d029604280a48287017c0a1414180be050239fc08722910586043816082bf021c0af4165810e05921f2c06307c90f9e03183e687c3018c1f04737871e45ea390c04722e504fe030914081c7061c8ed40b98e7e02e483e90bb203a426c13e807f038604fc82380dd01c63db4131822306f2142a071d0bb027e411c80e80e31dc20f1c38bc77b1f61142e8c6824c878f03740c880fb02d600e492187150e2e20cc41287370eaa04642b481ac827f426c0e1901d00fe) (q (ReplayFast.packedGroup 6 0x88c0e180dd01020de4285826104fa3e5497b87130e321c6c3ab877f055e16e407490270d0240ba2dcc67b0096027c0b481b30b5e41742dc80cb0956409a334c0810a16098492b804b069a3f4c512448981ba088c1bc804b0386020428582610cd23ab42448f95249a03a481392b52059122606e827d00b200e497b876f0e261c6438d81690fc61d5c3bf809f03620abc0748489204d19a611181c301ba02041bc850b04c209f402c92570e1e05a492791f103561d6c3ac877f055e19a48174fc182de3d1c94d90049f7714241f3416f85ce00547dd819102de088c06e837904fa01648f881ab0eaa1d64927877f0eb60abc3348f829f77005417380b924ba4bfc112819101ba070c040827d1f7601247e283790a16098492680bf018203a47f992b524ce3f048b9806700de00ec1fb8ff501fe44440a0928909fa446a888d111226644641c392d29fe70de411281c304fa3fcc07f9237064e0bac0b491e8a49b012494b5225881a16ec037924d03593f1611292189f8309f49374fbf88fa0f827ddc225032203740e1808104fa01641bc91550a1609840258fc501d23ef48d08fbf22e63f049128fbaa2e703742db91729f8b0de404f80a302d247c43b78fc5007611447dc52ff84460de4025819124323a7c97f816902d60c9c7495173a2e606c2193c0ff246e049417582e1064e454297fc3790446037413e805923e206ac3aa8759249e1dfc3ad82af0cd23c2a97dc2f722911cee01b80d10e754b86131873a85cf402c173906ca5a714241f052cf81d20a0c0e18059006a00ec86184510146098412688070ed6483c2fe924b250a458403783c921894ac601c819100fe4ac2961c475094d4ac606d828300b2019c38992a30fc5499e20692b09f77033c060806f24ce0fdc7dd92bf870e13d41f052bd870e0eea95bc03107794ad606780bf04f6103c958d26f00dd4aa6206806ea54f45f40fa518f84fa180433f918f04054a96274813aa547119486851f38fc647ca93fc7e325613f167de84651f8945ce05f827b20ba1d427e9c65d0bb617a40fc401585ce088c00a4729870e4c4a17ec2610145005617381c304f6005406c8fd305fa3d64131803722e50bf67e9801505ce02e417e80bf01e603640e1827b24fe1ca438991ff24a6080412682eb04c61dec921472980ce01bc01b92431ef603fc20683f70e52050293fc27b20b649be389905d83864a8a82dc0d925ee019c01b8f2a85fb3f4c00a82e70172416c0e1905d01b2013c921877b01fe0c1417e82eb028245448ec871b00ce01bc01d8f77078e49bc7be84f309b21ab42fc83bea4df10447c0505b9fa6005417381c320ba3cac82d82eb22a2476438d92f6a0bb036413d808104c600dc937505b836e0d3432d8a2513fa0c4c4f04fd3a536005406c82e7017249fc90c8fd320ba416a951d1ff24a61da6100876904a14176074905901fe48dc175915123b21c6c82e505ba4323f4c07f80d904f6416a94ec261252f063404f505b80be012c04281c3246e0504175830505fa45443ae91d9241e1c6c126806700de098401d80a320a211441e39059006610341fb917d20b613c4829529589c64a4e2fe9312a0bb01bc207905c8e9b05443a68250a4ff4a6c00a804b01b2019417381c300b209ec0408fa501f64bdc01c87130e2a47fc92991df0402093412882eb04c249fc08b82e124323f4c943d237005a4a0e11f81f0a4ff05a40a4809f0fc603a482c846520bd49d68be81f8a4e3492c035526d88a23ef2933c0d925ee019c01d8fb88e131c243b5523d879e0daa777c60308c2463200ac2e7002a033c06a8eef1d1601140399242a46b0dfc1e94eef802a033c94d92171d691c9e33a8f0a879f1b3c37c403f819e45c200ac2e7038609ec91a80151eb2098c126876b251a493c393820105d600fc90c877b1fa500fe7ac92b9247a3e9200ac1c300b209ec04092991d16098c403824d0bfa1dac9469213249e1c9c10082eb24a21dec74f819901fa04d439884e3079e117477b931306fa0e1c00a803f1ddd49467459239247a3a4a193c7610f160c9a921d2191e7548f601e8092a46b4a6c92e8eb4a453062c04f521985ee45448f39148a42f01048b842e7a42e0b9a34fc7d50d3d485e118908ca2df03f40c887230e3e484c92390bb826605443b4c2eb06560da2173c2e7206a03748b78ebf2176015406e819104f602041bc804b242e098490c803b21061da40b4809f01d242248cf806f244b1c4c38c871b0fc61d5c3bf81b109120aba3b4c37900aa037413d91f1035611743aa87590efe0abc33d87692447492c0374769a33e1da290cc05501ba09ec04080670ede1c4c38c871b02d21f8c3ab877f013e06c415780e90912422290bc27b01020aac285877d000a480a905c19102d600e43b7520981d247be22880a2a33f103c8464769a11203a43b45173849a4adc033516f85ce40d406e925d21773d7c0b6837904c609ec040919f000a142a3cec4610fc51cee049926d04990b9e05c929b05ce1cec11080eb00f10b9e7af80d504c60b9c7d48171007a024c391924b2532019c75f42e79ebe487c75f803701aa098c13d90bb017602f4079908922e63f6407f877b02820c143ce80ff009e0b9c0dd916f097214bc8be86ad09b60e340195173833245cc232908ea17700dc0db879d82d2024c90187228e77) (ReplayFast.packedGroup 6 0x1fc0338221211e0afc130873b0126003c38f8725248e1f8c3ab815308e211bc0d68543211642142d7918b22de3f62193c0151daa3f3c7af9073064e3ea60c4902c864f402c75f8fa901f6416c068803721061c5492091df064d420e0688293006e03c4033903b844240ea839ced51d7e3f3c7af80d1006e41b4805801520fa0a14196819b20e63f8c7f987490e3e1c4c1108093012a01a41308441233e422484180f5206a06b42d782bf212f032c25350839daa3afc836907d1f9e3d7c0689073006e402c7f1871300d23fcc110871f012a024c13090831f5206248168014a1073f8c39a80fb0926045c08c81c105c20e8c0f88053210541ce8058fcf1ebe005482dc16902da40b481a503b84e20afa816c0f1036d40ae2a18156a05317040de4fcf802a3f3c1109029052649aa814d00b20da3fd481a907d20523b5475f80d71ddd3fd60c58ff4a0530054813c16924d13fd693480149f9f005407380851daa3afc805906d253640d406b8fcf1fe641f41498ff500723ea4809c18d24d13fd606b819100aa01fc03387132496481c9238ff51fb203f485d4ff580be033422e873924653fce7f1871300ce000c00288389fc70cb4142924724a6054400782509f9f039c0b4816b1f52012413a809e82a30cb40cd81509ddf0a1419683751ddd3f160c692569f5b0a4c96f4f658bc21972777c19126213b565fb80148e730a1c84742ab89c60502071c275239502e63d28764802b0054809807f212e41cc14180590172038c76a92f924323f8c777903b0322035c1558f65006e05b403387130e2a1c643f192410eae417422e8095035a02fc22085af0902129c86442ab81ae064403f828300b21ce486282ab0fc61c4c033806f259e0fdc864473981ae064403f828300b23eb486492cf00ce434438987390fc53eb606b819100fe0a0c02c92b125463eb439887e301fe4764389915100de0bac206814309fa432a777d09724323f8c77780cf01a23d947e0c18b036d3bbe0e1807f00b23bbc7b2803700ce1c4c38a91ff2482477c8a882eb0ef63eb407d81710e06046404a837d099a11041d090c300a60eea777c1c30506016477785fd1f82433433490d10c0a43127e0c07f033a3f0423890d09f834a143f1920f0e26093403382610072472c7d64eef8506201c3ad826123b2472c38d8fad0072019a39cc283016a11c496790cd00ce19a438985fd23fe1d6a071c0e30e1f088417ec04500ed038e00a92992076425c07180cf01a6485c7b242e78bfa0f8a155c46f21a1038e839901324323f8c81d8191038601fc141805924ba3d940b6804522e2030407790c9219e038c77790c481c705bc071850909fa1f8c86690cb0ea216d40d6416f828200bc1f040e388c2118c8628509219901ce1e383be802b0b9c00a8223201e01cc81c819106f2038c766816f1ec600dc0b6876e82df016413e807f044603740c88379260a3f848aa8fab055642ac025816e855703fc8d090ad251242bc231929082df0374074816f02d206ac3b7875900761dfc85182ab08a20bf20b7c0e9013e028413084510556428c3be803b2405038e81c8379201e064406e822304fa05bc0b681ab0eaa1d6492787890efe038c10292e50651038e807903901ba09f4111837901c64bec7f0819102da06ac3aa87390ea64904175900f207205b406e923701ee03fc7d5803d064f02542b7811882df49747b140e3832203743a192070efe1d4415581ab04c205a40b692571ec501ce17380150446403c13e80e3019e035406c8f631d9a0104039816f064d142e30090b281c70b9c00a900f2532038c7b1870f016a067428590ae9f77080c00983d28e470e1c1f0450b84463b3401b80670e2647fc3d7827d260a3f842858019028248dc94484e30a120bac85690a504020fec00983d08a17088c766803700ce1c548ef92410e2647fc3d7827d260a3f8428582010382004c00787231f5603fc0a0928909c6142485690a507f60f42391cecd006e05c408b809305c20984941470f84463b3401b80670e2647fc13e93051fc201fc02c87e30e4600640a092370e1e1cae17582048e47016413e807f04463b3401b80670e261f8c22e91ff248e4c147f0850b0402081400785fd0e1e050401780ff26263eac852817108c211b40a990ab215e150c8ba470f8e1e42bc23890b28e1f142485286032161142e766803700ce1c6c3bf871523be0bac91b877b01ee3eac0b8850b022d038e00a82e7201e4a64071448584fa180433f867289070e143ec40e384fa088c76693051fc2012c241819d215e42cc24280e323b61c4c38a871b1f5605a48ff91df0efe03ec01c81170a1608142fe8605214a19a623e8fba8b73176c32e450b85c20bac18992d5250d120e24280e323b61c4c38a8fab02d2491c8ef80fb0072120c0a944898126045c39c8722864f0bdc8a481b3a3ce08120b7d0b30c0242c2039c0731fc1005617381c304fa05bc131824d0ed6493c92580d5011a020400a82230a1645441bc82eb05ee40147e7877b1f2a416c01e8ead0e564b8200ac2e7038609f40b78263049a1db43ab80d5002a06440b68379035505be173816f04463d1c0e1808101723f0406e83790a16098402584890326065c7e7902b0cd23ab42dc929701d2409c0d98169064d06ce07f923725120bac81491510b761d843ab81b28b73)))) (q (q (ReplayFast.packedGroup 6 0x403c0b492691ec605b4816903886bb08a480780fb0072019c38a924123be0d7408c83851ec615bc04a4385a01e08a401c80670e26481c97d8fe124960a4c03f8059010a039c94d873b207211740c89233051642ca1aec16902e249a47b1432f829201048078093002a42c484d828904520bcc9828fe103360cbc7d5835d1ec600dc03387130e2a491c8ff92410402003c407874f0ef50d76144822905e609cc93491cb02d240e41ba876f035600143aa924f04010cbe144822905e600e4033871323fe142c10241898d421b8a0a4c0411daa3b3205cc50902dd01060498015008202e40a4832f1e8e08a401b829303110cbe1148149065e1c4c033803924d206347ca432f85260a0c82e418788fa4c4a0a4c2290292061a0c4c28324de019a0c3c283052649bc033806f007600dc7bb9243029b3e041fe8411081e3de47be8f7b070e13f43b3414984520a0c0a487130386494c128832b23fe4544175829306d10526114806700de00d401d803901ce49a413980a3031a3f0c7dc840f24d902e602080b9002a024c0a4901d04523d1c01b80670e2647fc81a4149a03a05241148195200a05343898067007249a40c38f94829b0a0c0e191ff24a645441ae8250829340740a490050452039c14181c306ea0bcc8a8875d0ec2476490787570e3609340d5806704c205a401a809e8293407414181c304520bcc8a8875d23b2483c38d824d00ce098401c91cb1f29045e36785990df902e602080930506020402c80150172039c07880f51ebe05247b6904721e200dc0b682292432045c91280671fd23ec4879871301fe4a243f1846321e905267af828303860cb41288229079102e602080930452010404982830386020402c8015017206240cd83cd1eda00dc03387130e2a47fc929924123be45443ad825105d61b041978149029a1dec04a87031f62175c08c84b307421f641c2860321ed0f3694d8f5e83130054049804101720a0c0e1808100b20f341e48251065a0cbc7b6803700ce1c4c38a91ff0fc649048ef91510eb60bac3608717248e06221e4c283010201643b5920f2496493c942806700de1d6c22e803b006e0f242fe8f7722be3de21e6c0150126010405c848304e60f348238117249a3ec208bc0fb241600e40b580670e261c548ff91df22a20c4c08b43cd80be0a0c0e1808100b2472c7d880fb0072019c38991ff0fc61c0c3ad845d06fa0f3487283e921f2142423890f48907409c7f9418981f605c43818153012a04642eb83cd096e0e8424140b98506070c0c48fe9065a3fcc12881690ed6492c0338037017106261419304817349a479d40418126005402080b900e101d600b807481730a4c05c80ed01e203d475a8f03107206440aa84651e1502e65fb883917ee02e475a819110f23a7c02f857a81730a4c81d8bf71e122fdc756819d1e0e02d4141829320ba1c7c94d80b90cf60b0c130818924a102e6141905d0f923bbc0de84930dd63c2c300867101721d6a777c5af0b8216fc7818f0508161252756c28305262fdc43c8e9f20ba070c96b805f2536055422e80cd1d5a06260c481b69d5b005c39a871f1d160a4c749925101f600f4130874d022e0cac1708369060a1b8c7e989670642246a43cd219107308ac7844769802e47f23a4c5db0bf51c961a782be8af70a4c2bd865b10f115ee066845d02a9124e1a4836c8903005c8b841558506070c040805924661cc4927928d0ed1010604982830386020402c8015008203b407380f101ea3ab47708eb51d163d7c781832d02da1d243a682511fc606b4001920f0e3e4a14240809480830054020807197ee3ab2020c0930506070c00a804100e23d7c0aa8bf71dc23ad419688391fc61d24001871f0e4905560b68bf71d6901c614181c30102016496b8bf71dc20cb40cd8493251e09447498e9f0ed61db4907877b249e1e8494282eb040e0d8c3378f0a8083024c14181c30102016402080711ebe3bbc7708eb5065a4a3c3a482511d3e06b43b6920f0b5e481494281550a8615ec783918b1dee11bc7854eefa42e3db47778f5880e3010404981c300e23b84745883901f6489c74940718082024c14181c325e63db41968839251e094407b80fb1e761dac91b8f2b00e2493c1758fce9fb308848fe4fcf84424542020c0930506070c04080590082402c7af8fcf1dc23a2c1968fd89f9f485c7e7503585e64542805c04102d2024c14181c3010201648bb8ee11d160cb40cd8fd9810a09443b5920f24264a14916845d1d3e1cee02f80cc8e734bec7f4404182d2024c00a873900823a2c13a873a808301047e7d185257101060b480409ebf066c0c890468e7705a492b809f1d6a01240b58e928e730a0c0e1808100b206f439c85c122ee3b847858f07065a066c23892548e73005404087391ebe0104770873b1e15010692b8041056247f239cc0151ef609d439c4f5f81023db47c1873b865a066c23292548e733c0c92b8f7a812741b439c80928e4b0254193c56b0359024e00a900b1daa3afc7e78f5f064e40d40c8905b01a200dc02a807f012603d4844919f00d21c4c38a87190fc649043ab8095090206b2049d06d002a402c76a8ebf1f9e3d7c839905b01a20c9c81a8191006e015403f80930e261c5438c87e324821d5c22e8095035a11042d78481094e4222049c19120b60a4c068803700aa) (ReplayFast.packedGroup 6 0x22c04385950ab53d3e0448f8d1e9e05b40b88f9a9e9f3e3404280891e4205ac7a750f18116021c7c4c4bb0ab93cde87882f91f123f2c0ba8f36a1e302140438ff91f1605d479e50e5804e48da868c245066e19443cac7ff0f293fee31a89329f1b021404480871e7e3fec0ba8f8ca19f0d7c491473588ce1cd2866c08b010e13042cf855ea177022c044865a9ea702140438f419e8242ec7cf81711ea53d067a08ffea19712ac22b50c98116021c93950c591fe2484861c31311c53e3e18988c89e833e3c0ba8f40a17705ac0b68f249eb705c47ad50b3852a073410c50b1a3c604ca857c291038a08dc10c469b8d2a1a6c27541d383a6075435650ad810209ec39850ab88ce0e0c1ec92cb0841429623583830c0a0f62851c60507ad422e07e902ca113020c23487e2a1070a240d192328b1b16cc2c6507d8682057a83bc6b90de141ce07880cca0db0a3c1358ed9838e095a761cec31db208a483b4ec38462088c1178ec2a0bf18e43198d9a9b2b189c31686211b2920de41b8826a0a7017c8294ed589823b5282ec52f097246b282dc5d30be9111622284431e4d4166388882e8b3b16741e8505380c61452828c0f301ca3cb2823c04f025540ee3268674a073022414b80cca06b19648c940f981f203f478d502d80ae4842814c0530065409e2f1901d8daa1ab2809c46f0bfe0f4a807c0cb0182086400d91fca0171a041575005820e050a7fac4f51fe711f41f34fab88f23eaa7f4c3411fc70a5c1b442c781ce028a160c2c7017e0b027f0c2450cc642827e9c5d10be13f3e3f887e49f8b1b2c3714fc389821562097c10102bd04a6097801902513f0633186f09f7312ec26d4fb18a6a3dfa7d5c38f07c53ea635186e49f4b17bc1e1c7e910050ee61dc801d07853e561c483ba9f0712743494f818d921b927bfc4bb09b93df6216832e9ef712ec26f433586ae0cd27bcc4bb1eef0ec426f4f6d8dae145a7afc6d706193d6635385fb00a60e2c1dd4f4783b600ca79dc4b909b93c2e216855c9e0b12742e64f038bb6195a777c42d0aad3b560ad85589d9b0a5c1b64eb5823e137a756c5df0bba00ca15dc4bb0aad0ace15982ba9d2717240dac1b501993a2e1cd845290f30b2c19b482b9056200a285c50b25ea0bdc83e483988ee128c066481d8ba6194a407c29706820dc2404c0590f6e48c48ec92330016080a3ecc08308d61f8a3a7c08501ca0332050c04d01411d3619683628e7f10ec21f838908b51ce607990288e6b0e0c1fe872787a64b6403543c988fa14041e48551036a169238fc0f325b51c5e02b84e9103a460c09d471584fe0ddc1b0470980760364119840900d51c1e2f086568e0709fc1bb87310f460d822ebc03b07e20f4c2ced2d900d115ee7c186051ef1142e97a8fe8896f041c91b44b38b3a120e260855687d3041c0af43c98aa21cfa1d0c67d0bfe19ca1cec6cf0df50e1617a8132865f13042c88556864f04040bd815e8623102c36e8648829b057c0b1810f0aad052614181c3065a0be40a4411989c61632071c5e923a102a62f586ac812b14240a040938da21be2020c39307221ab201fc7b907a1005602080151daa3b3406b80d120724a6c7b14039a3c2080a00ac041019e00fc06b80d1002a40147e08f46802b010401f80d101b6035c05480af015602b40678093002a02547ac8f7b0072038c7b682930452490c07f877b02820bac0db81bf09c6454424985af0b821d843758f7f0fb61632071c1c3065a09443b59213249e48b479d877b05d6034e1149150807300e41168f8080733cac07d80d31eda0a4c01c81c300b24174389873500da490c0db81690e9a0464195836905d645443ae8707073a05347bb40d384520f2204ac041007e036c06b80cf012600540428095009208a4069829301c6416440d905f0742414a069c095008200fc06b8093038602b40698327208d034e0e191cb04c209343b59213249e4544175877b25ea1ce204ac041007e024c00a809504520a4c04280db01ae070c05480ad019e016494d8fa520b203ec01c881b20be414c302875b100e1d74130870706fe414402691ee812b010401f80d70126070c05580ad002a3fd48238fa5065a03ec813874c80e311d41f1403f802a01c40208093002a0c4404a803f107202541c2803f019e3a2c0698eb50526070c90c8e9f0ef60bac0db91510926493c375832e807f010c01f43cd8972136a1c2c095070a20e402480850526033c9138eb501be3c0c40d8f0b1dee0e86302929d100d0e1613a8fc4812b0a4c0e180ab015a02545fb8e93247203ec3a6832b06d20db417586eb065e493c41c9150812b0a4c05580ad010a2fdc74980fb2536025475a80df1e0620e490c8e9f00be3eb440d8f0b1e0e3bdc302875b0eba47ec2a38152865f02bc05680cf0ed620241268261058619ec39343118622005404981c3008202b45fb8ee1070a0cbc19682f301fe1dec12881410dae0c2c3b682cf05aa1e844e6831f22d50c4604981c3002a010406783a117ee0c421e4c1c3064d0c4677083111d250e860b492d724d24ae21c2c1c31dc23a7c196922d06bb4994128432f83863b84193c32d05e605263848250812b3a4c0b58eb48083024c00a8041201e0524197822906ba3eac1c283a11ec600dc03387150e3249043ab80951f5240e40c8832687430d748098faa870b)) (q (ReplayFast.packedGroup 6 0x4d9e1e18652a6cb198470153638796181a633d1e30dbe1ad463353618cc645323ffc7ff107e1bc29afc66720ed4d760db85c8a6b7286c1e58a22a6b320ac90c53098c6a482a7cfc1cd052a097a7cecf9d06e63e7a6c1c0bf04be00b40af4c718d8a1bf2625c5270a52146c6c14c33989630cc18d8c7091c327944e7831b1395232e46588e106362312616cc2d0636314a3e2c46b0f894bc635c92f0a4d7036c935526784fe499a981c229260536d613f8db4a0170384805508380b2420a2c6c4630b19480606e92008e2f068438b474d850a1d321d0c46f0741463e113918ea5af09f498452b588fe4ad2958c3fd25614b5696a92d69973067465c50a388de428a82fc62120bd4d5e1499072870b067c1c2424b850a092a419c0df106520c606e8830905b11ac416482588ce2092411c1a3104520861438820a50308e494053558c3e3f4a985c29726151d1e14a8746a6a710ec21c84bb26a30e2426f534f877a136a9a6c6050e094afe23e92bea697056c995534985aa0c2a9a3c5350dc94d1635a86dea687477c3bd53418c4a3f4a10ec29104391ece3d98001001a1672914c0e524510f463f1800d07a14cfe3548618a67b0bdc476533b8d560c3a940c0452501471e11b91c68e4f03a405247058e4e1c123b8c1c30ee14ce62cf8fc2a00f0c844e64f5b92fe25ec295898e9e933d247ad9006a66f1afc35a86bb1cf1294e529856712fd4cd631a86290c7e399a95ac3f7260118ae31586270c822eba315cbb50c5636728c8d2b523214b3e50a832113a1201695a8f0f100a3c4a95ad2cf25694cce36b8509061d4cc630f86350c6636726cacd971b2a364a8e0c501238115460878550a65f479c09c532d838e07d2995c4bb0ab14ca635683c7264f17940195325870e1d9a86dc1cd21b54c8e14482f323114c861b6809306d14c7e23d85530b514c762f3842b0cad1c960788725036d493600e8389127e0b3c926531b838a087a98cc04d013d4c5e0239170a4a31814928531182d241f2987c5bd0a861692985c33904d94c1e1758fe89e9305d40b58f48a60b06842748134a6034c04201840922454c06885840f221d4bfe0cf861aa5f7180c113827d01ba20241ec800d0026499297cc5410a7e4bde25c84dea5630fd495852f58bb217ea979c24522854bc63338606a5cb0364112827d0fc640b4389800300cd4b861fc84051dd94b5e96b910d0822443a96bc407081244a296ac3f107fa0fec88b52cf87f60fdc1fe91368eb7070c8c6428385061d6a965c34f05854ae677f83ed1de94ad695a840d081e44a295ad1210822448a958c3ef1de14aae35386a10a254a8e3df875ca53b17442f7461b85124aea30bc61b0d42185a801cf1d03263c627a2cf45200605c47ab4f4582ea05ac7a25297a40e04ca7bbc4b91eed4a1e35886eea11710b432b4ea78d9a4a1a748d2cb08353a3e1ab91b89d0f06648454e859d0a3a44740816d1d1d3a167428e8702e23a9a742c17502d63a123e9c7e70fa51c9e00980050e4d4a4636486e28baf0dfc2eb486390c61ba2947c127069a04aa43fc20723ce04ea431cfc510a621ac941887f0192031c030805f10b20dbc1ac8feb0b5614c4431528780c6018430d52838d8a1b8a431c56910c549c62ec8618a4df07dc936c34b03e91a7e35f869f236d49ae38c87b507ee0f4400380688e2b065438a526786e6088c157526584fa4632382c7050405495612f834704b1494e27e8140a4a30a2c101524d89b604aa923d2710f95490e0238076a3db45fc1f151a1931e25e41908972a33f0e2421b50f9832a0dd48f64e2381f605c40a94e158da21bea2a8c55102cd376e0e782168f8b107433987df0f8936d61b98231055d33f61a4809e9973152c0ab4b4183460a349554941833203f409d417d81ca05f404f493f8986201e1cb86ac8faf02f405d838900a200ca3cbc55322c91dc61418206855301441de42a5833e04ea14fc42509650936041864d038609348c68203100e1d9415287a50ce5093614f824d0ee2483c3d29285055219ca14fc2a1053e43e433946978ae232b204ec09d08ad06d609686b50d5e06d470a854d8b2a1be20dac6b30d6a388c35b8cb90d321abc34b924306ce0d9467e86f906a6250449f85770b3603348cf85e10e0e196420a824106621e5c3eb854d028e052c2b28563168236d46ed81b50132063c24f85cd09b2116a8cfc5651b6a127c8d083330f2e1f5c2a68567082a467c5a052438d5e1bea91cc73f08ad468624f854302962d0404c873f234148b6030821900520332913c9fb0c4227e2912c6cd0df1486635986dea42f12e4908c6d70d59482e1d391f18ba617ba8f7c4c10aae3eac28b51e9874a18e42f751e38d621b7a8f0c42d08b13e562fd80531f29477e36b850ca3a3198c8e5c5d31f4a193a8d6c6610baa193a8d0c49f233f026422b518b80324bc28c1c04d014d3d9604580891ec945d63f48816807300e40354955811602244aa5173a1e215844a8516f92a615a449e51558d9a1bea88dc48b0d0941fe04580870ab53fae7f582f720fd3e062998f80a233452c37849558d421972454c08b011219744aa88a903d2237249bc5730ace24da79bcf4f1ea60cb479b47878fd61e1a888c52f1e7543e63ef87309e6f02140438f371ea543d60458085093a115a879c5d30be13e6e1228f4e9f1b) (q (ReplayFast.packedGroup 6 0x275a5bacb7d0c7e19045ba4b7d96fa19146284b819702313a62bc56b0ac2315aa19c5230a5a28c2a18ca350a4a299216ec0c10b490b6e16d82dd006550be4f58315133150b635b86b51909503ea16940f06262802a16d40f145150ae2469144971f2e3c18f8c92a73f4e7c22c5427a84e27daa14c28f04b1509e1898a1e99671ad435b8cb2a84b0e2421c54238daa508610885d90c291b8635184d50dc14ef633386270d094ece9d9831713ed449624591249bc715a42b08de2a6531b34994535180660b6c994534b8ba24d543f287eb22961fc4417937d25e213949c54eb58ada15ac5924e11871210f25a4c56d169137066e0857316a523a6239833ba72210e2012c8e9004a0cea58fc57d1c2100960128349163e10fc018802f003a0e549a848e986764d2c25d85591d6a4ef4a0e833b09764d2c4748558a83f0d6492f541d889a1a2a6e1c2910d1923a69f788e88d3b1a742b285611b851a7671a856b1b790b8e34e82e2a8371b54a0cc5e50d594ece9d98d4ea82f0124073809ea82b16142be8e1ea827504471a856716ad50462b0856d1695393671d85611c993e96369853e98d3174c9dd86211f492dde1928b768137026c1d9845a9597032c1b74ac995922b2c2b38c68959315842b68ac8a81f0c8418b89ea9a3f347c69085651a81347e2b0856b1a3d50362f8940ba29e1b7a580caff0ac22c02a04c2d5242d501e205840507f2442a70dc5851c351e163c287e905c64ff42fa54058736137a154c4bb0551500e2b691a0a8031b4c35653ff8ba6478c41487e70be10aa626d8f7f07120aa29fec39b0226137a9fdd3fb165215ac5ab53fb8ae615b46e14dbf9b7e15ac2b68b2095f32be4690857316012be62b5856d15f136fe6df8573169d4fe636a93289b8b4fe46e2857316b14fe62b5856d16554fde40187f50c112b165628c590ae62b2a562c56b0ada2b129f7c4bb00a610ee02784de86770d1c9f7833b069210ec5974c0b8cd64eec8ea90769813328c2b08ca4966330242b08c0a965f2cbc2b0856716612cbe6ef856d165d4fd62b28db0a7e70b541a14c5b8ac2316a5a2c57116892d262b08b48a7e3158c2b48e32a7df15c419d834708760d245a2c5630ad22d129f4c66b0d721bba9dac21127694dae2b1856918d136e62b1856f0ad236e25c0c325170110ee58f936b093a10ea9b5cb1f0876172458f843f27d24daa9f5c32117414fa600e9228a7bb0c6c5fa48ef8b021bba19dc33b11dd4efe35186fca76f15a456c537586422b8a9aec82f0fee181a19dc6ff0df21a8c19d855891df23bc9ee93b726ba0d2457d83130dc61b2c569535da7ba23bc9ae834915f54d769ee88ef276e0c841a48b3a91df4efc0b4935d11dd3d1e2ea866b26c523be9ee93bf27d64eac9ba93e90852022c9f3831f06263f144778f47170d4fb62b68df0a7d74efc9ea93dd082a4f849ba856d1bda37a42e98d7527da17c431193eaa7db15b43f287fd27764fae8d28deaa6eb4f749ba93e98ada34ba9bad3e70ada4dd29f3c56d18b94f862b68df2a7bb4efc1a4935d069215c49ef93dd069215c49f3856927c14f9e9ee83490ae215a41908b56a7bb4efc1a4857127ba4d7624e85c926ba03c434953e585aa4f8e36a830e9e8f07ac7a351df8982477a9f0c3131f8a2b629efc56916014f761a493db8ad22b2a9ecc49d0b914f5e24e85c4a7ab127434553d3857a0ad406653b1a762313a9e8c6d50dc54f3e31c920aa79b1b1437c4da98ae636a29e5c56f16414f262b78af8a77f4efc1a38b1f08724f1e018801d03f14f1623f8690a787012c05353c18d4a1b8a403c395100d4efe9c893bd963e10e29ddc5d50cd6193a9dcd1d50c9d4ede1a48ac6a76b1b549a44b1f88e61a2a58ecb1f276a2c742b58b30a76b15b42b98da6963f15bc2b48571163d4e6659d85731b6130fe68e857315f530d661f8c61186a34e261fd399187d1e1e3c382e2a7670c4c66453b18cd6311a69fc6b51a7d4ebe1cb85ea96e70c745b953ad88e61a429d5c4c902ba15626c0c51f0a5636029d4c38f08f210e287dd0fb21d20fac86f4af7874e2bda61ac313195d2dfe5bf831918694d0e226847309b612f425d843e8a2b4d0c28a538f817e03049c753a78c8a18b45e953a583522a029d1c4730b894e8608d8032905746b4415938aa73f10fc239845aa6a3022c019812526a14e760d4898aa5d7022c26d84dd07124baa708c5811c213ad600e838911d1247e1d98eb491fb200c3f491f091d3137c0808124864f0c9c2e348cb919623f448f831711d12ea6190832317514e6e1908a18a7330c8418b8c82a72f355c18d8cd0804b00949cb53838d7a0d643784c3f987e0c6c6174c43a706310a9cbc0c9087d4e561cb843e85670acc34853938d9a18729c8c397071217ea9c7c25f006210fa9c6c5290a5636426c6c5290a5636329c5c62724314e2631f86dea70f199c313914ca70b0c846995383863630c29c0c6330d0d4dee2ec937aa6ff200440a8684a6fb1ae433386eea6f34de4702537b8d8e184a9bcc6671bf92e4618f83131721394e331866b1ca537fe331866b1bfd4dde01982dd26cf131435651918ba64d9c905450d8a821432402d19110094dd61908df0a6e7161470e5371822a25e29b7c053077d4db62c28feaa4ff038493f536b893a1cfa47ec321062623f29b4c3a721c1) (ReplayFast.packedGroup 6 0x1ac4712550f831e021ca87551186ae27a2a87c0cd0936164c2e454cf8bb63e5478152bd8bb20844a5981eb257935ae253868a896712cc0664c2b985615a42b78d6aa9671b5430c54158d521a84a5952af80a204aa71ac499255d33aea0a8ceb1c695306a6b803299b7336c6b1544b8dae512a5c7d337171d50fe1a6940fa81e533ca1f94c0a89b51344cc5027859e409a19ac2450669060e0c1855c871701440c183bb07161572132c24504c954362c8950b02fe171aa85c5911f85542620b8c0aa75b53c49d65507875e12f426f443da72210f2a2ad4eb20da51529b3c6d326cd54162ae80870065540e2ed8f030cb253e63a394f8a9df022ca774bc98ad22f22a80d3b124212fe65fa856917f153fe23b85aaa9fb02ec06182bea9f702f406382bea9f3185ca548736a8e70564a39521189824842a78c0cb29e153de1478658a9eb0a3c12b54f3a9a20a4c15f54f181820afaa74c1c704b9515678194f129d1072635481c928a953c69d68f02a9df0e2401954ed826a00243f154eb8bb61962a74d391086d539e1ca8436a9cb137c88886a30d5612fc8a381c529c30504187544fa9c25334a2754e38d4e1572712d3371c49533ea1f89cea197432c2ae4d0f88fa0f8a614d4cf1851336e687835519b5143635086a70a1953861679210a9bf10a422954dd864a26ba3a5c74b061148be06583e3245d536e1f78efaa9af13240ac94d729b336e42ae54d78aae156421c815922fd324e36a93b10d5931f663e8c929a9f353c69c47c58c9a1f12a19c7fd0ca150c61c382d299af0d541228cd69a9f15a46a74b9fa86650c25bbcb7718820c8c5cf54d5861e534e08586aca9a302fc1b654cf9cfa091468754cd8dae4d9a169c2d105a600ca9d8c2d7276152ae03080c729554826026920889ff13fc27986aca7630b6401952e588ee129a752cea509d23bfa6adca2f0a5228d2126c28b0499342637786f50d7234241ab8d5a9c2f01649724b7786422dda649cce706be324a675c5811c2d31269d88c4899d333a46754ba9a94e28a25c0cb8117522f8418f8d62a9971b5c26282d90d594e3625a8585236d368e8a38033023613726bdcda3271a35eaa64c9ed0a4a27caa22ca2b15460c844f34d13a88a14ac2948d129b47368c70785271cc5531e4ec858513ad53161b98375207d284e1aa8a12a8c7518c539858514c9530e53f857914e11ece02d87b2a81f2794a078a28a9830c944c954bf945252f65008319135952ee18d8325132952e666f835f190531f61ac835718f93b0ea5b8eb99d8608d4118822b1d7152dea1789928207040c08286aca96b03040df4c7385b20c2a5c0cb8118e552ce1b6830aa96318ac5d98d9b0c5e3682a57c1bf031d52b61ab935ea957017c1b68308a8e713242ac4b8f8d66389a5b8cb7116ff2e3c5bf4b83a8e634ea5b8cb8316e1529ea55851f143537662638438980f198c8cc473fa94e297a211c4570e7e108c8bc4c01937214ac4da4a3b94b614ac51d4a518a5629425ffcbff0a56147c6004bff980e14945ff4d819b0235dc2928dd8a95734442928d2a8a3b14744eb54a98da61852a53ca3f0a3a29baa52d2370a25528e2e991e8a943478c36f83211a7d38ae35886b51c55527e36d88e09f533ea426e549d94fa15945264e258d723892a4dc0bf06dd52661c383e4a92f174c32754958e8208faa49c6231ced5246149836ea91f1b5430a548d863635126b7c3a91add522e2cc9224a6c719849b14ed58b223b52a2ed45d04d1522606085aca7eb52242b193f4a91337942b78dbc9adf0e9c6b75487893e125c06651b1838e46c265ec56319791e1e3c3905aa90b1a9c30a54838da61ab4993c5e3264d5206a0d8032a8ff0eac26f547d8972137ca3dc053077a00c40fa44eda4c613b2a3cc131061151de0ec81e7006551d65ce831b170d51ce1908c62a8e3130c813546f8c66517ea2f913ea8db48943468fad0d15168e2d186f8a8d70c6c69a48fd91fa5182a34c63b22331b7c8a790f2a03b44644094e6188fe115a729ce53203a39828ead46123aa1bd2a33c04f25d151962b48b30a8c715f42c08a628fff1ffca30542fa85e0c4c18f8994a8c3174c328426784ce517e879945d8eee1fba62dc56918b5516e18989f4a8b3188c7e94f8982b63e22a2bc041262551562fd805303e15126a248a34a8a703042d547a78e221e9aa28c4152359513e2619152a89b0c744f551c3882a470aa25c4c30d593a2e20a8e8aa893147453254478dc61ba43648538a7170a8c34347f18fe2204a80ec6611cad31562b5856918a9377e33186bd0ddd36e623d84389b4f4ef482c938a9b4b36e46d3856b0ac236926d3cda70aca377a6f9c5d9203930ae6b2856b1ae92dce294852b14692dc65b8831b16e52dc65b88325185535ee6f9852d1af5458e3bd9162a88b34bc2968d10a8874b3c51f54418ad2158c6a04b8f971e0c4c18a8ba697070c841918317170550fe1908323133150f65448a3f0a4e297aa07c31f13592386a0788e0a87711dc2128452a19711ec2d54e1f810a022c05d80c5219537c624689d09b1f18fc4d54c4b9b1e312ca198a5e9b1f37c470f8d8e9be337546f885251ae9387e28f852b1afd363e6c7851d1c3d335635886b70d663352a1cc141061150de29689d0a86b17543308650989f14fc26d4b7f96fe31325bec9db0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x16c74e451ba79a3eb48d444ed89621aec92f85810a3613b2aa9d3cf0a56502aaa8d1110a5e553e02884daaa9b0d7c1668330aa9717844ef55498bc219628ccc61f0cce1ae48cc5547893a114a9a6c979131e0c6c4ba4f3d82ea05ac79e5135a95e2a8a144c2890409447e0778740a11f180ca91508588de4d32800c47507cd3e9e1d285ee9f33171407985c69f2f3d54846911d0c0a44d27aacf55210a17fc8474f558c06180488f4f439e8605c40b58f549e873d0c0ba90009f173e2c7944bd597aa3c7a7c9cf2f1f2e05b47d34f8b9f4605b47c94bd59f1605b47cc4bd3aa8e5524aa58bd50c4e2f4aaa5c6210c662f62aa4c62f0c7619047325547aa8e2ed45eb863517bd551eaa38da10c7a39baaa3c6430c5555160668029042d550e119806eaa8309dc904553f844a2042a9ec02b077954ee2ed94f725bd54e60e98256aa6f0d040a6553583a629e2a99c1951f9950962399424aa6310542ab552f82be473e00c952e86670b34199500b8502473c805552f805e0ef20a4cf251e323c6c78f81491e4154b613d82aea55f0bdc957552b81de01e2a94c9db13ae16044f35527839a0a5410b412b820e0502021c0430255549623c838f2625548e40483d32a430034009918caa3f286c0d48980aa3b28ac54581a91321546e1c48db8aa3311c433c55178c42182aa87c5950ab14e8e2c993a30aad542622f8490aa0b014c0fc5503841e0332a6dc5e307ba18621cbc6a70ab215741cb8db8a99f11ec21b49b9937e14a44dc4bff97fe271aa62c48b074a45d634291750bdd4e06333935522ea4e029a5c5e10c29470e313934a907f1fdc41f482ba38620aaa60c4350aad52be917935ea6ff4dfc327524180a653ba241c59f0905025e1c1846700b6020c0cc8733250a1f1c9079241083649ec0a58096a5bb038496e52ad80aa4ab2a55c1f1068a29e2069c2f701a54b6e077805d25b5515607585cca87f0e3c8c990350bc24c4aa1dc089052a03320eac25b04ae075432b52a583424a92a0ec85306262162a0ac0d900d54ece0688037035d4c3618d8852a5af0b2c19952af85ea41ea955c3f122293f6e17a82f31fb54a0635486a1061d49ae063806100be0b3c1a28309061e1b441b6524d9f9e182a8a7cfd3229e4862917c83b0fce4d52805c28120151d360cd874c968b0bdc96b4b2f968a2cba906c0ff028144f61ca924ca267015c9064703832a1c0a893c403007601a2408c7610e32019c00282028b3b49ac1fb918110220044001859c9d0f01fc74351018132108a85ec6170c2a178c1f05091a8da455271ac2a306f5363621285569aef16542e448379b0216446c68d770a5a37b2286c83723c50cee32c87470c39028e1a6834f01464f54a1f80a303d6076c1a4850d076210f42fd86a709be046c3e2833b00651f16042808b08b114361a4833b287e028c0f581db0f8a4bd42fd86a70bba38d42869091216a00cca39943b0b5542d6043808b0ab942462a090c9255600cc09e88e08a1b028c3e292f5287e17ec2ee8e350bb615040f5939f013249742868c4b2886369696a8ef329b63c4a286c1db0bf617742ed939f010a00cc71a86a10d4e1504917850d1b4a45e498d949525be114a71acfab00e2114a3e2c5f90f89369609e92aa98af04f42898d0f0a211f16a1f81db014607ac1d68c57004e1f14264947302b2157421288e12a0216aa3e2d43f03b6028c0f583ad18ae009c47093b10966533462587c49a3f1b5410888cb827a0c3a3e2c349287e076c05185412886232c12e81eb075a315c01388e127625114220867b299a169c1f28da5283a347ca6a830528c61f126d2c3ad0a82238401381eb276253341f285a7288a510c6d294d10e82518c89d912707fa3c426d2c8e11a3e0c22465d5031e0611347d588cb100935ae9d894cc9a3f4a041068e351009315e01992af010e021405d94ae9887021c045930d20fd30ae490831311fd1f163e290b5050a4402465c23d0d251f1685a9127227a44ec84891330c060e0c3e242df8d461a9408840c9876217ea051c34f287e076c05181eb087a03241a4833b05be43c40198da328e616f434542dfa87e2384a22942306925154a4e82df200e0c841ab89e113be2764a8489d285bf28742b28a16819350fc051843d03d6076c16f83490676032487894c08d3b0c8442844b38daa084430a433ba956232a064d43f01460d2419d868d057a0ad4a0a80c91ad510f62ee83af0bf50cee34e833b1a3e0c8462b42dfa87e028c0f581db0bb617ec1d782df21e223841a48f03295653bc21995010b5651ca16fc34928a9028ea1f80a325ea4af447040a3a87e0b7c1a488e129565464a8b868d06923d640ed82b5014650540bf919729de15721c5d4c5217a0de482440a38692076c15e82b501465054a87919729de0e2a16fc2df0d190cee9d98c4285bf50fc16f82b506923d642a094ab282a465c0ed951929de0eec1c3823d1b4a15742ab92ef18550b7ea1f9519056a0af4a6783491eb2076c4658da505be17ec2ee833b29ae541216fd197077653bc16f802b078e12cc36c433b867610f4a6b917eaa3307aca1f5517a7ea545c19089d50ac62762a8bca190ac62872615c80518555456437852d10c150562fd823728290326a1f82b506da076c06483af076e03149d8917f1b4614fc09e8f5eaa271aa4350830c9c4b) (ReplayFast.packedGroup 6 0x246e45b891b11ce1da40f48f8e916f246c45b89029237022404388cda7820d0a45bc8eb119a16e448d88b7048a246c04492830dc6248c363835f1d2a2462466c8eb06960794466831511413abe49088ff1d5e0c644574eaf91fe24840f490c2890341e430190c683ef12040fb4ea381860da2750c6a5267d3a7e04580870d461572240c0bb09013a6e42e831310ad3a5633590a09d230c7c471476981761da2746c089010e0d949f941f79d1a07dc7488e951f8a256274ace8d0c463f144994e919f8a2582746c1f71dee139471186030dc62582741c32d1206239c1ac89129c47030c014821f01163afc04485a91d8a17fc32d895c89cb030c014821f09ca1b144b0860319af17fc76244e58d421a940618029043e0224043836f06860fe44b284e511f1259604580890cb913964ae8969121a180c1af8eba87f343940618029043e02241fc84e50b52180c47b896306be242a2d4ceb70c9a3b12272cec90c9a3baa1fcc0c30052087c0458ee11d3e3afc7aa82f911ed07de061896503ee0fe436a836e87f3335c1fc84e502623bdc2d486a70a2e1b8c045808712a2250c2748f070a923aba2d4c61903ee259406185a899af25940fb80c30116021c2ae86a30d4e18642d4c36f04221b8cab1895889cb17f477b808b010a00ac00b84e51c463a0c74f83f90a8643c42d483bf1d3516a61c1846707de112474883d287f3388c4b28ef7018a00ac00b85a90b5a335c3698e9507f216f41df92b112650fe64ac8e8d07f13a5625c852f0a25388e0fb8965018a00ac00b8e230a0613e486485a919ae2564746934f07f13a3687a8ffa87f324f44ac8ef70056005c1e08939075224cc1fc8ef29c4703140458027010e050c2d6830129c652ca272c4e512ca07dc061836f0602185a272c5fd1dee022c042802b002e021c74a8e831d463a7c2a5846d033a0e0cab4841b0f821f0c918920507b20f4c71184e507de3a347508e9b09b20efaab4c08b1d3e0214741802b002e110422483bd1d3507de8d281f699af03142d48f810b5930ae66b88c283ef25944b680c3005207dc4718345122230ac47f90e506be3a6417b8ebb042e022476480851d1208dc0f08ed104c62302615c9590daa559cab141f7802e00a41708c2b0daa559c0fb496592ca4552ab3c2110c321aa4185496581864a0c4b288e3068a0da494189590c2e0844ab1c8af0c7a24caab0c34b058608fa4b2d28312ca23fc30b821112420c7c4574965a5060c4c49048bf917e2594122890eaaaf1b342f08612a8330cb476f4ef7a83246940448ecb01163bdc7b289670c9a3c027fdcffb12d55066a0c95572ab725643118932aaaf1b8c06180290d96087ca62cf010c023af2a0cc961018600a47e2821f11ee3af4061928306de0bcc76f537b8b720224765808b1dee3c04326896726f62572678c6cd28312bb631c86b528912ba66788aed0ad22ba2678c56d0ae233c2a61c02f098e518e0af855ca8bf34bc2b68afaa893502c8f853b58c72554a71bcb3b0ad22d5a677c56d0ad22cca575caeb0ace158c5744aeb95d615c46774cff9c6e33fc2b68aea9c6f159c2b08aec9a832d342b68e3696032c042b685671a8138ce21285930aad16e6044808b0b712d265a48b530ace38ca8eec63529890f3e2cf83cea123187439b8656a0170c8450d4a838aa61692228d1dd0bdd028622880a094e714a45414a658a522a1a523d46329862a2a506c0e1201521e67e0923b21e5146e345851b0d19087610e868c84cf099cab3486b848a517a267d56d1349111e27a8736872b0e542a7843e84cf099c542956913b6558c4fb85e10d9a0b3c35687070df2555c2a78a730b4a485c2b18a5485930c3ca6a92170281099eab78267069626fa133c2c90736558454085d321222a1c3198879141a091413384470d321ad453284cf0fca17c2267c78f0ffa21aa133c39b0c9614642678a551f72136cab584bd148e4e7c0468266888f0e6cab08a810ba6424454386330dbe20a441788010e22194c20a8447148e114c23f9145143d21e6ab08a8121222a1c31986cd069226142b3857114e629547dc851922321adc35a89f714ca0d942cf86fc8593558454085d321222a1c31991f10fca1fac3c787fd105e0b2428c86df2ab61a6435b86b5134a27dc532886b141a0d949da486b848a0cdc32981470a924ce453942c9aac22a048488a870c6647c43f5882f0fca1ff43c785d30d9a55c450682450ca61054abb898528922954164886b1f72138453981210a9221e44ed42c98d560b2426e811302421e1c4ed5449aac22a048488a870c66158c539848314ca51249a2486b90de21acabc84b914ca1ad45cf86deaaf30f1c35684dd0bca01446d1557782d2159c2b88a7314aa55d625d84dd2ae704bc2ae557190de21ac1a489850ae6159c2b88a4714e6295425d8fb909ba0eac1d982db26520474ab7d56913b555b618c8a1eaabb074c12c5559aab214acaae55658d6a502a95bc01b256d4246435886f212155862ec9561134a07a44ed9565234a2a22ab2c3172ac955ae2b2856f14e612ec52a55698642287aab3d2831511559625989f6aac34a0cab055638636287aab0d55b1511557e1d884daaabb136c52a4d6b9ad600caaadc325143d55662958b9f09722952aabc47b0e0d55563668614a6c718a49b151a9806e4ab274ec05500ae)) (q (ReplayFast.packedGroup 6 0x15942b087688927235c249856121ea23623b9c085010e43c401b818f0ee615c42b9856d126a43d449d4773911215bc2b48769910e43d444647358ada159c49b90f5128d0afe15f801e8d3b0ec43e24247848e1396124801e8927235c2b288d2857f0c8442e42498d3a2172123c0bb069a06da0f0c141061900de8788027002e4a3a00fc037003e254c8b9801f006e45ba0b9c0c51885007e00f802b004e005c01491a523d901d60428087031e091a01bc01f018a00ac01b8f8107c100de01b90f5127201d4878856f127901d62b28950806f25ac01b80c30176021404389211eca259c03a81e112da0db42498663068e225446082c305463da40b9901683c3007c03dc0c5005604b41f04075803e00dc03a8f65124203140158089010e4fcc488807b022e0f8203dc96712d60214044808712da198c1ab8f751fc240844608173069e225203ac0371eca007c062802b07c223fc4b580c3017624cc3218635115e25640f288c112420b0c1518075022e257c1b440759242259c47f896b018625b41b7866306b2430201bc01f0056005c014802723d9007e03d801f006e3f140f484e52ab6258201bc4e500f60d1400f8037121607a44848623120900de00f807b09ca00dc4908075123100de272807b003e00dc03a807b003e07a4aad407581860d141b48029043e03140458089010e4a0c39a81e1108a1b8c36489551d3e16b47cb8249220e152c15f88ba806f030c03d834506d2139400f822100ea258447b8355006e078445e824512ba255437144e5a34a139239ac735219e23aa39ac89d06aa240201bc085011200da272c5fd00f60d1400f822100ea0214044891109ca23fc1a588c11d4624841aa8f6512ce091401bcf61006e0344045808921361cd484c450b8d4a1aa430944e58422185a240c265048a50cc3b942b9842208fa03dc075003e21f47e292830ed246940618fc525060dbc272848100ca005c0448029010e087c11f850b00f60ae40fc85b90492211444e8c2b122522761ab835911cd211680d8603201101ee7e2928309ca030c285836f0902022c044865b00f623ec18988de8a17142c46d407b8442187c314807b11ca244c4b4895b0596175433081e521a2230a03dc08b010a01ec04480870cce404481090251e9640bc142835b08ce03448d44481a50612047e287699246139448180c306da031401490e511d61b8c1af86c70d923a7c10f85ad122a4db448b448181864a0c272836d018a00a4240876911920d5c7e290e5118e1b8c36386c91d3e087c2d688d526da235a3b4cfc501864a0c272836d018a022c04480290dc61b1c3648e9f043e16b428582491eaa3a0c18991070a9623ca285c31311ed1206941848111c913960618089010e3f141b788cc89034a0c7e283131201023e1fe9300803f01d400f808e848f3d3c42341f79ea205c47fe401f9f8a030c044808725060dbc37186a50d923a7c1a18235018a16b4013814301860dbc00f80bb2a8a228444e88b1113e229c452835526d9023e03a8235115d01d60fb876900ea023c12381f71f8a22bc01480c304323ae20fbc0751f8a07da15fc907048a2532124c2490c0217fc83541f783ee091c0f285b912ce230449084e509022444122868d057d1206047896103ee16e44b3824700ea3a344b6866b0d1a1204151896a89cb24840fb824703ca230404789610b72259c272896b0cc20a8c11c8eda89cb091c34642bf811e25840fb85b912ce02244b58661049342a43019070848f07dc03a82491f8a023c15f82b9118225842dc89670116022411b823d048e09144888e8d12da3d5433585a907f3180c78042bf9f8a25844b586291265092603a8fc5115e248405d80c3057e0d2c74840fd82e23d32047c1f700ea1764a5980fd0422030c05d82bf03ee01d42ec94b304220d2c9e8808e81fb03f410886d504920d2c371808e849316e400b8089005207c47e2834512ce22bc48888c1048a08c4763408f811e22ba07ec2110ed1023e471831f124101d60fb808f00ea0314061801f017603f41a581e52a8a49c436390c481fb030c05d82bf03d246948624075811e07dc12494fd03d203f403a42479d96180c75b4075848e3a8c0fb808f00ea22d41fc937a848f023c03a8089010e091c466891a849309240fb834b011e01d45bf86e309ca22d49bd424983ca07da047c08f1d46091e1a280c306de03f694190c4812f3d147c5408f83ee16e4045808500f60224043850b11f2211447f89671242258c8728911116e0d547548ec91d123b847688e99048e091412480d508ce0e0c0cc80fd012e1cbc8fb8417240a023c0a949639242257c47f491b924223fc061802912c2087c48d891112bf0d14861491b916e0d543018eba91f307dc28588f9234a22d448c48f9a50607dc28585b9234a22d434688f8916b030c014821f116a531247cc95f12c623dc4ae866306b23baa1fcc1f70b720fe445a895c916f02240438ecb28323aaa45ac6031c45142e7579283116e246c87285b9011602240438b9106ae22d447c876903d208e418986e30a16237474f824511ae152480648f98b72022447c8245212a0a7444e81e91d36231a45ac8b71d2a22d41a581e5118e0c7c44e4e958ed207a40f2831311652e464808e9511860d2c0f28b9111c93a561aa85b912d202241229095053a22c418981e911c9) (q (ReplayFast.packedGroup 6 0x10740188b738c96097a5a2c057068202248fa816920fa360c7f48019005e17846494a1380ae3eac6878ff51e5600bc797907d02d247d24b4c4e3142625a43008f3294271d848c082f7027125a614582f7040900460088013026a479c10149638f6a1edc8c091d9026a003c101495f844254aa4aec7cb0f92484ca76488380ba220a4adc3f707f63cb42de8f2e92b30cac4abc16902bd25561fe823507a64b64037428586ea065404082850e5e43e43d0816922d60d8478d832b02bd253e0408285246525361c78766928f08d4799493d878e40a249dc06100ce00d40e2803b00660f1c793493986023c7a49bc379036124d63018f329263071411c821892570a0479a492388de3cd248dc32b06e1246606d806a922f011c48acbf71e45244e0e2926e921f03843418494921b011c79a490b87ee0fac74087211e4d242611783732a59241e11a806c92030e0c41287c12462404c1f783fd1e4e4b9c74048fb87ea23ea1cac47b072923ee39b8f288eb702043ad48f9844e3cca47bc0e1051608941fb90848ff71134a1247cd81ba065c12d475f803e3cca075c44d1e4d02e614d80b904b6037478e868d0ebd02e623e867f0c02089c13e80eb1e36066405c8f1881d703ac79082830eca1e94339864b0c9a3cac182c553232503ae23e805d052e40e41a080eb0aa23c740c98f190a120fa48028305069e54e2338c0ab0c02089c14187650f4a19c4325864d1e561f348c946718cfe1804113801f04fa1214338845d08de1194238846b0dd63ca47968f311e56018c3fd81c31e420a5c38f8f1d11ee0814175836e8ff70e3c798867f0c02089c13e81fd04061d943fd864911f23a043b3915b088e1404a548f2f09ba178441b939491f347fc389954291ef493c3be929e84b719fc300822704fa2294040807f00163c8478d918f04060d0414b82610eca096c3d2864b0ce5229613e918d03864c2c79040398c0200e445247cd844e02d43e6847f11e6414478e8191032e23da479c47900c619fc300822704fa40e479082830eca47fc3d287130ce6192c9d4844d1e4e1c243a08e808f9b02d479680471e521f3447c88f31e4923e60d1819b11ef3cc42a98f1a8f9b0e3c23c867f22ca10fc220864b092212143ef87cc91e73cb40238f29071e018c33f8601016a007c13e88f31e3606640ce8f191e6214242a795250282051400c82eb192608142f08765072e1f3c22092dc91e7180405a85531e6206840cb8f191e3a041c0bf907d1e420a0c3b287cf0f4a12542c1867680730004005803891cf020c22f92c48ff32d1478c475f81c21d7c79643a1a5763c62156cf33008f08c42ff83f50d020384230804707a648c415640478d0203841fa8461008e0ab63e588e6808f0dfc7938013000e1a0414080e107420ab413085ff07ea492c92787f900d6080c3238e811e3e17b4023823925d10e862ff83f505021a0407084610efa1de43c092310f7a1f3c80983d7074219dc96e849506fa0e0c2c0864b08823cac6dc8f308baf3c8c140868108c2088407083f71e6623ac3bf82ad04c236d42eb8f2491d71edc38d9013000e01aa2ebd0851e3e0a640e285ff0fba1f7c32386770bda1bac2eb836d1e4e0d14a8248e7a5ba15ac24a48e5855e238e1bc8f1c91bf051491b84f900323cbc1f983fb1e5a23768ac8e8091b70a3423283e107c6138c28484fd0bfa3cc479786ed034619dc2c687db1015236600f867d0cfe3cb479182931035235e302837f08de0f6246ac339069e29e2469c8d31de60fdc88948d387d60fc478648d1a87a356c5b9852d14a9233629695589193159c6dd48c796be159c71e48c399a635641aa8d04917f22fc645835f19c522fe1ac835718f122f644b8a131455225e44b8a02917731f466d48b78636334a45ac5d12a2d22ce06b81aa88974ec47af4449949a274c1908a168887110c7de84491e59110e22584431e55229e06d9247114d22c600e83e2915f166c37c48a9a7d62de2453c4432a112296145822d2589228602391fc913f0e241df489d850e40ea44ccfdb1fd5225ea8889ea839307240f946338c661b8a449c5690ada2ab2444c9a5133206a44b74773821a057a319c68b0c661dcc444488d996233ec1aa8d3a911753dc34648898d9253fa443c3f707d63bd2441c0ed01992206200912090c73e541dc48458a6a1ba23b9c5bd0dd107b60f694fa8c6745b485d851b279a1a2c2bb85bd10c513962b885731b5501ee2ec86cd00f6184a15fc4b92801091e06180bb2ac100de35386a30c25007e00f8085010e091c15f87730c6616e444084e5108a235c46f88dd006e19040c7889911063d3c0f28245116521164408773003e211401b894f0c7e249a422c6330696139419585b90ee60afc1238845003d139644384e49103139444088878ee6007c1a2890f0c7e2412440c4e5048e221c19586330b721dcc15f801f0696211642286410c4e22242ec834b010a021c0c785ed115207a44408f9b112d22260428087031e22444ae8f9b1179221e3b982bf0ace221c46f834d1125221e2b382bf003e009c00b863f251e234409088848c671dcc00f88870c7218cc4984887803e1dcc4ab863f125521160428087031e224c45f8f4e8ee7091c15f84928ed3091404580850112021c0488f631e7e105c0a5890c8e6b3d247c944938ee61cd4249834d1116) (ReplayFast.packedGroup 6 0x414407a8f1d1e4648041ba871504c245ac19582571e4123ce796846f033603dc23984771e563cc42a586ed02a615b42c547b188de08847578e8107ee1c2c22ac5ff1e650a360838f1b04a60c04792810902160c1c356813d005e183ca9293131e6a3cac23e8f310abe1c042a586ed14fd094e0858109005a087c1298f29050f183c30886ac84a700b410f8f350bfa085c0838f1b016e094c1468e8108aa0a1c0ce8f3108ee3cb48e385d688ab11bc07b802d01b63cb423984771e563cc479983830a960ff41e989010f623c848fd87bf197210841e2c32b16e50a1e1468e811e6a11bc11085fd00fe0a1a146cf3508de016c1e2822100fe4a6422a8f1d1e463ccc0c8837901ba1cc43bf8ed084a700b479a82170042009c06682531d023abc0778f2c84a7009c01080cd019e00b410f8f3508de085c11085fd020e3c6c03f80b704a60a1e615870a84a7009c01080cd03223c7482890730bad02de05b8f3484773cb407a80ef1e463a041fe9542816f094c7948f8b1f1e02dc0568279005a0a0479182871e560e0c383821904763a0479985ff12a90a1e1468f2504a63e2c7c78279005a0a1c10f955706dd0a1e7c582871e4219541408f23051a3c941298f8f0606184c85742539e6a0a34792802704f200841298f2b08f203347c7802d050e0a047908f2311e6085c15b8f7504ad23ce1298f2b08f23e2c1438f210caa00bc16c88f284a7094c79a828705023c848368f229f370d0478d4253868a105479a8f8b003200b41438f031e42094c0fc4f979e6232e47954f8b9f1e3cd41438f211f3e0a347c54f9585b2041c1808f93868e436c1a14f8f9bb63c7a7c5c3391e49376e1458f349af71be447dc6a10cad160e300828b045a080c3b287cf0f4a160a3e4c64d1e41008e0168c4308ca036c2f285fd0062015c0118d7b1e3e0a440e6820b0c22376c7908f3301020a1c33e87310fc61f7c3e486730c9619347958479206a10e4260844111f612426bdc0231af602040e38f209af70a2c02b846501b60704919924f05ee081a011c029004606840c9819f1e623c74792847d26ad255e14584e90c0a35ea49cc05700b224e478c476f88ca11bc2358f2d1e523cac045881a81f3064c07b800301f2255c3b74f75a9360d1494188e09ec7067c02b80db1ec63da4389924b240e04cc0048f609ed3036c7a6cf4d00d13d8e0cf805701b60004001813324263d8679a8465051a48ca7aac225282915463b291ff0f721c4c1e9800700d9115611d861683673ccc0d9838f070e3c9c2a88f2d08aa110c2008a2c8aa306cc0778e88836711f494c8f1d00ba343c1f084e309ea14247978f1903663c7c79a8f33003e257c2a88f2d01de540ca95455188ca15424afc27905023d522a8c19300ae036c2dd867d0816257424a41b39e6606cc4af8f2d08fa4a6478e801f122a154413c827d1eab220c79145519a1e17f423e83e109c6142478c819305123c9406d875b1d0e3c842a88f1a83674a6478e847d07c2142478c819309c6343c2fe80b71e66245417b81b285130be49978288922b089c48a495f88fa0f84284895f1e6925a68ec877092bf4a6478e8f190326257c4b44f4d881e3cca06fc4e307c1036e06d80df1e993d4611487049e9f097c21f832b2055036606e80d91e9b3c7494c8e809da30a047684f4b9e4e45847944f4987ce3ca27a2c53f1e5d08c61188f229e7f3ccc11a8e809e0f11bc238846b1e523c0679884471e553bde27483d69dc31c4c90383849db70bd47924ed18cfe0aba479d4cd07c119c63918f26890b018c00f80cd207209e414c82931e423c7c79180810386367c10180d924ca1d9433887a5081e1214796864d11e63caa2c1c28b045a117423e847508f219dc7988f2d1e56103c06d88e70b061252765d1fd1d013b2600f80b7015a09e407a92c1103611cc7948f351e5617fc1c18ec712aa3a02763c0ed047601e2762c0f10e753ade2b584909d5f08ec755c2ad1e453aa61fa890e9d370a3479a4e9585ea3c62748c23d1e453a2600e9170836706cc09c4e839f563caa71ec4091c470f8c1c38f269b3f180479a48dba23e3cb2070cf350d02119407085fd04f2032c27188db1e32015c0cf8dbb1e3e0a543078f21215a1f7c33986770c9a1bb47958f31206a13d46cf4dbb833e015c17c887f24664924927800f040d21fe004800b10fd236e1ee88da9b6b02040e192650442089403c8e809b3f16447bf8f2f22d223426c1c27905220a4c78f8f2503860be46bdc20723ce250241bc68124fd149e79a846f08e211ac7948f311e5613d4797954909ea464c79d85910b3e45a46bd866d106e367c72d85271c0d0936235824c81733c640d08f31016a17f427181c31e5e360c79282931e463cd436985131e6602e433884111d01360e13c819f05f24cbc1034d5ba2e23a0266dc193032a334e78c83011e49322e08494d298fb03d479684651e6931e61438f34988748dc78c4c2b87fa3cca5c8cf2f0dce1b744d64b7f8a123cc25bcc46322cd2d162328f2c942715742d6455186821544031847d2072033c5098f2301da3a045a293031e3d2d163a382b72a4e42cc36a82fb0c1e1ab2509c3410aa211f481c8a131e561cdc2a9938f0a0e059c32a91a69427284c1a0855108fa40e4067829700ae020c22f87330f8e2d1479792bf09ea3c9c22283e10702)))) (q (q (ReplayFast.packedGroup 6 0x96e2088f2e84a74b1495685fd049700ec7114227805e089c232846f1e5a0a34794422781b2061c1138f25030e041c78d807f00b6032c01792d31e521814991422781b2096c799418780b6032c05f81071e3602dc0108027015602d40c8819b1e3a3c9494c935705323cd47408f231e3e08940c38f29210a23dc1fd8f2d248a3cba0c3c4851e65016e0838f1b005e089c12f8f2900b606749698f3080b7009c0108227019a094c78e90511e6a3b1479184650496033c0c38f2500b63c7c0838f1b00fe0f1445242539e6a1c04129428d8a121d9a129c1071e3606441e282531e563cd412580270042089c06680cf00b63c7c02c807f016e03dc017802d0e5e1cc490287df051a1d6c33c8f210c963d3a1e2c25f1e52089c01782e6851b041c78d8191044e097c794802f0dd60b9c02d8f1f00b2041c78d807f016e009c0108227019a033c39887df0e5e481412f8f2904a63cac79a824b030e3c9407b802f23120bac1b8832b02ae150c21f864b0ce62364799425f84a63cac79a824b004e008411380cd019e061c792805b1e3e01640838f1b00fe042c05b80f7005e181423784211e3a0644397873104be4624404918d240a1f7c79881a705d6004c32583d90cf21614375891b02ad094e79a824b004e008411380cd019e016c78f8059020e3c6c03f80b701ee00b423582530dd60a34794860508423c740c8872f0e62097c3ad92050fbe3cc47908cb9078a19e2210c0cf2532414419cc90b210a3a02146c227005e0f8412986eb1e6a11ac0138021044e0334067805b1e3e01640838f1b00fe042405b84e3232a3cc40ce854b0e5e1f6c2c742539e6a11ac0138021044e033406781871e4a016c78f8059020e3c6c03f8109016e03dc1468f2904a604f48ca83711e620cac0ce91f91971094e1468f291e6a11ac20a824b004e008411380cd019e061c792805b1e3e041c78d810b016e03dc01793130bfa094c5098f30851b3cd402d8f1f0c0a092c0138021044e033406781871e4a016c78f81071e3602dc07b846704a63cc412f81911e3a4a64828890b0e0a3a0212fc07f2312548c17588de84a7016403f819d23121cbc175920506e20cac65c424b804e089c02d8f1f03723cca113c05b1e3e1db402d8f1f04a6089c790845d030e3c940838f1b04963ca423e84791e623cac79a819d0c9a0552125c25f1e5a016c78f8253044e3c8479a81c308ba041c78d80b70032494430287650eb61ee40ce824b1e620e0c23d8f2a84bf094c1138f2108ba016c78f81071e3602dc23a84771e523cd47988605033a1d6a129c05b020e042c06d8f2d08ee11cc2af8f1b01b63cb42398f2b08ee3cc42a584751e6a185c78f80db1e5a11d4794860514ed089e22e805b1e3e041c78d80b7044e06740c88f311e3a11f423b92991e6a3ca47968e810c0a242c7a8422788ba03040c38f2500b63c7c02c81071e3601fc05b80190e6248cc8ec87df24623cd4113847908e63ca479686050496004c928822111f23c8c129864b23ca19ca129c02d0672097a125c0c1101a356a113c1071e3601fc05b845d00b63c7c02c872f240a3cd49199231018203dc00c802d1e56089c12f832b19723cc423e84771e523cb430292b31ab5089e7958f3508ba01fc05b80590e661f1c91992310e621f7c3258f03044e152c798847d08ee3ca47968605070619cc1e9848b0839089e22e802f0032108420f838108820ef479341b9844e08b479188831d01069e2ac843e830f041c78d819b00b63c7c05b80f70042009c0168f35030e033c06d80cd1e5a11d423b84731e523cc479586050dda152c0d3880b0f865464412864b24aa3c820d3c0db1e5a11dc79884731e56152c05792050fb6054c2c581690b5e069c0dc8f1c830f3cd40838f1b0336016c78f805900fe02dc125828d0e621cbc91991d90fb648c40c384e304a63ca430283d900264b1a129c4e3020e3c6c0cd802f0a1213f47988f2f0dda16340388f2c830f041c78d807f016e066c02d8f1f00b20a3439887df23b200bc0c38f3104a618141f28f2884a71bb402d8f1f016e00b4a8c864b24aa3c843b882eb04a5061e02d8f1f020e3c6c03f819b051a00bc0c38f290c0a4c8c3b6c8f904523c8c3a6cbf71d010a36084810708e211bc2358f311e523cac8ca95248497092c36986d50289094e0838f1b00b63c7c08480b7005a495479082f304a5092e2fe8f35020e3c6c0cd805b1e3e01640858109016e006401686ad0bc2176492a8f2103860cb4146824b04c21c043ad822103e91c060848107005e11c4232846f1e623cb479491950ecd0a3603f80b701ee1db49079205250a055c237846b0a863ca48c98f2a84a7066c1a9805900fe09041968771068631ec3b0924f0f4248cc336874c80b7041c78d807f0216042405b825305d60c1c18086ad1e4a066c1468f2900b61c0410885e11e6a3e547cf846f1e420cb447987310f4645ac1b983751e461c963928f1c91e73e7c79080190042009c06780db019a47f479684731d023cac4a3864d17311c061468f2904a60c04792813d060e041c78d810b0042009c47980cf01b60334796847308ee3cac2af8f351e621c042a586ed259a3862479c02d04320a3479481071e36094c1808f2505d63cd4110805b033601fc05b8021004e00b423787310e5e1e8c3bf92050fb61ec479688f3019a) (ReplayFast.packedGroup 6 0x4221e2cf3500fe016c78c8199016e015c0a3810705b61cbc8c080df1e5203dc016821f04320bac16c87b124924a940888f2d09c6139c79884c91e5e11dc1b8c5bd0b490b6e06f89231e510a9602d8f19033201fc05b80f7226505462df81be8213037c794805b1e3201fc0cc80f7016e49242738f2f09d23cc402b928523f6054419681690e064c5478e4107828e037c02d82df0a16184c353811081bf042406f81491e49037e02d8f1900ae037c15283c51e3e106478d8199016e01fc21087310fbe4a148fd8f331e6a041c10786110c1e17f408482eb01ee00bc00c8021004e00b446c837106560b6c9bb82870992055c33b867302de192c8c986eb0b5a3e5a210c107054a0f1478f820f0042009c06780db019a11d4796437186e21bac37c867708fa1e9406680cf0e651066086810f050d097e02d82f71e31041e084805b1e32041c12f425b85260a5c7918f2101b208943ad410784b63a0406f810905d6016c78c8057005a4504a9382171e6a3ccc7918f21053219fc06c82331e4a067c08390ad06aa1dfca96425b84b60f1411c8f1e878b016c78c82f70211096e08482eb00b63c6400c802d23fa02fc10b825e81bf042402d8f191db6037c740845d054a00bc010825b2072149c79a87671689096e07781b31e5a118c79840df81be117408482eb004e00b412d80bf1e6608cc1168f2325823c7a12dc221042e3c7c09ac22d1e65037e06f80af00de3cd47998f0704b5037e017845d01ee02d402d8f190e26481c06f813486c73c9481c8f2086bb016c78c8021004e0d72152c02f054a0f8a1aecfad01ea3c9496082f91e3d0c163408f3485cf00ec06d88a709223cac2208796854b0424175805b1e3200b4065821f04bf0bdc78f4109821211f4798805b1e3211740d084751e5a036c07b80b708f23cac0419132821300641528f2d11ba0424791802f07c2131427183e300b63c6407b825f09ea3cc40d0813b230203642fe805b1e3202dca9f8f1f050e043479a8f1b08e23a1a12fc1091e46036401783e11e5e097c8c087191e661044aa14109854a3cb401783e307c2008408480f52592149a152c02f07c617f41f080b701b60c1479884f51e5e06cc74082e704be1034791874323020a948ec87191e3e01a4002820685cf00bc1f083051e6213d4797825f2302103438c82e6860b036c01783e30bfa0f8426284e300b63c6405b80f70342118c924807f10fe3c6c78f810d050d0b9e06c95431e650a960848291044d0a361128f55000a080212fc05b1e3203dc27181368213016c78c80f7005e04241488293051e3c7c7928f2107c20f8c27185fd054a09368f387708213016c78c80b701ee008401380cd1036220c06780f11e5a3a0478e8193026644cc8c080010e323d32083c08100b63c6405b80f7033e041c79181091e3e0a440a49133044f1dbc79a414980b63a52084c05b1e32067c0408057016e0be4084845d08fa1cbc7988f350f422d02084c05b1e320be40e1819f0102015c05b80f7005e04243b5879f246609441b1866d1e69041e02d8f19033e020402b80b701ee00bc0838f1b02923cac1138f1f05f20934084879f24660d8c38a845f08d21bac78e8f2d1e621ce40ac915c849b117423e90ad1e62093479a4227820e3c6c087810d00b63c640cf8057005a0a1c11380cb08ba11f410f90ad1e623cd4175824d8f462d02113c1071e360434087828725a105260838f1b021e0434017847902923c7c0c3c28707c5052623c81071e36016c78c819f0102015c05b80f7005e070c17c81090ed61e7c919825124f60d841b1864b053a0c148a88f310ec2161c8c082a48213484c927813b252a1dc2083c05b1e32067c1a9824101ee051c08381570a8605bc0848f1f030e3cac8c9864b11f205220c3c0f700b63c640cf810702ae02dc040854302de042478f82f90386015c01781872626138c924894108320d720c3c5fd049a3cd20b7c47d08f23cc42a58f2a8213020405b805b1e32067c02b8241028e042485687df1e6a05bc2fe860f206a3ccc795867f0c9a19ca0b7c05b1e32067c05b80f7005e4c4c27182f52491042622e8f3508e211ac7988f2b287e40d43549194820f016c78c819f0482020402b80b7005e4814397845d07c61174017852707c1016e79a805b02123c8c149828f05223c947908f1f020e1d740b785fd05e61dc20b7c1070eba016c0848f2305223c7c1498f25051e3c840b78f2905e620820b7c05b01964b42083c1071e36016c0848f2305263c941478f21065a0a4478f81c3030e032c05b80f7005e483c8fd825102ae192c3268543087e3caa084c05b0196042c084802f005a05bc78f82271e52097c1439313027a086a12fc2271e5205bc78f805b019600bc10783e2844f05bc78f82271d0208bc02a81071e36016c14c8f2501b2061c03f80b708de1cc43bf837301b23b447994227820e3c6c02d816f1e3e0a6479282951e420cb40848343017e00647ec8f2525323c741bb8239172505be02d80bf003205bc11082251d9505be06c818700b6032c0838f1b00fe02dc01782271e6211c40b78e8104a63ca417380d90eb63c8414b93231e49094e15688da82df061c02c81071e3601fc05b923324621cc48ec816f1e521814928918900260bac1ec84e3028905be0c381071e3601fc05b805b0196094c0b78f3309fa)) (q (ReplayFast.packedGroup 6 0x37e26a83b8816f235483e405b82ce3c6a02bc3fd2025011e030943b1e421c6c3bf87130f7a015400f80cd25820a647918f351e4a0364119867f08d61f64768835b1139008606f8f2912463cd40848f31026e052402b81071e36037c794805b1e320064010813b1e464bbc79681510442011c78e859d25da3a02023c151044204dc0848f310042041c78d813b1e464bbc7968057008e3c7c05b80df1e521814013907301e2242c23d94f1058a428c795867b0f6e1f7c13587c90ce5054609b81091e6200840838f1b02763c8c9778f2d01be3ca40238f1f0c0a052402b805b1e3202dc12981931e3a4a6419c413b81be3ca40238f1f0c0a042479881370292015c02d8f19016e008401388f904a6064c78e92990e3e3a0447b8f2c826f015c0238f1f01be3ca402d8f19016e04dc09d8f350c0a36ec7928293052e3c8c79088f9055a0a0c79687650f72429446b8f2b22ae3c9a09dc0cb00ae011c78f81091e62037c794805b1e3203dc05580db01b23cb4791835d051e04ec79a8f210e8618144b441379e6a04dc0838f1b02123cc42a98f2b0a86015c0238f1f01be3ca402d8f19016e18146dd90ab1e4a193414b8f20826f032c02b81091e62016c78c80f70156036c06c8f2d1e460d74147813b1e6a3c8439e87bf02a1015e0238f1f02123cc406f8f2900b63c6427184e71e5e015c06d80d902923cb479180cb0b7a0d7414785a51e6a3c8430287712546054202bc0df1e52016c78c84e71e5e138c0238f1f02123cc40838f1b016e0084013805703263c7494c8e811e6a04dc38f8f2d121608a484241378b7e02fc06585a502b206f202bc05b1e32011c78f82f709c63cd409b80471e3e042479881071e36037c794805b1e32015c05b80210c0a08ec91991892462493c47c82071e46004c97783d31e5a0fdc3a6423b81be3ca40238f1f0c0a042479881071e3600bc01080270102020c43a8f211e5611ec2a9843f019a522432a9392826f011c78f81091e62041c78d80df1e5200bc06581370102020c7908f2b0aa610fc79a85ad0caa18149c98874826f04dc79180471e3e016c78c8057016e48cc9278f3501be3ca405b860511f2081209bc0471e3e037c794805b1e32015c05b828f1e6a3c84302808123a61dc2023c1091e62011c14a8f211e6a020405b82911e46036402d8f1900ae0a64792819f0e661f1c0a887e30ea2032c07b81371e3a0ddc816819f09c616942d781b082a3041c78d80df1e52150c2a988251e5504de02382951e42020405b82911e46036402d8f1900ae0a64792819f0e661f1c79a80cb02123cc40838f1b01be3ca409b84e309ce3cbc2df82db0b4a3cac2a18824826f011c1488f2301b2016c78c82991e4a067c14a8f2101020a92023cf3502a208ec0848f310292037c794805b1e3203dc01680471d020fdc12685fd07ae1ed43dc91810e3a097c10b82eb026d097e06f8f2907ee0884037424d808e3a0406f8f29005a086485785d682a308ec0a88e811e6a011e06f8f291e663b1c0238f2282a3037c794805b1e32139c79784e3047604247988149016e03dc016825f049a064c78e83c5018204240a88f30878b037c7948f350042009c8398eaa85b711ec541425f81be3ca41fb81091e62041c78d802f01060004795806908f6154c21b871d0b4a11043e785af091d093602b91330e661cb417587b9000e087c2fe880c847704247988149020e3c6c06f8f2900b63c6402b80b70042009c796871f08ee3c74066819301de3a0412684e309ce3cbc2de85a50aa63cac04187e30e2608ec799424d82123cc40838f1b01be3ca402d8f19016e03dc81687b301060fc47958f270aa6455a0a4c021004e033c06d80cd08ee3cb2084c24d1e3e0424175814901b2471c7914149820e3c6c2bb814902120bac016824d1e3e0a6410f825b1e42020416d425ba44a203a084c24d1e3e052414c805b1e32068406f8f2909d2041c78d810f021a02dc07b802d254a1d143dc810924920204041800d1e423cac1ec83410bfa3e7c10f865506061ab2084c0df02123ca20a4c24d1e3e037c7948f250292096c06c8f230522042679a84550211096e79280df1e5203dc02d8f1902924a943a287b92426093478f81a109d2041c78d810d00ae02dc0169249129e003479083d9052a17f410f8f35061a3d7c36886ed1289093612f825b1e46037c7948f350c0a093402d8f19034213a405b80f7021221fc924424d81be3ca402d8f1901ee0a3c1498f211e4a0be412692a485b7016c78c81a101be3ca427482a5816e03dc816425b9e6a036402d8f190342037c79484e9016e181447c8253901254841ec41079e6a041c78f805b1e32066406f8f29016e181423782db078a3c8c06c8253054a3a0417c825b1e490f1616d80cb01be3ca40838f1f0c0a016c78c819901ee0a3c1498f211e4a070c6c1832d05f2255c27184e710420a947988f2f0eba036c8fd8f2d261e055a16dc0df1e52041c78f860500b63c6416d82f702110b6e02d8f19020e3c7c17b82a581be3ca423782a48213037c794805b1e3203dc0108027019e036c0668f2d08ee11cc79887171e55041e06f8f2900b63c6407b8021004e00b40838109019e036c06c8f2d1e460a4496092df043e11cc79a8f3105d63cac79985ff0e2d042616d805b1e320f1414a829905223c847928f2305ea) (q (ReplayFast.packedGroup 6 0x4260e7821880d73cd400f80591d020a2c00892c9019a3c84036828323fe1c4c0358f2908de03e2035c0591d0238f402c8e81049601aa008c28b003e016474080cb08ba004407c8f29103611f423c8f2d1e623cac33e840f11ce160c0ce81a303863c6c7928f21068241b207cc3fd0e09004602c8e810042004408487b723b21cac91b405980b23cd204acb7f1e31016604a8f3300b217f430085ff1e3e3ca449880bf23fa403c458405991b6016479489171e65016602c80c1012a01e202ccf3300b208c402c8f33003e03b496089151e3d0166799801f00b23c7c07c8f2301da4b0207cc0591e3e071494c8f1d01f23cc408c8f25032a0ddc0d98f2d08ca06c20d9c0952a5506c6799867f05360254796868f115a22ac50641199e6619fc14d8095003e4a6478e829925b6085c796868f19b624e4232811881f33ccc33f829b003e257c04a92991e3a0174238819701f23c9414c80cd042e03bc49c8f2d0d1e04664568379141903e623886ed106219dc3de877880b33ccc00f895f25323c740d98f31032e03e479281191e46036433f8059106104660d98f3101f23c9437692991e3a065c2388f33003e257c02e80ed25923c84141875b0ec21d9406d87db0f4a3cb433b95190cf619342558f2b0b5e04644a640f988e23ccc00f92991e3a1f3479182931105016602c8f33003e0174010877d0ef2493c3ec82031e5607041c7804500650256748809511b502ce07c815e812b088494c8f1d06f2025478c8193045a3ccc06c92991e3a02cc0d887590efe3b4479a40b3a5323c742db825a812b4a6478e80951e3e0de4799868304420084103923719b60c04792827f106209343c08f290f9e118475440959e661a0c11092991e3a008413e80b31e32081c13d8f2905021e043e792531e5e102c41980951e610a0606c929911c909ee13e846107ea180c48787cb2462493c7dd40b384fa03641108f3325323c740c980b31e5211841fa908e816709ec94c8f1d032609f402c8f330d06036411080b305023cbc950845f08c63c02140c0b325323c740c9827d00b23ccc34180d908162de412dc1b31e6102ce94c8f1d032609f402c80d91e66020c059800b1e560e3c23c825b1e5e102c48787cb12ba493c27192930405096e0418f2b00fe3c6c0408f2101664a6478e819304fa036422387371f56138c2fe887f1b760bac12d8f2484f74a6478e81931e6616bc2db85bb1e623cbc13d808300fe02cc7958f1b08f6154c2d284e309ea4bec794427ba5323c742db8f31032609f402c8f330d060364110837903660abc794879d0ef1097e06c8936849f00840a0424d9e3a036c23f8021028213f42848f310b96118c436886923d5081e94c8f1d004216dc2dd8206847711841f59234845b3ca41568f34844f065c78e41ab9e4611fc34781c508f23cac041847d1e623cd4341845d01b2008410f82190442069409c8e8125323c741bc891d141904e62078138834b06840d18cd282730154041828108ba20dc9568445006a0e1c8bf407581ae0bac02a802100ea3c8c1488227050901d6120829b00ea088411640f986561c5203acf211e4601d4792837701f2069479180751e4a0ddc66d82eb01b200841168211140a288c1968f1b02be05a40d587550eb21e243bf823b065103e67928f21010e3c6c9f9832d120501d613d808119b60bac06c802106020c0c17d80751e3248741bc80f91276212c108887681f3117417587130e32481c3ab8133027206c407c84e30b5e15fc1b285ab1e61069666d82eb01b2008419582d50e2a1e7c3d1924b243624ec1838f1880eb0de41178cdb034a0bac06c802106020c0c17d8f1924361dfc3c6832904763c8403a893b0e261c649038757229222cc9888f1a84770de406c952d0c4e3cca116cf2306f208bc4cc42079e5e06e69448f3082a33c8c11981510e321e2c28c80bf0dba4c6c175824f06e63c9418186e7147d054606790af2a863c8a0a4c22501b2488a09dc90f1e6504de793803b081a089418288a71d0502be78c819f074102b61fd84071e9502ae010923680cb1fe47404011803e036479180db1e5a0194036881b1e520ff405780ad1e3200442748f3125be018411a8f1f0c060bdc2a8820480233c6400f80d91e46036c796806500da206c79483fd015e02ac05681371e624b7c23b80611e3e06e4301801112c60f4a09bcf19003e036479180db1e5a0194036881b1e520ff4057813702123bdc03086031e3d04de1fe87b50f72460438e93050006241a036ce8101b23c8c0578291051e3cd478f8f210c0208b4141806d1e520ff42a8406d9d02036479182911e3e08b479a8601051e3c8414187610fb61e841498f2500da00840a0923709c614241758f310dda2d0441188350656150c02d406d9e32036479182911e3e08b479a8601051e3c8414191ff0e261d848c082931e4a036c79680ab05120e14271800300da10249928f268213033c06d8f2d003e03647918f3510360334794847300ae0e0c795410786e63b4206fc29101be3ca410c85fd06fe0fc401d8f350ede0f4c3dc871d128e01b206fc291042e0c0478c82fb04321b5417585fd00c2008402082871e6a3ccc763876f003e2364740881b006608d4796803501b6103c7b481af0e361c7478d87dd0f9e0c4432384911e5e17b422080df1e4e110c23c8555086d) (ReplayFast.packedGroup 6 0x2d42fe828323fe1c4c05c84fd25523cba05cc0471e3e0194794806300da3c9481c8f21016a003c78c819903423c6c79880870a0213d405c80cc816b003c01c8f2d00ca3ca402c8e810022011c78f80951e32068479884f51e5e457c09b409580723cb405780651e52011c78f801100b23a0427e85091e5e3cc420685b302921f2c09d406d801e0194794819f03460252007c0391e5a02bc0328f2900c600440238f1f04fa0164740822501b201b4790800f1e4e00ec201805b255a1c4c041800b23fe3cac100847920720bcc792400f80da3c8404480391e5a02bc0328f2900c600440238f1f04fa016474080d900aa0e1c007923301063cac23c9039019a3c9405a80e10e6d02d60328f2901063cac23c915e801f01b4790808900723cb40328f2900c6004400783e3207203341f080e11e49003e92780af00ca3ca402c8e810022011c78f822501b211e47958083001e0f942fe80b5114a3c92007c0591d02015400880d9015e011c78f827d00ca3ca423c8f2b01064a148fd8225019601b479080db1e4a041c375836f1d9a0bac195834104023c6c007816f02ad041e2718011008e3c7c13e80d900b23a0402a80af00ca3ca423c8f2b01061ccc3d287e1044a00e47968f350d0248fc130847d1e62032c0368f210b1a19d4797864b09e213ecaae40db8022011c78f827d01b20164740805500ca3ca423c8f2b08fa3cc4844877900723cb479a868124cd01b601c8f2d015e01947948011008e3c7c13e80591d02089406c80550102070c3ad90ad246617f494687df2496016c79383871f560f8c7958f35019619343408a0d04a219d41ab81551e49016e01d8403123100e60328f2900b23a0400880471e3e089406c805b0bfa4584793803b0072480c3e0403980ca3ca423a805b0bfa0f8c1be900100723cac79a806301b601b481c8f210c9a02bc010882d083a150c22092c3020e3cc40cb819d1e3a3c6c0bf8160820f14242e0900281f3064c78e405b80723cac79a80651e5211d403180db00da40e4790864d008e3c7c0e180af002209f402c8e81044a0084141875d0eca483c3df87a504a219cc195867b0952110420f8543029e016a06dc0391e56020c0328f2908ea02bc0318011008e3c7c13e80591d02089406c80db0eb602d41b140db8022011c78f827d01b200e4795808300b23a0402a80af00ca3ca411285fd22c23c9c01d91cc816b02bc00880471e3e09f402c8e81044a0364010918905d60be4621406d9e4a11d40cf81a3032a3c647988f1d0cd214242e091550b5500e60328f291f5617f402380651e52004479a806d1e4a02bc78f827d00b23a0411280d90e6e138c6dd8f1909fa14247978f3103463ccc208803880db0194794838f08ea02bc03180591d0200440238f1f044a036481c8f210ece3eac2fe806d050636d479391ff00761c4c7aa84071e5e13f42238f1903423cc2057c0651e5202bc79a846b1d0502be0328f2900c63cd42358f2b08ba00440238f1f04fa036402c8e81044a02d40578f252072149c39b40b580ca3ca401081410a123cc42388f3480cb008406d80b500c9036e0238f1f126a01647408011044a09f406c80f91e65019603282ab020e119c2368f2b01b63cc2083c011008e3c7c13e80591d02089406c80eb926a094a06dc0db1e5a11dc02c8e81020e0fc44ad80eb094d041e00880471e3e09f402c8e81044a03648428f3480cb00440238f1f00b2019206dc011008e3c7c02c8e8100af23dc79a404780223cd406d8f2d008e0ab4794404780ae3cd400880db1e5a1a0414d80591d023ccc3478233081e2ecc1078fab008d036e00880571e6a3ccc33f80591d0208cc14c8f25052a3c840308021038a011c08392411e4e102406d95491f562ebc2ff8f28820f0164740823305323c9479a80d9041e3eac794810707fa1dfc47540db80b23a0406c87fb1e4e1c2438d877f1211011e0e2801100b23a041198057052a3c8479a82790196030c03080211e56193402387091e4e014c0198387071a3ca432f83fd0bfe2ec41078d9880db55243fd405780c201b479692151e56036c02b8f2881b701b4796806108ea1d7c066405780b23a046158f330706004406c80591d023cd402b87b90e3a550a036c06100220a6c799801f019a01b40d5890d1e5101b602c8e811e66103c0088683046611fc06c829b0042036c794847d08f20f7c79a868f1e623cac5d982110416050c036813881b72434008cf2300223cca036c1a11e3101ae1fb8918804711fc2018443114e0e0448c86610e261eac20e4011802217f408c8d9f0023004402c8e8100c63ca41fe892d0022018c030805f1d424f8c008806300c201647408f2907fa3c7c02f933d1e31004602c8e81046a3cd400f80591d0201ac0118f1f0c2e004496480cd1e4201b4149808105063c9492791ff0e2601bc02c8e81081210447938f2f257e3c1c8418f30804701ac79a801f258211740118f290a16036c796847308ee3b247958f31238e0164740808307fa0a4410881a50e16035c39240db80b23a041fe801f0042471c0e286d5127a3c9c11d803b0f721c7448c402388ba0a4400f8021103611f41ed83df1e5a3cc406d803522fe084c01140db80b23a04148801f10363cb4207867d01b6246438d871d0fba1f3c32484950db616bc2d98f4480d701ac08cd0af1e3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd411b826b2955003674d80008013376c000400580b23cfa001c92b0003001402c8e8100063c8c000800f019e3ccc79a8f0700123cbc3be84112445001600280008007000c0004009801e033c2328ed120a2238a002c0591d02000c79182331e65000e63e800e8003003c05e80bb00b23a040108001000a3c7c001822100120bec181822f1e46071400980df1e4d002611091c88007001c78c800301f2003c8288003007e1c743e78001000a3c7c00680091e46033c02c8e811e661a0c2078eb7121d000e00080051e3e00340048f23000e3c6400780cf00b23a0402a91cd006a000c01d91331e4e0bac01c400d8042020403f8f211e36073405b4005801a3c8c3b68001000e3c6400780591d02004400281931e3a414401f87130e3a47fc3e7802300ae3ca2011c00f000e3c640c98f1d20a2068479881991e361db406080bd0176016474080210792008c0238f27060a0b9a023c053070e00cc0e0917d0406141c2fe87288047003c0038f1903263c7482881a11e6201647408403081a008c793403f801e001c78c81931e3a41440d08f31019e0164740912700de3c9c485840d1e52008e95f8f2e800b0034791876d000e3c6400780cf0182016474080550fc648cc8e68e170e26493c00284e300de080c1e585fd1e9100460038f19001e033c02c8e81010201fc0588f211e364c1c3b1400d800e3c6400780cf00b23a040788f1d03264c0a004c0071e32003c0788f1d032603d479680cf0182016474080550fc647343898003007601bc8168f2707ee138c3918f288003001c78c800f019e01647408f25033e000478f81350c3500060008f23001a471a000c00d00b23a0400082250046071478f4001801e033c02c8e81000e3c64792819f0002186c78f4001801a001c78c8f25033e01647408055001e033c00087e30e2600247938011006a00e60e2800f017e02f405d80591d02008410f85fd006653bc1c38f2b1e5245ec7994011800e3c64792819f00b23a0402a800f019e00048e6400980b23a0401d80108003003479280071e32020400080091e42071c0118ee10021008e00780bf00b23a041108225042e3c7a008c00f019e01640338e80801b3c940068f1f0022008c793802101023c840e680831e56003c05e924080470044004800105d6001c78c819f001e033c02c8e8100463c8c07a8f2d080642c40344023802201fc78d800905d6001c78c819f001e016474080210046414478e8377026649dc3a181690f4602ca011c2eb000e3c6494b80591d021c4c117805a80230bac0038f19033e003c06780591d0201543f192330ea2484c00880071e32067c00780cf00b23a0402a80211e5a414407a8f1d1e4645241bb87031e3625644594013838a24f2008c0591d02001c78c82eb1ec50036003800b83fa0c22003c0131e3e376c0098f1f002247fc05582eb001a08848a88f21001e001c011824f0dae00e40788f1d019e016474080550402002c3f1934903223e6a006c0131e3e01647408229001900e60078c7d000d00360098f1f01560bac00891ff001e001c0788f1d01ea3cb406780591d020154006884922a2492c790802300723c940ca8f608073093c007800701e23c741a08345031e503c7c088888047004c78f801123fe02ac17591511e4241b4003401381560bac008879b001e001c0788f1d0602336c792837500260cac74d836080270164740800f000e03c478e80ab06023c9403a906d1e410046127800f00b23a0400380111e3e42bc369871301ea3cb406780bd017600848938f27238e071417f893c80231c4c02c8e8104520036007800701ea3cb412780cf00b23a049548f2f09fa3ca41fb806e800f093c0038f2909fa3cbc79180111e3e09f402c8e81044a003c0678013081a3cb400680ad0eae17f44084013849e001c79485091e6213f479780591d023c8c0088f1f02921d543e5800d1e5a118c2d9813a801b093c0038f290a123cc427e8f2f1e46003c0798f1d032e16d412f40079e46004478f827d00b23a04112824f09c6001c38987af23fe003449a820300260f52006c0070e263c8c0088f1f04fa093c27180591d020fec797893509f200347984007804248dc02c8e811e46004478f8225049e138c00780cf05d6001c79884f91e5e0fec037400784fa01647408225001e11b401181971e3a4144485806b051a001c01f87648047003c06780ea80233c8c127800f019e02ec02c8e81004248dc36b82ff045e0044389893a8023004479480591d023c8c0109237045e0c04792827f049e138c00780cf00aa1ebc79983fd0046054479792891e6211b40d283d08047008491b824f0dae138c2fe8211001a06e45c84011804248dc17f824f0dae003c06085050082061a006c46d0f5e003c06780591d0201541eb83d907ee003482882270fc5003e01080651e52003c008847d1e62068478c8141001e0194794801108fa3cc40d080951e3100460328f2900b23a040238f1f001e004478c819f1e4a018c81c8f21016a1c4c8ff80d2802301b401c8f2d015e01947948011008e3c7c13e80591d020894010814305d602d438991ff0402081400285fd2a4a1ca47958f2700463cd205ac06d00723cb40328f2900b23a0400880471e3e089402d867080db00e479680651e52018c02c8e810022011c78f822501b201b479290391e42) (ReplayFast.packedGroup 6 0x3569cc85710ade2ca201ec03d01aa098c07d8171091108ce5cf8a3e846308cc118451581ae03447ab4513893a1a4c22b80e70a23115c98c84528a1f158c5a545018a022ca2284c6230ba23e9a283c6d10b2a1bf2280c565169513ee216870689eb010430e44e3869e263a209c6230fda1eec9e2841288d7058c240445d8ac22762223c44708d61172223c46b088e0d3c1a584e3159113c69d880330bd2485a275c0172a79139e2b18afe89c70d3c2358321088e2c02149c36d05261a4223ac475237d12562cc845e890b3d4c44a446b88d60d2c1a784471f021212248c9d50ae225ca242c4850642123e53e8567131d12164b9856713b1120635486a7027a044223cd007142111c631d86451a2911be5d08639173511ae1a5834f088e3e04235446d9616159c6a3446ba34211a62b38a1c88cf2c2c2b88d388533020414c829a88cb030c9d8846488c74dd456041e388862b320ebc1d703c600ca221c44308c62c32232c6d723ae112a231c35f159d11862b18a7c88bf3e640db85c6888f0d3c1a384472a160fa42c8929109820d2c47086d71eda47bc3b98286822b297c4c7811513c90c9e29783272221111e223845d869e4a4422aca890ada263a223c455088e0d3c2b6897888ab287c223c34b0642276c190834f069615b44b9433386aa0cca222d3e11679110e1ab835515c910de2b893da8843108481e867f20c51086341867d2085107e9dc86f4883b517c2b893de88334974921952b08b50f56197859107a90f6e26083d50aad0f66260859f26721b3c1f48510850f0a1c18743d7a39e518a145c28b15090f562608fc307d2143a09fc13f29d50f461e891ee87a7057ca8543d189f20fa47e143c995260e3e1c789dc878b22fc4614327aa16164419343a186ae4b5a1c7c32114410e1625a858509d50e0e35b86b119750e066758e46844f1ae411342178c3e085a18ac315035d0dfe35d88ee86f30fd444343638852530a182c6b311690c0e016830486030c0c8aa41498602052205ec6d3017909be13791b086bb1784aaa435b8da6536a19cc6eb1c490bfe36d82fe865b1b3c2d1432b89725542050c0e901410ca636b913c86234a1c684430785b25352182c01929ad0c0e753946c8493092443e42ff8d622e3a17dc2070e7d0b9ea5d94bc85c716bca3242af85ae506a156c639274d0aae6be8d8b0b02361a027c04f23650a962a9917885371a8c99d406f80de234c1fd83f307da3bc2037c06f0536101c1ff8ef88537442c2068eec80df01bc88642958a6a1712147c6a10d52041a146c14922a90a2e9ce8a24851312ec62741858aba061422b4285876210f42fd86a70bbe137c48f93a08507199c10542818a7e3dfa13fc3cb226109f6917937c84f714d426e426b9f721fec15d42038406136a12fc04d2451096e95e92f484b312f4056947e83073dfc25d82a90305094e36a956680df01bc890425189764fbc953424f8b2a4f32126cf9909521712125c3bf009a115a11dcc33047632441908cd884770c4c18b8d60846708cc73b866b1cf508ce33186671ce908c673c8e7f0cc239f203ec429075a116202ac07d00aa4882116c42d02c5089e2ea866b0c1108962e0903e824f1b44a704049885a55cc264812700a201248f042178ba24df441f92f084174074342406d8cce01b2103c2070a4a2942103ca2f0a3e28c2102c4bb21e2444429785912a160cbcaa8810120a60e24287877b07d2145416a93f91f55080e8b185c48403144c07f94a4839f14d47dc4109861a0c3c14c8108839b0a6410f41c3859a207a0e0c59f09823bba0dec7e70f060b8c2f841b980761a9c78541b386ae497a0d8c0e30cb906be18c89ce835713e40a241a58c460f2c896419d815a17ac8d1801b024900e62ed803b23c2071c025826f0071065636688ae830f1afc34d860a816711ec059417f80c650c20b7c9ed06322852020c04107c1058605f81b682af013403941559bbe054691d91f0829f198ca30414985320da20a1c473086d04ee05d81bc82730914a1a41378a4a0f2c9ae91ba826b19443ca833082330b3c8139480820f01041f240f98992131c8a940f199d6398a002c005266a03c431c862d1cc903c699a80f11cdd03ce68d8c970626314a078c5ed266a524a023c0470c72502a075c031263a0972070c42d0cb5037e016801903e9036ea2e85f081b30ad434640d38766137a05ac0b5025a1ad453140bd8bc60f7430940b9868a0db205bc2cf0bb2513a05ac6b114fd02ce1c4843e81630a8c71a87a70d0d02be2b88b12815b00bc00e8124815729cc52c40959c261604718408389be14f2040c6a30d560c3203fc3cb0c1901d69dd85d527ed01be46984031df501b630f85d122e9004e030801280d712ec3588f7f09be1464034c39b2891019e0a3832d0aba105460540658972557a02dc6610c521a1202cc2452a99015e29f84dc808f18e42fb403f806617a412a803b885a197201cc09f017e03a48cd8258806b38dc2b893ec8047114c010c459002303a404f400f8d521a84185400d86124d249f986d70255002633085d50901001e44b88bd06b20d7c50240059b2a417c9988da08007109c383400180020bac0048f1f238e000a000c0010007000c79140018002001463c8f20800b003479280091e3e00140038f1900b23a0400780cf0042073405b8f1b035e)) (q (ReplayFast.packedGroup 6 0x1c5629587148fbb344431c8d308fb7288431c8a148fb30ef41e645058d4e1414a5947c98f921f043ddc2110daa1eea3e7c2110daa42f23e6c9d50a3e275a3e5ca710a3e29823e4c2110daa48943e3c6150c2e178c7df47c18db6510c31c838e8f7f105415d47a589761e923decd490ada2c0a3ddc2cf068a0c2ca68927d29291ee6974879c8f6f161474741b5836a38aa3dad27d047d1ece2c891de8f63047401947af8a3e295a3d3c5710ac62d1a3d2d3ef24e91e8e28286ac8f4335547e08d588f3f03fc39a479d860e5382385c7430d59130e26187648e0b1c8c33a47038e061c12293c70b0a4e3592101c4b904051e6e29783cc8407444429782028dcf0aac2be85851afd02be05786e683a7074c12e4797a39e177a3c1c78316311e563178d928cf30914a3045498a92207221dc6fb0df210ec33c433b8bc21c1c366833a8f1b27b418e899a8f17079c0ec87898e4613723b8c78912f517f694187710bfa1e262b68a348ee317f43b882f28f07159c6c447718da2159c2a68a3285e70bcc50a45fd8ee225ea2cfc11101a600ca1e8c59f07a10ade15185fc85630ac415b80cc8e3f058499086fe81e71c7c0794781818206da3bfc42d1f111dc694187708efb274418989ec8ef714d48b6477986ce455238fc71f18fe0c5c61e4771869a510a323c6a7096513d635386ab09e918ee31d8621175d029607380a480bb017432345df80ba177a308c05d0c2116ee02e85ba8b6f01742db45d780ba175a278c05d09e1013e02e804e83af01740eb446580ba1192142c05d05091dbe02e93d2836301740d840b780ba02da07cc05d01f11db602e8e928ed70174993476580ba520a08cc05d02311d8e02e92148ec3017449e475f80ba4902225c05d08951d7602e8c928eb70174756451b80ba146a3acc05d2a751d5e02e94ee8ea30174a72474f80ba54023a6c05d1b450b4e02e82d28e8b0174a43474380ba4ec239fc05d28ed1cf602e93288e6701749a8473180ba4baa397c05d0e9d1cb602e88388e5701747d6472980ba4bba392c05d22a5033602e80cc80670174019472380ba451a38fc32118591c7640087f28e370d9408b43a9875228b238cc12b06191c5e2ca8eee8e2b158c2b78d688e271654a878dd90ab51bb621680e12116075435086ec87b31bfc37c86a30d421b442ac8fe90cb10f4636783d107b11c2e2b8856f161d1c262ca854d0cfe1bfc35186d10cb23fa4a8747059aea15b458847038ae215a458a47018ae225ea269c4d303791bd6368854c8dcf1b9c6b946a98d4a1aa416886fb14f21962376c2970df5039624e93d70b9a108c07292290a2200748bc433b8e6e0cea057c563015d099613290f28dcf159c58846dd9d16525a34dc21106b90a769a0829d04cb09943f742b380ba22bc41c82b288770a5c0ea843b2a6919e632d86790cb11a3e20b91ca8a9f0174345868d217635ec32b8fad0d421bea21dc6a30a9e1be212ac43b0d46095221dc42d0bb6197419f8f0a807f0eac1d9803e876b0edc21d434181c20d04785425580ba0d242dc85db04aa00e219ec42d007654dc2ad425580760ed412a833d0b751a166bc8d6f1b2d1a0e02e85b7298200ca33fc6a10a9900fe02e83bd1e16057401f40e380ba038a33ec05d03b251dc2f385ba8cf3179ca6745c78b2a171a125c24b233519d61d584da8cc3084ca4742f5a71218fc82c911a85e728fc18d89ec83db03d496040c799160502031c5d526c50186330938a80bb216402e806324d60182031d30d10f50186426885900ba0c8443d405d9f8a017202fc5d1079617bc7e792f080bb031c941836f10b2018c030805f0cfe07b4179867500ba0ff49578fe680bb018402f805d1d760bdc74c42f380c6018402f805d0cf20bd41798e9707fa3f5a0f6c859018e4a0c1b7867d00c2017447a868311360c7c75c81ed11891a0e0f4941d118919fe33e88ed12520c4c18c88cf03d2228a33ec85f0dc61b1c36488730c4619f433c88528cfb018c33a90ed079623c233cc06100be19de17a82f31fb919d6030805f0a97152c84046738cc21a12338d08b0d4e3bba336c5d10c3e17ba31ec66d0ce2399c31e8d9c8ce318c43128d968cdb2ed45eb862317b50de61bc8f0f2556448a334d00905ee3f32332c2312211197e83782291d9d0de695a83791dfd19560ae8350890f199424386848c93442487b864d213d191e08184d7009d0f0e1e194968c3733bc6f48571169d184604380cc84cb1ddc132460f9cbe1584722460d87de2202304d11722520fac89b423984720bf22a7c54f08f6539a301c2f521d917f68208f6702da4052153c29d054e309a1c1c6b50705177e8a384de8baf512c6b543779faa3fb41bb8fe48b771ab42dbc4c9098e00ca2dac5b50b6e2b3c18e8b0a8b6f0c641928ae28b6b2a9455b831b154d16ce2f086ac8b472f7c5b782a3174d1676513832113c5163e25186908b1b0d5c379458b9c520f2c73b419f8796025a0cdc53f055106667528f14832306440cc8193033e3ffa0c8c58b0322066c7e8458baa663f2a0fbc37506a60dcc0fb8f9c8b07394c72c457f8a3e29722afc4c90221110e6b68dab074e371a0f1c1e308862bd22aace1b1c9d15462be85791b09068601282ba832f065c0d08fd48a970bdc7f645278ae615bc58844898ae6290207dc9c51392270c4dd9125136d) (q (ReplayFast.packedGroup 6 0x23e431087dc921302f4913490791ca0c6c43f49039b522cca480c4e516691f063e08af891f302f4467922691ef2d942b88e0291eb315462e856f18b123ce650856f19610d56446856f194234a41aa8cec91e3280c18d8a2a91a7234c4f548ed91da326c2b78ca491df33142b48caa91db15ac2b48c9891d735442b48d3a91271a8ca4247c18636224c2b687c091cf239c59e856f1655239e2b885731b65239661f85712791237e46f831b11c727c42b8897491bf1b6c9a688dd8ae2286246dcacf0ae2320a46cc41d063622064408ca50ada2b4a46bc56d0ad62aaa46ac571279523164628bf491a728944d980591409231666f80591a6922d666e80591a49224e568856b15b121fe43f8c990ae62b4a43fc5710ade2b4243dc87f0ae221ea3edcd230ae62c0a3c6c8b511262f0202ec0bd00ba22aa322c6b50d6e32da02ec7db0f1a07a4316864500ba02f446248cf8636288a101c591040523165c5831b1745230e24e83b1117b3e0c934845a88870e8c221446f995215c456e405d80ba02f4455423b963615cc6b840f393fe0c6c513405d817a191431f805d01e618e49cb81e90c7e017436d80bd047503ce05e88bc811f023c9588eed08023be202ec0f30f1a11bc97a80bd00ba22c245fc01f0965017697a843d003e1764369805d222111be3c680f325ea0edc21e86db003e1f6c0ef846f0f62015e39180568fb702f4a4f47c18ae6326a3decb470aca2c823c6c6390fb5118e3de8adb0ada3302079c46301e61f0405e81e90f19118e07984630f8202f4322863f03d222f65d2831b171903ce0798463017a1b6c31f823a916f15c42b78b2688c71f0423180bd0db630d40f4878d0c8a51d2237c1df25ea014c00f85d90da611bc35684c50ec122d62b88569155d118e3e0846303d21b6c00f8301014602f42b885b488c71b6c00f87c10602028c05e857108c60c5c18d8ac2916715c42b48b5888c7118c56748b18d1a471c34593250c2d22062b893b690eb22dc6ac47dd863628823e0c8750f8222041a687dd063615c458147bd86361ef2440c0bd194e0d3444040f3817a03ca456c0bf25c922ae36d82f281e71b6c07947db817a27e418d87da841f02fc10794948fbb0c6c3ee48a7994e22062b88ada90eb02f436d863905e520962958a568ebb1dac30a450b868a0daa1efc3df0c2d11be00f850b07ba0b4a1ddc1c5043102f61dd846f03d202f43ae42e385c62cc42b18c18896720940664307860e12ca05ec0bd077611bc368942087770eec43a832511012296085830c91071ad45964875910618fc43a43bb803e02f418083ba886f10dc9f38ac6912f176410894cb112d228e2628830913b1dbc346489b86ce385244bc35b0c5d220e43a8645174918ae39184da8c4f12fc31740bd8c56189c05e862b1105189e313863f147118ae315942308dd190632093e8910f16dc2ab44b3896618ba441ca990c5a28f23d9c32f27521eca3f0ca6514b918be0ed81eb006518ae05e862b0c5e11bc2ec86d5003e10f43f04641a77615dca98462f817a18ac23785d90daa18bc0ef82cf003e07bc2dd834d0c8218fc0574641817a1904322832510e91906317834d017a2ad42b88bc48c5f18bc3228641017a3144191862f817a18bc5ba48819b1e266a43fcbb70ae62ab243dc56f155518be19088750c7e2e92315c87b0db618ac5d9862f1b3521ee322863f0c5a2f623f0c61504261f842fd48759736190468c47e18bb20edc3f046618bb217ec029866103e121ce3c085c890674e6c4ea40bd8d1611bc05e86db0146127441981e910db1b6c22488698ae64682419c0bd093a1b6c23780a3106621a44368573175618bc6b6486d955218bc58b48338936128c00f85d910660332434c6450c5a2acc2b98bba90bf128c24d873a90b30db47af48538236137a426ca471f0a3c447fb93b3206120e685986588f3f04ac3cf4109827a042241bcdc3043120d6192896e90671b5410a861490631b5c62b482d86422b12259c3870bf502f623784b3017a07a43aed2cf0c5a14164ef8321144512ce05e83bb877618bc3228a388777266c31689a884b700cc3ad8119875a17ea081c4a10932033205ec46f003e1b5497a85d900a60eec36d846f25ea02f4029801f04b63d648cb8119281d02f605e86db08de4bd402985d90daa028c00f83b1075a14dc62586150e8612cc10985bb0066169c0818df3021e06ec52390651f8e40c4444816b0c8a25ea05ec46f25ea014c2ec801f0a0a02f21ddc43d0c2a084c3f040bd817a10f425c875c817b02f41dd4505803e4bd402983ad0e86176436a8df32996004c282830e904b1dbc2c7446f904a11bc546862d146d209631c862108de28e23d7c7af14cd208e52c851f14d120862b78b2290371dbc8d580cc9023468ca65480fa8a61442294ca810a52295a406ce490ad237d23cac32118c918ee018801d03e915562aa8e2e88f74cac23d87f8855b0ab431d82ad0f2a2eb2405c1d50cb520267bd952f26551fe625d95728fdb1c8c35647e389761ab23f0c7230eb91f7e1b380cc8fb3037c265455b898e132421c815f0ab51cc623887308f771a9c2f184dd0f63048c3d8471985aa4d2438c8f9282af114c0ab845688df1eec2378325134e18e44cd47c986561f62238d54f09b911be238846e8f771f243e08211059e1eec91293330c2d) (ReplayFast.packedGroup 6 0x262a107c7f9087204bc23d4015869600520d3c3a7074a29020aac6cd034d00560f48015059e1b54108830b02aa0d140dac36d24fa083a0aac6d50422489430b93330f8d042e25f84bd0e7d00561a281b5002a05541cf810b27aa0dac1c1805d0db614f417d82f307721b7c88b9103051a20a41e287e706aa0e9c64c439fa9164f5436d82f300ba0ee41cf828d11e61ac44fc91e310521f9c1aa8c992aa6327a1aac05d0ade0e948f88caa851b017435b86df10521e441aa831b118a15bc146435586d6017443a835526d224621cfc36b104a14ac0038a41074a43820dac34503690c9e2928a1a848f12e4888832b023a1d920dac155002a1b6c0da82f3069a042c1cf824727aa24341938ad515be2b441d28aec864f15cc4f74247a7aa01741c1839f0dbe20a43c8831b0fb6091c1468573074a5124583428d916a2fca123cb0d0ae634a20dac6d30972417488883270a5e08041ee80e50f9105561a2815500ba1b6c085836b173e14fc003910282ab0b8400a8155017606fc2494155869a00544958af916020a7c3b78693041e040a085d2250d9a0a343e3401589ea0b3c36a8211061e005402e824702821e7401680270216173c2f781550afe06d4a068a908bdf1b6c3dd85190a7e06d436f88290fce17bc5484247859e1b5412345e3922e32b227ac01501e5099e66385691959074e53d8561150d069e3b587ec82ab0d3448540b9818602e200ac15504ce13d416786d504220c2c187835300ba220c063812b02821a9c2e785e3068a03fc0e9836d10ce032c8f193610a1a20a42bb87e70ab2069c2f880150a8a38e2441c345059e1b54108830b06da030c16644f580ba0d1416786d504220c2c187836d0186032c16680c709ea173c1748867152a29c4ab285f090cf1b6c28c84dd05f50b3616786d504220c3c09e94710e7d05fe6f6856d166d05560aa8267068a1b6c17982cd11e201740bf87a1929a27f2166c52514e228244f989bb14ce29ac166835f048a198c2e981348e7b39742b48e0887b737ec2b48e4e82ff1ac49b09119078905560aa86db05e6099c0bf834507b6017443391e310521f9c39e89f913fa4f3c4f8473d80ba219c8f188290f221e8439e946b0ac65234a85814724b60c6c67247a180ba478c413914b0d620c6c3d0486790ea280c02e86b70dbe20a439e831b1abd1cf63c887e7279e24021edc52b1802209451d89f1140e298412286b706be198c3ff417f8da6417429784b922220cac26d811d040208140bf88470ace219a0bfc17f0ec905561a6826702aa0d1402e86db11a2220435b86df104e452c5978b1d0a822ba41b183db0aee24dc1af91b882ab0d141a6815521e225520aac2670db60bcc0aa873c8f9f35042b0856716b11cf625c805d12aa1cf43e788290fce17bc3e082bf06c6256a3e7d38923c61adc4958c948e7b01741e2887526c21cf22f7c5cf0bc617942f787b12809055625c86d300ba1464a8a852d119a3cec23889f7137e2a145408a8b07360474100866323a2055447e876b07ba05fc2a282450fc61ccc50543378a4a14ac2a68b2d0ace374a133c3371276099c0ca87ce84cf24ec19b8211059e1b3418785fd00ba1b6c09380c7129e14fc1a6802d004e173c3dd861b0be21fac4178267271215b42b4888292770cdc16786cd048f0844187813d28e21cfc00b80bb22e2091a491c56110cd0cde1a2833691ab23542b8856315ad2356651856715a52076355947f12b11cf64918e4a866f255c36683370a9a1cf41a689f50ace25d23e1cadb0ace32fa39ec6cd12ae0cdc2a6805d0bfa0e7c1a6873d0d6e1b7c414831b0e1a174c50e856715fa2b9c25a81c28e7b0c6c58385671a891c3658185671a850e7e29289f30636286a19bc5fd00ba1b6c4a7853f0e7a0cdc47786b70dbe20bc38882670ad2123469a914527b90cde02e83370a8623640b4839f090e1c342b489f08e1b32ccaa98ca4890f329c2b48cc0873f017435b86df105220bc3f388010e22121c46a85d323e24f3c8f4839f128e4f7440e841b0f861c34246914514310cde02e894105c61adc36f88290fce1e4440088d5066e4fc449d4337a79e0cdc4a2473d869a255487884bb1efe3ee4aba8471023a1cf41c482d292b725643e04957869a255a4acc2d10f62034c1694957825a0f3c4aac92b1601253e2968266929b0c6c5124901863624022a4c35726c10cde16692f3048a0cdc2a48d2c928f4f7452d8245128b0c6c66f4941981215a465e493d8636286249dcde31bd924e6704857116d124de5308571132124d6695857115f924c65f5857115711e861e287a0925b3ad46e0492b863625d42b689f692532a042b68986924715b45ad45cb82f6172a48eca570ae2261a48dcc6b0ad2317a48cce0919f634ec9798c16922f38147068c1300b233da48ac2c311f10b1e0ac950a84e709cc16348c9805e10e23dec7bd0ae62322487c56f12f924064628d3a8aff15fc5364821904215a42b88b50904337ac2b68b3489cb240427288209207240c59b856f1649240e2b885731b5922de45b8902921b32742b98ada9217242c59c856d1bdd242e2b4857116a924264c385731491240e6d785731671155658f855491f34c6c11f40fd97aa3cf407e8ff891ab0c6c6a485691a61214e46a89028c8b1acc322457d8d4e214c3ad4095812a15f49b946219212)))) (q (q (ReplayFast.packedGroup 6 0xfc677283f121d124963338e508d0f08c4343491984ae196248bc43528c5243e705857116d52436707857116d9241642988b709ca52bc473490194a615c42b1898285071ae414148f392ca175a215c42b0cb9237e8658558914f186c88c817e8af344647e98a96812b025472185791c4d0e0604a8e5681e333ac07883810af238b23e4c9bf0ac226f232fc52f0f360f1c3e444119eca05b2206d131114e3c5a114ce85045203f2205c43d0e490be607e82f91e811016206865f082210142058ef0918b369496a92e11155130e26188c507e2100c87344c3a1ba3b741fb90d882db17842614097812e3a141f88f430002237c0b68f9089874d9c261803291bf3e841f88fa2881b197c206840707fe3c3a206cef5081a445246dcc01138d234e2298fab011d197e32f88d30802100c78948d39e1a102489b4235a22e369411a8f12919b170c04748c59dbe0fac77148c38952023a45cc7371e0522d65508635152514865378a7d0b0a2a8a119c233173e14821fcc3f919ae3af2442d32d0dcd1da64b787018ae2267a373c6590cb6022c071465fa22e444c2078ef28c9b266c51f831d13d90fe630083f88b5324bc4928905117222143b48926844716a411182291dad16a6760822f20e9154688b8f131b4a100c8009136846b100c3b39136845708d445a822b0b5108d611a82290cbe424c326908c85571b9c15585511b210f0e1e190f28b5316a475f43798e0228ba047c08f06f120363148635101922d67848ecf0c9a3c5a455d2d52571229e1fb9138911f44c488e864d214d082e331820a8a432a242908a6e8f57341c6114417977a105c5e6471d8f562704546871d141d220e031871d8e3a04e2287c5710a1d11f623e83e106c6169238acdfd295e3822228c3a70962114228fc51f0a5614642b787150f66359a430c75b0e86485a34ec8650a4a21822bec3b7023e3dea0eec69d076215f2074c69d0762541c9cf804b0bbe077404f80c101d210fc8ce487f93a615944ec4875967a159c6f345cba7ae48acaa344239e0a476c2114205a2221e6c197950b0b2208143fd85ca90cf2bec2b38d2c90af2c342b88d3a8dbb1f9c40086dd23e11e9e3d38de10ace2cca412d0f1111e159c4a447ab9522018c5464423893a108c9eb4575977215cc557441b8aea1eac20d48238d661ad469e47ed89064ce4214815900651f6e1b986868f8f2fac2b48bec82ff05fc2b4857116a5139e2b884e68f871f0c68e856b1a5d1f0e2b4856f1a411eee7f486fe8f5b2cb459a83cb16211e865f1856917cd0bde61c856918750b9e2b88ae6826f0464392406989765364995405d8f4201a402e813713e214ac4f6413780ba01a428c82e7026e01944f782f7073f15cc4ba42e780ba27ac36d89f9026e0bdc4ba949f05ce00544fd892b0f3604b41cd8a0318d2159c20a832f13e904de02e94c900d1017618d805d073e01a202ec31b00ba527c0f48136875b0eb42928a430aca298a1d6ca2d0aca28ca02ec31b00b90c5e17785730ace2912177c9830aca25f202ec2ef00ba28841d687ad0f3604b41cd8a2b23e21f9418b878f139e0d1446943ad875a01a23d6c069064e28521d6ca1f0a5a2852101c3ad29bd01a60348203297627aa101c06904050afe2ec82be8d2f29742b8898c88df2a9c2b88b9c87a74dc450c42038db60b9c09b417d823e046c3ad4137863a2662034c06913fa1eb4034817d0f761f6c17b813700ba527c00a82030f8e20a441787e70e221f0c237893100c21a5c5704203826e01a417b82030fb505f63d680690f761f6c17b813700ba527c00a87c710521f9c3e1887f114e23541a291f10b22542c1e9839b27b200640be85ee84072b3c2b388db0406321a3e1c79b073647c410287c28fb701a417b892b191215b456747c7a43227ea034c06912991eee223813680d301a43d6c1e9293d1d9660b80611c051ade5fa8d371a6604e466f460b891a19ca034c2f700d2133446f4069927a527c18d86b7026e01743ee834d0ed6070c034879a838715b450f4137826e27f44a68137a93e07a402e949f002a191436f88270fa220bc3fb88290fce070c09b86db0a7a182c45589f1279e32d466684b10ade46dc64e857727ae121a305c64511561d949da89f083870c6c0e143dd8ae2243a0e1d42d026e017436f8829285a527c00a81c3190615c41a6876a8387233c2ea8a19143612c40e187ba826f04dc17bc34d293d04de1ee864500ba1b7c41787f70db60bcc3b5813710ae0bdc6468c8f190a018c2b9856d01e632042b38c89190e127425d8e330c0f1dbc34842f78ed6527c322805d13e627f44fd857300c60f2c2ea89ef01e6181c335892b0ace280c24e834513ea35dc2ca871e85df0d2ca4f4137a93e1b6c179864500ba1b7c41387d1105e1fdc18d88cf144a286c2ea83cb026e182c33582ef05ee28ac3d684ef096a15dc50e86ff26560aec0a28fe90e6e0d2c7ef89b3048a1eee1a28a048ed71b6c9a6476599a23334667806319691d664c393a5144118f624988c2855b0ab431e43858d760e122f7c49d08b501ee03d8300860700bc18141198bba04622dcc4bd28fd0ca6017832880eb19ac03a41378c5a04da27ac8231535124e34e828488f716e43ac40638d7e018a1eec015293d0e7e50c852b14290e0e503851f14110d568768ee907e24382146ca4b0ae6) (ReplayFast.packedGroup 6 0xbcc003836b02c23ebc05281771ed64d342e185bf02e2130c80c8fab0299029605287270d2105860b082f282ef3dac7d7817720891046179836b0376150400388d121be41243ac934d074e15b452a440785d20d141b5834d01e605b402e8087010a02ec45d8895036e3d021fdca9f1536302c55143cd8a320f341194379a9ea1a32155d1a5008e0d141a5834d125e0aac1ff837907db07a40f383b9077e0e242894379868a0d341a58047234a24bc15583ff00ba22ec1b582f306960d1449791a5119e12741f684528557011c155837905d244444584379a34a0d141a5892f00ba0ba4324816c85570ba41a6834506d60d2c023892f00ba469445d84850216137429f868d046e0f7c3b7427b8ebe249432b41a7836e1732079c4df03b2079c4a240b1824618aa023c0b101e6011c1a686e90a6a0de2079c2f301630d141a681e903ce02c407983b9077e0d8c48040f3868a03cc0f4827b034e1ba41a2834d01e607a4058804704f6069c7c081e306d60fc41f5911f05550fc67fa900110e60f9a155c34501e607a413d81a7008e0d341a580b11f02078c1b584070d060d5212ec3fb04ba0fc213dc34506d60d2c079880b03d2079c17280b1045a0d340f181e707d600440f4890123c22412116c07305560ee2058c1e905d203cc02383450162069c29a8fa8834f01741b586648163011c174911101e60d141a581d903ce069ca4c82e503d20d3449e894504f6137405889250822495c0a292e7022208b422b4411800a0dac0a2811102c63bbc2de800707ed069e2ef894709c214d40d340b18cae24642268427085a02c2203c71d151d0fee86c8edd07f6437a1f6c3eb2752464c39b845b0b224a6c2e440f3868a4694079834b29d2017445d836b11e10f1625b81ab265502ce1c487fb016621cc21f41a780ba22320b6c10b09bd03ce1a291a503d203cc17281d91eca079c0b6834d034e1c1c216850f07030e04273425d880e0fb476f41a783c60ee4179836b02c214f417d90de82c3069c42940f3808e3d942f0834506960d3417491110216137c0ec87070ebe473c213842d089a02c476c8658816305844914047868a0dac1a5834d05d207640f481e705ca249c70f80470162469407981e30c360974597873d06c60efc871425d83c62204485870310421b0440683a70bc503ce12e836b0b72177c39185eb07361ab400386af0ee224a40dd80f30fca452c1e2828b2a3a3f0437986f10b62160a1e2d0370f564132079c5f720b6516431a8e7281630d2c0f48047068a0d3405840f19a06091460f4047924e0b940f381e906960d341a2804701e203cc03982ab877e1a8407540f38e06078c405836b07d600448f08b2e81e30d141a581d9124e011c0f381e905d20dac1a68945128e001c07981d101e206ec2d386e30d420f1432b82ab12f6113c7da904b02ea3dc21e2c5a710161a8432b844d148e2522078c42d1dde53fc407404785ca079c0ec834d234a10442f08657085a2cbc2d38737068a07a41798e1f05ca079c0ec82e906d60d342ef87230736113426e86ad0a321abc1e2894901e21f3c0238554929343f487583f522090f161e280471175249e1a68b1d068a0d341a581e912920ba40ec81e72786253427583bd239e1c8c2178926929b017426f85df0d461b8c446494983d20d340f381d905d224f458e8947928a137a49ec3bd239e1d5c4334665917619921ffc05d00690fce87d83ff21ba0fcc86c43ff87da0ffc873492581c6022437348d59c22546c404417782ee05d44c7417782ee1daa405cfab10160e4c32b48cf949a23062b78a5e916b102420790dc8d0718d43118a98898f164434144359536199c551415b82b6131c21a855c8c93007c045808906d6259c45d8648911b02241b58967118224444b6896b11763f8243cd10921de0ff477547ab8c4618d43d58e728e7b18e42b485831ca6249439e46398c7237fc9bc46019bea37ec3338df68bff18042ff907a87d70fac45a90d90802439a1f5d0ed07d643fa215c5e701d703ac21548678bce195a3b2ccd5008d18e670693651c110e0618d88d4812b02541c0460d8c5a18e46fa46098c12501c3b2911507e6443a304c6090c1a444c1fa910c8ecb0ffc1f69122873310d41cc43f79dd243fc1fb90ec8ccb001433243a3919e0e8c6fc47158c72188c4678f6b1b9630940488b628bc71c5487987e50fce1e3c3fe88150bc61adc43c87648e2b1c5470241e383c615c4446450f8a1e37942b38b3a89cf139c433488d911a52e41ab835918e90e8e1d183a71b91233e1d283a71b6110be2dc892b28c610bc9a9448582761212079c0f315422a6c89a8a9281e724f407987dd0636233ca578a2a91e32a7c5088aa1138e3f8455147c9800e0dac0dd85a7148e1f24825909d048a0a2a310c4550c42143447849458d4e25943914263a13e42fc1318f7290df43c443743eb87d6438245ac3f507de437231fc63f116924f64ff89fb13f252bc501471d94ce1c74548463f8c7e18e454849238b5a1722437c92310dd0aa615487f8927701749fd493783a24fea498c5671b7906a63638fa48163001c02e82f3153e271c4c78aa115462a2451488b50cc606a405845418a724a442a0480b87c63eac065880a925f55242f094f90e0d1f7654987dd13f124ae0178916924f001c1b581bb02ca3d044c2856b12f9)) (q (ReplayFast.packedGroup 6 0x1c8c35685cf0b62118c0968b4919fe2c041f681d30c3b0914a3745e3817a00ac2f59217104a178c2e884628be7042c2ef85f30d59183625d87e30c024ebcab94601a1e21f8c7bd85f3a3461d821d5c3ab100e008a2f8c34d09760f3c19e842d2ae60a022cbc14b2045160e2cb831b05ce0d3405e8583104a453c2f1c8910ace252a2c1c31b017a165c0f381d905ce0d3436882cf0b061c8c08e86ad0b9e11ac23185b194ea159c4c3446388c617c22cbc1e706361b4417382cf0db60f3c37a83d7023a0a02231c7eb105e118c36f45838da215e607186ad0592082439143d7a1e20f5a173c34d05cd15566ab8ce317f6354c09c8d548a4f52b4333938b17e113ae7348e711a0a308409c8e6c89a31b7c41487e70af112de36f911910521f9c7e98e3f0ac637f2231c6b30d6a29a2222d0cd0fd90b9e18d82cf08c60b9c36a8211002a0c2c2f083451d9a1962199c42d0cae1a9c3508f0b07d20ccca8942e7868a240423182e70d661ac447b42e78636118c05e86df104e452c22282e708871b5c2c8950b07d247ba173c463063602f436f8829100213ac17388f70886113c2b88b0488871a5c413914b105e1c44221857109a212da173c4eb063602f423186df123a20bc388882910021f9c94e839b05ce23942278571161212b458342e78dbe247441487e7253a0e6c1738697104e452c4178711095a110c49c8571295a12da275c31b017a1b7c48e88290fce13ac272842d0be2173c32b44eb863602f436f88290fce3f4a173c2e7116d118e18d82cf0da2118c261c21127c600542f0861d0f46031a231c901079e118c35a86b3167e15c46eb4463863602f436f8829105e1f9c38884630dea05fc4108b1d0c3651241cd890b095b20ac339446388c6186c19e885288c71bd47e98820887f1acc88c42e785fe1b7c413914b105e1c441738463087e15c4300938b181910fe5af84d115dd0b9e17f86df104e452c41787111052130c2b882e7087e12b449a91c31a6512b6a568e8f08860b94272443f8fce23dc42b88e7182e4a742219145073611fc8cd42e7887e0b9c67d84ad19e9130e17f86df104e452c4178711105212dc26184d1126a470c58244d18a9252b474784e505ca2d82261c8010fce23dc42b88e7157e4a748a28139073611fc8cd8b68896f10fc1738af515e212b6333938a888b242c4108ae9083a52b4459844488eb178484842ab90ea15c41554463960615c4698444f8d6e34d2221c6392716110c5f742e785ce337a221cc0f295a305a21fcabb0ae22fba1c0c47f0db90ccea9a80e086370d141a6804700ba0ccc1c0876b0806159c50e831b13e9100e19e840287030ccc1c0804700ba0cf44834333869a0cca208c7472a910cce20888d883730ccc0dc914288230d344aa86db00ba0d140238411038210b4383864502420d340268f7f0736146400286570dbe173c41487e70be6118a090c4bb024255ca208c34d0f81101e346868b29ea00c40a144038b2a12ec2ac812f10110ffe36783cf08750cf62ca867f0e2e0cf49df43f38ad234021f8cce10ad2337a1f6c9bf0ada25c20dcc241028e06e21f1c4b90cea1ec479d43d781c61f8a1e2c84320ed0ea6700857116c50d56256938a85cb15dc33842b7949e15bc53042ab8ac62d3212fcee921c2100c87f425d8196087a0d8c63f0361078e29e8767118906c64c78aa114520adc4e341ab8952069a0bbc89309b905d646a83d682e3127422d889f0a2105b6800868a82d72af42b38c1a814b05dc1aa404d8f8a05b2023c0a5008e0d2c1a681ab009a0fb4a23404d808e07a40b8804d093a0d2c0d580a502d6097c22b838903ce0efa0b5c49d21ea3c149ec853d0b2e181a026c345069606ac17481e9000e02941b5834d0376150446883ff1f6641249a6817502d63dbc80f804d0ee608b20d5c04705d207a40b880a505560d141a5834d03621ba437188450d1a0ad4934823720da0764003877106d621140dd886f0d421a9436486e10b7206ac2cf81e3263e1ca422b41e386d61a2c226865d05761f24523889913d106ae25b81ab078a3d045238989130e188c88241b1808e05c49ea834505d207a417980a502e20e6c155834d10de042c26e8519000e1f7431085770362155c777841500ba0fea0d8c765282505c6052817103d20ee20b8c047014a1a341a5834d23060ba41a2836b03d213ac95b91cf021653d40f382e50ebe1d84a31815f036205c436488450376001c3e48f4112ed05c605282ab03d213ac95b91cf05ca1d84174817122221b620b8c0a510de4adc8e7834d014a079c3af893b01c6195a052c04703d20ba4155834d068a029437486e30d921a8c26f944707e2078c12e8171093a22f20b8c36b02e109763a08bf70b1d05c60b8852702ef05dc76e83fd21b105de20483ef1dbd05c6870835502c328bc1d48a36814b101c17482ab008e0d141b5834b069a0bcc2088007014a058424e95471f560fca0b0c2f3000e10441b5816124ae05c438a87dc82e3495c1b5910321c23edc7b988db1eb613440488a4082c30bcc003836b04ba3eac23a83e310ce017446740a5868a0d341a5804705560ba4203841105e6029424e814d88b6495c46940a585e6001c1b580a524ae05340b0917702ed05861d1860d0c5a110a0a6c00706d6058487040a585e6001c1b580a5093a551c7d584c2814b) (q (ReplayFast.packedGroup 6 0x8400a8f650602011c058c6d504224d2a010c34502c2080416780b1016a00840ab80290901055e1a686d7059e055c091811d060a0c5e0ec8032860b00c40b842a9a9a20c2a0abc5b9060900861a680b50162058410082a90dae0b3c182815703ce24fc1e3802082af1b5c1678305127e055a182c8110e7d0aa600b8392851b0af428840b5815602c41a680b50a322e7c11dcf05047606da05ac0b1016a4f5405541a7a1ea1b44457817f8ede3e0a05ac0b1040202d40b080bd05d61b6c110853f02fe069c0438017004e021405d90f122e205041df41a78f16076409187050f6105fe1a682cf0da217f425b8107041205c426e81e70e4644a443283cb10ed05c6091811d07d902d605580b102c2080436d80b50a32312c24e80e5066d02d605580b10db614f405a849d04760d340d340e5869a1bd407240b5869a080405e8161016a0bfc45340b584020584167834d0bfa12dc0fe80bd016a20bc3fb88290fce05fc30d882124160c143d683cb0ada3752082c10502e208ee15e858e820b027c073858e816b1b7c90c86b51c3a15a46eb40b182c2080416786db016a041411d86d709720aa4146851909ba545428c80b1256e0f32154c6d70cbd0a361a680bd1b8a36fc9ff892c847708ec05a8519069a1a740ec81e70e46137415483ac847704140b08201016a0d3405e81e70476105414687bd0ff210ba146c2ff22320a3211dc2ff0dbe20a440087e712120a342e986530c9e08ec9dd8a39294633a41228c02847708eca518ced048a3012082c105069a0f4418b41058402058416786d1016a02f425b8209020a08041678161096e082436880b5069a02f430687bd08c6174c2e88a96816b0d3410080b502c202f41b88519163a1ecc05e8b1d06e2147c52943719206214c21f84e4816b0d3405a43378db614645d48bff09ea0e0c6c087cb0f5e17141ab866b048a15dc8ea40b5816a0bfc0b082010db60bec05e89032232214a05ac34d06e20d342fe82010da21b6c05a8337189502d61008161017a13ac05a44b78da2049c8d1879c816b2c7425b86b50d6602d42b18dd6896f12dc3d344eb8dea2c721b8c3cf120108b646285fc82c30d141b880ab040205841ff823e82c305840f381d906e202ac10086db045a25141e0811d09a31374262d3d50a7d0f0618d80ea845b0dc40b0820110161b6c05581e7059e08b429e83c1069a1c0c30488c509421d021e0c49d2336172a0b0c1d903ce13441008371098a058411fc1e703b20b3c36b88f3061e0c2c2f3813d01721cfa0b0c0ab03b2079c1e084c5040202f436d8161047e447c3494161847a0bec29e855102c2445a268c2e90b0513161ff80aa873316dc1cc43c1a3160f043af886687ff08dc34643bf8b4e21321cec6a10cb10ade1b682b6872700ac1df87c481d7038c075803286e302ac10082cf0da2226c85d86f903b2079c34582e70e5a040c1a691cf05d2177c58e4201868a017405580470d16079c0ec90bb07260804391837106aa0ba4367839d09be54d48ab865a86e30ffc21d81430d42219c1c484310cb229e426d83710dfd0806055805d0726011c34581e703b242ec36d84d1069a4c7424e8355094200440dd873f077e0bcc40587410a821b3c262820102c6025c3b544d187260764023843b02861a8443384070cb10e4e174839289871a2c76c8a79017e4b9437f4393808e1bb438483cf0d521a2c0f390bb069a0f6429381450abe154c32d88ad03a9050e0a1843b0d221a84a7a865886ab127424c83550cb21a842d286f886ab29e42d286fe828710ec0a188fa83a71c2429b40ab8156074c28c839309720d52240c02b07ab17ac90b439383a61a7405581d903ce1c8c0e9851906ab0ba426e431b8172259415bc1412a2504160f381050d5a1a7439141058da2468c2f5838d07261344a7040b1823a048c01983c7016102ae18d82cf01561b5426140ab868a0d3408282b7063602f40e98355059e0764055890105570d8c2f592108157146405587b305550d561a28354856f0d141a6831b020a074c36d84eb165e04b436d83831b021ebc5d48bff0c3a15fa103c6d106ce4982082c345069a0adc18d80bd03a6081c1aa82cf03b2079c47985e70a32058c492810509010ade1a6831b017a074c1038355059e07640f388f30bce146419983d501571f8468989b9015614a41519381056d140e281845e820b041441843558db61f2c1c18ba917fe15fc27a94ad0cce0d52155caeb09ce0aac1ab89048a4f07642db89170e7d081e0e9851906361b6c1a684eb040e125624a8b2e89d71b442a683cf1895134628c8239115617f2173c0e30066201c32b41d386360b3c17381d30daa084400a85e10591074e1a282e7063607640e981e709d6149c05e834d0b62134435986b11539178e35684df071a17aa293c2e9069a02f44a3839b04f6155417f86df105220bc41387e70e22452c2fb88c70a4e1c322aac46b299513ae0ec831b05ce0d340e980bd059e178c30686af0dbe20a4417882710021c448a584d109d61554293ca8d0a4e2a42217cf7b09760ef48e7842e8bc70b9c25d90f103ce07640e9831b069a0b3c49587b10b0610b4785865707d21a84186c30f061a08341b64583927a251a26bc39b25390fb61d585eb00661ab426b87c483a70d1418d86d105ce0d3405e82cf0b0607640f3860d0bc6) (ReplayFast.packedGroup 6 0x3f1401140eb930e2a340cf8a6680eb011c9418023868a008a030c74508ad01365b5856d1cbd012655e856d1839008e1a6802300ea01241a5801503d2079c08280348047008c026806101d6048c08e8075008e1b5c0f4834b059e05c41d58029062d03ae0308123023a01d40268023008e1b5c02482cf002a15e40ab90f512a215844a94061809a12e401180470dae0b3c00a816122224bdc03081d9047e15540b181bb0ec208dc04280b9112a24840fb8484809b0ba40118047009a01241ff807503b207a42dc85eb059e1e7435184d0809b008c023834b00ea013408e812303b20f02026c1d903ce251426e8075098a01260118047059e005403a8049009a03ac0ec81e90556143a075c0490046011c167804d0dae005403a81e903b2183424094130a5e0f8a030c1e906e101361748049069600540f482010092008c1a594e903d200541188075009a0e6c00290b9185203c419c83ad0fca1f9c8a5881506221bc42bb839d078610542a282bb1c8239146a3806118350126011804905d2011c16780f303b2079c479846b1249012603a8023002a03ac18d80490a1d03ae0118047069601d4199816b0046011c0f381d900ea0d2c4a280eb1e160ddc1f486a105b503ae011804703b201d40f3834b009a09ec01381e92932251426e82cf002a14fc1bb86a104720e0c1068745000a058c3c18179086a1032011c34b004501ce85d881a80470ba408582cf040e1b4403a80eb03d207640f3811100e604ec408802300560f541c9413ba176040c34541118dda0d8c30085eb072616ea039c10b03ce076407581e90da20b3c03a8163039a044409d853700e617f4083860900224e7c403845882770c3403a41118da20b3c00a85fd020e04441de8085128622544b0813b033d04460d3807482170054085812d006a0ba408586cf07a2058c03a812d037607a425c80151e76044419b82d102962072088c6cf21761aa4088823b89f21be20e6c3550d15042e00a810b08a9052e0e683b8821703ac03a810b0a7a08ea085c0eb00ea127487a810b1aee1e0444e410b80ea042c091823b09b217bca0b858f013d042e87a81d9021503ae1a5814a8047175c01980eb275e0e34011420184d2119c1d482a90ae22d745b58abd040221ac5b342a9982a37e47058e070546187c132426995e615c467c416b802a143a0a5c015078e0aa436882cf00ea00540ec81e903ce052c287833306c617ac43e85ba829707a40ec82a90da20b3c03a814b0be218320a5c01503d20aa416786d100ea058c2fe8005020e052c0bc816b07360ba4026417996d63434722858b0b2d05ae2fb87ef0eee1ea4236816b077e09a470a835306f605e44c7414b9a062d747338e3b1c42052c1e5902285530aa400a83c7825a0f44a0942a9802a0aa401a82a900ea07641e3836321e21ec414043c7802a504a154c015078e14f4154850e878f01d40ec83c7079a0d8c2ca84bb0f620aec26f844d0e3e35da1e3c1d900ea0f34174810b821620741e343cd8176030c3a08914878f16e40a281630b3d0efe151816a861b14f421142a98b2a117a03ac34d00e908e611c82a922e101d61a2807485b7011c167830c82af12ec878892b023a1cfa03ac157008e3f1403a4161808e0b3c90884c103b207a40798811275e518a079c0472192079c36b82cf047e19f4106813d10b101d600a80d505b6055c02382cf002a03cc08e812303d20efc0b086af078e07f43fc841500e90f1e3fc84150e960d4c1fd407580ea0f1c1eb8b630c462c6203ac3cd00ea0f5e2b98a4c80eb2d8c03a8b66879b37442b98b6c878f37242b98b5c877f43c429340f385b612ec07984df03d205d21dec2cf03b207a40f385f285b7055c0238fc505b50e8e3118f46873b39f46ae83571a150e661d1868487071ed4007431b8246011c08e831b01c60d2c0ec837786ee246405f94f729290dde104820d123103ce0f481d903ce24f40794371859e0cde0ec85e282af0cdc58e833702ae005449b4337825a055a078c0f11cd50b9e1cc803282c3083c40387f882af4a0c00a93fb02ae0b9c0b083710b8e14f42ca812f2655055e941801527f60b9c0b083710b8e07a40ab853c85f31b440f042e785ce4a0c00a93fa85cf4a0c00a93f50ef60b6e00a949c83a70f2c447416182c20d2c354416185d20b9c0b081d903ce074c8b686c50a7219fc7c685ba83a70584173834b2786076400a82f90706074c1ec84c30cb606ec62582db0e6a263a17cc01505ce07a41ce42e782c200540f482e7023a048c1eb86c508064fea173c1e902c212ec4958f7b03ce0ef20b0c2e902c21b441a5843a82c30d2c94182e7066e4f0c0f481d9002a05840b181cd028a044405d80c3003e3a8c44a88ff12420b0c0db82f906ed0b9e00a93f48223079c0ec810b02220b9a1dcd0e51d4622544888f3711fd0eb62fa905b0ba239d21cec53d073907360e686fa873b00142fe83b905f60e8c88b43838e120dc429e85c686e316543c0855b0e26155c464815e866f153c21d840707390c1646684e0860316fc37c420196c6187c5ae41579ef616540ab41fb8c3e2a6a0b0c6a30d42007426f91cf256e1d5c32b415791aa0aea08bc1fb0df5008608b85992479007600e86a1004219647f186fe816b1eec2ac401586960052055c4310cad00560f480148043533c32b40158156))))) (q (q (q (ReplayFast.packedGroup 6 0x1b44038804100f6027c050808f014f1a9c07540a180e201ec03080a700c2055c03886a700f619640748b2e813f01840dd801500f6010403886a702ae0284625809f17a6419c3ac8b2f00760a2c2e984630069027e030807b00e2027c053ce1f01f1027e038807b03de01840508c4b003a01040ab86d1014e043c063809f05ba1be2063c015003a0b040dd873505c200f405e898e814f029c09b40a1803a018400a82c100f6010403881570da20b3c17084bb097e13840b283b1248608cc15681070bfa00f4904880480c301ec02080710d4e055c00e86f508be166c05086590ef20e540308071008201ec00e86f508be166c0ab86a7014219643bc8395018e1b4400a80eb89c20ecc9748614818f03a4030c061014f009c01584ca80c31d14030872f0b99028600e86f500e2005405080c7011d028600e86d1008201ec22f859b059e515c03886f502c6005416084e1018e0ecc2fe8077100a02848ab85c11c2a06c41b380610d3a03aa03dc34b00f6029c58e8071003a005437a808e814f0074038807b00821a9c36882cf002a1e74974805309c101ee03d8b1d00e207bc05384bb097e059425e807b03760104392823301d71cd4423407b80f6007437a890080f702bc03d8195008201c425e84bf0e4a02ec0d540af803a01c435386d1059e005444d80ae807b43547e490b7206600f47c340af87761e72047c63b0fb1010629f834b015e01c407581270a7a00540ca801d0ef21a9c36882cf09aa0bf402085fd0c2a023c97480170e89049e00a80eb01be18ec038801d024e1bd42654127a786007400a80eb01be057c3688071015e065416784bb09aa0bf402085fd060a025c17740eb82ae53ac0b08071015e065403d815729d6007437a853d002a12f426a84bf08160f8417e80bb118616a2057c53f0696049c00e86d1059e005406f80af0a0e2064a7040af81d6049c00a80df0c76007403880af099503ae0a4801d024e005406f815f0c761b4403882cf27861bd426584d5020e0bf42fe8305012e25bc4c4897701d625c44bc829d1315052603886a702ae1962093c071018f007436886a7018e077c35382cf002a1e7414c8218815f1b4426a87c50bfa106446980838b7a1d141b386fc80e30d2c00e8083015e01c41678cf1002a07d4029812680e302bc041801d0da200548be834b0c7607d4022805300e1049e1678cf1002a07d402280df024e05ac0a482f882d70b3c3688287045902be29e8083003a1b4426f801522fa014c9364083815e007416786d10d5a020c26e8df30bf205ac08388c50e0502be041801d059e1b443568df309ba007437a86d1059e17e40b58107118a02ba0b5c01505f90586074853c8107007416786d10d5a17e4041415786960d1400e86d1059e1d1c0ab86a70f39055e36895351c2901c62fe88c500e210142fe401d868a00720aad4bf029752eca264021854e3584153802082870e6488b40a9a2fa02a209dc04b04e500761a6801c8047011475c401d803a005409d9154803b005400e802282770da414b95490045048636081ff0c4a49349a0402185422ff200ec1210042007409d81c1282504ee090802127f5048600e83d112aa0086010801d8696007203ac5010ae624c200ec015297e017403a801c808f235c2ba401d8696011c354801c822308a44c740e99ef203a200ec2e90039042e5de8573156d04162b58dce81e71ce434540f1a75a10e2073cbcf0ada2ada05acbc70ae22ada055c6432961021606f8884803b0054042801d015602d401180df01ce10b4a3186a70cad039e1408b1c816b005405a833d004502d600a80b5120e52fa05ad47b1ef502ae00a8085003a02ac02b8b1d004602ce2168f02815700540118015010a007407c8595016a53aa042c0870052005c04280bb043606dc8fe884b0452211a00ec01d0155015e0ef81ef00ad02ae4aa9412803b0054011801d002a18ec2ee842b01563c0c8cf8748803b0074023c01500470174a5f401d802a008c00e85db0bd207d402280530096011c2f78142808f00545e9853d05f608d4179401d8046005402380b303ea037c02280530096132c356801d08b6078c17940b3802a008c0f78f030e9254948ab853d00ee20143264047838e1962011c01500461a9c35085db0bd2137c06f876080470054011804703ea037c02280530096059426f84e10d46041c1798301012e16d2023c1ef0e4a1c8c356814502c60b7a011c01b005a071c3734015868a008c8d280470166005443e82cd0045011e02380b3079e011c0598015025a0412059c023234a008c05980e701e2011c10882cf27c6050409584c911bd03c61a6801501e60d3407380b30502039c87881e901660474091812101e20b4c1b1819a820b0d34a0940f3816600d2073c34d002a504c059c0e70166008c07986d5059e084418593e306a600543ce812b0d4e173c2f0834d2a1e15742ac927d082a15dc346890d153e107c331890e81cf02cc00a834d0a1d02ce07982cf004608449f186d506160d341f480b30976543ca7094d124fa00648b882b8816703cc1a680230daa0b3c108830b27c607a41a5879d29c2483435385e50bc2009c00c84df0f2e02cc073927d04720ae2073c21127c6081c0ca873b00c2039c92b82b881e70d3401180470d9a153400a848e81e3008c0ec815480eb10441ae402380ea) (ReplayFast.packedGroup 6 0x503c2f69445041a273416a811302ae01ac9678f470a0a1b5410893e301fe5382089c2d5097638cc05e82051dde3c2c1a0803f06ea0dcc0ae874b0b7a07b4112407b822620cc0a7807b013e1b6c2b78563089228747be8157025a511436d86b1276a510a089c14f00f6027c36d852f065644443cd811302360e6c0d38a1d037a159422441bd82c213c40ab8349139e28141658786834f4444195852f02ca0cbc19484f0829f01ec04f81bd1066158c50e86f51066158c50e86db0ade11245d480bd288a09dc11d8829050e0d2440086db175208fc4d980bd186e069c0ab829d0ba609141cd8653029e1054aa3859c834f1f9c05e842d0e0e069a143c4d3053906f636d81cd00f6273c05e81bd143620a49a241bd8fce1b6ca0780bd03663f4c35186ab097e141410894e083671f9c0de93fd0bed01ee04f823f017a0c844d881b3106601ec19086db0ade158c22489d91efa3b54197815708f210541229191288501ee41983210db601ec2b78563089227641458321017a0a84106c357040a0a1c0ab41b3847e0c844d8809f017a1b6c0d99111025a1e6c08d9445073608340ab816523e227643f2834922961e3c23c83350a8e3a3a106c32b0a5e13c40188161098e21fa0d9c6db039a0c844eb86b5013e02f436d86df1052209c3f3914b036608341539445055244640ab42a9869208fc05e833b036e141424f84d723790a9e19089d913ae1edc150420d817a1b6c106828b8dea5112106c6db041a055c1a48479050f152410cd3d50b39083636d877f040a0d5c23c41b38db61124a21832113ae1ad405e83a50539027eab7809f0db6500a04fd56f051606cc11f809f0dae55bc2f685610f4a28720adc4b9123e3c2c0ad815909e107063f381bd0bee044c1cd92f91e75027eab7832108ba55bc14581b32ade1b6c04f81478ad6112204fc4c1047e0c844d880bd0db6247c04f81470692120c0e0844508f210540ab82af0ba6091428293590ca5051e19089b10db651141a491e308f220a41ab87910a1a08142bb81572656051c19a41b3aade1b6ca01956f051655bc10681b30ac22872106d56f064211740d9c6db2ade06cc2b58449281e1b4410484bb123e14fc10641b3aade0a2cab786db288a02f4143823b1052209c8a581b32ade1b6c2b5856108922874ab780bd0db612ec140891f0226046c0de86db288a503c620837f054e086462442a78daa08443ae41b38642275c0d982a18692273211ad441046909ce637856918c509be00a846f017a1b7c41487e709ce09bc2b88af70bed09be05e86df10521f9c00a85ed268251a42fb8d3304e60e6c2f091e104de00ea0d3c1a705420e9c2fb41f782b607da150d45902910a7636f88290fce17da14bcd350ad2353213bc6b11a7d08fe1a5823e84d313bc0fe9478847f111c11f41d784220d6c3a1826903ad092e232836c847f0d3c05e92cf01d61b6ca078297042221b411f824904ee511435891190496055a13bc1950ef21a6c13b8745056248e415c92991aed0a5e96780eb0a0a174405e8462847f1b6ca07834f047d0a2e2b48832850f55bc5be8523201503a60748321064a2dea041c6d1010509ee16780270172078213ad0af0d2109ce69a8325178509a609e93e282fb05f442f424b8daa11d211fc0150db646842b6956e84775284633423996020c84564408186da020211bc41d064210da104c02d05ae0824a70418b8316115c04584270c0d056e0ad842a846b34b42b08d2e845b12ec48f8f0b02b20866071908a841f4dac62d8c5c841b05843a6420b8cc63f0410583811075081e25d85a11b190816172850c840343b4302908083ff1274216845704ea1a4201fc4bb007e466a0fbc42d049507a6216851283cf4adca8241e3859e48442f083450885076650b8325133907360759442836f1b4437c8e150b361f7a0d8c83512f106ae00a8034834f3f4c68b407180e244420cfc6d1042211d20cdc6d12176226c15986f882fb0a5c32c41798ace268a0bac3dd091225fa0b8c39f13dd05ae8a5937c8243174409041658a5e08120b1c02f1145058625e8674807b00f493a40a78daa0a1a047c4bb011e05d4053415f8cce446a0abc9e1064228920a4d38518bd049e3ab8886824715bc224410f875e0edc878874306061d6c3f141078b2610cc15d40f98ae61122075c525064e0c844eb40e997460c8c62340e5905a2be2063c6b50d661e5441140af8d4e05f426f40ad89720ebc41883b7075e2182053c08f1ef50286888832b097214bc05688310249027ea1b89da811f02b4107407ba94e0c843e640618db6007400a94dd145501064d383251441008601085a2803b0d3400e403590f60c94472401d869600d41e7801d165e04b401a401d808200d400e86d1059e005415f84b9007a048c0304041803a005402088191c290106174804080e30b3c90b85e90f610106020803500e20f3c24a4071803a00d436882cf04760c3a020c34b006a12e400e82cf242e00540e5804103ea0186069947c808300d425c801d059e485c2fc84de806b0ba401a403d802a4a9a01ac345069601ec02080710d4e055c00e80350cb20394057922508fa00da01ac07b008201c40ab801d0da2005417082c100c2027c05080a7011e1324063815f189600f405e8034818f005400e86d100e21a9c05082cf00961ee2047c015003a)) (q (ReplayFast.packedGroup 6 0x14047806b002a01cc54d8a6f001e297ca22803f153e510c35f862324163f3c7a3403f80d6003c52f846100d600140078a5f007e024e2f680150ade15c422491a103fe070a039c06b007e003c52f800508c202c410886d527aa1854940812b072d00fe035800f14be001401f8073011f1bd4230407380d6005455081d7288a2a6c52f8a6f28860e9c02f403f80d62a8400780050daa084401f8a9f00d6005452f8a6f28864c243f28563229629f437a94450d763f041a981f6807f01ac00a800f14be15bc2b1844909f629f2007c005002a01ac2f6800f222200fc54f816514fa01cc0478093038250241a4819c81270054096944500d62a6c335879b0736510c05086230d1e23f48e58449048a105424e809d138d023e88884b90dae084407f835b009d01ce0358015001e001401f816514fa2a7c09694450f360e6c19591110a5e2a840398a9b03ae19b48e887e50a8a05aa039c06b002a2a8433185d3097203fca21812523ba1124157823a807f0014007832b222214bc058816309e20ca4433400f80e6003c1b28e14801f01cc0358015000a5114047800f007e005454f8a9b14de024c53e85670419024e33586bb002a06842bb86ef107a1fd41d19442807f00542f683492342159c2b98a7d0892127401f400f80e6023c0358a6f02ee01ac550800f1535023e00a82d50bda1b5410893e504120b2490686a709be0d1ca82407b8cc61bc431a815080e701ac00a8a6f000a023c368820901322a6c0398107113622bc06686f514fa159c2b291a1089201ec0494107953e2a6c0e08aa10dea29f42b391a1069e510c44189c680e71b4403581b7017e03040c28aa10336041c039843a830b06dc06080bf002a01ac37a8a7d0ace159425a91a1089208ec3a28519237a1db4a21839b0aee19b43e991b6813301ac0cf86f5032a1de4066801514fa159c2b291a108921d1404c9238811f01ac00a8a6f000a51140da8a9b030a2a7c3358177011e29f42c2856527d2112441d849d2886188c36e408f802a2a7c33585d10d7607042f684bb0316271c1a79443011e188c7a3849d0399062e12286510ffe200c1ab8c4d05961e120bbc06b002a2a7c54d944514de2a840fd806b002a075c5508a9b0cd629bc00284bb02ee1124719944307ce09fa0bbc66b0ba205da0c2c5d1002a511435d806b0382003c550810714fa16142b38565096a4684224849d0316510c2e683cb0a320e1434f87d5059621042c68c4c820f005425d810703ce127421681ff030a0d420f3c4bb002a17b4224857309c61dbca2183a50a12104c28c81e709b5003e00a944500d6003c0fdca7d0b0a085c1e59442801f0054a2286670ba207ec007844883f712eca228eef288615dc1e58216836b084436a81b503ef31cca1c4177802a003e8ee9442800b01ac0a7800500d600540fd4005800a01ac0bb800f1535070623c8ce682b706342ef400f80d62a242b08a7d03ee0f3c00a806b151215ac22481f72886188c2b691a10ac229f425d891f288a1ae40ad8a9f0cd6081c62681c10fe620ec11386f127d207f41a98577001e155c214874e840f19ac35c847906ae41dc3ff883b048a019c3c8834f07422fa20adc44702b507de03580151512158453e84bb0ada46842b584490502046c0fb86d11136081c1048103031a03340c287d708b507de00a944500d62a242b08a7d097615b48d0856b0892510c29f8c4f0c4608ec1cd8209253a1a843f2908b22961ff43208a9e800b01ac00a81fb000a00540fb944283f7089454441d783f62a82002c06b002a2a840bb8a890bda510c11980050a7e123489b84a503ae1b441049403047705843a683b3023e13820ebd44529fe44ec67584bb1dde09aa0bbc06b029e05dc2f6806b151212e436a80150ad615b422491a1123e075c01e42258ada08361a491a083ef01ac550863500d62a245088a2908aa15ac2b08a4d14fa0d3c4e3815b0546099454f417782ee01ac0a741778a7e191c36a8209042205dc0fb84db01fe538401983871d410816636856918c1053e544856914bd03fe16c80ff029d07de00c84710d5653820f6c7e50fce452c40a81aa839b1b743f941c3893a07da0ded01d271506ce0d9860a8023012c00841ab8cce06aa0d9c7f100c506ae3ed935e834f0e2432b41799b6e0f2c6e540d381a600f2035c23f00d605e42f68017005207d20bcc06b0db60054124414f84224f8a08ecbc917a101ae0bc806b002a053c0d881b303562374888811d034e11a20d5c0150362018435886db037a06ac5d4826e837b286c00a82cf037a149450a41bd93321ac405e91e328d220a451285670fce28740de84bb0daa16ca0bcc06b002a053c0d881b3064a070c3808015222204740d381788387005419281b10e020c9400a89a1038614944cd41c3847e005419281b100c202f42f691e31052159c3f389a304a23f4c36a89a8837b26649a08a22836701ac00a814f0362070c192856d1349053e1a6806a813f1b441b2871880f7128c880406b813e01ec03581138db64684a0785730ae21124419852f065644440508161024a1d0c68f406b80d61b6c03d91a1013e02f42b885671066287437a81cd04ee12ec36f88290366273a035c3210db601ec8d0809f0ace276437a81cd0642275c35a80bd0dbe20bc3fb86db00f646842b888330ace27642b98449013e) (q (ReplayFast.packedGroup 6 0x35747a3804d0fe6161c2c28801083646b2034ca9b154218a499b94452342159c2b98a7d089202cc6ae8f47009a1fcc2bb880128a20aea000c09127860002017c227286a00bc97e9150807f1b7c4178711095900be09c943504860d82007c00f1f8a510a007c02f2ade003a017cfc5281e00bc7e2803f113601a4196876f019a1a4c250814680d301f4017800f03b6043c3688fc50ad215844198069015d00be0c280d500fa00fc7e280a3001e00bc07281db05aa01ac2ee81eb01d204f42328099047100be06a807d007e3f14051800f005e0394074c1db03d6096a06ac00f0a5a02f47e280d5023e016c17f86df105e209c3fb914b0fa22e045bb80e924be0f2c2c0835304d2061a08fc00501aa003c45483250646311206ac03f001e3f1403e80a3046e3f1401f807d001e028c0a180e480fb00141c7800e807f00fc2ce800e80935264229400f801e012202dc6d528421982007c05b001d013635d93e9107e3d1a007c185001e3f140a880d5029d003e01f8fc5000a003c5ef8bd70146039a007c0051f8a00fc08f85690ada003c7e280051526028c8d0400f9cde01340078e0b0afa0ec40a181dd1ef61d3c214807d030249ca08fc60f2822028c726406983b607ac21e814300d1043e36886fb29d60d9453c40d5879e1b447e2812503d6050c063843d03b601a603482890066043c32a40c789761b442ed917d0fc60ed445c82d90e86069c1734099853e206a02dcfc50442503a01fc05b007e55ba02dc03f00933f14544403f9f8a503c2468fc50ac215b42b4856b007e14b402d8049013220cc7e284491eee468408f81db088a02be50e832113b1026604c8b831b4e508c0a4409988920ec48d080af0bf5016e2b58fc50892026401f8fc50286508c11b852d017a15a4246867b018e052436f8829105e2004388868900b603541a480b3182250ac2274099807e0126002838e807f3f14002856d007e2a4c2b5844902a2053c7bb91a10236047c0c6807d10c100fe09294230ad215ac7e28125009205e40a1803f013205dc6db41799bba381c70081778c5206ca0a1c53f01bd01262b48fc5024a01243148749007e0ec470040498ad63f1409288b9091a19ec02484a502f2448a024c5610ada15ac0a185db0ad212340249145102a1dd40a8803b048244fa0a8c56114f901260248be5045a30520a1cb0b1a9e351c1168d26824b3f140028a9281c71b542ec8211060e186206fc1610c4e557a06ac23505460b8a054c28f293217ea053c66725c502160bb899e805f0064017813d0496112a03ac56d01fd01ae2fd80530bad0116002892880472eb404b8ab080271b2c1db84d5075e1c2a002c5ed000a062c0098029002e49b2009c18b069a062c1a5801300461b540cf818b059e3f14002806b0bda01141a2947100ea02a40258053010a13042c8950b07d2029c28b40a98daa0b3c489803d00e24f8a03ac18b059e01ac7e285e12422143a022c2cf048d004e0c5834d03160d2c7e2806b0316007401186d5059e00142f68045068a297c06f863b29c2004c10a92e900960adc03a845b0ece184a042ca5f273e01d62b78a4c808b3f140358005008a008c36a818b059e17b406f863b04a2538400992e900964e7c03a404583160b3c01186d50bc21e7410a821306960d1412b95488047062c1a680050316067c02286d7059e17b4011834b0c7602a4038829b10323d7a038c6a7059e13fc281402383160b3c0cf80450dae17b40028fc5003a0d2c011834501be01c400d8837061601dea79868c80e3244c071830f061605f4092402380d600147e2818b033e01142f680770dae0b3c31d80df00e2008c0e580e30ec2012c28791e101a901de0028fc500d62adc0c5819f008a078c0cd404583160d3402282e9031501160cf818b059e3f1400e800500d617b41a2834b01be06d40228a9f21e61f9c40a8077010a035424e8275024b0a4c3a54085836e006c3a893d528f501de55080210d0d011603580051f8a062c1a585ed033e00740a88045024a1a84011808503ea012c02985ef0a7a0bec0a14023858202140fa8839004501160c582cf000a17b41a580df068a3f1400e8045036e006c0e280771d7253cc3a541b781be07d402984df0d4620dca70404585820114042c01b010901160fa8053008a137c75c86a7107105465d38be1156e2f6c0a8856717be2f342b981e9177906d62f682ac833f062c1a68fc500d61152069c4b901a651f20cec23121ad066e2b38bcc832b2f3c2b48bc6831700140c2cfc5281d05fe1a5812482ef275418f8a1882d705ac5e08563179505ae2b08569177d03fe07f896e82c734cc2b48d4a82a307b47e94125859e037ca70881903c104164d28a1f063e276a07fc979063e25ca002c015000a02c67e28248814315c431c409f8e36027a04ec2d91195026672d856b1b99024e0608427092e1442039c535236900fe72a856b1b95003e0828e5e800b3f14002803f025a00fc0358015001e297c002944501262a7c0398a9b0cd6118419784152886188c1d391ca80e701ac0498005001e297c01f807304220d6c1ef8461065e05fc21c409380d6003c52f846100d600140078a5f007e024c039c015288a01ac5508073153e198c0358015153e2a8423085d3065e105432788030fd24c24a21407380d600542308f7d024500fe035800f14be) (ReplayFast.packedGroup 6 0x8048a6406591323ae44ca40618d5a45f4086875e809f013c37f868b00af11ec346404fa72236e437f404580020552020c00111c1008e01183ef08123aca01fc1c703f200549964035995e15a46644033a97e0054470402f951627dc1ac8a1e8057097c45a8ee308023b72011d04f07fa3ac2010c40f07ea3b7a00fc07901de5152007c9af0b022682006c0bf212d002e1f383e501823a22002c0c500564c4c00f808b0112259c4b0894303a624ca000c00b069a000405d800500160d2c00a94fd001a003c00e80b9059e1b5413d82bf0bb237cc1a2802f09fe217403881bf11a20e2a007d3d1001b0b3c00a8001018a030c05d8027245a1d2c05c8fc50039002e0588000800b00040028870800300340058001016e00040028015004200fa006c0010016003c006402180161b5c371400f859e00540ef81ef0066175a006c00b0dae000400a8005001a00fc37280210696002c36b8001059e0c3c279800f002a18ec0274021800200341a58001002a519a006c00b0dae00041678015000a0d341a2834b007e034c31d8f810dca06ec17e936f001a0c3c1f484f309fa00f402580230452261a006c005000200541678a3705fa0d34005803f1f0206ec36b86e5068a244c40c804b1ebe0fa427e8097130d002e00586d500021b8c00e80210016000416785d90daa1e7410a86e30d5a07bc0ef8723068a0d3401a813706da003201cc42120c241a43409040804300140008015007e4f44005c001069a002c1748000801700e4000800b03de077c7e280450f12008402080358002005401a8a4d0ae6263a020d3d701e63c12010c34b002a0b041a282fb05fa008405e806123c60104413914b135226ac4cb94ad1331008617d82c100422a8486a80ab016901167e2853d0072000400581ef03be0d147e2801d069600542ef95070bf20ec4a4c8057106e011409580770611011600a8345008a20dc9e182fd00ca4cac2df81111359019641b93c300ca53a4078868b0b8601f41158a9e80cb222c136865880af0bf416080571d720eec41c80bf019612a40228021010628fa02bc10b008b06c42b981d8807300040058fc500ae312c29d82cf0376077c1a2801d0696005417e8045106e0194111926929e61d2c18481310f3e06c401c8b6d15e60d5c585404585fa0b0405480650082088ca588045077501960dd888901ce02f48334041a1aa08bc789400b80020054002800b007f0104549400b802a1b2c0bf40018016503c000834f007e01cc005807f01fd00fe000834f007d011605f80cb095618244508804807f002c03a810480671a9c2ee803280732d5c59d8b6d09da2d0a019c6d70e860424019402f85320202007c6d70139002e00581e50001003645286ac801700041a7800500160f24039891c801700041a7800103ca0112000c00f001604b4007800100161b6c00684490aca1bd4057400d80021b6ca21800f000a0e3c005940f2846003441986f50135002e00086db000a0e3c01c80a30002167400086db281e00141c7803f112e14140058449288a199c358800f28860bd429580651065002e00086db288a02f404791e3104e452c41787110fee20a4400800f000a0e3c01f800b10660214a07822105d606ac9c3937d034600bc0ab8f7d013500fe01c80010db600141c780a300021b6c0488449288a02f401f91e3105e1c442ce92cf000a0e3c36d940f017a057ca118504812300e40008005071e1b6c05180010db600141c7803f281e024441994230132026e2b180ae813300042ce8005071e1b6ca2280bd23c6209c8a5882f0e2200e4a07850526fa4ef42bb847f28e6080c3174091800200141c782850073000436d91a1007203e201fc0eb259d00e6000800f0432023c0008005071e003c36d91a1288a1ac4a0780bd0226159c2b880af10660ec412c84bb007238cc0ab83e126c200fc1a982530a09023e0008005071e1b6ca07851901be20cc2959442810b26cc19089b0810708c40ce90c707ea434a000c001030901fe2b8808480fb2dbc55b8bdb17ba01f420b857b01f901f655b80911779016e07d89b4800304940008897001e04947e2800100b6112446080658a5e02b43cd405b8016297c2b891a10ac629f419782c7085218ba005c52f00c90006007805b00021b44457889b09650006092805b0016003c7e280a327aa000202dc12501c6016a035cff32a4a0f941c8855680d3498c9be405b801e3f14005806900b5000622489c7234204a408a800080d3023c52f405b9f8a002ca228a6f1542297c54d8667288614f417d83cb024644ac024d52520020122005c125001e01cc005805b0c7a02a45379443153611241e58069014621a2034c9c703b61b44457810f1136027c08b8a9f117e070412290a6801b1b4410480690019002e092942300161b440078073024a29bc104806b069201a408380c7293901ae00780732886468400680f880d3037c1d8808308b6026c0ad400d81be0ec4041814c8017003c0398a6f2886511455089c715364cdc333862900164e2c0de881710260d4c1ab87f52296070403f937d03fa15dc290800d067e4caa005c00f00e62a6c0929443154218a4a22866714de4cdc034806b1a4e1594245815f14fa029c14188170aee0d4c3fa947300fe0504005406b82d218a403984cd0b5e11041d881eb0ea2046c317837d263a)))) (q (q (ReplayFast.packedGroup 6 0x10431480d900e501060008084804702fc3a08001028a01540118a2313be27ec18c80151351008e74e827902d216bc3188041008a0f2c02190551dfa3fbc0c980230cde44ba02ac077002a275a022c9e7002a26ba021c63104f216242c380231d6647cc06e8ed305220fe2011c05500ea008caa08f5680830d3442740359d3a00e494180010086011418c83130082005403b89af1352212401a40459d3a215450189f3006a27ea021ce9d1456286c42d80351445010674e89d713ce277c4278035879606648969057032e161c03a40278002015a00cc0390dc61ba400580130b861b1c422834d069e006407a82c327aa00d409d818f208e009c06640358072002c00986e30d8e0d3400c80f50c21006e00080868033000402280ef22e201e400d821f2929002e00c800b0936032c06080390dc61b1c01a82c5069a011201ac00b00721b8c36380010032126c06080cb259623e200cc00b08ee11cc060925d22e24614973801900721ba401a86e3031e1a8c1a4855702cd002e1a4800a80575264015400b808200e437186c71f024a0c06080cb069a0184022800b262e010a022c001263623e476140438002020a020c0c101961a2c9654039808a0102009d283000201641a480130dc61ba4422807d1f020f9c0009283000e0084016c16f1336285400a877c80430fdc01090e707fa3b8a009c6e30dd2211403e8f8102d216bc9418001028a016c90f918524b2172405f80cf01da522400a869306de150c1a48043005a03dc0ac821f032200040398039035a1d543a9921323f6054c009405b9f02000492e86e30dd2211403e83e725060d241b580650e420d341a785c9262e063c05f80ed29121a4c2a9845700c20754039800700b6098c314808793be02164fd8313144501967c080010dc61ba4422807d07ce4a0c1a6806501070dac00383ea80e701cc4ff40818102274431a80828103000404289730ada276c3258085092225cc2b389d9139e05944eb89cb00ba1b0c4f2824f13ce0d640404085869e0d244e789b1139a19e440088152716020e01d89e2810302044ed820b0de2278c41d849d0db902062b68973069e0d244e789b1139a09141ab808480774f54020800113961b8c36289e70d92275c4e789db283e15b441d89730f220d241a789cd1362450c979824113c200ec22e407f843a3ae2033c56f13a501661a4836a80af50bc02b405180a2021c0bd81010e6604ba01ac5c30a821b8c35184de801301fc1a6807f010200d41a4800905d6017403383f1052e353c94186e311d61b1c044805902c61e6433583c480cf01fc04080350692002418c831300ce0bdc4f092f30f32210c94186e304e61b1c9c1866b1235019e00482eb006a01741028015032900d603f80ad006a0204130808306921bb201ac07f069202b40048067010610b401a808d1e060f6a01ac08302e601fc056809900ce026c074803480cf020c00480ad085a1c1c033808d11d602c40dc87930fd20c4c9a08273002a0472046c42d06be19c432d8577048246bc93c954c80cf00241f88035002a0c4c17b403580120fc418c809e801301fc00080af0002019c133809700fe02b40408941069202741658321006a002424392830166023c4778357014500260008097064200d400491a50169002604080970002019c13382a300fe02b44a08349013a4d5430f85d100121f9c06d88ef102a02342168e610d11019e0338001015a0204130807f12820d24376805d250600d2033c0970002019c05a80b7012200540558321234a00d205bc00100fe02dc04b4067800201fc04b8067012202de18f80af869a02aa04bc001012d019e00080150156250404780ad00fe02041308349013a019c4778321006a00ec057908a816b00046548569198502c672b85691c0502be2f48378807700ec35386331ddd02b603f80ad069a23d2056c7c300020c4c47640a3848a028a055cc310ad230ba051c663066204d43cc869510863f0204fcb970ad22e5204ecc750ad231da04dc3f319e5019e16583570d7219ac2ea9077026a20ec3c8881f074212bc033409982b213247854097990615a46444091970e15a45c4408f996215a4665408986be0d641f84083846a020c0008313128102162e987ff0d3204d2041c20f002a05ac00083191281020603f834f010200043e3408180fe0d3c5fc807f069e0d3418987a080ff1074000888100fe0c4c21b407f8002220400a83190f1901f636386d30a7901de00089f313420c6450d407581ae47ca022c015008901ce4f18313144d01c633b854a80c30184032ca1500021df2030c001002a01840b78b8480c30054030831913350186000801502de2e6a02bc9cb035e264a027c001285d004e0038fcd0cd204ca006c00d0d15003e1a881c90685003647485db001a128c4458762801b23a43a48053071211cc8cf80570bb6022c43184bb2656018400681c50e62003c0d4813e801f004c3a7853e801b00044748749071211cc2ed919f10c612ec02b932b00c2461c30b84a701ea03bc006804f00e2401447c80651d72003c4d2407191d21d2423985db233e218c25d805726560184364807103b6077c5b84071809e23a42ed874908e6467c43184bb00ae4cac03086c90da60e248c384a701ea03bc006875f0e62057428c88f91d7219344d789ad132e26a44ca862d06be) (ReplayFast.packedGroup 6 0xd24a8f800f25fd00fe34682bd0dd21b8c350803e805b43bc875802d012900fe00594b50a721a2c06484a6807b00f43468fc52506524201ec00b0dd214e434686e30d4208f46388fc5234a005400580c9001a0aec01e801100c2001c9ad8313069205c201ec061148e3b9c1fe9104803f007400f4013a756004a016c5ff0401007e005802c803b00f41a58221000200fca93801d0a160d1400f8021063a0c64021821b2a9246946b08d631176339c5fe8fe11ab9010e0e2803e803b088400e4041959616aa01fc70f1d72007c11082710581007e010831d003e00fc0108319234a2884030929114464d6c090403f8016008418e83190442000400f8315143e46943719283043a0d2c35086c9145617ec50d92430b0201fca788145292216ac44c403d80220884027403b943a0004a2d401d803a009a01bc0bf251500c61f283e70062097200ed283003900d61898020806714c4004402b802200540158025869a1da401289ad12de15b442289a4805b00ac004834d0dc61a84064804680570004a5b40298002509a012c0010295007e0008032802f1ba401c4013a0fe049a008c01100264a0c4f240118056503c01281d1002e278c008801f1be2276a00fc01713c600ac4c9802913ba18dc008847f13ce009429a82950b9a15dc13e89df0d8e274400f848b13a60584016839b006a16b47d884bb00a21574785841523a2278201ac9e713ba005c4f1857704fa277c00189e10cc60202016c06f09b63ee48e04029802211fc012801713c646944e8848d0916276c4e98535052a17341d881611a1e4a64037401193ce275c35d8025002e278c00889dd005246944e89529014e277a008c025002e278c4f3802d13c200444ef827d00da531ca94839b039d00b600b89e30056264c31b89e713ae1aec01286630ba6301c9bf85770f7e531a008c011005a276c27d845c805b1b1c01e40118bda00b4008402b806a00ac8d289de805700d401281d113ce1ae44e8801713c600ac4ed848d2a52029a015c03513a2009400b89e313ce14d401589dd006e277c01f86a30d92136c4eb839b007500fe01a803da68e009201bc6c7268d00ae01280350a6a274400b89e313ce214401480df0916274a012c9d500ce00d44f3803713ae275400b89e313a200ac4ee83a70c6a158c24889d9069227341a78025136100ee31a805e805700dc4ea89d10a3a275c25891a513be00ac4eb801713c6279c4ec94c700d24e32015c9d113ae02cc4ef89e7002e278c35d89e10056018c2ea87f3103e000417689ca806f00d44ea84910012158c299950d13b100d600989e4802f00ec01a801713a500d601d89d30ad6276c009884513c900b64e9806713aa14d42b9887f030625ca014c5351f0200a48b489de8053275c35d89d10052557c25d94c7014d00a64eb86bb13a219ec0538577298e093425d93a2804b1aec4e78357037a01ec33389e12a96422a00bc56f13a900464ed856b13a5003e28a80d701a23d742748f38800b0d1c1a28349000a07cc12a800f004a155c3518044801f0d2400780110d2649a422b4011868e0d141a48005001e004402981f100524f5424c80170a36503a00bc017098216aa00bd17d008616aa008c01108a5003e1a38345069200140f98255238a022c152802d001e01343454005868a0d1c002842d01c2095401f93c727de00da002c041002e0e541a38345000a4f1c1528425005a00d43d2803d0096014c2f78008805b071c0164017868e001400b4037806e4dbc2294041868e0d1400293c7004a06840208037a6de00460088458800b001483f93ab01d100161a381db023207ac02a84c909820e542db917f07c2144c0b99283006e3a3402e800480ab42d4074815d0aba109444e404d8e561a32022c6e3281d010e364940e802f03640208103002e43c41c94041851a1a4a01ac02501161a941a186f70ede1a4424e94ff09ee4d0c004402da8521a32011c00b0002509c011402ba6be20fc03140238046002c4ed40238042002c00a84ce804300e40108001001627dc94181d1140627cc2c089ed004627e401589ff091a46648d289fa8057000401589fd004627e401089ed2506280c00589f703a227cc2c086330dc61b1c4fd816d034900ae000802313f200844f69283140607444f9800b13ee160437186c713f6188c02640238002008401189ef03120322011c001001615ac4fb40218012002e000800b00260084500884511c5008600580210026263c37186c71312008c4c385d112f6188c7c0898107961abc422897f00022404228814500d60bc47f840238046002c0108013131e25ec37186c713123e044c083cb2506264405493d5131a199c31491308047002c0108013131e21140ba4021801600e4422817500721b8c36388452506002c000802106960d1c00c801b02520dac003802306260f4c50a8a210c463eda011c84500161242010c0390042002c422849106262372010c0390dc61b1c4228f812506000400a802127aa01841a2836b000e00b420c802b004500b6a9590010047028443c4021802a1b8c35086c71f024a0c005800101260d1420c83e706d6001c030908b0cae02948ab802080330d2c0f2802680271b6c01c400b800200b42d7816900723e0437186c70016004c37485c30b7a0f9c00c82790002051405f8741006a4a0c01182e1285e)) (q (ReplayFast.packedGroup 4 0x7c00986eb0056002c01480190036005401080251436160401a802d00620f9c5658070805b44b47f880410c05004e016802f0026280a017c02d1455008e00380038046000a013c0f50585008e0198011005e00a2002c0050071003e2998038800700e40038011000600148d280270032008c00a8a1b144615ac50b8049004a00ea001c007002200f400c803300724a0c0058023000e00540108a2b0d7a28ac2b585610012285c00f8a1b001e16046039199144a000c511403d800e002c01180150ad600242b68a17092625e200cc0010031009e9488038803b001c013400d803e0022001c003003e16ac006801c807700d4891401f83a200e200ec01f003900d61e58060801b10b40064033800201ca009c313002500be2468060805b4a0c01c402ba34a00e2012c62300c1007e25d800c803b155c006401993f20c4c5104015806a0042009c01d0055003e31a8060801b001c01d8010800f005400e8024800b4a0c002800b252253fc3454005803e002c3748033002a006400386e31d3e003400280e928e60d42006c6e30d4217ec00381eb03b6004c37186a3000e4a0c7e2836b001a155a003c68d1f8a4a0ca48803f25063f148d2816d007a076c34682b5043e0af400c800b03d645c401681450442291c003802f1dfa3fbc82a908719fa) (q (ReplayFast.packedGroup 1 0x5c001800f0019000e0a2802b003a00240f280050016000c01180370021000e0058009000a001c3a080ef0005004601388f88013002c00480070022) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34903 : (runProg 6 (evenMask 217) (s34903,get4 s34903 0) p34903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h82 h94 h96 h100 h116 h119
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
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
  have good : Claims4 f s34903 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z7299,(R u1 Z4 1)⟩,⟨Z938,(R (R Z4811 u12 12) u76 76),Z938,Z938⟩,⟨Z1830,(R Z5249 u100 100),Z1830,Z1830⟩,⟨Z2620,Z5781,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4052,(R Z7603 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4883 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,(R Z5432 u96 96),Z2032,Z2032⟩,⟨Z2888,Z6713,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4368,Z7791,(R u65 Z418 65)⟩,⟨Z1384,(R Z4984 u96 96),Z1384,Z1384⟩,⟨Z2226,Z5566,Z2226,Z2226⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z6868 u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z683,(R (R Z4742 u12 12) u76 76),Z683,Z683⟩,⟨(R u1 Z1666 1),Z5087,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,(R Z5676 u100 100),Z2407,Z2407⟩,⟨Z3551,(R Z7025 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R Z7369 u119 119),(R u65 Z25 65)⟩,⟨Z970,(R (R (R Z4832 u12 12) u76 76) u96 96),Z970,Z970⟩,⟨Z1897,Z5302,Z1897,Z1897⟩,⟨Z2668,Z5805,Z2668,Z2668⟩⟩,⟨⟨Z295,(R Z4140 u96 96),(R Z7659 u119 119),Z295⟩,⟨Z1195,(R (R Z4901 u12 12) u76 76),Z1195,Z1195⟩,⟨Z2072,Z5463,Z2072,Z2072⟩,⟨(R u121 Z2955 121),Z6760,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z485,(R Z4464 u96 96),Z7823,Z485⟩,⟨(R u28 Z1407 28),Z5006,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2247,(R Z5601 u96 96),Z2247,Z2247⟩,⟨Z3373,Z6889,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4759 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1717,(R Z5121 u96 96),Z1717,Z1717⟩,⟨Z2441,(R Z5705 u100 100),Z2441,Z2441⟩,⟨Z3610,Z7074,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R Z7442 u116 116),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z4849 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1924,(R Z5343 u96 96),Z1924,Z1924⟩,⟨Z2684,Z5830,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R Z7704 u119 119),(R u71 Z322 71)⟩,⟨(R Z1230 u96 96),Z4937,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2121 121),Z5488,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z6814,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4612,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1487,Z5026,Z1487,Z1487⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5625 u96 96),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨Z811,(R (R Z4778 u12 12) u76 76),Z811,Z811⟩,⟨Z1763,Z5150,Z1763,Z1763⟩,⟨Z2489,Z5734,Z2489,Z2489⟩,⟨Z3665,Z7160,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7481 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z4867 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z5851,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),Z4306,(R Z7774 u116 116),(R u7 Z344 7)⟩,⟨Z1288,Z4963,Z1288,Z1288⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5514 u96 96),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6850,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z647 u79 79),Z4704,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1574,Z5047,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5650 u96 96),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3503,Z6973,Z3503,Z3503⟩⟩,⟨⟨(R u82 Z901 82),(R (R Z4795 u12 12) u76 76),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1813 u100 100),Z5192,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2544 121),Z5762,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3757,Z7232,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,Z7323,(R u1 Z12 1)⟩,⟨Z945,(R (R Z4817 u12 12) u76 76),Z945,Z945⟩,⟨Z1834,Z5269,Z1834,Z1834⟩,⟨Z2635,Z5785,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,Z7618,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4887 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,(R Z5436 u96 96),Z2038,Z2038⟩,⟨(R (R Z2904 u54 54) u64 64),Z6722,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4400,(R (R Z7796 u116 116) u119 119),(R u65 Z427 65)⟩,⟨(R Z1388 u92 92),(R Z4988 u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,Z5579,Z2233,Z2233⟩,⟨Z3321,(R Z6872 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4746 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1692 65),Z5095,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2420,(R Z5685 u100 100),Z2420,Z2420⟩,⟨Z3583,Z7037,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7384,(R u65 Z29 65)⟩,⟨(R u28 Z978 28),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1902,Z5312,Z1902,Z1902⟩,⟨Z2672,Z5814,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z302 7),Z4176,(R Z7672 u119 119),(R u7 Z302 7)⟩,⟨Z1201,(R Z4909 u100 100),Z1201,Z1201⟩,⟨(R Z2079 u100 100),Z5468,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2962 121),Z6770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4490 u100 100),(R Z7828 u116 116),(R Z489 u76 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5010,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2254,(R Z5607 u96 96),Z2254,Z2254⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨Z774,(R (R Z4763 u12 12) u76 76),Z774,Z774⟩,⟨Z1729,(R Z5126 u96 96),Z1729,Z1729⟩,⟨(R Z2451 u79 79),Z5711,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3619,Z7101,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u12 12) u76 76),Z7457,(R u65 Z66 65)⟩,⟨Z1041,(R (R Z4853 u12 12) u76 76),Z1041,Z1041⟩,⟨Z1931,(R Z5348 u96 96),Z1931,Z1931⟩,⟨Z2691,Z5838,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z329 71),Z4260,Z7718,(R u71 Z329 71)⟩,⟨Z1235,Z4944,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5492,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),Z6820,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z602,Z4628,Z602,Z602⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5032,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u46 Z2304 46),(R Z5632 u96 96),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,Z6928,Z3443,Z3443⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4783 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1771,Z5156,Z1771,Z1771⟩,⟨(R (R Z2504 u110 110) u128 128),Z5741,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3689,(R Z7168 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4021 u12 12) u76 76),(R (R Z7488 u116 116) u119 119),(R Z163 u12 12)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z4871 u12 12) u76 76),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z5390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2831,Z5856,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z364 71),(R Z4318 u96 96),Z7778,(R u71 Z364 71)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z4969,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨Z2207,Z5537,Z2207,Z2207⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z6854 u116 116),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z652,Z4720,Z652,Z652⟩,⟨(R (R Z1600 u79 79) u96 96),Z5053,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5655 u100 100),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3519,(R Z6991 u119 119),Z3519,Z3519⟩⟩,⟨⟨(R u82 Z905 82),(R (R Z4799 u12 12) u76 76),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1817,Z5206,Z1817,Z1817⟩,⟨(R u121 Z2551 121),Z5768,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3778,Z7259,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R Z7342 u119 119),(R u1 Z16 1)⟩,⟨Z952,(R (R Z4824 u12 12) u76 76),Z952,Z952⟩,⟨Z1838,Z5273,Z1838,Z1838⟩,⟨Z2659,Z5790,Z2659,Z2659⟩⟩,⟨⟨Z267,Z4104,Z7627,Z267⟩,⟨(R u71 Z1161 71),(R (R Z4891 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,(R Z5440 u96 96),Z2053,Z2053⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z6733,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z436,Z4416,Z7804,Z436⟩,⟨(R Z1392 u92 92),(R Z4992 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2238,(R (R Z5588 u96 96) u100 100),Z2238,Z2238⟩,⟨Z3335,Z6878,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4750 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5101,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,(R Z5692 u100 100),Z2428,Z2428⟩,⟨Z3591,Z7060,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z7392,(R u65 Z33 65)⟩,⟨(R u28 Z988 28),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1909,Z5320,Z1909,Z1909⟩,⟨Z2676,Z5818,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z308 7),Z4188,(R Z7676 u116 116),(R u7 Z308 7)⟩,⟨Z1209,Z4915,Z1209,Z1209⟩,⟨(R u57 Z2086 57),Z5472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),Z6785,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R Z4504 u100 100),(R (R Z7832 u116 116) u119 119),Z493⟩,⟨(R (R Z1469 u30 30) u61 61),Z5014,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2271,(R Z5611 u96 96),Z2271,Z2271⟩,⟨Z3388,Z6898,Z3388,Z3388⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4768 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1755,(R Z5134 u100 100),Z1755,Z1755⟩,⟨(R u46 Z2458 46),Z5715,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3644,Z7139,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3988 u12 12) u76 76),Z7462,(R u65 Z70 65)⟩,⟨Z1049,(R (R Z4859 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1963,(R Z5360 u100 100),Z1963,Z1963⟩,⟨(R (R Z2741 u54 54) u61 61),Z5843,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4268 u100 100),(R Z7722 u119 119),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z4955,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5496,Z2151,Z2151⟩,⟨(R u121 Z3057 121),Z6830,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨(R (R u94 Z1547 94) u96 96),Z5037,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2334,(R Z5637 u96 96),Z2334,Z2334⟩,⟨Z3469,Z6935,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,Z5177,Z1787,Z1787⟩,⟨(R u57 Z2509 57),Z5752,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,Z7193,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4028 u12 12) u76 76),(R Z7577 u119 119),(R Z188 u76 76)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z4875 u12 12) u76 76),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨(R u7 Z1997 7),Z5415,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2847,Z5861,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z368 71),Z4334,Z7782,(R u71 Z368 71)⟩,⟨(R u28 Z1344 28),Z4974,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2217,Z5544,Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),Z6858,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4734 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1605 u79 79),Z5073,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5662 u100 100),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3525,Z7006,Z3525,Z3525⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4803 u12 12) u76 76),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1822,Z5229,Z1822,Z1822⟩,⟨(R (R (R Z2582 u18 18) u54 54) u58 58),Z5772,(R (R (R Z2582 u18 18) u54 54) u58 58),(R (R (R Z2582 u18 18) u54 54) u58 58)⟩,⟨Z3784,(R Z7276 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z7362,(R u65 Z21 65)⟩,⟨Z966,(R (R (R Z4828 u12 12) u76 76) u96 96),Z966,Z966⟩,⟨Z1885,Z5285,Z1885,Z1885⟩,⟨(R Z2663 u116 116),Z5795,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z288,Z4128,Z7653,Z288⟩,⟨(R u71 Z1172 71),(R (R Z4895 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z5454,Z2059,Z2059⟩,⟨(R u57 Z2941 57),Z6755,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4452 u96 96),Z7819,(R Z462 u12 12)⟩,⟨(R u28 Z1399 28),(R Z5000 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2242,(R (R Z5595 u96 96) u100 100),Z2242,Z2242⟩,⟨Z3355,Z6884,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4755 u12 12) u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5111,Z1706,Z1706⟩,⟨Z2433,(R Z5698 u100 100),Z2433,Z2433⟩,⟨Z3596,Z7069,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7428,(R u1 Z37 1)⟩,⟨(R u82 Z999 82),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1920,Z5330,Z1920,Z1920⟩,⟨Z2680,Z5824,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),(R Z4208 u100 100),(R (R Z7687 u116 116) u119 119),(R u7 Z317 7)⟩,⟨Z1221,Z4922,Z1221,Z1221⟩,⟨(R u121 Z2112 121),Z5478,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z6807,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4548,(R (R Z7848 u116 116) u119 119),(R Z518 u12 12)⟩,⟨(R u94 Z1475 94),Z5018,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5615 u96 96),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3415,Z6902,Z3415,Z3415⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4774 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R Z1759 u100 100),Z5141,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u46 Z2469 46),Z5725,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3651,Z7146,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3998 u12 12) u76 76) u96 96),Z7474,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R (R Z4863 u12 12) u76 76),Z1072,Z1072⟩,⟨(R (R Z1975 u110 110) u118 118),Z5366,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z5847,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4288,Z7769,(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z4959,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z5506,Z2177,Z2177⟩,⟨Z3069,(R Z6837 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z632,Z4688,Z632,Z632⟩,⟨Z1560,Z5041,Z1560,Z1560⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5642 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3473,Z6940,Z3473,Z3473⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z4791 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1791,Z5184,Z1791,Z1791⟩,⟨(R u121 Z2535 121),Z5757,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3742,Z7221,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4036 u12 12) u76 76),(R Z7587 u119 119),(R (R Z192 u76 76) u100 100)⟩,⟨Z1129,(R (R Z4879 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5425,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2851,Z5868,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z389 1),Z4356,(R Z7786 u119 119),(R u1 Z389 1)⟩,⟨Z1358,(R Z4980 u96 96),Z1358,Z1358⟩,⟨Z2222,Z5549,Z2222,Z2222⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z6864,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 Z1623 28),Z5082,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2402,(R Z5670 u100 100),Z2402,Z2402⟩,⟨Z3545,Z7016,Z3545,Z3545⟩⟩,⟨⟨(R u82 Z915 82),(R (R Z4807 u12 12) u76 76),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1826,(R Z5240 u96 96),Z1826,Z1826⟩,⟨(R u82 Z2596 82),Z5777,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3795,Z7294,Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7300,(R u1 Z5 1)⟩,⟨Z940,(R (R Z4812 u12 12) u76 76),Z940,Z940⟩,⟨Z1831,Z5263,Z1831,Z1831⟩,⟨Z2623,Z5782,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,Z7606,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4884 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2033,(R Z5433 u96 96),Z2033,Z2033⟩,⟨Z2897,Z6714,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),(R Z4372 u96 96),(R Z7792 u116 116),(R u65 Z421 65)⟩,⟨Z1385,(R Z4985 u96 96),Z1385,Z1385⟩,⟨Z2228,Z5575,Z2228,Z2228⟩,⟨Z3317,Z6869,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4743 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1672 1),(R Z5089 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2411,(R Z5678 u100 100),Z2411,Z2411⟩,⟨Z3564,(R Z7026 u119 119),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R Z7381 u116 116),(R u65 Z26 65)⟩,⟨(R u28 Z975 28),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1898,Z5304,Z1898,Z1898⟩,⟨Z2669,Z5808,Z2669,Z2669⟩⟩,⟨⟨Z296,(R Z4142 u100 100),Z7661,Z296⟩,⟨Z1197,(R (R Z4903 u12 12) u76 76),Z1197,Z1197⟩,⟨Z2076,Z5465,Z2076,Z2076⟩,⟨(R u121 Z2956 121),Z6761,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,(R Z4468 u96 96),(R Z7825 u116 116),Z486⟩,⟨(R u28 Z1409 28),Z5007,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2248,(R Z5602 u96 96),Z2248,Z2248⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4760 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5122 u96 96),Z1723,Z1723⟩,⟨Z2444,(R Z5707 u100 100),Z2444,Z2444⟩,⟨Z3611,Z7075,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R Z7443 u119 119),(R u65 Z63 65)⟩,⟨Z1027,(R (R Z4850 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1925,(R Z5345 u96 96),Z1925,Z1925⟩,⟨Z2685,Z5831,Z2685,Z2685⟩⟩,⟨⟨(R u71 Z325 71),Z4252,Z7706,(R u71 Z325 71)⟩,⟨(R Z1232 u96 96),(R Z4939 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2123 121),Z5489,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),(R Z6816 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4616,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1499 u125 125),Z5027,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2295,(R Z5626 u96 96),Z2295,Z2295⟩,⟨Z3428,Z6924,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4779 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),Z5153,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2498,Z5736,Z2498,Z2498⟩,⟨Z3666,(R Z7161 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4010 u12 12) u76 76),(R Z7482 u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z4868 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5381,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2827,Z5852,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z361 71),Z4308,(R Z7775 u119 119),(R u71 Z361 71)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z4964,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2189,(R Z5515 u96 96),Z2189,Z2189⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z6851,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z649 u79 79),Z4708,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1579,Z5049,Z1579,Z1579⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5652 u96 96),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z4796 u12 12) u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1814 u100 100),Z5198,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2547 121),Z5764,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z7242,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3822,Z7326,(R u1 Z13 1)⟩,⟨Z947,(R (R Z4818 u12 12) u76 76),Z947,Z947⟩,⟨Z1835,Z5270,Z1835,Z1835⟩,⟨Z2637,Z5786,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4092,Z7620,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4888 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z5437 u96 96),Z2042,Z2042⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z6725,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,Z7798,(R u65 Z428 65)⟩,⟨(R Z1389 u92 92),(R Z4989 u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2234,Z5582,Z2234,Z2234⟩,⟨Z3322,(R Z6873 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4747 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1694 65),Z5097,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2425,(R Z5686 u100 100),Z2425,Z2425⟩,⟨Z3585,Z7055,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7385,(R u65 Z30 65)⟩,⟨(R u28 Z979 28),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1903,(R Z5314 u96 96),Z1903,Z1903⟩,⟨Z2673,Z5815,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z304 7),Z4177,Z7673,(R u7 Z304 7)⟩,⟨Z1203,Z4910,Z1203,Z1203⟩,⟨(R Z2081 u100 100),Z5469,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2963 121),Z6772,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4492 u100 100),(R Z7829 u119 119),(R Z490 u76 76)⟩,⟨Z1447,Z5011,Z1447,Z1447⟩,⟨Z2256,(R Z5608 u96 96),Z2256,Z2256⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4765 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z5127 u100 100),Z1743,Z1743⟩,⟨(R Z2452 u79 79),Z5712,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z3980 u12 12) u76 76),Z7458,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1044,(R (R Z4855 u12 12) u76 76),Z1044,Z1044⟩,⟨Z1937,(R Z5349 u96 96),Z1937,Z1937⟩,⟨Z2719,Z5839,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),(R Z4262 u96 96),Z7719,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z4945,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z5493,Z2131,Z2131⟩,⟨(R u121 Z3048 121),Z6822,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,Z4632,Z609,Z609⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5034,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2310,(R Z5633 u96 96),Z2310,Z2310⟩,⟨Z3445,(R Z6931 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4784 u12 12) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1773,Z5165,Z1773,Z1773⟩,⟨(R Z2505 u128 128),Z5745,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3691,Z7173,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4022 u12 12) u76 76),Z7571,Z164⟩,⟨(R u82 Z1103 82),(R (R Z4872 u12 12) u76 76),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1993 7),Z5398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2836,Z5858,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z365 71),(R Z4320 u96 96),Z7779,(R u71 Z365 71)⟩,⟨Z1341,Z4971,Z1341,Z1341⟩,⟨Z2210,Z5538,Z2210,Z2210⟩,⟨Z3211,(R Z6855 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z653,Z4724,Z653,Z653⟩,⟨(R (R Z1602 u79 79) u96 96),Z5054,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5656 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3521,Z7001,Z3521,Z3521⟩⟩,⟨⟨(R u82 Z906 82),(R (R (R Z4800 u12 12) u76 76) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1819,Z5212,Z1819,Z1819⟩,⟨Z2556,Z5769,Z2556,Z2556⟩,⟨Z3780,Z7262,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,Z7347,(R u1 Z17 1)⟩,⟨Z958,(R (R Z4825 u12 12) u76 76),Z958,Z958⟩,⟨Z1839,Z5274,Z1839,Z1839⟩,⟨(R (R Z2660 u116 116) u119 119),Z5791,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨Z268,Z4112,(R (R Z7632 u116 116) u119 119),Z268⟩,⟨(R u71 Z1163 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,(R Z5441 u96 96),Z2054,Z2054⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6742,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z440,Z4420,Z7808,Z440⟩,⟨(R u28 Z1395 28),(R Z4994 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2239,(R (R Z5591 u96 96) u100 100),Z2239,Z2239⟩,⟨Z3351,(R Z6879 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4752 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5102 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,(R Z5693 u100 100),Z2429,Z2429⟩,⟨Z3593,Z7061,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R Z7393 u116 116),(R u65 Z34 65)⟩,⟨Z989,(R (R (R Z4841 u12 12) u76 76) u100 100),Z989,Z989⟩,⟨Z1911,Z5324,Z1911,Z1911⟩,⟨Z2677,Z5819,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z310 7),Z4192,(R Z7677 u119 119),(R u7 Z310 7)⟩,⟨Z1212,Z4916,Z1212,Z1212⟩,⟨(R u57 Z2091 57),Z5474,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3020 57),Z6786,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4508 u100 100),Z7837,(R Z514 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5015,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2274,(R Z5612 u96 96),Z2274,Z2274⟩,⟨Z3390,(R Z6899 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4771 u12 12) u76 76) u96 96),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1756,(R Z5135 u100 100),Z1756,Z1756⟩,⟨Z2459,Z5716,Z2459,Z2459⟩,⟨Z3645,Z7141,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z3990 u12 12) u76 76),Z7468,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1058,(R (R Z4860 u12 12) u76 76),Z1058,Z1058⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5361 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5844,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4272,(R Z7726 u119 119),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),Z4956,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2154 46),Z5498,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3058 121),Z6832,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨Z1553,Z5038,Z1553,Z1553⟩,⟨Z2336,(R Z5638 u96 96),Z2336,Z2336⟩,⟨Z3470,Z6937,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4788 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5178,Z1788,Z1788⟩,⟨(R u57 Z2512 57),Z5753,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,Z7196,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4030 u12 12) u76 76),Z7582,(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1114 82),(R (R Z4876 u12 12) u76 76),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2007 71),Z5417,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2848,Z5863,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z369 71),Z4340,Z7783,(R u71 Z369 71)⟩,⟨(R u28 Z1346 28),Z4977,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2219,Z5545,Z2219,Z2219⟩,⟨(R (R Z3234 u61 61) u64 64),Z6859,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4735 u12 12) u76 76),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u28 Z1611 28),(R Z5075 u96 96),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5664 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3527,(R Z7007 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u82 Z912 82),(R (R Z4804 u12 12) u76 76),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1823,(R Z5236 u96 96),Z1823,Z1823⟩,⟨(R (R Z2584 u18 18) u58 58),Z5773,(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,⟨Z3786,Z7278,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z7363,(R u65 Z22 65)⟩,⟨Z967,(R (R (R Z4829 u12 12) u76 76) u96 96),Z967,Z967⟩,⟨Z1893,Z5290,Z1893,Z1893⟩,⟨(R (R Z2664 u116 116) u119 119),Z5796,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨Z291,Z4130,Z7654,Z291⟩,⟨Z1182,(R (R Z4896 u12 12) u76 76),Z1182,Z1182⟩,⟨Z2064,Z5457,Z2064,Z2064⟩,⟨(R u57 Z2945 57),Z6756,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R Z4456 u96 96),Z7820,Z473⟩,⟨(R u28 Z1401 28),(R Z5001 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2243,(R (R Z5596 u96 96) u100 100),Z2243,Z2243⟩,⟨Z3357,Z6885,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5115 u96 96) u100 100),Z1712,Z1712⟩,⟨Z2435,(R Z5699 u100 100),Z2435,Z2435⟩,⟨Z3606,Z7070,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,Z7438,(R u1 Z39 1)⟩,⟨Z1002,(R (R (R Z4845 u12 12) u76 76) u100 100),Z1002,Z1002⟩,⟨Z1921,Z5333,Z1921,Z1921⟩,⟨Z2681,Z5826,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),Z4224,Z7699,(R u71 Z318 71)⟩,⟨Z1224,Z4923,Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z5480,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z6809,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,Z4564,(R Z7849 u116 116),Z519⟩,⟨(R u94 Z1476 94),Z5019,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2291 u76 76),(R Z5616 u96 96),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3422,Z6911,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),(R (R Z4775 u12 12) u76 76),(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨(R Z1760 u100 100),Z5143,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2472,Z5726,Z2472,Z2472⟩,⟨Z3658,Z7152,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3999 u12 12) u76 76) u96 96),Z7475,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R (R Z4864 u12 12) u76 76),Z1073,Z1073⟩,⟨(R (R Z1976 u110 110) u118 118),Z5374,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z5848,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4296,Z7770,(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z4960,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5508,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3071,(R Z6838 u119 119),Z3071,Z3071⟩⟩,⟨⟨Z635,Z4692,Z635,Z635⟩,⟨Z1563,Z5043,Z1563,Z1563⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5645 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3498,Z6942,Z3498,Z3498⟩⟩,⟨⟨(R u82 Z894 82),(R (R Z4792 u12 12) u76 76),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1803,Z5185,Z1803,Z1803⟩,⟨(R u121 Z2538 121),Z5758,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3746,Z7224,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4042 u12 12) u76 76),Z7598,Z194⟩,⟨(R u7 Z1132 7),(R (R Z4880 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5427,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z5869,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),Z4360,Z7787,(R u1 Z392 1)⟩,⟨Z1378,(R Z4981 u96 96),Z1378,Z1378⟩,⟨Z2223,Z5550,Z2223,Z2223⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6865,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z679,(R (R (R Z4739 u12 12) u76 76) u100 100),Z679,Z679⟩,⟨(R (R Z1630 u30 30) u64 64),Z5083,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2403,(R Z5671 u100 100),Z2403,Z2403⟩,⟨Z3546,Z7022,Z3546,Z3546⟩⟩,⟨⟨(R u82 Z916 82),(R (R Z4808 u12 12) u76 76),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1827,(R Z5241 u96 96),Z1827,Z1827⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5778,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3799,Z7295,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,Z7301,(R u1 Z6 1)⟩,⟨Z942,(R (R (R Z4813 u12 12) u76 76) u96 96),Z942,Z942⟩,⟨Z1832,Z5267,Z1832,Z1832⟩,⟨Z2632,Z5783,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4076 u100 100),Z7612,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4885 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z5434 u96 96),Z2035,Z2035⟩,⟨(R (R Z2899 u54 54) u64 64),Z6715,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4376 u100 100),(R Z7794 u116 116),(R u65 Z422 65)⟩,⟨Z1386,(R Z4986 u96 96),Z1386,Z1386⟩,⟨Z2230,Z5576,Z2230,Z2230⟩,⟨Z3318,Z6870,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4744 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1680,(R Z5090 u100 100),Z1680,Z1680⟩,⟨Z2413,(R Z5679 u100 100),Z2413,Z2413⟩,⟨Z3566,Z7031,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7382 u119 119),(R u65 Z27 65)⟩,⟨Z976,(R (R (R Z4834 u12 12) u76 76) u96 96),Z976,Z976⟩,⟨Z1899,Z5305,Z1899,Z1899⟩,⟨Z2670,Z5809,Z2670,Z2670⟩⟩,⟨⟨Z297,Z4156,Z7667,Z297⟩,⟨Z1198,Z4906,Z1198,Z1198⟩,⟨(R Z2077 u100 100),Z5466,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6762 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4472 u100 100),(R Z7826 u119 119),(R Z487 u76 76)⟩,⟨(R u28 Z1412 28),Z5008,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2250,(R Z5604 u96 96),Z2250,Z2250⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨Z758,(R (R Z4761 u12 12) u76 76),Z758,Z758⟩,⟨Z1724,(R Z5124 u96 96),Z1724,Z1724⟩,⟨(R Z2449 u79 79),Z5709,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3613,Z7076,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3966,Z7453,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1032,(R (R Z4851 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1928,(R Z5346 u96 96),Z1928,Z1928⟩,⟨Z2686,Z5835,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z326 71),Z4254,Z7712,(R u71 Z326 71)⟩,⟨(R Z1233 u96 96),Z4941,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2125 121),Z5490,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3045 121),(R Z6817 u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4619,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5029,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u46 Z2297 46),(R Z5628 u96 96),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3430,Z6925,Z3430,Z3430⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4781 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1765,Z5154,Z1765,Z1765⟩,⟨(R (R Z2501 u110 110) u128 128),Z5737,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3668,(R Z7162 u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u12 12) u76 76),Z7483,Z141⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z4869 u12 12) u76 76),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5385,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2828,Z5854,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z362 71),Z4312,Z7776,(R u71 Z362 71)⟩,⟨(R u94 (R u82 Z1319 82) 94),Z4965,(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨Z2194,(R Z5517 u96 96),Z2194,Z2194⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6852,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z650,Z4712,Z650,Z650⟩,⟨Z1592,Z5050,Z1592,Z1592⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5653 u100 100),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3506,Z6986,Z3506,Z3506⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z4797 u12 12) u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1815 u100 100),Z5200,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2548 121),Z5766,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R Z7246 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z7334,(R u1 Z14 1)⟩,⟨Z948,(R (R Z4819 u12 12) u76 76),Z948,Z948⟩,⟨Z1836,Z5271,Z1836,Z1836⟩,⟨Z2638,Z5787,Z2638,Z2638⟩⟩,⟨⟨Z247,Z4096,(R Z7621 u116 116),Z247⟩,⟨(R u7 Z1149 7),(R (R Z4889 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z5438 u96 96),Z2047,Z2047⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),Z6731,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4408,Z7799,(R u65 Z430 65)⟩,⟨(R Z1390 u92 92),(R Z4990 u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2236,Z5584,Z2236,Z2236⟩,⟨Z3325,Z6874,Z3325,Z3325⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4748 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1695 65),Z5099,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2426,(R Z5689 u100 100),Z2426,Z2426⟩,⟨Z3586,Z7056,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7386 u116 116),(R u65 Z31 65)⟩,⟨Z980,(R (R (R Z4838 u12 12) u76 76) u100 100),Z980,Z980⟩,⟨Z1905,(R Z5315 u100 100),Z1905,Z1905⟩,⟨Z2674,Z5816,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z305 7),Z4179,Z7674,(R u7 Z305 7)⟩,⟨Z1205,Z4911,Z1205,Z1205⟩,⟨(R Z2082 u100 100),Z5470,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6773,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z491,(R Z4494 u100 100),(R Z7830 u116 116),Z491⟩,⟨Z1461,Z5012,Z1461,Z1461⟩,⟨Z2259,(R Z5609 u96 96),Z2259,Z2259⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4766 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z5132 u100 100),Z1744,Z1744⟩,⟨(R Z2453 u79 79),Z5713,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3627,Z7122,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3986 u12 12) u76 76),(R Z7459 u116 116),(R u65 Z68 65)⟩,⟨Z1046,(R (R Z4857 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1951,(R Z5350 u96 96),Z1951,Z1951⟩,⟨Z2735,Z5841,Z2735,Z2735⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4264 u96 96),Z7720,(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),Z4952,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5494,Z2136,Z2136⟩,⟨(R u121 Z3055 121),Z6823,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z611,Z4636,Z611,Z611⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5035,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R Z2321 u61 61),(R Z5634 u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z6933,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4785 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,Z5170,Z1777,Z1777⟩,⟨(R (R Z2506 u110 110) u128 128),Z5748,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3694,Z7179,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4023 u12 12) u76 76),Z7572,(R Z165 u12 12)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z4873 u12 12) u76 76),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u7 Z1995 7),Z5401,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2839,Z5859,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z366 71),(R Z4322 u100 100),(R Z7780 u116 116),(R u71 Z366 71)⟩,⟨(R u28 Z1342 28),Z4972,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2212,Z5541,Z2212,Z2212⟩,⟨Z3231,Z6856,Z3231,Z3231⟩⟩,⟨⟨Z654,Z4732,Z654,Z654⟩,⟨(R (R Z1603 u79 79) u96 96),Z5056,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5658 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3522,Z7003,Z3522,Z3522⟩⟩,⟨⟨(R u82 Z908 82),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1820,Z5215,Z1820,Z1820⟩,⟨Z2560,Z5770,Z2560,Z2560⟩,⟨Z3782,(R Z7263 u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7351 u116 116),(R u1 Z18 1)⟩,⟨Z961,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z961,Z961⟩,⟨Z1871,Z5275,Z1871,Z1871⟩,⟨(R (R Z2661 u116 116) u119 119),Z5793,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨Z269,Z4116,Z7634,Z269⟩,⟨(R u71 Z1167 71),(R (R Z4893 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z5442 u96 96),Z2055,Z2055⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z4436 u96 96),(R Z7810 u116 116),Z459⟩,⟨(R u28 Z1396 28),(R Z4995 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2240,(R (R Z5592 u96 96) u100 100),Z2240,Z2240⟩,⟨Z3352,(R Z6881 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4753 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5105,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,(R Z5695 u100 100),Z2430,Z2430⟩,⟨Z3594,Z7062,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z7417,Z35⟩,⟨(R u28 Z990 28),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1914,Z5325,Z1914,Z1914⟩,⟨Z2678,Z5821,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z315 7),Z4196,Z7682,(R u7 Z315 7)⟩,⟨Z1215,Z4918,Z1215,Z1215⟩,⟨(R u57 Z2095 57),Z5475,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),Z6787,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4516,(R (R Z7842 u116 116) u119 119),(R Z515 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5016,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2280,(R Z5613 u96 96),Z2280,Z2280⟩,⟨Z3412,(R Z6900 u119 119),Z3412,Z3412⟩⟩,⟨⟨Z799,(R (R (R Z4772 u12 12) u76 76) u100 100),Z799,Z799⟩,⟨Z1757,(R Z5136 u100 100),Z1757,Z1757⟩,⟨Z2461,Z5722,Z2461,Z2461⟩,⟨Z3647,Z7142,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3991 u12 12) u76 76),Z7471,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R (R Z4861 u12 12) u76 76),Z1067,Z1067⟩,⟨(R Z1973 u118 118),Z5363,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2764,Z5845,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),Z4280,(R Z7728 u116 116),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z4957,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z5502,Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z6833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z623,Z4680,Z623,Z623⟩,⟨Z1554,Z5039,Z1554,Z1554⟩,⟨Z2339,(R Z5639 u96 96),Z2339,Z2339⟩,⟨Z3471,Z6938,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4789 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,Z5180,Z1789,Z1789⟩,⟨(R u57 Z2518 57),Z5754,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R Z7200 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4031 u12 12) u76 76),Z7584,(R Z190 u100 100)⟩,⟨(R u94 Z1116 94),(R (R Z4877 u12 12) u76 76),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2010 71),Z5421,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2849,Z5864,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z370 71),Z4346,Z7784,(R u71 Z370 71)⟩,⟨(R u28 Z1347 28),Z4978,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2220,Z5546,Z2220,Z2220⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6861 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4736 u12 12) u76 76),Z663,Z663⟩,⟨(R u28 Z1612 28),(R Z5076 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u46 Z2370 46),(R Z5665 u100 100),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3528,(R Z7008 u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u82 Z913 82),(R (R Z4805 u12 12) u76 76),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1824,(R Z5237 u96 96),Z1824,Z1824⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z5774,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,⟨Z3787,(R Z7281 u116 116),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,Z7364,(R u65 Z23 65)⟩,⟨Z968,(R (R (R Z4830 u12 12) u76 76) u96 96),Z968,Z968⟩,⟨Z1894,Z5296,Z1894,Z1894⟩,⟨(R Z2665 u119 119),Z5797,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z293,Z4132,Z7657,Z293⟩,⟨Z1193,(R (R Z4897 u12 12) u76 76),Z1193,Z1193⟩,⟨Z2070,Z5458,Z2070,Z2070⟩,⟨(R u57 Z2946 57),Z6757,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,(R Z4457 u96 96),(R Z7821 u116 116),Z476⟩,⟨(R u28 Z1403 28),Z5002,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2244,(R Z5598 u96 96),Z2244,Z2244⟩,⟨Z3359,Z6886,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4757 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R Z5117 u96 96),Z1714,Z1714⟩,⟨Z2438,(R Z5700 u100 100),Z2438,Z2438⟩,⟨Z3608,Z7071,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,Z7439,(R u1 Z40 1)⟩,⟨(R u82 Z1008 82),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1922,(R (R Z5340 u96 96) u100 100),Z1922,Z1922⟩,⟨Z2682,Z5827,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),Z4236,Z7701,(R u71 Z319 71)⟩,⟨Z1227,Z4935,Z1227,Z1227⟩,⟨(R u121 Z2117 121),Z5481,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z6811,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z535,Z4584,(R Z7850 u119 119),Z535⟩,⟨(R u94 Z1478 94),Z5020,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5620 u96 96),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3424,Z6919,Z3424,Z3424⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4776 u12 12) u76 76),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1761 u100 100),Z5146,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2485,Z5730,Z2485,Z2485⟩,⟨Z3661,Z7158,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4000 u12 12) u76 76) u96 96),(R Z7477 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,(R (R Z4865 u12 12) u76 76),Z1074,Z1074⟩,⟨Z1977,Z5375,Z1977,Z1977⟩,⟨(R (R Z2770 u118 118) u125 125),Z5849,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4300,Z7771,(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z4961,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5510 u96 96),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u28 Z3091 28),Z6848,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z644,Z4696,Z644,Z644⟩,⟨Z1565,Z5045,Z1565,Z1565⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5648 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,Z6943,Z3500,Z3500⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4793 u12 12) u76 76),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1805,Z5188,Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z5759,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3754,(R Z7225 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4044 u12 12) u76 76),Z7599,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4881 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z5429,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2884,Z5871,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),Z4362,Z7788,(R u1 Z398 1)⟩,⟨Z1379,(R Z4982 u96 96),Z1379,Z1379⟩,⟨Z2224,Z5556,Z2224,Z2224⟩,⟨(R (R Z3260 u125 125) u128 128),Z6866,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4740 u12 12) u76 76),Z680,Z680⟩,⟨Z1659,Z5085,Z1659,Z1659⟩,⟨Z2404,(R Z5672 u100 100),Z2404,Z2404⟩,⟨Z3547,Z7023,Z3547,Z3547⟩⟩,⟨⟨Z917,(R (R Z4809 u12 12) u76 76),Z917,Z917⟩,⟨Z1828,(R Z5245 u96 96),Z1828,Z1828⟩,⟨Z2613,Z5779,Z2613,Z2613⟩,⟨Z3800,Z7296,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,Z7303,(R u1 Z7 1)⟩,⟨Z943,(R (R Z4816 u12 12) u76 76),Z943,Z943⟩,⟨Z1833,Z5268,Z1833,Z1833⟩,⟨Z2634,Z5784,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4080,Z7615,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4886 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,(R Z5435 u96 96),Z2036,Z2036⟩,⟨(R (R Z2900 u54 54) u64 64),Z6716,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,(R Z7795 u119 119),(R u65 Z424 65)⟩,⟨Z1387,(R Z4987 u96 96),Z1387,Z1387⟩,⟨Z2232,Z5578,Z2232,Z2232⟩,⟨Z3319,Z6871,Z3319,Z3319⟩⟩,⟨⟨Z689,(R (R Z4745 u12 12) u76 76),Z689,Z689⟩,⟨(R u65 Z1689 65),Z5092,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,(R Z5680 u100 100),Z2418,Z2418⟩,⟨Z3568,(R Z7032 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,Z7383,(R u65 Z28 65)⟩,⟨Z977,(R (R (R Z4835 u12 12) u76 76) u96 96),Z977,Z977⟩,⟨Z1900,Z5310,Z1900,Z1900⟩,⟨Z2671,Z5810,Z2671,Z2671⟩⟩,⟨⟨Z298,Z4160,(R Z7671 u116 116),Z298⟩,⟨Z1200,(R Z4908 u96 96),Z1200,Z1200⟩,⟨(R Z2078 u100 100),Z5467,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2961 121),Z6764,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4484 u100 100),Z7827,(R Z488 u76 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5009,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2253,(R Z5606 u96 96),Z2253,Z2253⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨Z773,(R (R Z4762 u12 12) u76 76),Z773,Z773⟩,⟨Z1726,(R Z5125 u96 96),Z1726,Z1726⟩,⟨(R Z2450 u79 79),Z5710,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3617,Z7078,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3976 u12 12) u76 76),Z7455,(R u65 Z65 65)⟩,⟨Z1038,(R (R Z4852 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u46 Z1929 46),(R Z5347 u96 96),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2689,Z5837,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z328 71),Z4256,(R Z7717 u119 119),(R u71 Z328 71)⟩,⟨(R Z1234 u96 96),Z4942,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2126 121),Z5491,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6818,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5030,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u46 Z2299 46),(R Z5630 u96 96),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3441,Z6926,Z3441,Z3441⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4782 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1768,Z5155,Z1768,Z1768⟩,⟨(R (R Z2503 u110 110) u128 128),Z5738,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3670,Z7167,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4020 u12 12) u76 76),(R Z7484 u116 116),(R Z162 u12 12)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z4870 u12 12) u76 76),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5389,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,Z5855,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z363 71),Z4316,Z7777,(R u71 Z363 71)⟩,⟨(R u82 Z1322 82),(R Z4966 u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2198,(R Z5519 u96 96),Z2198,Z2198⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z6853,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z651 u79 79),Z4716,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1597,Z5052,Z1597,Z1597⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5654 u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,(R Z6990 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u82 Z904 82),(R (R Z4798 u12 12) u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R Z1816 u100 100),Z5201,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2550 121),Z5767,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3776,Z7258,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,Z7337,(R u1 Z15 1)⟩,⟨Z950,(R (R Z4820 u12 12) u76 76),Z950,Z950⟩,⟨Z1837,Z5272,Z1837,Z1837⟩,⟨Z2655,Z5788,Z2655,Z2655⟩⟩,⟨⟨Z265,Z4100,(R Z7622 u119 119),Z265⟩,⟨(R u71 Z1158 71),(R (R Z4890 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z5439 u96 96),Z2052,Z2052⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),Z6732,(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4412,(R Z7801 u116 116),(R u65 Z431 65)⟩,⟨(R Z1391 u92 92),(R Z4991 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2237,Z5586,Z2237,Z2237⟩,⟨Z3326,(R Z6876 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4749 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),Z5100,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,(R Z5691 u100 100),Z2427,Z2427⟩,⟨Z3589,Z7059,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R Z7387 u119 119),(R u65 Z32 65)⟩,⟨(R u28 Z987 28),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1908,Z5317,Z1908,Z1908⟩,⟨Z2675,Z5817,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z306 7),Z4184,Z7675,(R u7 Z306 7)⟩,⟨Z1207,Z4914,Z1207,Z1207⟩,⟨Z2083,Z5471,Z2083,Z2083⟩,⟨Z3018,Z6776,Z3018,Z3018⟩⟩,⟨⟨(R Z492 u76 76),(R Z4500 u100 100),(R Z7831 u119 119),(R Z492 u76 76)⟩,⟨Z1464,Z5013,Z1464,Z1464⟩,⟨Z2269,(R Z5610 u96 96),Z2269,Z2269⟩,⟨Z3386,Z6897,Z3386,Z3386⟩⟩,⟨⟨Z782,(R (R Z4767 u12 12) u76 76),Z782,Z782⟩,⟨Z1746,(R Z5133 u100 100),Z1746,Z1746⟩,⟨Z2454,Z5714,Z2454,Z2454⟩,⟨Z3642,Z7137,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3987 u12 12) u76 76),Z7461,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1047,(R (R Z4858 u12 12) u76 76),Z1047,Z1047⟩,⟨Z1957,(R Z5351 u96 96),Z1957,Z1957⟩,⟨(R (R Z2740 u54 54) u61 61),Z5842,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,(R Z4266 u100 100),(R Z7721 u116 116),Z334⟩,⟨(R u121 Z1265 121),(R Z4953 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2147 46),Z5495,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3056 121),(R Z6827 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z615,Z4640,Z615,Z615⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5036,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2332,(R Z5636 u96 96),Z2332,Z2332⟩,⟨Z3447,Z6934,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4786 u12 12) u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5176,Z1782,Z1782⟩,⟨Z2507,Z5750,Z2507,Z2507⟩,⟨Z3696,Z7182,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4024 u12 12) u76 76),(R Z7576 u116 116),(R Z166 u12 12)⟩,⟨(R u82 Z1108 82),(R (R Z4874 u12 12) u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1996 7),Z5402,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z5860,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z367 71),Z4330,(R Z7781 u119 119),(R u71 Z367 71)⟩,⟨(R u28 Z1343 28),Z4973,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2214,Z5543,Z2214,Z2214⟩,⟨(R (R Z3232 u61 61) u64 64),Z6857,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4733 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5071,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5661 u100 100),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3524,Z7005,Z3524,Z3524⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4802 u12 12) u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1821,Z5225,Z1821,Z1821⟩,⟨(R (R Z2581 u54 54) u58 58),Z5771,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3783,Z7275,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7352 u119 119),(R u65 Z20 65)⟩,⟨Z964,(R (R (R Z4827 u12 12) u76 76) u96 96),Z964,Z964⟩,⟨Z1879,Z5276,Z1879,Z1879⟩,⟨(R (R Z2662 u116 116) u119 119),Z5794,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨Z271,Z4124,Z7637,Z271⟩,⟨(R u71 Z1169 71),(R (R Z4894 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z5452 u100 100),Z2058,Z2058⟩,⟨(R u57 Z2940 57),Z6751,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4440 u96 96),(R Z7813 u116 116),(R Z461 u12 12)⟩,⟨(R u28 Z1398 28),(R Z4997 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2241,(R (R Z5593 u96 96) u100 100),Z2241,Z2241⟩,⟨Z3353,(R (R Z6883 u116 116) u119 119),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4754 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5108,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2432,(R Z5696 u100 100),Z2432,Z2432⟩,⟨Z3595,Z7064,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7425,(R u1 Z36 1)⟩,⟨(R u82 Z997 82),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1919,(R Z5327 u96 96),Z1919,Z1919⟩,⟨Z2679,Z5822,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z316 7),(R Z4204 u96 96),(R Z7683 u116 116),(R u7 Z316 7)⟩,⟨Z1220,Z4919,Z1220,Z1220⟩,⟨(R u57 Z2100 57),Z5476,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),Z6806,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4524,(R Z7844 u116 116),(R Z517 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5017,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2289 u100 100),(R Z5614 u96 96),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3413,Z6901,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4773 u12 12) u76 76),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1758,Z5138,Z1758,Z1758⟩,⟨Z2463,Z5723,Z2463,Z2463⟩,⟨Z3649,(R Z7143 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3992 u12 12) u76 76),(R Z7472 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z4862 u12 12) u76 76),Z1070,Z1070⟩,⟨(R (R Z1974 u110 110) u118 118),Z5365,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z5846,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4284,(R (R Z7732 u116 116) u119 119),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z4958,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z5505,Z2171,Z2171⟩,⟨(R u121 Z3060 121),Z6835,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,Z4684,Z625,Z625⟩,⟨Z1557,Z5040,Z1557,Z1557⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5640 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,Z6939,Z3472,Z3472⟩⟩,⟨⟨(R u82 Z891 82),(R (R Z4790 u12 12) u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1790,Z5181,Z1790,Z1790⟩,⟨(R u57 Z2521 57),Z5756,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3739,Z7220,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4032 u12 12) u76 76),(R Z7586 u116 116),(R (R Z191 u76 76) u100 100)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R (R Z4878 u12 12) u76 76),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u71 Z2012 71),Z5424,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2850,Z5866,Z2850,Z2850⟩⟩,⟨⟨Z387,Z4352,(R Z7785 u116 116),Z387⟩,⟨(R u28 Z1349 28),(R (R Z4979 u96 96) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2221,Z5548,Z2221,Z2221⟩,⟨Z3256,Z6863,Z3256,Z3256⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4737 u12 12) u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1614,Z5079,Z1614,Z1614⟩,⟨Z2401,(R Z5668 u100 100),Z2401,Z2401⟩,⟨Z3534,Z7010,Z3534,Z3534⟩⟩,⟨⟨(R u82 Z914 82),(R (R Z4806 u12 12) u76 76),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1825,(R Z5239 u96 96),Z1825,Z1825⟩,⟨(R (R (R Z2586 u18 18) u54 54) u58 58),Z5776,(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R (R Z2586 u18 18) u54 54) u58 58)⟩,⟨Z3789,Z7287,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,Z7366,(R u65 Z24 65)⟩,⟨Z969,(R (R (R Z4831 u12 12) u76 76) u96 96),Z969,Z969⟩,⟨Z1895,Z5301,Z1895,Z1895⟩,⟨Z2667,Z5800,Z2667,Z2667⟩⟩,⟨⟨Z294,Z4136,(R Z7658 u116 116),Z294⟩,⟨Z1194,(R (R Z4899 u12 12) u76 76),Z1194,Z1194⟩,⟨Z2071,Z5460,Z2071,Z2071⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6758,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,(R Z4462 u96 96),(R Z7822 u119 119),Z484⟩,⟨(R u28 Z1405 28),Z5005,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2245,(R Z5600 u96 96),Z2245,Z2245⟩,⟨Z3372,Z6888,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4758 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,(R Z5118 u96 96),Z1715,Z1715⟩,⟨Z2439,(R Z5703 u100 100),Z2439,Z2439⟩,⟨Z3609,Z7073,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7440,(R u1 Z42 1)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z4847 u12 12) u76 76) u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1923,(R Z5342 u96 96),Z1923,Z1923⟩,⟨Z2683,Z5828,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z321 71),Z4244,(R Z7703 u116 116),(R u71 Z321 71)⟩,⟨(R Z1229 u96 96),Z4936,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2119 121),Z5482,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6812,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4610,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u94 Z1481 94),Z5024,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5624 u96 96),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3425,Z6920,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R (R Z4777 u12 12) u76 76),(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R Z1762 u100 100),Z5149,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2487,Z5732,Z2487,Z2487⟩,⟨Z3663,Z7159,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4002 u12 12) u76 76) u100 100),(R Z7478 u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R (R Z4866 u12 12) u76 76),Z1075,Z1075⟩,⟨(R u7 Z1981 7),Z5377,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2771 u119 119) u125 125),Z5850,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4304,Z7772,(R u7 Z343 7)⟩,⟨Z1282,Z4962,Z1282,Z1282⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5511 u96 96),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6849,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u79 79),Z4700,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1566,Z5046,Z1566,Z1566⟩,⟨(R Z2347 u125 125),(R Z5649 u96 96),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3501,Z6965,Z3501,Z3501⟩⟩,⟨⟨(R u82 Z899 82),(R (R Z4794 u12 12) u76 76),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1808,Z5190,Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z5761,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3756,Z7231,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4046 u12 12) u76 76),Z7602,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4882 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5431 u96 96) u100 100),Z2030,Z2030⟩,⟨Z2885,Z5872,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R Z7789 u116 116),(R u65 Z415 65)⟩,⟨Z1381,(R Z4983 u96 96),Z1381,Z1381⟩,⟨Z2225,Z5559,Z2225,Z2225⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z6867 u116 116),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4741 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u1 Z1663 1),Z5086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2406,(R Z5673 u100 100),Z2406,Z2406⟩,⟨Z3550,Z7024,Z3550,Z3550⟩⟩,⟨⟨Z926,(R (R Z4810 u12 12) u76 76),Z926,Z926⟩,⟨Z1829,(R Z5248 u100 100),Z1829,Z1829⟩,⟨Z2619,Z5780,Z2619,Z2619⟩,⟨Z3801,Z7298,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34903 ok34903)
