import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s40932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 5682272796012252938260) (lf 57349)) (node (lf 1335331) (lf 1117009265149542484) (lf 8560199086184591867974) (lf 1335331)) (node (lf 12819325111) (lf 981883680853655604) (lf 12819325111) (lf 12819325111)) (node (lf 1810589) (lf 134700107415572) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 3490125) (lf 6789149499130388987926) (lf 1138699)) (node (lf 8633913991695749628042) (lf 918820090991411228) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 98531217821735768159698950) (lf 864793387868880954) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780423) (lf 134702523334712) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 401425) (lf 3408249) (lf 1044925280483049504) (lf 401425)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 8634112159970596012096) (lf 1695823) (lf 1695823)) (node (lf 7584210993) (lf 909801896485847048) (lf 7584210993) (lf 7584210993))) (node (node (lf 14564139145) (lf 864785695783780396) (lf 7305766428382346068006) (lf 14564139145)) (node (lf 1405158271937331252) (lf 8855256905078282829868) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 65426780905495) (lf 9150639019429028773972) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577716415) (lf 675616912067182604) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1335429) (lf 3391789) (lf 882786895388737556) (lf 1335429)) (node (lf 55528894341157) (lf 94568469331996) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 8855401024664405458996) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070935) (lf 1103489671180615706) (lf 14967070935) (lf 14967070935))) (node (node (lf 86321394720901) (lf 3490135) (lf 7231979443291280621590) (lf 86321394720901)) (node (lf 103915728511141) (lf 9150548916650155622428) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 7822338323837052616762) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 5534653800828964536328) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 819740903416971292) (lf 972878680487821344) (lf 12013723795)) (node (lf 31339638464533) (lf 15435874376) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583932489) (lf 1035944469373550664) (lf 7583932489) (lf 7583932489)) (node (lf 2023669) (lf 7231889363602151653384) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 1035926879402246196) (lf 7453376411968333201450) (lf 120409073868947)) (node (lf 32439015923739) (lf 981879282807144492) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804116066455) (lf 9150639028225121796196) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 7969687071156861091852) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3227961) (lf 7305703368091958116372) (lf 4630585349)) (node (lf 30239724199971) (lf 8855211860285916020764) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161600707) (lf 7822284278442500816950) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1103490771363348516) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 3342687) (lf 765696601867157530) (lf 253963)) (node (lf 7449468971) (lf 131952938975276) (lf 7449468971) (lf 7449468971)) (node (lf 58829979639883) (lf 981890277923422272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 6789068426640514777096) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12147990677) (lf 12080021515) (lf 118754638495776) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 131955623329876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1080989262411497544) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 7305766411889671651336) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230805) (lf 1080966172666970123) (lf 891809490625151024) (lf 121506572230805)) (node (lf 846779546229620890) (lf 9150638997438796218412) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711885015) (lf 1103489669972656136) (lf 16711885015) (lf 16711885015)) (node (lf 3260685) (lf 738667312084975628) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1105927) (lf 3178821) (lf 972858890755178516) (lf 1105927)) (node (lf 58827831861283) (lf 8855256896282189807644) (lf 58827831861283) (lf 58827831861283)) (node (lf 125908377247941) (lf 8855355989767643299894) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 1103489672254357546) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1433735) (lf 3506539) (lf 7305703371390492999706) (lf 1433735)) (node (lf 11216124826914795126800) (lf 105565330604086) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1679437) (lf 8486457142587358347328) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 8191029983444245594120) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14429642899) (lf 15301640203) (lf 7969876235535350530084) (lf 14429642899)) (node (lf 105015642841239) (lf 136354743648356) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 9150566957436944203852) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 112159514787912) (lf 7305793463174249873470) (lf 4228112407)) (node (lf 35738356211759) (lf 8412553066105004310580) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733373595) (lf 1103490769752735756) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 7010591487311040937996) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548869) (lf 3162407) (lf 675621315348185108) (lf 548869)) (node (lf 11208532131) (lf 1117010364661170262) (lf 999907976310145094) (lf 11208532131)) (node (lf 12819292319) (lf 1116991671688036404) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1103475377260806166) (lf 1826911) (lf 1826911))) (node (node (lf 614411) (lf 3260753) (lf 765694407407386646) (lf 614411)) (node (lf 24741897609229) (lf 1026906483658915868) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035941177349128326) (lf 8412580091001303466042) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 1103492972534120516) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 96766755176584) (lf 3539321) (lf 792726996127137824) (lf 96766755176584)) (node (lf 3959873587) (lf 117660629778496) (lf 3959873587) (lf 3959873587)) (node (lf 909391) (lf 9150666030031676768320) (lf 909391) (lf 909391)) (node (lf 1974504) (lf 74774172925960) (lf 1974504) (lf 1974504))) (node (node (lf 972878684649324680) (lf 1116987273641295879) (lf 7453376409769309945894) (lf 972878684649324680)) (node (lf 12416639157) (lf 9150422824656682041388) (lf 12416639157) (lf 12416639157)) (node (lf 122610110882003) (lf 9150611998930776129622) (lf 122610110882003) (lf 122610110882003)) (node (lf 1818814) (lf 7453160222693544607756) (lf 1818814) (lf 1818814)))) (node (node (node (lf 1597575) (lf 3211569) (lf 81371242692628) (lf 1597575)) (node (lf 125905692565667) (lf 10469572636) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115624304816) (lf 9150566944242804670516) (lf 106115624304816) (lf 106115624304816)) (node (lf 14899970264) (lf 134701583253536) (lf 14899970264) (lf 14899970264))) (node (node (lf 112711552868493) (lf 3277145) (lf 7453367393773962166294) (lf 112711552868493)) (node (lf 846773498580123812) (lf 9150620974244193681436) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 4899512329) (lf 9150539925943575281722) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642343) (lf 6272523563778688778248) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 954848891969896476) (lf 972881979022753824) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 116561923440716) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1513271052682756112) (lf 981902372551442504) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 2023651) (lf 6789194527430081380360) (lf 2023651) (lf 2023651))) (node (node (lf 8043618171440365453450) (lf 918834388870463542) (lf 972870985383084074) (lf 8043618171440365453450)) (node (lf 1414162721943142426) (lf 7822338316140471222316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076770979996205891734) (lf 9150666053121420951658) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 792710503452639244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7231952420594004721684) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 7084360458003596869660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 8486367065097252634678) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1103509463061299236) (lf 15772442819) (lf 15772442819))) (node (node (lf 647199) (lf 3424613) (lf 891797393312579610) (lf 647199)) (node (lf 11879702699) (lf 105565196386356) (lf 11879702699) (lf 11879702699)) (node (lf 99740291233317385788735498) (lf 1080969471201968192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 8559955857719852957704) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14295670933) (lf 12483354682) (lf 747687705479266340) (lf 14295670933)) (node (lf 34638441930791) (lf 126458199326806) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1117019159478976584) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 8560172030501967134728) (lf 7986798647) (lf 7986798647))) (node (node (lf 990878240020267148) (lf 918839886428602432) (lf 855785091652632632) (lf 990878240020267148)) (node (lf 12685107373) (lf 819754093060210740) (lf 12685107373) (lf 12685107373)) (node (lf 1777877) (lf 1103509461182251016) (lf 1777877) (lf 1777877)) (node (lf 3211535) (lf 6789167508031340363788) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3162439) (lf 7010456384819777716246) (lf 581639)) (node (lf 102816082665643) (lf 8855274910680699322396) (lf 102816082665643) (lf 102816082665643)) (node (lf 954875284410613892) (lf 8855392018564662329398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1099005867797004484) (lf 1103483075587145776) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1695919) (lf 3285391) (lf 8560117997202043240474) (lf 1695919)) (node (lf 132503030849709) (lf 119858981978166) (lf 132503030849709) (lf 132503030849709)) (node (lf 5167947789) (lf 8043744292016778559552) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929839) (lf 6125012661583527231496) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615985488019) (lf 15704580202) (lf 8560181053094384680996) (lf 100615985488019)) (node (lf 135802505322647) (lf 131957099724906) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307415701) (lf 9150639015030982262860) (lf 119311307415701) (lf 119311307415701)) (node (lf 8120901689) (lf 6272559594774731063308) (lf 8120901689) (lf 8120901689))) (node (node (lf 12819095707) (lf 128652189450312) (lf 7453376426261984362564) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 7527136372163099492404) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 1103509461450686476) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 8560117989505461846028) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 7010456383720266088468) (lf 548875)) (node (lf 11476983971) (lf 1080983764853276683) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228129) (lf 7896161325630509187124) (lf 35738356228129) (lf 35738356228129)) (node (lf 1576312102153994270) (lf 1103490770423824406) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 1663115) (lf 3391829) (lf 7969786155846221561878) (lf 1663115)) (node (lf 1351104630041640972) (lf 1116978477548503068) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 4899528773) (lf 954865381221662778) (lf 4899528773) (lf 4899528773)) (node (lf 127008828350631) (lf 134703328641092) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3422724115) (lf 3383707) (lf 882802288551657504) (lf 3422724115)) (node (lf 12148170899) (lf 128655746220096) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 1026932871938015304) (lf 6375989319) (lf 6375989319)) (node (lf 16175136944) (lf 6494001586253917896712) (lf 16175136944) (lf 16175136944))) (node (node (lf 50031738724379) (lf 837768490630152203) (lf 7231916403891613597738) (lf 50031738724379)) (node (lf 12953526453) (lf 8043645201829859950636) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 9150639020528540401750) (lf 135804250415303) (lf 135804250415303)) (node (lf 925761) (lf 6051225687487578062860) (lf 925761) (lf 925761)))) (node (node (node (lf 1335443) (lf 3375413) (lf 8560027921910960783380) (lf 1335443)) (node (lf 125905692565637) (lf 119857237147676) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 9150639001836842729524) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 134703462531104) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 7453376400973216923670) (lf 6346382602072256233604)) (node (lf 846773498580074636) (lf 102266124582956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7047159881) (lf 9150611983537613340730) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 7305541231908302716936) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182836931262867980292) (lf 1053928084040663068) (lf 999906875724562464) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 128656551526476) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1080981565829988424) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7010591485112017682440) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1035927976698888203) (lf 7305766433879904206896) (lf 18143888236557)) (node (lf 103916399583387) (lf 9150503889449974857772) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882133) (lf 1103466580228128776) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 891789696731185164) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 7453367392674450538516) (lf 11074084997)) (node (lf 819750800901554310) (lf 9150395794262824747036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 55531042054213) (lf 918834384642572342) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139264581) (lf 1103483074916057126) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1187975) (lf 3408231) (lf 7231862351899992031258) (lf 1187975)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (node (lf 129206375243971) (lf 8043699256020504772672) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098570) (lf 6051207670890045292552) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 47832447049751) (lf 12886040640) (lf 7231916400593078714404) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 125358956118106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 8043735291414593568844) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 8191246156226359771144) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302559) (lf 981890281211904064) (lf 7453376419664914595896) (lf 1302559)) (node (lf 12953559197) (lf 8412535051706494795828) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 1103466580496564236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 8560054939110678544396) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3293511) (lf 855766396733489174) (lf 1630343)) (node (lf 129205167038635) (lf 7822284264148849655836) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026937276964839556) (lf 9150548930943806783542) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099005867796758692) (lf 1103509463866605616) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 2214731789) (lf 3359091) (lf 8560172040397571784730) (lf 2214731789)) (node (lf 132503030833297) (lf 131953610063926) (lf 132503030833297) (lf 132503030833297)) (node (lf 121509793849485) (lf 9150548936441364922432) (lf 121509793849485) (lf 121509793849485)) (node (lf 110620845065368920025317422) (lf 7453178234893030866952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416376981) (lf 16107044875) (lf 7010591501604692099110) (lf 12416376981)) (node (lf 9076626847213796245654) (lf 7084360466799689891884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 8855401042256591503444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933528) (lf 7231790286609372577804) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14966841503) (lf 1117004865827602439) (lf 891820485741428804) (lf 14966841503)) (node (lf 106115691405471) (lf 8412580087702768582708) (lf 106115691405471) (lf 106115691405471)) (node (lf 990912328639266970) (lf 1103472078591655956) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 882782500161093644) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 7969687075554907602964) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1117019159478976523) (lf 15235113123) (lf 15235113123)) (node (lf 4362543137) (lf 9150539922645040398388) (lf 4362543137) (lf 4362543137)) (node (lf 1827031) (lf 134700509429786) (lf 1827031) (lf 1827031))) (node (node (lf 42334217805837) (lf 3539285) (lf 7305739397988488773654) (lf 42334217805837)) (node (lf 97318390292621) (lf 8855392004271011168284) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 1035930175722291258) (lf 5973286983) (lf 5973286983)) (node (lf 1044962122311188646) (lf 1103509466550960216) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403094675) (lf 112159246352395) (lf 96764405612576) (lf 10403094675)) (node (lf 12550824099) (lf 14227767368) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 1117004865827602504) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 918833285130780683) (lf 7305739408983605051434) (lf 102815008792731)) (node (lf 1116998273120780468) (lf 9150449846254446313516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 118211661586583) (lf 8855491117547673960538) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 6789095450437302304780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3506485) (lf 7305676346494193844244) (lf 1089541)) (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624713411) (lf 8855274924974350483510) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 16442572832) (lf 7181459491) (lf 7181459491))) (node (node (lf 7527046286980775231620) (lf 3162463) (lf 909809595483504662) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 116559775957036) (lf 4228259887) (lf 4228259887)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 5534689829625983565832) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12147925139) (lf 11543830572) (lf 972886377069330464) (lf 12147925139)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586627) (lf 1080983764853276744) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 8191183105831576469512) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635340) (lf 102263910105146) (lf 7969876242132420296752) (lf 1279039888305635340)) (node (lf 102816351084699) (lf 9150548925446248644652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549304248486510664) (lf 1103475376321282056) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326217) (lf 6789140486433576091660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3277119) (lf 7969885233938512265236) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 7527091322972686172188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904068) (lf 1035927976699035702) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603338648727339044) (lf 1103509463195516966) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1302667) (lf 3359083) (lf 7305658335394219212826) (lf 1302667)) (node (lf 62125695688749) (lf 128654940913716) (lf 62125695688749) (lf 62125695688749)) (node (lf 8634004080183119200394) (lf 9150503900445091135552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 6789077433839769534472) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10256777044239291965446) (lf 14228185172) (lf 8560118002699601379364) (lf 10256777044239291965446)) (node (lf 135802505339063) (lf 136354072559706) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531272257522515988) (lf 8855401037858544992332) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023607) (lf 8560262102494514708488) (lf 2023607) (lf 2023607))) (node (node (lf 6375612447) (lf 1053947875249963072) (lf 8560199078488010473528) (lf 6375612447)) (node (lf 7084401006900703232156) (lf 7084387492795500675124) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1558295504352788506) (lf 1103475376589717516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 7305703363693911605260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 82470754320406) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 8486367050803601473564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687899719) (lf 8855473083357955145782) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616103) (lf 1103492971728814136) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3506547) (lf 891797395997245466) (lf 3288473609)) (node (lf 1080961229026328720) (lf 116560715481146) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 112713499443340) (lf 9150566950839874437184) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 792708304429383688) (lf 1974385) (lf 1974385))) (node (node (lf 14564139159) (lf 16643981323) (lf 7969822193439333613606) (lf 14564139159)) (node (lf 35737953558581) (lf 7084369473998944649260) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 9150611997831264501844) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 8191020978444014092300) (lf 2007261) (lf 2007261))) (node (node (lf 1297054836638056464) (lf 1026937269984591883) (lf 972885279034245188) (lf 1297054836638056464)) (node (lf 12953575599) (lf 9150449850652492824628) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 1103486372243030036) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 891789699415851020) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 6493929535256949604372) (lf 90117)) (node (lf 2617548835) (lf 1035945571099918422) (lf 909835983762571334) (lf 2617548835)) (node (lf 12819325103) (lf 1026919677798449204) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 134700240994326) (lf 14832804045) (lf 14832804045))) (node (node (lf 106507) (lf 3178833) (lf 7305658333195195957270) (lf 106507)) (node (lf 1417261) (lf 954848888547246108) (lf 1417261) (lf 1417261)) (node (lf 127007486173379) (lf 7527136375461634375738) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808136231) (lf 1103500668712976446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 3449251) (lf 828753594659684384) (lf 9731940489)) (node (lf 3691421747) (lf 12885491776) (lf 3691421747) (lf 3691421747)) (node (lf 647243) (lf 8855473088855513284672) (lf 647243) (lf 647243)) (node (lf 925801) (lf 972852292208558088) (lf 925801) (lf 925801))) (node (node (lf 101165137297544) (lf 94567328710700) (lf 7305793449980110340134) (lf 101165137297544)) (node (lf 11511308769138242404404) (lf 9150404810258172526636) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 103367511432038939215151174) (lf 9150666041026793046100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2015454) (lf 6493929530858903093260) (lf 2015454) (lf 2015454)))) (node (node (node (lf 1597573) (lf 3440941) (lf 891794094777696276) (lf 1597573)) (node (lf 10773348923200854310916) (lf 98966515908636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171377) (lf 9150548929844295155764) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038159) (lf 1103490770692259866) (lf 14967038159) (lf 14967038159))) (node (node (lf 95117487743109) (lf 3178841) (lf 7969849206241004863510) (lf 95117487743109)) (node (lf 97318390243469) (lf 8855419025868775440412) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 8855355991966666555450) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243941) (lf 5682227753418909384712) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 864776894657298443) (lf 1044936275599491104) (lf 14161207443)) (node (lf 1387139475112869924) (lf 15704342600) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 7583899665) (lf 1053958868151468104) (lf 7583899665) (lf 7583899665)) (node (lf 2007267) (lf 7305676339897124077576) (lf 2007267) (lf 2007267))) (node (node (lf 6862900449933387776138) (lf 1080962874132037643) (lf 7969885246033140170794) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 1026915279751938092) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798002144061571270) (lf 9150666049822886068324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 738667307118886924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 7969786154746709934100) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 9150359765465805717532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 7896071254737473241142) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 1103492970386636836) (lf 15772475619) (lf 15772475619))) (node (node (lf 385035) (lf 3514795) (lf 828746997589868570) (lf 385035)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 99739700883462732043010058) (lf 1026926274868215872) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 7231790284410349322248) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14295474325) (lf 12080734260) (lf 127550731649056) (lf 14295474325)) (node (lf 9002857885867424645268) (lf 136353669906516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1117018059967332424) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7305793433487435923464) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186381) (lf 1116994971498381370) (lf 972874283917967408) (lf 103914386186381)) (node (lf 855786745484361882) (lf 9150666019036560490540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777879) (lf 1103490769484300296) (lf 1777879) (lf 1777879)) (node (lf 3293453) (lf 6789149493632830849036) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73735) (lf 3195205) (lf 1044916484793237524) (lf 73735)) (node (lf 90067113590792198824411146) (lf 9150404801462079504412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840311429) (lf 9150503894947532996662) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 1103490771766001706) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695879) (lf 3162479) (lf 7010591495007622332442) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 12214403126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5167996997) (lf 8634031095177303195712) (lf 5167996997) (lf 5167996997)) (node (lf 129207784521898) (lf 8559964864919107715080) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12282224791) (lf 15301959780) (lf 8560172045895129923620) (lf 12282224791)) (node (lf 100617327796375) (lf 128658296356966) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530389) (lf 9150611993433217990732) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147449) (lf 666609712812425228) (lf 8121147449) (lf 8121147449))) (node (node (lf 6375596055) (lf 117653516124167) (lf 8560172060188781084734) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 8855274923874838855732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066955) (lf 1103492968776024076) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 7231952416195958210572) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3211559) (lf 6125012668180596998164) (lf 548871)) (node (lf 11476967587) (lf 1026940568519524363) (lf 1044943972583931974) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 8486421107193269551156) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909938719) (lf 1103483073842315286) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1155211) (lf 3293521) (lf 7010555464011580047382) (lf 1155211)) (node (lf 26941055082509) (lf 1035913683047874588) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 8855301948771138011194) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 1103500669115629636) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1204243) (lf 3187075) (lf 891806189405683744) (lf 1204243)) (node (lf 12282405043) (lf 119859653066816) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 954875276826345544) (lf 5302214727) (lf 5302214727)) (node (lf 16175136944) (lf 6789140484234552836104) (lf 16175136944) (lf 16175136944))) (node (node (lf 118759605059720) (lf 1116987274648551468) (lf 7969885243834116915238) (lf 118759605059720)) (node (lf 136901614297269) (lf 864785691287486508) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441748167) (lf 8855473100950141190230) (lf 119311441748167) (lf 119311441748167)) (node (lf 16510599358) (lf 7969669056758351577100) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1204363) (lf 3244337) (lf 7231862348601457147924) (lf 1204363)) (node (lf 125906229436579) (lf 112160655638556) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115624272048) (lf 9150611980239078457396) (lf 106115624272048) (lf 106115624272048)) (node (lf 1818844) (lf 134702522892320) (lf 1818844) (lf 1818844))) (node (node (lf 95118293049477) (lf 3342681) (lf 7969876227838769135638) (lf 95118293049477)) (node (lf 792728653582860428) (lf 8855491083462813499420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57730333745221) (lf 8855401027962940342330) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 6493884492663606050824) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 963856091224653852) (lf 104460987121696) (lf 1220629)) (node (lf 103916265447603) (lf 117661435084876) (lf 103916265447603) (lf 103916265447603)) (node (lf 1513271052682723344) (lf 1026938369496236104) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635))) (node (node (lf 8043618172539877081226) (lf 981884780365135883) (lf 7969822198936891752496) (lf 8043618172539877081226)) (node (lf 11584834533905444192282) (lf 7896125292435443646508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798002144061472918) (lf 1103458883646619656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3547567) (lf 828739301008474124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 7305739396888977145876) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 810733699665920028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336097181763) (lf 8633941017687197483062) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442787) (lf 134701181157412) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 3457381) (lf 972862187813208090) (lf 647215)) (node (lf 11879702695) (lf 12080185396) (lf 11879702695) (lf 11879702695)) (node (lf 113813212455107) (lf 1116998268757803072) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355549880548) (lf 666607519023661064) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 117110136283269) (lf 12483387450) (lf 6789167521225479897124) (lf 117110136283269)) (node (lf 34638441930775) (lf 128657222615126) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1080992560946430024) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 882780301137838088) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651873428) (lf 954868679756480523) (lf 7305793459875714990136) (lf 990895282651873428)) (node (lf 12685107357) (lf 7527091336166825705524) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 134699302109192) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 7231889365801174908940) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122439) (lf 3211591) (lf 7305604289999667413014) (lf 1122439)) (node (lf 129204361732267) (lf 9150422815860589019164) (lf 129204361732267) (lf 129204361732267)) (node (lf 1026932878448541828) (lf 9150539923744552026166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099005867797004452) (lf 1103489672657010736) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 7600842271574581133446) (lf 3309935) (lf 828747001213943834) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 125356540198966) (lf 132504104607919) (lf 132504104607919)) (node (lf 1495237412451287052) (lf 8412679173491640680512) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897071) (lf 6789095448238279049224) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782145171) (lf 15704612970) (lf 8560199067492894195748) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 136355146301546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 9150666036628746534988) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543862660726840) (lf 6493920523659648335884) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966579355) (lf 131948912115719) (lf 7969885260326791331908) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 7822284277342989189172) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867210) (lf 134699570544652) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7305793435686459179020) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 7231817312605183361044) (lf 286739)) (node (lf 12013854883) (lf 1117012563684425818) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 8043735278220454035508) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070935) (lf 1103500666028621846) (lf 14967070935) (lf 14967070935))) (node (node (lf 1155085) (lf 3424597) (lf 8560081966206000955414) (lf 1155085)) (node (lf 1351106279510409228) (lf 8633995046589074866204) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933166964805) (lf 963872580610621498) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 1103509465343000646) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5570207763) (lf 3342721) (lf 891809487940616224) (lf 5570207763)) (node (lf 12550856883) (lf 131954281152576) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 1035940071326974024) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 6789149491433807593480) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 864790093561856052) (lf 7305703380186586021930) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 8412580083304722071596) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441649815) (lf 9150666042126304673878) (lf 119311441649815) (lf 119311441649815)) (node (lf 211114286514240) (lf 6125012663782550487052) (lf 211114286514240) (lf 211114286514240)))) (node (node (node (lf 1597587) (lf 3391797) (lf 6789149498030877360148) (lf 1597587)) (node (lf 125906229436549) (lf 125354795368476) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033730115) (lf 9150666023434607001652) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 134703730999328) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 3473755) (lf 7969885235038023893014) (lf 7526974222789667537028)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 5973286921) (lf 9150620990736868098106) (lf 5973286921) (lf 5973286921)) (node (lf 66527500738633) (lf 7453115184498247565320) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981046450943836164) (lf 1080949679992307723) (lf 1044942872669356064) (lf 10182981046450943836164)) (node (lf 103916265447589) (lf 131955086458956) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 1117010363385823304) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7231952413996934955016) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1053942377691824182) (lf 7969849220534656024624) (lf 15944730714125)) (node (lf 105015911276715) (lf 7896161321232462676012) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882121) (lf 134699301470216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 972854491231813644) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 1035923583015338118) (lf 6863008536317934354460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 954863182198407222) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531981545509) (lf 1103489671985922086) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302673) (lf 3457383) (lf 7305649328194964455450) (lf 1302673)) (node (lf 12819226791) (lf 119858847760436) (lf 12819226791) (lf 12819226791)) (node (lf 129207314784459) (lf 8412634137495366893632) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098538) (lf 6124994647185017716744) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10256632915856606773254) (lf 1105992) (lf 8560081973902582349860) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 126458467762266) (lf 101717107957927) (lf 101717107957927)) (node (lf 46734814781461) (lf 8855392030659290234956) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 8560181037701221892104) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 1026926277485690944) (lf 7969885253729721565240) (lf 2214846491)) (node (lf 12685058221) (lf 8486322028001467220020) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275530) (lf 134699569905676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 765688909849247756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3342663) (lf 882787994900365334) (lf 1122313)) (node (lf 102816082649251) (lf 7896071240443822080028) (lf 102816082649251) (lf 102816082649251)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103486374658949176) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3391859) (lf 7453376403172240179226) (lf 3288473613)) (node (lf 132504104607889) (lf 136351656640566) (lf 132504104607889) (lf 132504104607889)) (node (lf 121509793800333) (lf 8412697187890150195264) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666798638) (lf 693629116787933192) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14563860629) (lf 16107266160) (lf 7231952430489609371686) (lf 14563860629)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834291348) (lf 9150548947436481200212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121531563521933496) (lf 7305577262904345001996) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 999903581552459926) (lf 1117004867103031372) (lf 7969903274725300846660) (lf 999903581552459926)) (node (lf 12953575611) (lf 8486367063997741006900) (lf 12953575611) (lf 12953575611)) (node (lf 999919527894007962) (lf 1103473178103300116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 7453376395475658784780) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 765693303332274196) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1117019160754192486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362477601) (lf 8043744285419708792884) (lf 4362477601) (lf 4362477601)) (node (lf 14967038111) (lf 1103472078994309146) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 7969822184643240591382) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 9150539909450900865052) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028807) (lf 1053944574500208698) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 134704670818392) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12013707411) (lf 126452897726475) (lf 855785088431357984) (lf 12013707411)) (node (lf 12550824083) (lf 14362001480) (lf 12550824083) (lf 12550824083)) (node (lf 14966972615) (lf 963886874261880904) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7453232278088559411208) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 963869285364187188) (lf 8560118005998136262698) (lf 102814874558611)) (node (lf 1531963) (lf 918828887084433452) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 9150639022727563657306) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3522869) (lf 765693307895758868) (lf 872488965)) (node (lf 1026919682161262724) (lf 6715389547731715719196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14161584323) (lf 9150422830154240180278) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1103473179177041956) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 3244383) (lf 972859990266806294) (lf 253969)) (node (lf 7449485359) (lf 117659287601196) (lf 7449485359) (lf 7449485359)) (node (lf 50033081294923) (lf 918839882200711232) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835916005) (lf 5682263782215928414216) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14295408787) (lf 11543085067) (lf 999907975236206624) (lf 14295408787)) (node (lf 9002857885867424759972) (lf 125358553464916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 1117012562409111624) (lf 6107586579) (lf 6107586579)) (node (lf 2007253) (lf 8560117987306438590472) (lf 2007253) (lf 2007253))) (node (node (lf 1279038238836817932) (lf 1026922976333217803) (lf 8560172052492199690288) (lf 1279038238836817932)) (node (lf 855787295844221098) (lf 9150566939844758159404) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1549304248486494280) (lf 1103478674856214536) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178765) (lf 7231862344203410636812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3309887) (lf 8191246162823429537812) (lf 11074183301)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 1053942375476953142) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134550210374361710628) (lf 134701315375142) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433739) (lf 3391851) (lf 6494019610548032061466) (lf 1433739)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058124478226456714) (lf 7896161332227578953792) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15772434634) (lf 7231799291609604079624) (lf 15772434634) (lf 15772434634))) (node (node (lf 84023517546408279781031942) (lf 14227767307) (lf 828752498772082724) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544182333624451366932) (lf 9150548943038434689100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577781975) (lf 999873891449683976) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595991) (lf 1080969473014235200) (lf 909828287181176888) (lf 2080595991)) (node (lf 1564735) (lf 837768491569725492) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 1103478675124649996) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162391) (lf 7969786150348663422988) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989884648439812) (lf 3342667) (lf 7231862349700968775702) (lf 1188989884648439812)) (node (lf 8633859947400709554314) (lf 8633941003393546321948) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98530627489893313900199942) (lf 9150620988537844842550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1103500668310323256) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139273) (lf 3539315) (lf 999883787054333978) (lf 139273)) (node (lf 8855301943827497320592) (lf 119859250413626) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 120960038027404) (lf 8634103152771341254720) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211049) (lf 828737101985218568) (lf 7584211049) (lf 7584211049))) (node (node (lf 12416360585) (lf 16644137080) (lf 8191183122324250886182) (lf 12416360585)) (node (lf 66524279136309) (lf 819749695013699628) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 8855473099850629562452) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007229) (lf 8559955859918876213260) (lf 2007229) (lf 2007229))) (node (node (lf 10625612834976808796176) (lf 1035944471588290644) (lf 8560289157077627813956) (lf 10625612834976808796176)) (node (lf 12953575583) (lf 918833285130944564) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 1103489670777962516) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 7969903243938975268876) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 7231799298206673846292) (lf 155653)) (node (lf 2885984291) (lf 1035945568885194763) (lf 8560262136579375169606) (lf 2885984291)) (node (lf 12819325087) (lf 1035926877187407924) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1103472078725873686) (lf 14832803997) (lf 14832803997))) (node (node (lf 221195) (lf 3211601) (lf 6494019608349008805910) (lf 221195)) (node (lf 26941055131685) (lf 963856087936204828) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023044291) (lf 7822284280641524072506) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 134702925987902) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11879456909) (lf 3473785) (lf 882796790993436704) (lf 11879456909)) (node (lf 3959857203) (lf 112163071557696) (lf 3959857203) (lf 3959857203)) (node (lf 647239) (lf 9150620994035402981440) (lf 647239) (lf 647239)) (node (lf 7584161841) (lf 999873890375434248) (lf 7584161841) (lf 7584161841))) (node (node (lf 118757323341960) (lf 1035922479140667403) (lf 7969876236634862157862) (lf 118757323341960)) (node (lf 1405189058732695604) (lf 7084387488397454164012) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 103367511432038939215151126) (lf 8855419057754612645974) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2015422) (lf 7231799293808627335180) (lf 2015422) (lf 2015422)))) (node (node (node (lf 1204359) (lf 3457325) (lf 972858889278324756) (lf 1204359)) (node (lf 10773348927598900822020) (lf 100066027552796) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 869299194305118384) (lf 8412697181293080428596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967087321) (lf 134701180551200) (lf 14967087321) (lf 14967087321))) (node (node (lf 95118293082253) (lf 3211609) (lf 855766399954960406) (lf 95118293082253)) (node (lf 103915728511117) (lf 9150566931048665137180) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286981) (lf 9150503897146556252218) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 630578716770140168) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 864776899690758172) (lf 882809985133166624) (lf 12013756563)) (node (lf 1387139475112869908) (lf 16107044936) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1513252360850833424) (lf 1080980466318344264) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 2007251) (lf 8560054936911655288840) (lf 2007251) (lf 2007251))) (node (node (lf 8043492070650799079562) (lf 1116991672963498036) (lf 8560181056392919564330) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 1080958476085690412) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8191327264458147414166) (lf 9150639029324633423974) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326211) (lf 747674506507845644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3309881) (lf 8560081965106489327636) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 6715425576528734748700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 8043645207327418089526) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 1103500666968145956) (lf 15504007363) (lf 15504007363))) (node (node (lf 385031) (lf 3375461) (lf 855768595756744730) (lf 385031)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (node (lf 99740291179273090748661770) (lf 1035933474257174592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 7305577260705321746440) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12147925125) (lf 12214919222) (lf 6789149506826970382372) (lf 12147925125)) (node (lf 1499191) (lf 119861129461846) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 1053968763756265544) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7453367386077380771848) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386137229) (lf 105557948628999) (lf 7305766438277950718008) (lf 103914386137229)) (node (lf 12953559227) (lf 6863008549512073887796) (lf 12953559227) (lf 12953559227)) (node (lf 16711885015) (lf 1103492968507588616) (lf 16711885015) (lf 16711885015)) (node (lf 3326221) (lf 7231871351402665394188) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3227973) (lf 693636808134836246) (lf 188423)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182341) (lf 8043735279319965663286) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1103500667370799146) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433759) (lf 3244399) (lf 7231952423892539605018) (lf 1433759)) (node (lf 11216124835161333678096) (lf 116560447045686) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5167996941) (lf 8855392024062220468288) (lf 5167996941) (lf 5167996941)) (node (lf 62129856929895) (lf 675614718278418440) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429708439) (lf 15436144742) (lf 7453376408669798318116) (lf 14429708439)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 8855473095452583051340) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 6051198665889813790732) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375858207) (lf 119856096297032) (lf 7969885257028256448574) (lf 6375858207)) (node (lf 11732417495893935570974) (lf 9150422829054728552500) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 122610245066907) (lf 1103500665357533196) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7305739392490930634764) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 6272586620770541846548) (lf 155659)) (node (lf 12013838499) (lf 1035947767908483083) (lf 972888577569128522) (lf 12013838499)) (node (lf 1581121) (lf 8855355988668131672116) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 1103486372377247766) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1269899) (lf 3342673) (lf 7231916392896497319958) (lf 1269899)) (node (lf 1351106279510458404) (lf 1053928081825792028) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1035945575865442438) (lf 9150449853951027707962) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805324288199) (lf 1103503967650562116) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1543675923) (lf 3219847) (lf 93465870680096) (lf 1543675923)) (node (lf 12550840499) (lf 125357211287616) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 963882476215304264) (lf 6375989323) (lf 6375989323)) (node (lf 1974448) (lf 7231862342004387381256) (lf 1974448) (lf 1974448))) (node (node (lf 118759605043336) (lf 1116987274916986924) (lf 6789194546121779052586) (lf 118759605043336)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881991) (lf 9150621006130030886998) (lf 122610110881991) (lf 122610110881991)) (node (lf 991345) (lf 8559964867118130970636) (lf 991345) (lf 991345)))) (node (node (node (lf 1335435) (lf 3260721) (lf 7305649324896429572116) (lf 1335435)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115490054320) (lf 9150620987438333214772) (lf 106115490054320) (lf 106115490054320)) (node (lf 1818840) (lf 134702925594656) (lf 1818840) (lf 1818840))) (node (node (lf 112710479093893) (lf 3359067) (lf 8560172038198548529174) (lf 112710479093893)) (node (lf 846773498580123788) (lf 9150638988642703196188) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933166948361) (lf 9150548933142830039098) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 6789032397843495747592) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46731190509573) (lf 981870486713761803) (lf 891820483057057824) (lf 46731190509573)) (node (lf 101716973740197) (lf 119860458373196) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513271052548505616) (lf 1035945568885194824) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 1286173) (lf 981884783653765174) (lf 8560118009296671146032) (lf 1286173)) (node (lf 105016045559979) (lf 8412634126500250615852) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 1103463281693196296) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 855760899175350284) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 8560117993903508357140) (lf 9463472261)) (node (lf 127005875298467) (lf 7822230220953321111580) (lf 127005875298467) (lf 127005875298467)) (node (lf 46734412161093) (lf 8855301946572114755638) (lf 46734412161093) (lf 46734412161093)) (node (lf 8634112179769926238370) (lf 1103475378334548006) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 3506533) (lf 6272631660065350516762) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 112162266251316) (lf 12819243183) (lf 12819243183)) (node (lf 120410416455883) (lf 7822338327135587500096) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 5682272789415183171592) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957683957892) (lf 12886007872) (lf 7231889378995314442276) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1117021358502264904) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 7453376393276635529224) (lf 2040055) (lf 2040055))) (node (node (lf 990895282651873420) (lf 963875882702389312) (lf 7453367412465659838520) (lf 990895282651873420)) (node (lf 12953559221) (lf 7896026217641687826484) (lf 12953559221) (lf 12953559221)) (node (lf 2040025) (lf 1103463281961631756) (lf 2040025) (lf 2040025)) (node (lf 3260687) (lf 7305676342096147333132) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3227975) (lf 747680004065984534) (lf 1237127)) (node (lf 102815948431523) (lf 864776895194464284) (lf 102815948431523) (lf 102815948431523)) (node (lf 1026937276495052932) (lf 8486466144289054965814) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003056068993060733092) (lf 1103490772168654896) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187857) (lf 3342703) (lf 7305793443383040573466) (lf 1187857)) (node (lf 106114751766673) (lf 126456051843126) (lf 106114751766673) (lf 106114751766673)) (node (lf 121509793849541) (lf 8486466149786613104704) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833839) (lf 7231817306008113594376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026205551422750854) (lf 16107044871) (lf 6789167522324991524902) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 136355548954736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 8412679184486756958292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775456441) (lf 6789068428839538032652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12819095703) (lf 136348770959432) (lf 8191246189211708604484) (lf 12819095703)) (node (lf 106115691405495) (lf 7896071253637961613364) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867162) (lf 1103466581033435156) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 7969876222341210996748) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 7305604288900155785236) (lf 548883)) (node (lf 15235080355) (lf 1080990361923141643) (lf 15235080355) (lf 15235080355)) (node (lf 4362592289) (lf 8486457135990288580660) (lf 4362592289) (lf 4362592289)) (node (lf 14967070927) (lf 1103509462121775126) (lf 14967070927) (lf 14967070927))) (node (node (lf 42333143965709) (lf 3473749) (lf 792716005171658774) (lf 42333143965709)) (node (lf 97318390292645) (lf 8855355975473992138780) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 981886979388538938) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108013067185963206) (lf 134703462858822) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1812127763) (lf 1105931) (lf 972874282441244704) (lf 1812127763)) (node (lf 12282388643) (lf 136352327729216) (lf 12282388643) (lf 12282388643)) (node (lf 7449862223) (lf 1053954470104891464) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 7010510420318724866056) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 864790088797028363) (lf 7969786166841337839658) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 8633941012189639344172) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 9150612001129799385178) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3424565) (lf 7305658332095684329492) (lf 1597603)) (node (lf 810742502000967812) (lf 126454307012636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033746499) (lf 837769591081353270) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 134704670638112) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046280383705464964) (lf 3490139) (lf 8560181045397803286550) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 11543314476) (lf 3288719403) (lf 3288719403)) (node (lf 7047028745) (lf 8855491099955487916090) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642313) (lf 8190984947447971807240) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645083369476) (lf 1116978478555529244) (lf 107759522054176) (lf 10182981059645083369476)) (node (lf 103916265447573) (lf 136353133035596) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 1026940568519524424) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 7305739390291907379208) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888187405) (lf 1116992772206690358) (lf 855780693606121520) (lf 18143888187405)) (node (lf 105015911276699) (lf 8855392013067104190508) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 1103472077786349576) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 1044912086343483404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3162431) (lf 882786898207604756) (lf 10000375941)) (node (lf 1035927981061849222) (lf 7084369465202851627036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 963870381587365942) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1103490771497566246) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433745) (lf 3228009) (lf 738675008666370074) (lf 1433745)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (node (lf 129206509461699) (lf 8486421113790339317824) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545428901930) (lf 6272568599774962565128) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10256777031044682629126) (lf 1138760) (lf 7231952429390097743908) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 128657491050586) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 9150539935839179931724) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 891787500392595464) (lf 2023655) (lf 2023655))) (node (node (lf 2214846487) (lf 1035933474257109003) (lf 8560181064089500958776) (lf 2214846487)) (node (lf 12685058205) (lf 8855256909476329340980) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224275482) (lf 1103472078054785036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 7010555458514021908492) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188959098322862084) (lf 3162443) (lf 891795194289324054) (lf 1188959098322862084)) (node (lf 129205167055019) (lf 8043645193033766928412) (lf 129205167055019) (lf 129205167055019)) (node (lf 47833655337027) (lf 9150566945342316298294) (lf 47833655337027) (lf 47833655337027)) (node (lf 65428391796839) (lf 1103489673193881656) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 139277) (lf 3424627) (lf 7969885237237047148570) (lf 139277)) (node (lf 864788446912544912) (lf 105565599039546) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960038027460) (lf 8634058116775067467840) (lf 120960038027460) (lf 120960038027460)) (node (lf 13503521126143398363182) (lf 738665108095631368) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12416376969) (lf 16643981319) (lf 7305739406784581795878) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 8855419056655101018196) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 7453151215494289850380) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 35736342749213) (lf 963886877550231636) (lf 8560199085085080240196) (lf 35736342749213)) (node (lf 106115691372703) (lf 8633941016587685855284) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810651) (lf 1103475377126588436) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 7969885229540465754124) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 828743699054985236) (lf 1138821)) (node (lf 1351717) (lf 1117021359509012586) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 8412679166894570913844) (lf 106115691421881) (lf 106115691421881)) (node (lf 1827023) (lf 1103473178505953306) (lf 1827023) (lf 1827023))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 8560117995003019984918) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8043744272225569259548) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 1080966172667084858) (lf 4899528713) (lf 4899528713)) (node (lf 1108013067185733798) (lf 134705744560232) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14161191059) (lf 10469212171) (lf 882806686598234144) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 14630469704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122059683872966) (lf 981901273039798344) (lf 122059683872966) (lf 122059683872966)) (node (lf 679987) (lf 747672312316477448) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 981883680853491723) (lf 7453367404769078444074) (lf 120409073885339)) (node (lf 34638576115739) (lf 954857684640268332) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976533143) (lf 9150666044325327929434) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 7231817308207136849932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 7010555462912068419604) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235326147) (lf 864791188845625398) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1103483074781839396) (lf 15772459235) (lf 15772459235))) (node (node (lf 385041) (lf 3277151) (lf 1044917584304865302) (lf 385041)) (node (lf 3154468903) (lf 119858310889516) (lf 3154468903) (lf 3154468903)) (node (lf 50032947060803) (lf 954868679756546112) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905372803303) (lf 666607513789169672) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 117110136283283) (lf 11543863340) (lf 1044943972181000224) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 126458065109076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1035953265466703944) (lf 14430150867) (lf 14430150867)) (node (lf 2007221) (lf 828737105609293832) (lf 2007221) (lf 2007221))) (node (node (lf 86322065875085) (lf 1035930175722176523) (lf 882802291370393648) (lf 86322065875085)) (node (lf 855787295844221082) (lf 9150620983040286703660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384981) (lf 1103483072902791176) (lf 14564384981) (lf 14564384981)) (node (lf 3195149) (lf 7453223273088327909388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 8560181044298291658772) (lf 13221666949)) (node (lf 58827831877675) (lf 7896026204447548293148) (lf 58827831877675) (lf 58827831877675)) (node (lf 125907840311491) (lf 1080963973643829302) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1103478677137915946) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695883) (lf 3441003) (lf 6789167515727921758234) (lf 1695883)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058123378647646346) (lf 8043735284817523802176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772434602) (lf 7305586267904576503816) (lf 15772434602) (lf 15772434602))) (node (node (lf 10671546515) (lf 14362402902) (lf 7305766427282834440228) (lf 10671546515)) (node (lf 135802102669479) (lf 128658162139236) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 8486484170782192386124) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 1044909887723470856) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112411) (lf 1116998269764829248) (lf 972878681964478520) (lf 4228112411)) (node (lf 35738356244535) (lf 7822257255745224917044) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 1103483073171226636) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211543) (lf 8560081960708442816524) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188989885118226438) (lf 3391821) (lf 8560027923010472411158) (lf 1188989885118226438)) (node (lf 8633913991695816810634) (lf 8855301932278463594524) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217785703672605851654) (lf 9150639002936354357302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 1103503966845255736) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 3288604689) (lf 3252619) (lf 882795691481792544) (lf 3288604689)) (node (lf 1080969475564880016) (lf 125356808634426) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990904631520952460) (lf 8855464081656258527296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 882780298318970888) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563844233) (lf 810742500255236140) (lf 8560118003799113007142) (lf 14563844233)) (node (lf 66524816023607) (lf 7822239236948668891180) (lf 66524816023607) (lf 66524816023607)) (node (lf 47834326425623) (lf 9150621005030519259220) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 666609718046916620) (lf 1810621) (lf 1810621))) (node (node (lf 1297071879269629968) (lf 1035944469373550603) (lf 1044942873072304196) (lf 1297071879269629968)) (node (lf 105015911309487) (lf 954862082686779444) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810645) (lf 1103490770289606676) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 909804097925365772) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 7305586274501646270484) (lf 286725)) (node (lf 2886000675) (lf 1117010364392734806) (lf 972886378545872966) (lf 2886000675)) (node (lf 12819292335) (lf 1080962874132201524) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1103473178237517846) (lf 14832738461) (lf 14832738461))) (node (node (lf 352267) (lf 3244369) (lf 7305676347593705472022) (lf 352267)) (node (lf 26941055131661) (lf 981870486714122268) (lf 26941055131661) (lf 26941055131661)) (node (lf 963883583311200390) (lf 7896071256936496496698) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108203214755541699262988326) (lf 1103490773510832196) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 11879456905) (lf 3506553) (lf 891803990382395424) (lf 11879456905)) (node (lf 3557187619) (lf 116561118134336) (lf 3557187619) (lf 3557187619)) (node (lf 778319) (lf 9150639008433912496192) (lf 778319) (lf 778319)) (node (lf 925745) (lf 1044909887320227848) (lf 925745) (lf 925745))) (node (node (lf 118759605059732) (lf 1053936880133685292) (lf 8560172046994641551398) (lf 118759605059732)) (node (lf 106115288719541) (lf 837764093523214380) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511405016791359471638) (lf 9150566962934502342742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510599358) (lf 7305586270103599759372) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1335431) (lf 3178801) (lf 1044916484389994516) (lf 1335431)) (node (lf 99517413499043) (lf 105563585773596) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624304824) (lf 8855419039062914973748) (lf 106115624304824) (lf 106115624304824)) (node (lf 14899970264) (lf 134701314785312) (lf 14899970264) (lf 14899970264))) (node (node (lf 112710479126669) (lf 3227993) (lf 7305793441184017317910) (lf 112710479126669)) (node (lf 103915460010125) (lf 9150611967044938924060) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047028805) (lf 8855392020763685584954) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 6124949611188743929864) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 85771235688476) (lf 891817184522125344) (lf 14161240211)) (node (lf 1387137825643986964) (lf 16643981384) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12396716463577138528272) (lf 1117009263874179144) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2007219) (lf 765686710825992200) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 864791193073483830) (lf 891806192090267690) (lf 8043618172539944263818)) (node (lf 1414164371814563866) (lf 1116987273641525292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9076798002144061571222) (lf 9150666050922397696102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 765688905285763084) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3326265) (lf 792714905660030996) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 6862999529118679597084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235375299) (lf 8412580088802280210486) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1103503965503078436) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 3391845) (lf 882790193923620890) (lf 385055)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233317385855918090) (lf 1053947873035092032) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093924) (lf 7453151213295266594824) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14295408773) (lf 12214255627) (lf 7231871364596804927524) (lf 14295408773)) (node (lf 31339772796967) (lf 125358687682646) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134467) (lf 1080990361923141704) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 7969876220142187741192) (lf 7986798679) (lf 7986798679))) (node (node (lf 846763051944411276) (lf 105562444988480) (lf 7969849224932702535736) (lf 846763051944411276)) (node (lf 12685107381) (lf 7084369478396991160372) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 1103503963624030216) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 6494019602851450667020) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3342661) (lf 6125012669280108625942) (lf 319495)) (node (lf 90068884532267569981440010) (lf 837755297430192156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026937276964839618) (lf 8486457137089800208438) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 134701583810602) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695903) (lf 3260783) (lf 7305739400187512029210) (lf 1695903)) (node (lf 106114751783085) (lf 117659958689846) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 9150539929242110165056) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 693629111553441800) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429905047) (lf 15436177510) (lf 7969885242734605287460) (lf 14429905047)) (node (lf 135802505322663) (lf 136354877866086) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 9150621000632472748108) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121032761) (lf 6124985642184786214924) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671579287) (lf 125353654517832) (lf 972881980499361854) (lf 10671579287)) (node (lf 11732417495893935505438) (lf 864790089333997620) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 1103503963892465676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 7453313345080875483148) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 6789095454835348815892) (lf 286731)) (node (lf 15235063971) (lf 1053962168901124186) (lf 15235063971) (lf 15235063971)) (node (lf 35738356228145) (lf 9150503893848021368884) (lf 35738356228145) (lf 35738356228145)) (node (lf 1576312102422429726) (lf 1103489670912180246) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 1400971) (lf 3375445) (lf 7305703369191469744150) (lf 1400971)) (node (lf 1351106279510458380) (lf 1080949679992668188) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8486466157489704943750) (lf 918836583665827898) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 1103509465208782916) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3416479) (lf 855780690384781344) (lf 1812111379)) (node (lf 12148170915) (lf 126456722931776) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 981896874993221704) (lf 7449731147) (lf 7449731147)) (node (lf 16175136944) (lf 6272640657369000624136) (lf 16175136944) (lf 16175136944))) (node (node (lf 1269787) (lf 819754091852234763) (lf 7010555475006696325162) (lf 1269787)) (node (lf 16711622839) (lf 7896071249239915102252) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881943) (lf 8855491115348650704982) (lf 122610110881943) (lf 122610110881943)) (node (lf 991297) (lf 675616917301673996) (lf 991297) (lf 991297)))) (node (node (node (lf 1597579) (lf 3309873) (lf 7969732111551181389844) (lf 1597579)) (node (lf 125906229502117) (lf 117658213859356) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 8855491096656953032756) (lf 1597507) (lf 1597507)) (node (lf 1802456) (lf 134703328296992) (lf 1802456) (lf 1802456))) (node (node (lf 112711552966797) (lf 3391835) (lf 882787997719232534) (lf 112711552966797)) (node (lf 846771849111306380) (lf 9150666010240467468316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259970569) (lf 9150566947541339553850) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 7231754255613330292744) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801187861) (lf 1035913685262712860) (lf 972885277557686304) (lf 46732801187861)) (node (lf 103915996995733) (lf 125358016593996) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728595) (lf 1053959967663112264) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1026920777309929483) (lf 828759095841849392) (lf 18143888236565)) (node (lf 105016045559963) (lf 8633995055385167888428) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106603593) (lf 1103464381204840456) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 882782497342226444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3473723) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 127005875364007) (lf 7896017197248293535772) (lf 127005875364007) (lf 127005875364007)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1103478676869480486) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 3539301) (lf 6493992588950267789338) (lf 1187979)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (node (lf 129206509478091) (lf 7896125303430559924288) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 675614713043927048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 12885426187) (lf 8560054952304818077732) (lf 1237015)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1117024657037197384) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130791) (lf 7969885227341442498568) (lf 16712130791) (lf 16712130791))) (node (node (lf 990895282651824268) (lf 981890277923356683) (lf 8560172056890246201400) (lf 990895282651824268)) (node (lf 12953559213) (lf 8043600170231632674868) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 1103464381473275916) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3260743) (lf 792716001010778134) (lf 1368199)) (node (lf 129204227498147) (lf 7527136358968959959068) (lf 129204227498147) (lf 129204227498147)) (node (lf 8412670172895966150788) (lf 8855401025763917086774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 1103500667773452336) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1140957193) (lf 3482023) (lf 7969876230037792391194) (lf 1140957193)) (node (lf 132504104607917) (lf 128655075131446) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 8855401031261475225664) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 7305604282303086018568) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659209) (lf 16107233392) (lf 6789194543922755797030) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 6715425585324827770924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 8634040113371674230868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136904835801273) (lf 7010429357724455305228) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966579351) (lf 1080976068271767563) (lf 8560181070686570725444) (lf 14966579351)) (node (lf 106115691405487) (lf 8043645206227906461748) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253801626) (lf 134700106776596) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375389) (lf 8560172032700990390284) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 7453178241490100633620) (lf 548899)) (node (lf 12013887651) (lf 1117019160485757030) (lf 12013887651) (lf 12013887651)) (node (lf 35737953509409) (lf 8855392017465150701620) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827035) (lf 134700241633302) (lf 1827035) (lf 1827035))) (node (node (lf 42333143932933) (lf 3490133) (lf 7231952421693516349462) (lf 42333143932933)) (node (lf 103915728511147) (lf 9150503880653881835548) (lf 103915728511147) (lf 103915728511147)) (node (lf 40136939708425) (lf 1026922976333332538) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108013067185963174) (lf 1103509465611436106) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 10134659219) (lf 105562176487435) (lf 1044931877552914464) (lf 10134659219)) (node (lf 12282388627) (lf 13690830920) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 1080976068271767624) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7231871349203642138632) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 864790093830291508) (lf 8560081977201117233194) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 8855301941074556616748) (lf 16711688377) (lf 16711688377)) (node (lf 122609976631447) (lf 9150621008329054142554) (lf 122609976631447) (lf 122609976631447)) (node (lf 3187075) (lf 6493947545257412608012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 6494019607249497178132) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 131951865233436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356277955) (lf 7822257256844736544822) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 134705073340448) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980976582794) (lf 3539291) (lf 891795196973989910) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 112161729380396) (lf 3288719399) (lf 3288719399)) (node (lf 57730333745161) (lf 9150639005135377612858) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860044872) (lf 630578722004631560) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10537312403) (lf 1116978478823964700) (lf 909835981346619424) (lf 10537312403)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 1035947767908483144) (lf 5839151123) (lf 5839151123)) (node (lf 2040053) (lf 7453313342881852227592) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635348) (lf 864793392365174842) (lf 7305793455477668479024) (lf 1279039888305635348)) (node (lf 105015911211163) (lf 9150539918246993887276) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549287205854937160) (lf 1103473177297993736) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293449) (lf 76973196181516) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 7453376399873705295892) (lf 11074117765)) (node (lf 1035927981531652230) (lf 819740898920677404) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 1103500667102363686) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1695889) (lf 3309929) (lf 6789149501329412243482) (lf 1695889)) (node (lf 35737416622125) (lf 126455917625396) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043708269824413548682) (lf 8855355995265201438784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 6493929528659879837704) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256777044238822162438) (lf 13691347020) (lf 7305739405685070168100) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 131956025983066) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257522516036) (lf 8043744298613848326220) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023639) (lf 8560199052099731406856) (lf 2023639) (lf 2023639))) (node (node (lf 4228128799) (lf 1035933476740448320) (lf 891813888671662136) (lf 4228128799)) (node (lf 12684992669) (lf 9150404814656219037748) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224209946) (lf 1103473177566429196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 7231916387398939181068) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205138888510980100) (lf 3195211) (lf 972859988789952534) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 8412580074508629049372) (lf 129205167022243) (lf 129205167022243)) (node (lf 47834058006599) (lf 9150611981338590085174) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616135) (lf 1103490772705525816) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3473779) (lf 8560181047596826542106) (lf 2214731785)) (node (lf 1080969475564880044) (lf 12482838586) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990904631520952460) (lf 8855419045659984740416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 747672307484590088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14563860617) (lf 16644104312) (lf 7453313359374526644262) (lf 14563860617)) (node (lf 1515577) (lf 9150395803058917769260) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 9150566961834990714964) (lf 52232775721031) (lf 52232775721031)) (node (lf 9187586568371679461560) (lf 7969660049559096819724) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625612834976808796176) (lf 981901273039798283) (lf 8560262135479863541828) (lf 10625612834976808796176)) (node (lf 12953575607) (lf 8855301945472603127860) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 1103483073708097556) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 8560181039900245147660) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 855765297221861396) (lf 1204357)) (node (lf 55528894275619) (lf 1117021359777448042) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421873) (lf 8486466143189543338036) (lf 106115691421873) (lf 106115691421873)) (node (lf 1826975) (lf 1103483074110750746) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 828744802190688278) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8855401011470265925660) (lf 103915460059277) (lf 103915460059277)) (node (lf 57730333745223) (lf 1116994970222919738) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108012517094375590) (lf 5460866824533992112136) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 10470121500) (lf 891813885987192864) (lf 10403111059)) (node (lf 1482805) (lf 15301640264) (lf 1482805) (lf 1482805)) (node (lf 5302231113) (lf 1026937269984591944) (lf 5302231113) (lf 5302231113)) (node (lf 1666396739890462770) (lf 6789167505832317108232) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102815008776339) (lf 1026919677798285323) (lf 8560172049193664806954) (lf 102815008776339)) (node (lf 34638576050203) (lf 963864884029227052) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804653068439) (lf 9150621013826612281444) (lf 135804653068439) (lf 135804653068439)) (node (lf 3285391) (lf 7305604284502109274124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 7231916391796985692180) (lf 2483101701)) (node (lf 1026919682631049348) (lf 774704902646890524) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13624729795) (lf 7527136373262611120182) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3318163) (lf 747682203089240090) (lf 647185)) (node (lf 4228243499) (lf 125355869110316) (lf 4228243499) (lf 4228243499)) (node (lf 58829979623499) (lf 963875879145504832) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803301) (lf 6124985639985762959368) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537312389) (lf 12080701492) (lf 108859033698336) (lf 10537312389)) (node (lf 9002839869819446395028) (lf 128657088397396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 1053967664244621384) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7231979435594699227144) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186389) (lf 1053944576715079738) (lf 7969885249331675054128) (lf 103914386186389)) (node (lf 855787295844155546) (lf 8855491092258906521644) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384981) (lf 1103486371437723656) (lf 14564384981) (lf 14564384981)) (node (lf 3244301) (lf 8560027917512914272268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 891794097462362132) (lf 13221798021)) (node (lf 58827831894059) (lf 8486322014807327686684) (lf 58827831894059) (lf 58827831894059)) (node (lf 125908377182403) (lf 1116992771199664182) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727093284) (lf 1103483075184492586) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1302663) (lf 3457387) (lf 7305676349792728727578) (lf 1302663)) (node (lf 11215908654132681342992) (lf 102266795671606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8634058124478159274122) (lf 8412670166292385923136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772237994) (lf 7453160220494521352200) (lf 15772237994) (lf 15772237994))) (node (node (lf 12282159251) (lf 14630871130) (lf 7305793448880598712356) (lf 12282159251)) (node (lf 105015642841255) (lf 131956697071716) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531272257522401300) (lf 8855419052257054507084) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577650871) (lf 5534689831825006821388) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596059) (lf 112155286896647) (lf 1044936276002537528) (lf 6375596059)) (node (lf 35738356244511) (lf 7896044232040197341236) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610379350171) (lf 1103489670241091596) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227927) (lf 792710507613519884) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79174032212100) (lf 3457357) (lf 738672809643114518) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 9150449837458353291292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217821735768226848774) (lf 9150666024534118629430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365607) (lf 1103509464403476536) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 270353) (lf 3375481) (lf 891802890870751264) (lf 270353)) (node (lf 1080969475564863632) (lf 131953878499386) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 120960037978252) (lf 9150611986836148224064) (lf 120960037978252) (lf 120960037978252)) (node (lf 925807) (lf 891787497707929608) (lf 925807) (lf 925807))) (node (node (lf 14564139157) (lf 819749699509993516) (lf 828753598283710502) (lf 14564139157)) (node (lf 66524816023605) (lf 7896026213243641315372) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232641372183) (lf 8855491114249139077204) (lf 52232641372183) (lf 52232641372183)) (node (lf 16376365244) (lf 5682272791614206427148) (lf 16376365244) (lf 16376365244))) (node (node (lf 1297071879269613584) (lf 1080980466318344203) (lf 8191264204709729747014) (lf 1297071879269613584)) (node (lf 105015911309471) (lf 963869282075738164) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810637) (lf 1103492969312894996) (lf 1810637) (lf 1810637)) (node (lf 3293473) (lf 972854492708667404) (lf 3293473) (lf 3293473)))))))
set_option maxRecDepth 524288 in
private def p40932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82411c53878a361a7a066c1010a0e03323e6c7cd01994ca62819328952706c45495385820e4bce013802100fd1f7e404809e8fb323a43ec47cb80c6033403187cb11fa1f7c97953838e02149a9c0c8690f5d4bee99f81fc90db03343e588fd10da1f1c48587af093a4bea03ec06300f94c0698080cca5930af49644877921a21da9bfc08f059203aa26dc09109b501e603180cd0f8e242c3d78079000e4b2a9bec2f101d54dee031937aa60703349818154a6f701dc004847aa6f3170c31744df8122137a91bd2370a554dde03782cb01d54dd62548524a6e701f499781fca6c3018c9b05371882629b29b7c34f25ad4db606b82fca6d700ec04f53678a06018c21a9366a6d3018c9b3c49d08f94d8e9b180cca6cb220c29353638f961ecc03c5361801201da3e8c7d101994d7e0318154a6bb058c1b7535b8f66221a3cec0630f394d663e380cca5974b2c12248f3921e23cc38f535780c600fc03a530f88260b9296bc063261e22fc40882430026001c96b530f80c61edc3f1930ea6034c04124485991d22162971c0cd25c607f29aac28305e94bae00c80cd25d61e6240ec8bf1039219647e8864a6a7082c156487390ba21ca958d2b12661202640480cc853b015c14e9351841608d23e4c7c9019948d6066852b246a1f1a9a7c10505e94d3699781f6a69708243f55349841208d29a3c06301de026c03b93458f661efa9a1c11502a5098e1cf8262a57f01bc95f5341810e098a425c90f10954cfe98287faa67b223442e87c4a677041415182f4a647022c08282a326451e8645f87a0a6730b2c128417182e2109a3d4c7a9112d4afe16592be915f243c4575337a60a20623e7c7cf019922464878890a66b0c141925333860a0e92998c30506451e8e08187a2909306441828848902b242c40a480d91fa2032997c7fb0f6723f43d952ef80ce4bba996c065019a4c0c0ad532b904e0b92994c1010199212619192a7074920a64888848902f205c41482e08f7b24343de5327a58a0b82992c659259f1c7c96788c4a647015c0585315810e019c103931504ca202c990c90d102d4c06980880ca63f019c98a48098f8e242c3dd47a3811601340584797901220443cb87a30f5e21c497d531d8f9603323cec0cd0f8e1f2c3cb879d0f5e21b497dd2fb00f14c6e066847d0f964c6647e886ca62f204445f8870a62b081c122531380ca1e7a988cb6904ba2bfa987c075000a054a986c05124754bfe97f80cc90532434414530b822a1e7a984c06502a54c1e98180cc8f3f1e7c066530591fa1f7a981c7df260323f43e5479f8f3e1f3297fc7cf25fb0b8c417c7a3105d4bee004847ca5f30194190838102a620fc3edc90b0fb54bde032803f01ee4bd603a92c3819a4b0c3d747eb85a601bc1aa82508fc323a43f5479f8f3e1f840a952f384a20d140a952d3a5a62022978c1db02a54bbe01e8074a5db242c40447e9921a1fa2434c90b10d14bae48687c8a5d3021c15a841701fa4b9e0fb92e5819a4b8e96187f6834f02340d352e181a60bd296fc0cd25bb1f1c3cb92db8fee07e296cc7e111d2203a96bc15300ea4b563ed92d392161eba968c7f90fab24343ea52cf922223c211fc08f047d491e0489246a59b1e8c40848db921e236a965c811019a1e8c3e7423f85a209f211bc237004208fa0d5c08d03554b2610382428357047c0d552c785be4b1606688272587242c3e352c180de0b4c95fc20904a14af6304862aa577008c01a8234907b02340d547ab8f5620f2953d2a710914ae610982150e694ade1e892808f531ea448352b582ce0dc2959c0a709fd06de0c881b6a5632404419c90f10654ab639e92aca55f1d1c23c8582a55b0c2c19e52aba49600da954c73b0a7a16fc30281430add4a9e4888830a54b14cc2ac48f591ea1c7a449c903112522b645689110fdd4a8e3a68784a543049439a529f8c3a4a0a3d6c7ad115a174a94ec5cd0c5d4a6e2ea83a5253322d44618850a52f155c2e99295911e4a4e48888aca5231cdc35e87708f4f160c25f889f0ba61e9c458528f8c020732946c5d525171c7c458890311e94a262c19287911e226e488889aa50b1fc441ac90310694a0e17982eb01d54a0630380a7039949fe1e8877ea4fb0b4413c527b859e09ea93cc5af24ef14c42ab5275803e00cc2345273877a0f04938c08f04160b4413d526f84160a6c13c526d87e60ef2935c59d0b2a04a2917c43f245d49a60488517087e137a933d25b09363d3a932c2e124c720244858826a4c30f241e0525f9216215292ec3cf0efd496e25884991ea54966437925791d21f8292ac0710a2e494e24492518d121a3439a524f878e0c3419d524d81ba038c01b524b841a083c39a45a58eb616940388517091149260388517090d491e28c84dea48b04742a752438bfe13ea3bbc74f0eed22e648588b8a48317fc27f523f8e6e1d343ba523d80d6041c03f523b80d601fa91cc525246f21a491ac90b110548ce09c8227006d48c63a687550d8148be048851709ad16ae2d5872b0b4948b60388437091148ae119822b006d48a6303922787ae1dfa912c6070efd488e10882788dab12fc36a52219202231e48788c6a43f17fc3bf521d8e661cac0f381e906dd486e25f85d8a433049c0d252178e5e1cac34a52158a82150c01b521386120f741d152118a6a174a907c37d15e1) (q (ReplayFast.packedGroup 6 0x912933c2bd040e0e7c1a79266a72b192c9ca464d8c9a1cd2a28c6050efd513e152877ea89b1d643c1544b8886110439a54498bfe13d2a23d2d304894d0e1a7934325b2090aa22d3bf0745510e45e8610a8834d1c234543f91be22c42e95337a66e099a933d26704cd50f6412828ca8770b3417a54398a66174aa1bc20326ae4b4c121543586160cea9c9d39305194ffe08793fea867146c24754318a12476a7fec5091ff950be28388c2a85b01b40f680eaa857108c3bf54298eae18643c35427807612a42748077284b4d1404e54238f72223429554218842102a96dc7db25b5507e00e923aa83b18f4334541b809e48eaa0cc2c12639505e2e78196a82b07c4205541387ae0abaa08c3f101d5503e32186e0a81b10c423d540ba7a601d2a04c11702d9501e02f8468a80b19cc244540383f20274a00c7bd0ff14ffe024832102614ff69a3846ca7f700ec0d8934ca7f30d3497853f786d20d8439a53e78a364f9a9fac63d0dc14fce04d813127e31f5c3df53ef869a4bc496c8248a7db06c40fc53eba6b614929f4c0b1035a07fa379c7010de54f9e2ce848ca7cb12cc9e9807ca7c710dc2c693e18a36121a9d4d3a925914f7e18283a2a7bb1be436253db89d202729ecc03b00e94f5e2ce8486a7ab055496c824aa7a74d7c3da53d1868a0e629e7c43708d14f3601a846aa79712cc03e53c9a49608e29e3c7370efd499615b86790dfa499412253c58fb61f4a9e1c57f02b54d964619364a783484c9dfc8530e3d4ef62aa8132a77716b431753b9835a05329dbc4e10a4d4ed621b848ea76715d4339848ea763180c3bf53af8f6601da9d6c7a51061499e9338818a75710c423e53a9901e210c1c04817856a205c13253a7910614929d2c8c3110614a29d1c66708d94e8645088f6832704540e987bf0f761f0498287e70ffa4c240c981f7068a0e6c206840aa73f026c9ced2cb0f7d4e6e3d9807ca6eb1ff40fe53738cce4dae21b846ca6d3026c3e0935f8ffa07e29acc2e10f220b7a9a3c43d08761cd298bc1df11854c5603a92d525e14c3e3ab86190f054c069658818a5ef14cc2268556a5971ecc03a5267901a4b221b9d2c9101e495c978436b86d61cb41b9525ba62e11f23e5c06f0f95033608080cca4ab018c9b947df81061f7a929c067259548ce0339300922701c4929479780d21e5a488c1d525ed16962d285a6921f10fc92a490d828a48ca131c08704c5242e07d93749207141c29548fd85724c3a47dc083268d23e6350926682a707540a9407f80e201fa47ac1d526bd23be282936891db020c9b548eb857a4c52471c4b324b501d6031807480f7018c03d407780c601da0c9c0850325090e0338242813f020c04f4265810e09920cac0850329065e042819688fb01a423e409b8106026a262c089098911ee034847a890301a4240447f80d211fa123c067048d092e033824a848b019c122424980ce09220adc06502b50556032815482af01940ab415980ca0562261c0890985131e04484c6813b020c04e4267810e099a264c0890991237e48188f4913f240c44f48c99206232243ec90f10f9208648788208f3723f43cd48d591fa2352453c8fd114d210647e88408faf23f43eb48c392164d623cac90b0f2921d648588e290bf242c43a485390be214a41dc85f107522d646188b49143230c45048979186225a440c8c311011fd646187f491b323bc46f48d391de234a43fc8ef10fd232e47788ca8f4b24443d2485d922223623c9c85d0f2523a642e88ec9183217446048ab90ba22aa446c85d1119219e42e8866917f22fc47548d7917e235a422c8bf1089201e45f8806917b23a445e48a991d222a2421c8e910851ff647487fc8f3324343cc4863921a218a402c90d10091e4e48987928e3f23ec38f48f791f21c7a478c8f70e3d1e96478871e80331e9400c479b8f3600623ccc79900311e563ca8018a69b03dc031934ca593019c96452f1822a0194978539783a64e5a99cc06f267149ee047927aa4fb023c93e47778e6e1dda937c08f24dd135e04884d68173022c05c40b5811602d2335c7390cd50cfe39e833e86831cf41a0425180de094226cc09109b1137604884dc84b301bc12c425580de0952129c06f04a5095e03782568503023c1404279811e09e213dc08f04f509f6047827ca447023c911427f811e09fa3b8c7370ee115be39d856e891301c4244416d80da05b2059c08b016502c604580b0816f022c05b46698e7219a2338c7390ce119b639c866c8cdf1ce433745738e7615ca2b6c73b0ad915c639d8570867b1cf419e43438e7a0d0a19dc73d06751dce39b87728eeb1cdc3ba5219811a48620d2c08d0349068e04681a2835302340d4448b80e2122a246c0710919121e0388486a5231d3c948524f8e7a493a924c43f249148f6028923ca7330a9c3bf534da69a01d29cbc085021e06bc0c9537389664dca9cac649006d2156485885507d14e4e41b882591de2092977c0f925dd07261e782a8838f07243be81c6a7230134081923aa6870774033834f26851f1e20981fc819b033428387c712161fdc44181fd05ba14a29c7c7e310b60faa247c071091d216e45f885aa6530d3496b487b90ba21ea408c7bb0fcf242c3f347a180321e8440852dd81fa022496e932882a704340a9538d806611ba9c5c79103f94be608692f8a713) (ReplayFast.packedGroup 6 0xab27c8c303064917c62f8894a9bdb17d4ab84a0f8dea24c645f87ce8be3022c047808d2aa617c4498891f1bda55b4ab2860312be255c0c880991f2924c62f8954f2aa6036c01682510122023c12e8a0f08421b7c4d989311f2e3e442fe956c9f23022c04690011f35283e12e85f1005a0a0c048801d011e55545078f9104724fd44b55555aaa60974048808f0dbe3e5e2fa954c941f022c0468289050a3e5a2f8d553123e0a0c00e802d0be20f3411a8423083a554c048808f2ade55dc6f68f9b141e0e7c9fa95551f2155deab6956512bd55be141801d005a08d4abb901b12ad55564a1822112c5406e048808b09f517c6aa985f0a01b18d432c4a0f9bda0974048808d2ade283a6f6c08f201a37b40d881b3203537b6806808b011e3da40d78fa68be30244046877f0e4a55542f8891f12be022c04681911ba237b40da8e18aaef022c047808d032202647c88f97050a3e52aa6d54d126155d625f86d0aae712fc2e95565812202342fb9564aae30244046956f8c2e17ba943d2870ab155b6015801d07220532ab5c63504ba55a625f86d6aacf1564867c325219b20ec44c4f918116023c0468f91219a0a1c86755658a7e17c2805c39104694006805834f200241940da8f7eaac70f34aac8342aac318243c3500b8116023485f900b036a3e4aaafd47d055d557612e83a90da6556e46c884ea183232c32b500d8116023c0468f95218206d4806554d8322283a871c3770859407e048808f0dbd05c63be81709fc31abc4b94fad9fc2438a7cdc08b011a3e6caa6901f03663eb27cdcf9b2189556691e842ca9771cf4a5d55578c3218a2aaac02b003a1cf439d814ca68b00ec03b934511d9554e1e8928eaaa30f44213528f81160234947554f805603640b685c301b200ac0b690118c3218b27cdd011036a3e6aaa6c1af03623dba7d9c1b31f65446e3a885c50ee93f867f081b12235552e167821104a5552696a9308aa8f0b2ca9e554580b202d2aa1cb3b1652113c58c5541842e086439a553f810e0ad43e7553d8412094aa9dc50f086a1a0c24055398d0611faa9bc115260554d6044850d118554ce16181e5263954c60828299016954be0f483b7034554b616482952a57082c13c465d8c6a1972a94c4e509c63dc2a93c78d19ed54969c0847aaa231d44a8855238076139404e5521893a11fa7fec5031ff954462e09510aa3f0b3420553bd80964ef2a8ec08f05a203aaa8dc6dd24d1546609283b52a2f188441e5515821a04547b05513824a20f2a88c6190b4d4c0e0329302aa1f0a1c1039340aa1b017c01b550b8c8a54263ae8734aa0f0ad4102828504c9541607480d72a074bcc12955018e020b92a7fc1e7023e05b2a7ec58d29f7146c24654d58a2e5352983c1d5260e0562a7cc30b07aa0cf2a7bc1e9076e0b4420554f5876e49f2a79c75307161dd217fc10501690bde17f80d505ed53c61f68313077553be30380af039d53b62fe862ea9d718cc32c53258c664c92a74c6010c51539e0a0833ca9cb05241c8833ca9c717f43bf54e18bfa15b2a6fc7530d7e1dcaa6ec5450bd9536e08c81a2a9b314fc2b654d7872e1dd2a6ac43f091111c632b88c911b9119e233802308e1534e02c84ef29a310e423454cf90760c8aa66c7310cdd532e2fb853f0add532618683c0a98f224446386570e32155aa62c53f0ae1530e1178340a9830e441a154bf8ebe0dbaa5ec53d0add52ee1e6877ea9730c2c19f54b7879a0cf2a5ac85d103d52ce230866ea95f4a9c99a537d84e2498250cc8931099285631e86da93fb17e426985ea93ab17ec0ce85ec930b190401b491b9162224c2ac43ab8c8218fc01b4081810228543c883ab13a90e9e174937c81030e9c30e861f13fa22cc412891b0102020c043870d05aa4a0c4ea8a190f0a0b3407582f1051e261250cc74d295d0e9e4fe88b710a61e0c3c4874d074e2862a58c3c90efd52be3c78a18874f1e3c1d354ad8b92189aa54c1430add283616e828e93fb52a44fe8a05141952ae09781ba940b185c31549fda9520214044949d0bae17644fe86090a6a28142de8626a953021404485f50bfa2834a4e89fca94f0bbc21443a7874e2752a52c2710db926f60bf81ca874f021404383db074e0fcc4de54a384e20eeaa50c2ef0e1926c618283a88bb7082c13d43ab87561d343c68a188757021404480870f061e1430486170c320f6c1fb83f3141a28144d889bd0a6a0c241d592990bb5527e31a86d6a93b14cc2ec549b8eae1e2aa4cc06710e24c64966931d001e0912a4bc0890a1e230aa4ac01f04694ade30392b707a203ac04581cca9271df427a5491886e121aa47c1f72802026aa46c0590165522e26d84df08724902a44c33700b608eaa43c7bd10d53f5615d82c71fa95216021806501e252040a994838fb61eeaa40c1b5013551fe15c841307c551f639e8739047551ee02080f9095e01daa3cc6430db551de07984e7008e027aa3ac601039d51ce020849728e311f49c0d38100ed51be2fa85ff034a007c059546d809a02caa35c08d0c3a185c0758025034951a60f3811f0345519e2f29218a8cb049418681a2a8c7041ca30c0532475517e0f0834f261151762a285f50c2617aaa2dc16d0b1e0632a2cc23707aa08dc11c830f0679515e21b859d27c1515607a804709d2027aa29c1a3034e049c2f547a18f42))) (q (ReplayFast.packedGroup 6 0x12dc8f7563d895a12bc902563b892e128c25091f6ac6f12a4743455bac6e12742ad5639840e494ab1ac221065224667cd865e8ab7156c48c9637096601c4254963523d54c7e15e931eac6f24642ad807100d658dc7a784a52c6a3d0ab1bc06b093212447a396358c5e00a400d856b2c6717fc23456319dde58ae1e481a2a7733d4c2498f489e7320341224f318e9a1dc2794c1d503f93c7e014801b1e171cec39c846c92334ee42ad806b123205fc79c4efb81c2034417e49198ab64ee4b15849b01c20344037806d00d618940bf85c91e263b646de8efb0efe06fc775811512320af416182b71e3e3cc47948297083e0bd248cc49100d63ccc014801b08d2138448c806f1e263cec9d18f0b040603fc0368ed903aa1414981847924a558ae9dc962b0ab54ee62ad80712c6205fc2e49607044b00a400d846d0c9e03dc038806f00da009424e84b5213247548ba81d52746455c01f820326ae1ec43da88050ffa08940fc831f277158c6038817f093a447ab17c49d225958b69e99356ac5701c4035817f1e69416e25984b52409156e2ad807100d63b1425a905d0966416407d8ec31bfa416c036900700de40d406880290036189481181d50b924e8c236902d0efe193c01f820326ae1ec43da88050ffa089411181f903fa0c7c14181ad081a0f640588f7303620a2480a83b1207158a6038806b1d8a12cc82c96291d85156e24e855aac5300a400d96278b9211a2765c1b12739156e2ad806d00d6170c0c24ebf80d601bc75f82c51d9558963b58ec98f4a23fa2adc06b00de3afc0368eb900e200a400d81850b5a17342e48ec31d92126c248846d0cc23b2c341855b14071d5434f455b942e27ec501857d0b02156c3d4876aac4721bc98c9257263a00340aa5621917e1bd2b0fc63b0cd557ce39e95f2ac3b1b2c364863b0cdd4dbe161936e8d3b20cc19446998d3a1ca434c561b8c0652f2ad2cf6303aa3d7a85fc1d5217d4e8e014801b274506fe06f8025003606fcad283c702994e7601d939d01393cde0da8f369f3f3e7c86481b31f613e7e0da81af1f3d586626986daac2f0d3c1619306ac2b10d4261553783b654da75dd6131d7a3a7c0d88ebaac27584c75281b31dcd584e0da81af1d454fc6110865e9e6f02749f88132923301ac041808912323ab42778f36ac23581c79a4ec980e201ac764849b1d8951c600b800728e13b8e038806d00d63b8c24d8edc9e0f01c40358f0709363bfaafbc3cb2bed583e3a68772ac1b18cc32b560b8a624abab04c3cf05de10b2b03c49d0952472a761c0711d861274254904e9d8701c40358ec509223b0ab02d4870139580e4468524ac030e5c91f55ff8ea60e3c3ba5473886251caafed3ad064557ee9fd94eaabf31d2496754ef87ae53baafbc5fb033a072aafac6050c0e11a2af9c3d5244957c61f983c5085157be8669334abdb0bbc11a55eb8e92565aaf4c22f299a0ceaaf3c47908a2472aaf2c74727424aba1b5c06f00da0fdc1b5555f8ef6557aaf1c02104a14dee3da886f093a4deaaf0c6d90d2951fe0eb947eabbf0adc92955dd8f2e0912ae2c3c90779204607a81df036617449ed88112b89576e2fd81ceabb310c4249847aabaf080caeac2c50489574e29295d1a75e221a43cc86510f1573e9268488ab9b1a3ca9e55cb89de572621c84d6ab8f034c310816ca5cf075c20892e6ab8b043c0d98194ab871d643c255c18bca20f2a8bc3f32a2d56fe95c8250ab7b02c405a95bb87964892adcc5d1032d56de0f282c707d556d60ed811502b556ce03281e30f9d56c62a395af888e1cd2ad6c5e7245d56ae15e824aab53048c2cc816cab4f07840ad493192621bc2ad2c1bf29b5568e1eb81cd28ea046441e55a18b7a555aacfc8d911655676a45924298df1d0c3a2873f0f1a1e3c9878c6f19de0fdc3c254f1878a53c2328c83110761e9448486510ed5566e036806b030956660378253005a03aaacbc30903224a320dcc5d5115a06e2acac3c50efd564e3aa8782ab231504235558f8ea61b143b8558d88a2562e31a86568e2b1c5438b9566ab1318043155587871253e2ac2c75907ee1e1aac1c44f0d66195aac0c451298d5346335866900be5342abfc63d04d61b72238c63508e21b42abec311027a0d02abdc6e50c6e1b429c6c01f271955e602c80b8aaef0244047940eaa9b17c448f954d0e6e0f3c3bf874d0f0618943ba55718e9a1b143b9554fa2da45dc367917eaa9b247c7cb89730f1a25eaa67c635288f19649fdd4cf119d4556045808f045e0aba8a3d44700ed247e48f894aa0f7223c44d8584a0371d543c24f7f879a0cea6f6d15520f60d348a349b3909a0e924d6c4e509c63e124d4c1d327f5171e2e3923e92bf1d34490c5cd0ee9247e49e9553123e24844af8ded1359257e0c8808b011e023480f89b304ba3e5404c89a912af17fc80d491f927a554cabb891f0be2553cab8901b203e255c7bf954d04ba257a7bfc0db011600b4046809904a23dfaab2c091011e4fd4045802f003a5592abbc93d2aa617d42ff9577123e09744ab895f8122022c04780991f9e12fc4af4f7f9f323dfc1a68f92aaef407c4b5556f88a655b647b9555912e155a80ec89711ed403e80e900f03623db22f8c39712f617c4aaa893caacb11b427e55558f1a3e5c4b950018cb23e6e46588369f2f0f3c045808f05de) (q (ReplayFast.packedGroup 6 0x2cc0388e310c02148a225c0711c62148c27987a8883701c40369075021a01bc883803d00c200a400d8fb1010603bc20d87d30f7e026c04e828309c2160c87f935704061ec43cc87d5089604cc89687d98aa211a22c1c0e101a2006c01385828fa701c47d880ef007a4b2a3d4c4a92259106e0388fb101de01b483a806f220e00f40d68f9f0836449c0f0936e8837009406f81a3073603840688071084254bc885935500de01c48838207057a03bc9809340854f0334038806d053e41d4086806f220e038c06f802525de0adc3d788150fb6517c89382a7035a106c7d88f9f2a5e068c885839b2a1d106e06680e3053e01c415381ad00de441c97787b7105e0adc07c80d1003602c41419358854f01c40369075021a04ac037910725de1ebc3ed945f224e1ec440287d50f7a00f4099855100de01c488380f901c20344014801b004e12a425a962f227a4e8c234846d21fe13843278203013a088c7d88283050a13cc058910b04f253d41e581ca853f0334071807100de01b407b82a7053e1ea40ea9083211e4bbc3da87fd083607fa3d4c0e3019a03dc01e940a853f089407184b309521ea4153829f019a03dc01e812b01c2034403880610052006c49a810d03aa1f4c21081f90ff60bd43eb930529de04cc09881530aa20c7c1a28469073217348f547d3853e1ea407184a91252033449a810d054e03dc01e812b01c201c4450840d1caa15443028133039e1f4c3ec933b0fb61ed4a2f935722b9395606680e3054e12a414f87a9126a2284206807102560384068802900360bd4a7784692c6e388e300877e925301c40378029003639544949182926b01c40368029003638448538929abea1dfa450c03d03aa4d323d4c2a7019a04ac036806b030a16b407184a9096a17242e185cd125224ac49a85310e861ea43b54583a0160bd2153c0cd01be06b401280e309520a9c0d284b3036a0a7c03885831fd637847fa877f0052006c2fc85678ace11a22c1c29f01c6160c068801b0166037c01281a50bf201c427796370efd160e068801b0166037c01281a50bf213d478f877e854f06bc0d680f700e20344037806d00c2006c7118f9f21b2439c83590ed0166075427984ef21e6148c044850321c24bbc15b92c2853f038c066807101a201bc036801b0efa18ac3178583273a06b40d784a911423e7c86c90ed016602c4277829f054e43cc86f90d30112140c83582bd12214e7607180cd0efa18bc315858301ee00f4038806d0952228403a87b50ffa07e40ea81d320d52286038802900363b64a2185e71fd6490cb1345838efa18ac304862f01c6033409580df0052009400d8093036a160c1e581c7107a179c92184a92c4e06d407b807123d213949ce45838b5a038c2e485c30b9a24a449589350a621d0c2c1889d11422244483876b095e49e2a27c0e101be0ebc2054225819a04ac112544381be0344012801b038658ac05853d1a7a25212a01c2c5057a469a9cbc0e101a20a9417a4f4181c20344a1582f49ddf06d4078809c90231814a5e40e380d601c40718f4f094a3d0c317841d8052006c2fe963281c701ac03880cd01c6037c0688029004a006c2e4841d0c4a17d42ff86011ea2069423484d701663bbc7a18f4d1d62012c408441d819a01ac0388f351dfe03fc20e8dc30efd1076035807100da3b740ea810d00de3c6407080df00c2500c0fc87fb0ff24c143f4815328be0d147a0841d08160e6c1d793971ddd500e038806b036a3ac406f80d100e201ac012801b035a06bcb1880b0a0af06d4a014f37808603c479b504b8e5e15c281ac07100d63bf677e84911dfd40b6038806b205a3d0c2538f52a05b126c799c4911e913b0e2488eae9d7b124479540cd9d7a0334038806b1d863cd4763c4911e653b0eb2280cd02fe3b0a762c06d00d6124476d4ebd89523af275fc28b013d3af624e80cd2c8a01c48e5817f209d06fe30688c10fc90336b2280290036589c0df964502fe033275cc06f00d603fc77b455ba88621ba291c0e101a250aca2782f4819b156c066851100da01ac24e8eb90afe01ac7638ebf00da3ae40f184e100c2148c9d280ff1d79148e2918ec49d8f020c0448e9f09de3b1a762c06b1d7e01b475c81e300c2592c3e840cd837e59142ad904b00e201ac76284b520ba40d43b7806d200e078c28380fb00c200a400d80cd2c8e4c743e887b3111a40b423584e10a521be4365502d8cce40b2066c07100d63b1425a905d204658a4038806d200e01ac762903503c603ec304806109c217e40668f7309de415c2f595350a7e1ebc9d1902da6ae40b2066c07100da401c0358ec5206a078c28380fb00c2020c01d87d10f9a1f7c44687fd019a14a40fe90410df2103477d503580de01c481a82c520bd591e0718071010602247b995cb20ad412e0df817f2c893bae12e92129db3037c012883d07960692765c0f71d953b0644c883b06510896036806b030506feb22807100d606fc2b48ec1093a412a0dfc55b044a591c035849d1d8201ac0368ed90afe078c2888f1f0efe06fc775811502aa59363f2964b91821842112c071209601ac0388f35044a447ab24cc6f0ed5591eb2280290036159cb1947a98f52155ab22c55b2c871824316564181f20adc46193030f5e001403a44ab8f5e01d224fc49f09563d0ab1fc06d00d6062ab1ed63d23d6) (ReplayFast.packedGroup 6 0x51c4aee4f118406090a783c2072b553c1631094dc9e03016c0a64ef58a623bd42d892869df747648ef86cf23353be6229865c9deb16c42988586914322847d990ca9de317f42b74ec38d623b0a771c49d053d3b663ae863b0d293b4659386a9164123e676888f89daf041c17e4ed387820a5493948e39da2238c7ac4ed1893a416a762cb1f1d871ad45b04eb988a6114458b49158076245275ac1272b813aae259852a9d534b640ac4a17820651b24fac2950cce27761058238934303d428487de93371cd49a389358c8e00da261c43309c6130a495c21124f5245e161834924652456077939e8bd3049c2f4883c900b07a41db82d106ae047c0b6840b02f220f42a295170eae168a401d2db25e11e8607b80748f3f5134205470787a657a22b3c64909a21b6a291ca211466088451144758c02489a20ec2710551106e39487230e5e4ae4153c2cb04a5089614c80e380b202c2066c023090d012634195d48033006440240298c0e073a00dc1b5054d006600c8935044a038c20d80cd1dc6107478f806d00d600a400d85c90b863b3c23684692746193c2708ed100923b5ca15892a809301ac036806f1da6080c28282b708ea01ac036806f1da6080c02480ff01a2006c3dd87f71006220c77782230a523a8414182dd27d111d6976824508f2257220dc49d1d890b8e301857084831864ac9412d8a66155a030c2032bbd0066171841d100a106c171801901261724014801b09f611a200cc0e3019a0894402893505c6106c2828f1f00de01ac00c8eb91e363a9c044856700c2148c78840618ace01ac0378ef700c20aec78e406183aa3c7c086806f00d601844cd879f03fa07e41a2840d082606bc78a8ee9289e1dfa00cc0cd01c60894402893505c6106c78f810d00d60184014801b0b92107423484fb00323c047838915011210d49d1852308f23bd477c804904060adc3d0401985c600a400d88050b9211a427080e3126a106c20e84fb1e3e01ac00c812d048202240428ef128861dfa120c0ff03aa14140308707274904b606680e3044a24d4171841b01fe07542828f1f021a0184096808913364e2c9d2412d80d6148c797401981c60334086880505c6106c28285c30b9a00a400d85c908d2138448b847501fe0754236841d1e3e018406189a10fca20040a981f90482006409689589343038c23c80ff09c213ec282822500520094013888d0a521e3450b863b0f221dfc31589dd1342185c3aa838d07220c74494491781fe075450381550fca22343c68528922b043403580611e023c1c044843527463bd40248203003221cca9d8f0888370b8c40280290036589c1718f1f126a089427084ed09de106ca158915122e033402182e31e3e24d4402822501ea27d478381d520ad27d6021942b01c2037c068806b004a1dbc3bf82f505060f5c1e983c9013e0e640d187bf068a4c14a4289f4922f24d4071806f00d601847528ea70a0a03fc0ea8efb0df24e941628eb6922b50ac07080d100d6021c0418ea90efe0a5c17a441b922a0b8c27784ed09c224d407180cd0256037c0358025122e3be475285051e0e040420d81e303b63c1477385e71db2108e0e781a48837010c035806f1dee0adc086806108461f7c3ea828b08363bd248bc2e309de138449a80cd021a038c06f806f00d6018401281d51d863a9c755850501fe0adc48b899b0afe07e475a81ad2c263bb62f381a49d8707540668ebd808603c482b4e55875a49ba4fad2f11dcd26863bd80d100360f24ade491783aa03f49814477846a19ba171c9170df20b8a211c7dd08ee1f22171c0e3126a268403584231d7a0adc81a80fd03aa033408680d100c2009400d84910a0a0b8c20684131e7e39540fc81ad035e3bb4a978f21010e06d49d28ec309c202ca171c2b701fa07540358061004e07f43fd87ff13364c144178087010a517c1718f211dda3cfc14194f4922f038c49a89a100d6108c75e82b7100a089481a80fd205a1dbc0ea80cd021a01844fa8ec31e9612440fe899b010e245c7908391053a58727a5c0e30a0a01ac49a842301c63af481a8413081a27d476189a1056e03f40ea80cd01be034403080250036124479f8e5503f206b40d780b11dda0a0c0d1952f07363c841038f41a6822074a9f4e5583aa043403580610ff6266c9828087010a054c7908eed1c630d14a7b49f581c624d44d0806b08463af415b903501fa0754066810d00c2020c0da81f913371fec3fb9305118611de23b8154884724d4402822501c603340359035205a07543b7842313ea266c77d961d050610341518ec3008627ee0da892f81e2523a211c06b0ef61df421193971e8224bc76149f581c601ac49a89f50a26268434186f9206a075400d89fb1b8203fc3bf8e31010e020c7908eaf0bfe54c2718c2c500c2283a4fdc49101c527d62488f4a91cb239437a49a180de01ac2488f169337038406882f8926b1274071492f85060f4c9e8492b81c2034477d877f0d720bd41eb83d3126a266c097892b08f224ba4cdc9f508f227ea49ac99b08f22682494c54f0e6922860da81af1f412016066812b2b351f4e27084688acf00a400d84f30acd1ea60f185838afe0552225d4cb08d1106e00d80272746199c11d8551063e04d2153c28b01350a7e25484b523dd038e07180cd00e20a7c88f82a72226106c22580d10036)))) (q (q (ReplayFast.packedGroup 6 0x41aab7cc7392b755bde9258234adeb0c4c20083bcade70c4c20083baade310e426e489f913e22c29fdc71727f55bbe02a80b09043208448055a3ab46341a1a8c351295b17f4a5656ed977633e4b4f8c74add71d74b74c6470e695b9e02a810501615b9649583baadc70f041de82d104f55b5e1bd8aeaad8f088455e56bda4421daab41c63b0d7219a2b25c75d133536962fb853f00be016c2b84d018f1e338a1a8cd01167e23e4ae983508f571374a50847686a33404b418da52b2658f4b258ce719c231041bd8637060659fc3a28cdd09721e0c3c4875707b6336c29a88f70e3e1e9445a87ab11fe174c1a885790ed5592eb41964b1b4a3404b41963d09721e0c396873f0eae1e3c6bb8d7918d635cc31a830306f214d447b871f11be22d441d88dd0bb20c8ca4f818f0442096c9308bb6a0930c4c1e14da5ad7a3406b4195d32c9623e4b6096c72ba658f4ac9968309b6137407480e70f0600d4019872d0e421cfc3ab904904f65b7431385ad2cba36943c7946b172a33ec6808cf5189608843198533060657f26d2cd911b4a31f46d08d690a6218cc181956ea09313740198439004652c41cc8601029a5974588878f2b4636846b48aad08a604bc82456c7aba65a0c47c96d72c971ce4b6383c92c9652c426d84dd0c02039c3c1870d0066111c21c872d034a3b4c33756d7ad825b5aaaad5552b155b8629896df88a25634aaad55511995b5eb4184db09ba03a40738783006a00cc39696d704f618acb6ec77d0c0206941e056db8a665b662988d86adaf5a0c26d84dd0f061c84396803301ce12e4a5887090c021a840d2926104b65b5c3c78b0d293e2374464958b08a62c12b6bcb61293e2374464958b2dab114c59a56d384422aca945c74925154ace30392b2ada3114cadc56cf917e21c2b66c2510d3d5b2e02f846cad93114ca6356c788ee5a2426f56c581ae03a417a56c386fe2c32b60c5ff0c555afe39087230d295af660c878f17d55aee12d949ea19f433c2af56b9825e5a1432e567dacfa2332b5bc02126715ad63958786ad6716b479856b186064eb4a8056af86061d243d249858ce219ac2318984ad5b0c0c1914f9b9f360ca2b55c75d06e11d462e287510ee15a2e1e5819d2d155aa63af81670b4d5a9e3b386588ee71af43b956a5871e1dcab51c6b32b195a86181837906455a7e18183792d3b0884191569b80ae02e2b4cc37b27f63be2b4bc30306f60c8aad7c4452b5d5a5635f8708ad270f149e356918ee61af469e568f98ee0de467f4477806a008c23b568981d2035cb44568d813213aab45c5ed0e4a1dfab44c2f50e1911de223843908ed5a1e234866ead0b2334467883b112e5a04193546b86fe51aab41c5f50c555a0638e855cacff1a84384567d912e157ab3dc3db0f1159e61bf8b10acef087419156758c761ae433556738e5a488aa72c12f29c959c62299276acdf0c4ca85566d887e145c26c50d3a1a61e1aa53c3cf294d22b6456949c9f27021404180812a961a0c7c9566b8eae1cd2b34c74f0d3d589e06a80d72c4d599e3568b5aaccb0a5c386566386f62bc2b30c3cf278d597e94c83a8ac970f24b25565d98621e3c5fa565b85920a02b2cc8d9293d595e011823aacab43342ab5653806220f2b28c37f06f6311ab27c44709bd58f6200963cac97487cb23c7210f0559161d3870cac7b1d643c5563b8eaa18ec34f5633a54e4f7ab18c55d2c57225c4665629888e10e43345627850200d426f561386de57d60f3811f034957a6480883311220c94aeec71d0ab15756224866eaba70fcc3c455c196260de457855bd8a921cd247cc74d0f05238e47c88e2ab7314cca4e92950aad56ae0809364ab470dfc5b548ad915a52aaacdc7210efd561e78f818aaacb009c0708280aa770bb4158553993624a9c9985535852e1dfa342c4790d0954ce182901caa2f237c46e86d6aa1f114493c5445860a1d1c3199444aa030de47c854e786f63e42a72c83b1f21532e231948f846219baa40c8df11b951be2e68626a8db118c27f530780ca4c1aa35c37b18953b06760855ea8cf08441678280a8b7035406982810062068aa27c74d0f0d510e08c814ca81703dca05542b81f6574aa13c6012b454da60789368a7d307bca2d53e581f64f9292ac0fb24a904d602581349deb1d0c77a4eab81f63aaa00dc0fd00354dee07d937aa7b70404a8053d180ce54ca9d1c0f703f118462838610a73f07c4a8c539d83d651aa9a1c2c326853afe0228ebea72f58ecb1e535983be56e29a6c5132a714d2607a93daa6031804a3752ef80865202965c0f5284d098e15f8262920703fc48148fd81fa23f247dc03b11f53ece1098fb293eb017c4fa44c38a06130a961c1eb1dd94a1e1ea94e6844b04141124eef80863bba93dc5ff2ac949be1e694e4a4db1a8ca75415380ca054a03fc10700fd23b607788eca4470f149365035861a40d275ac1eb1d69106e345841a9cab0b4472a515587a645528aec1412b0d441e1cb911aa1ff07aca3350d9859e488a4ddd0d91375439e3418f14a1b3021404389b0a1a71cb41dd50cb84420a42841c20904a141ae189836ca0b70fcc3c2505787ee570a81ac3c7077540b61658256826b155409a500b8062007c11d4fb386a609527d0c20904a93d2e1a68f109e7f51c41234f2f8c7a19aa790c05126913c7ea04818c9e2b) (q (ReplayFast.packedGroup 6 0xf2cb2a83f3077610a4175827b2b12009c94f46519316264c399830d0626269c3c78ce313aa19424d3c99306260c343938301131618d44d3878f2b765edc5ca8b910a665c1c5bc8c3f04423be25c8cb91188a33441109698972b2fbc5e38be90a661d14ab749a78c6a264c186873313161e3c4ea969e9327262cb4593ad1b3634044c9878f0ca32fd467a8b9518960884a3583030a661d1419188390ca25dfa4c9d3ad0f1e366cb2a968b07965c9458585332d76264cb8389a72b3a30fab83c6352f11264e5f489932b395bb6181976e9a03262c680898b2d164eb431a878f2d3d5676add87212f465672b72c40120355a7e30083cb17d633745c682212f4e336c3a185352bfa3104b8387592dc94eb63c78b0716220f2cb458b0b2d761cf4add8b049b371d64bdc4b978f1e1e345cb4ce98f1a31f63c78b12985b14cc2988ce898331e346bf4bc18f1a1e3c672498b93161cb450e905b0e4e56ec189830d06021ccc30089d5183230b45e0937927592f065e08d691b3631f468384532d3d4eb631a96ed0a664eb45dc8bb12f0a2e0a9d6c5330c6a0884bbe845318c633649d68d5a985b303c6188bd71852114c31a85332ada1d2c3a48c23048230b260ccc192f4e5eeab76cd870a625bb2bddcd73176e36046358ce71aee14d4bdd57bd8b9a1dc2bc2c4532f095a7eb4f90cd02591a163728684af6f1ccc4eac61713a95ed61f99428af674cf429457ad8b8218ba4c5d7a713155df6bbe812caf4f1864ac4577988a21ac4aaa565d8b9a535a4c5d65507965c94300898b07e6109c21483bb059209ec01080272cba5d8ea9897ad039d597630095890c5e18740758d61814e05fc014498b93161d346b0965d2ec62dac3a683cb2d762cd2bb1c74d168559763a697a6a4db4b3c9365655879610140cc83bc9ac31c84add498b8c020f2c4c58a1d2f4e5e946b0965d2ef25d8c5e08d071ad231f422996552d3d5d8e31a96bb19b22ec46ad93ad18c559761e586011ae62edc6c08ce70c6a4eb4bbc8c6a9ac3262c50e97a72f4a5a2c1e58b432cba1cf4bb1818f2f66114c6b057b3ab1218242ea88b1112604b42288d18acbb303cb5d965caf4f5a2c5ac4d618aae223c94997a90ba92876300929c940f1a842e68f30936b114cbd3498bad160f2cb9297b31ac25e94add873d15ba5edcbda81992f725e8cace8a1d131626d450397bb8c6a4eb2aced5890c3a03ac053959ca75b1d2c9d6969eaf6b0f2cb7180272f695ede6b097a52b761cf456e8ce71a0e33c431a97b92f6e313abdcc3cb0c025de2bdbc74b060655b42288cca9ac31384b4586010796366c6bb8d870c6a14c46b0873d18525bb4bbcd7072dcb1004b7281790c5d5bb663a97792dd95ed61e583bd07824a04202951d0c3a5622bd9c3cb2f6318049e357af8c3a1e22bd6c3f3084e5eae0bf862eaf531824ac457a788a2343abd2c5330a6a35cabd1c4030f0913de30084f7014e562430e80eaad17180430b968aab3f567c90d57a1a50610b2bcfc50905821f32bcec5352bf94fee9fd8658af371cbc34b49358c8a24d2bc4c7452f115baeb75803688b7116c2b8579980be11acbcbc03504715e564468800af2718243c157918c125e3e25c85d2a727096c1db842708520ddc16a939306455e3699e85249df3114c77c962b02595e2e365869a9ac356ec6b04f41856a3d02bc4c30306f61e94ab6865111fe0c8c32a876aabfb0c0c1bd95fcaf0f0fcc1e58759071a5b92bc2c74b2ad91dce3a78772aecf43342ae465daece1972ba4d74910615e0e22984511a2d227e29a889eaf0316b4bbfc8970259172e2e58f30913f227c2ea54478e9a3cc43ba86a106ee511abbed62b0cb91eb63d688c4a03b40742ae577b8f9a22f430656e586265b9483557798e964eb618193ac815b02b4014577788a255b2b59c6a12d655dd6181874b11bd5dce0c781caaee318d4369576f8442533a44fc89f0b095db6acf86d0aed700d42a7576984425ab2b5dc4bf08a604b4adc8895031e2364b5d83c0aec75b8c1e080312ec55d9e94988c4aecb512c2475763806a153caa0576188a604b4bafd62b0cbd5d762299554aeb70c349435759889a47cc2728fecaacf0c0c2999566adfb00d4b7e57578e8e14c4ab6575582820d02ba9c47924095d461ed92a2a50f0e44943574f8a32136aba6c5470e695d2e3ea886aae934a4c2ea57478c6e1134ab657458c1223e2b88c3f32e215d0e28c84d8ae83113493c570984165c22336c63b0cd95cfe3968784ace7174cb3985d8ae7b21fc44a573b8a66486ab9cc021006a11a2b9bccc1089a3342a84c7390c765422b9ac45d0cdd5cce562837d1591319e3a2874118cd51b630380ad28d95cc61bd8ae4ae5f2bcc1bc8b14ae5b0dfc1bd8ae0ae570dfc58356fd8062153cb7e572986360eea139c027043609cc0755727890e1a62b92c08d005a5b8ab91c4db2e43146447c5673831e59cab8fc6370dca1b4ab8ec7450e862f32b8dc2c9020a0be2b8ccadb0d6a2b2ab8bc3bd077e023c18d56738c1259cab8ac53d2cd50c6e18c831b006d5c4e0e7810303095c461de970f8e5a416ab86c0e901ae0be2b39d6732e055c2e1f98426ae130b2413d5707862610043ac96e506e95c1609992d103f15c0e1f98786ae030e640c156ff8e721dfab7ec7390632190439a530b80ca4c2ab7dc3ed071a) (ReplayFast.packedGroup 6 0x3d9c9338f68a5f7075497d9308b0f7021c15a8285258d09ce2fe8272b0f30ad4172587784060912c3ad057123d46068c09175069e47128c0c34d06964602433c8670f8961ce0288669047561c61eb97b0b0df03fc0fc586d84220b3c128586b820e0b2c17e58698a2e10fc2474387846e4e241858387079a016c19e5867a93211f4008801724a5619620d95470cdd618e24c8524b0c3145437b585f8bea185c2f6585db0ba30fc1bf8bcab0bb0df41bd8be8b0b704bc7c853fb8e264feac2cc5030a4d615e1268234b0ab4a7c01b81390679614e1e38340afbb0e24c29570f87120c2cbee970eb0a70f34c28c3f7084d613e28c84d6aa171cf4a85584da42a15b2c24c3cd3091612e1c392acb0930e1ca1a584780be5edab87c3892e1d4a6694c85d4a70704049c15845837a06929b1c06326c5610e047808b055624f2c20c68f245960fe11a97bb24f95fa601e810f035e03dc0ca97e900ed60f61a692c8b077078c2bc977eabb31444aec58398a0a15ecaec5837887e49a4a8d8643091d60d6285843508f560ce08781d3032960c613e821984f2086436d582f823e4b0a9e1c1e3278560b621884930aaa1152c15ceef2906054ac14c63d0db955861ed9560b04f03e403b58258c86529229bc10d0a6e1612a54c6052951608e07b81f730434cbc03b581f8c0a49fac0ec3050f49606e177870aa9470f24a515819847608e4c0bc3d306160e2419e401b8086006a9bdc50526f54f6e15d93da9b370f546cd441d8792107275fc0f31d7d4bbe07892eeb02b17d478257bb878e5eeaa6cc5f729b156862fe95a092431d4c1c78920ac2f019cb0b54318a0650c2b16c0f72c59588e0329622a4b71a0c92d8048b0270754bbf58118952010403b5525901e1ed403a8007048923d69bd849d24ae23d400a80052a49603e0429536b01b0144955580b85da0b9c0754a058bea2812c04c645090d601e0979334b00b0f4c3bf5803a5061c32c00c05d08d15ffe30f862aa50b06dc94293349de3172477857fd87f60fe407557fb87f21e12b85c3c52e155fe615882af05ce0a02a9dc0a52a755fde02c805d038d5fd636e90d90d3d5fce045809109f912569cb8f47092a3d62bf8c95328215fbe0af8370afdb1cac3968128afd7040c05a51298c7e117c3344d759aea46cc20b9128afd31fa43d857e78086075c49757e587a251d2bf1c75d0d3508a632082290cd55f863209786ae9b1d7cba657df846a5f761048edaaa170c2ca8557dbaf8e1c32146c25d05192fd65fa97d98b6216d465f5689ad12136abebc3cb1c455f5641d89090ed55f4e5f4844d17cd5f463098628af9f117c2a08570ab7b1d6cade57cd811a023c1e0518da31a452c1458fc8aca7594c13c57b781225edabe5c1f107795f2606780db05e95c9e164827c978f2f1cb9357c785921b72be2d4d114295f0e1648278af8309741d153938c7a19ac9c997bf80be19a2970c0e525c14d260239348af770c3419e57b983d220f2a4ac03129295ede21c8036af3b137431f84390cdd5e1e01080352d0d5e160aa800d11855dfe0868154aec70bbc15484292e670b44140572f8d9e0992b96c44509ad5cae2e48572ae4b03dc0e9962cae1f059c76d94bf2db30b4c12956bb837a0632b54c51b09115a9612e8bbcad3f15fca9b4495892a3d3ab4ed7a52db235dab4cc75d12a61cd2b45c03d00ed5906581837f1595568e42e86d2ab3b10dc94f4c31ab4630c2890d1211611560eb958aceaadf126c25a8f34a8d74fa40c154118ebe56f29d6c66b0e620cea9c9c63d0dc24d4433552b583861dfa94fc30f062200da4a9c31512a54a360f7818aa38f05840c14953862e00da00cc01912a546ae0339640a2430dfc5684ef9aafa0d0418780368a8f059cb5485ab0a8e122276dc75f2569366e0a083429b3332bc9098c749b0b471c8d58413224135d62078411222935c608d811d0e6935be3a996a49ac303ac05294269a033344b978adc99a35cb4b9943ef87de5042639c60124b9312e2a584d8988b0b2417c44cba486522c26592469767555c60c4b9f976616d42d88b9e97672ecc2d98b9c985f30bc2da85b11a5d30be69185b31add30663c6878f199233bc2d78ce497eb32f42d98cda978f1d6c34b4bbf8c024eec0ce491992320c8a5cacedb093a429a5c8c6352b052456145891497031c049d2465d8cba486a5bcc22115852756300862e932710dc245498b8c6a1b42328c6b30d5e2c920cec19d09ef1804139c5c90c5d06763288993131609cc4ea8c190ca20f2cb8883f3031e0674213837709ee0c0439697030c122de429985d5116220d43c68c2f2d3a2efa5bcc78d1b3113de1e583f308525c440ce81990c020eec164827b0042009c01a97632aa65624923846d09ed2756bad865084e719444c98272934f24043b54993ae1e264a139c98b0f1a18d432883cb2f6a5c446379787031e067413983010e5a0c34b81860913aa269c9468b9093ab2ed46348c171aea35c4110979c84e719441e583f308525c440ce81992f6a5e1c4c5878d2aa60eec49582c904f6009c01a89d516f2269c5c896bb04e65c1c6309589248e2e0427b822108925df2139c3f307960eec1058219084e554c3008c0d2b1218bc30e8d6104e52e46613970718e52de65da8c69182e0c0c110939293ab4a1c32849a78a6614c46c24993aaa6))) (q (ReplayFast.packedGroup 6 0x3fc296595b9a0236f2cabc033003e1ce439d84e108de02cc6e084e91b5562e66d980ff0e7a1ce48058db505e2007c019802500561cec17486f92c8e372c2849957110a149c270846f1b82138c2748dc51b561464c5c80b2b2af372c6d68033004a00ac39187270e4a0a0c99087bd25de36ac14c86dd1b720b0410282650d9e371428c924701d6179c0ae8128b2a34cf42934e3389ca06d47195947aa96551c15757cd8a2a2442b69c17706e155d639b873d0732340473f555f806a008caaf54f180b263da930c7790e721cec233805f09f610e4236514b89fe377c743966d11da13947444fe1a606588c799c01508f5281e93081e90775275eb9684d732861cd248dc5331236174a4b9c1250345255656496d31619252e24e8f328bbb13b42ee9892847b1a84503823d12aa25cc3c7894b13ad25ce4b9823d0d423e5c7f0891f2fba25cc7cb823d12aa007401682352cea259a7f0c01d005a5324ca897cc92ab281c35689549f2b18dcaba49638f1e271a4a5c63b0eaa655c34a45f18322557211ecf95127a65744b98a0712c63e5400e808f005a3f8418f8221047a651c4a898b712d617c4cad94f1129609743b3914ab2b7652c1f9891e8be30e342f883f3329557f63a295fc9fc365744a88fe112853e56cae8f9512e55c461e297109fc300740168fe132b525ce4aa8a070d6a25ca4ecc9d9130152e61c494b8b2cb14c42d8855893b32764492595bb2b608e4c2449d993b227444e489bf136d3e567cb8950937f0974048808b011e023404c8fcf1f2a12fc0c889bea033228480c59638f1e407c4ec59618c061184bf954138116023ca09595f803a00b411d595d8f1e281a4edc78f0f1a276acadd4c9123e3f867cb915512c63f84503576d897e5db42e95959857e4c4abe6c3c52f99655e06e802f261e121aad1c72d0e621a5240fc28d04ba568c40f429f8d42128c14f59558116023c1565953879e0e34c285951846a1cc433550159f3e4052ca7c08b011e0f24156541f81b6036448f840a8cab3d9432a8f70a093033ca0f4f1d811e023420090489e1f3c3c3678f1cb29b15a4236594bb24e0efe047808d078a0efaa64c08f011a0f1ca644a07940e25eaca4c7550c861a52ca3c96712c61a9c4aa5665acca1b72ca2d4d509f5650e01a803306396506302993f87a25bfa825c60308c2412ca5956e98eaa5ba2ab2c2af056255949bf593d811e02449fa548f88ca523a20ec27107921074c9dc2af32730414059593787721cd2c9ac78d19dd64ce9c88182b2331ce439e9918b263114cac55925b24a3722c97c5c3030d64b60ec81fcb2571e445fc5909893a12a4c845929893a3902c93cf97123d6426c848e92b24b12747495923821a078c0aa5921969e0dfc584591f9c22383c07d9472ae631cdc39d8b430e765cc439d873d159d64761018246b2371ce439b86cab2330a8c11b59178e360c8ac8ac77926f1644e07b8076b22306d4291590f8ef601fc9c882acb21b602c214590b8c664b3e9678656b2133a3c02f98f6b20f080c15b8244b20b34943c68d2690c321a4430590389de11bac80c78f14e1581607a983509ca5812c7fc0fb302157ae31995eab1fb04bc54858fb8f1e2fd2311c6230f0563e6029936ab1ef1ce439d936ab17303ac0f598b8b1eb1e4467f58f38b5a63c63bc862eb05b012cc1658ef97da04bc53952c582024b12c76c30531d709741d458e984e209dc11c58e7814a0ac2a28c73b07ae5142c72c69f31be0d7c39a58e385a64b04128924f04263dfc20558e18b1a4922c6fc2d32b7d637622285e309bd636e6b88036b1b34ae4c6c53cd80424f32c6cc2d306be094205cc0550171635e16983552b7d6356117961eb1a7180c230856cafe35fc401b58d18d721c22c67c51928f15f2e0f597cab19b1d5434b564b92a6592a342c6ab0d09632e031806500d23b72c64c1db03a63b3ac63c06301f20ad43e6548984125222c62c73b0bee1dfab82c10d03aa5c12c61c1d326d163062fa8601034962fe3be82ac90f310cc262887908ad5fae02697ea89cf139c1448bae8f5b14cc31a84530cae12fc3d65289a4ee14c494455738a6a55cac5ec271077e0eec398812525861b82c5bc6430db93e66c5b8f990366430ac5dc6172e0562e63bd8779039562de0da8f98b16b1cf439a58b385860922c58c20906ca62be1698250a1cf144c87358ad8512139c55b58abaffa1e1ac54c6030ae5629e2278656a04b409470c81b51ba140960d981af1ba53e767ce81b3035e3eba7cecf9d036a431a80ad0151ee540667bb901903624092c51d0130362408280ad023036240527d5cf711ece3dcc28982030862124c92d4f999f5606bc7cc46a98d52628ac52c01f2475628e5b08b6d0d462d9ac50cb6116f22b72357c78d16bd1aa63578b5f0d522d6ab7bc78d15e11abe35286af16c9500602896f683ff03c40da8eef280207fac4fc03f00ed20b63fe882cb13b00bc235589b822a0552c4cc3d10399625eaa08278b12b14642f395c8a8a707a41db9452b1271464ae458918c1a042c2e781a4b11f10f4235588daa8249f2c45c7610d95622615c92e2a0d3075c83458878af616dac42c4350a1611f2c41c03b00ed6086c1081fcb0fb007cc3e43a586120e92c40c36506b610aac3fc087010a3e52962c2bb258a4f6ac3ec03308d5499e7b78f5f1ec2) (q (ReplayFast.packedGroup 6 0x37dc07b8e0b1bc607540d680af03f24cbc6e74dfd8ef2147c04587210e4e1cdc39e82f105de3404317862b1bfa05cc1b7837103e218749bb4dfd8ef20bbc739862b0e7a1cdc6808dd700e6060c0368163093a387c28d8dfc9baf14b403987370e7a0bbc09581831ba60c8456e878f1591374e03687790a3e0a6429680631cbe38ac10280f70c5607bc70f85010a363a0473b8dd3093a1ebcc4f4dd38582021c1418815118609940e881d90d9e387c73e85191cf1373e39c873b3022375a28fc52d007e0bbc28f80fb00ee1ebc3ed8e1b1c5e1cdc39e83991c0a0d146e698f102f2374c0a98dce9c5f39cc6ee4e1b81f6147c296803f00ee1ec43de82ef05064d14a2a84e11c5e39cc70d4e2f8a3e0a0c47d80fb0a5a00fc03b93450f5e1dec10e82af00c605743bc8e2f2f56147c14180fb268a1384296803f00ee1ec43de94550e721cec2338dfa9c5f06b404181b51c664094961952f1c6e38b428381e511860b1c71c4e1b8e721cec6ebc4671ce923b69768e828a3f1cdc39c87090d8e14b407d849d1bae4d5c24e84b309521ce439d82830f5e1ec445c87bd11da138428f84e508ce3a247458e870a2e48bc924807131c2387c2e785751d1a07443064dd78ce637ac6f0868f1bae4d5c96995d691df4d844774de780be11ba6f1c0550299376602c87390e76386a6e8c4e31e161b3c4428877098914b617482ef0a5a03dc0778e252676374a296c7390e6e14b46e887090d8e37641518e3f29e264a26ecc0630ef21ce439d82831bb238fc72584670966127427084fb1c8a3904c70868f26d6391c71d82c51baa00e44d081d91c4937663bc872305060a5493086dd09fe3984748849d05823a1c8a5868f2cda1eec7298e89102a081cb974dd18a5a057439d873d0506378c72b8dd11c5e377c47d81ad036a3c046fd4dd1852a557c3bc87390e760a0c02f846f09c213ec6e893451ba5374639c873d00be08ec1048201004e1cec14a955f08de13840ae82830df24d7c78093451bb2375c6e682bd007a01dc3d787b9102a223413289030a4e402c3668de70192374492385cf2fd14d7e39c873b2abe11bc27087790ef60a0c0d681cd11f6402c9a1d39b110d402e37c89030a4e379c28081eb1c3d395e39d873d1c4a38fc6ea88fb035a06d46f88e4380ba05326f1c52d0e721cec1518e3f00b2378c70dc4393205378e29682a31c7e01640ae87390e761cf437c8e431bc601dc01e8df1029a02bc2334de38a061ce439d87b9111a149c27084668a5b0ba417782830df2010472b852d054612a403b87b30f72221c6f18f0b1c85378e151829902ba1be444689031c8e14646f18e1b09c2149c2848e4a9c371c8c36e84da9bc7173c2f38e1b03a61cec39e80772fd21ed46f887fd00aa05340d6986e8a5b0a0c17782e91cae010422487790df213fc2968dd509520a54aaf80770f7222344818de31bcd3c2e27198589bc71c8c6f586dd0a125d0c29384e31bc514b614184a9008214b2742c7b10f7a515272bc0411c4a4cec2548dd30a5b14b4a2a4e1f8e721dec39e82f1074e4dfc709c08b32be0aba296d3af0f7d0576296815d1c0b05fcc78452d9c3e0ba401887210e4e057408b82ef0e7a1cdc7098d0106e2094c3398345023214b439c900b0066007c39d86f91cae381401f8e7308da12a471093151c1d381639c873b1c0a386c72092f10a0a1274a3987e51c7e22349db938c9ce71cf4b208e849c3f03ec2964e138a5a384c07b8e2a9c2714b439c8e13004a00ac1d385010066007c39d86f908da39ec73a4e1381ce057408b8e0b0232387c39e8739201638f429680310ef21c941748e1303e239f42f68e2b01ee3c2c73a98111ce61ebc10187db1ca24bc41a293389e1700cc00f8f0a9ce714b40ae81170e7a1ce48058e3d0232387c71580f71c16076c042803f00c6042c01998110f5e1ed43ed87951ce61ea40aa8433036239dc2ba8e791bba123c9348299316d39ce0ed935e9c27382c390872706de39cc1288e5104064d0a0aece130e4e1c940ae812903d6591a72bc68f0e11384e709852d0e7a1ce4805873705de395c0af8179023e34047158e1f1c7a37dc0d797249caf1cf439c900b0a5a009401583a701f600cc00f86f91cae140439c873b08da38fc73dc4a92846604272bc7270e4a04a4177810b0e7214b4174802500560e9c07d8033003e00c439d846d0e12140439c87370d8e395c73d8e838f5e4d5a73dc7370e721b1c33985010e421f6c43a8e7b1d06517c28d8782a8bf19cc39187210df25b341a29309018e1bd2742c737164d3a0e3398e911cb651cc3478e949cf74bb43ed945f323a575c98f83451d0a53dc7334e578ce6385c707991f30221a3c3d78e0725da575a709d8f30a5a01cc39e87392016042c1778e45007e39ec1a2815f0312384c72b930924ae1ed403d852d0066007c39c873b08da12a47454e57868a031c05d81e1286e3a0c1aa8e569cf71cdc39e83991a0239eac5cc0fb0966370eae8852a8a5b007c178923b0a593706661878f1a8514b6177801f32ae057c6d783450e7a1ce48058db5021600cc39b873b1b6614b4384846d0d8e07549848dc10ce6372c3f18491259a370c3478db7058a080c125452d9b660bbccab834505e2042c37c98b9022e04646d78db103b64c243f2888d0a59655e39b873d0732656a296c13732ae) (ReplayFast.packedGroup 6 0x1b3437c86ef1ef9389e7148f69011e389c74f840d082e3dac16681071c5a3d84042923324a60d341018f5f1eca50b414a96c49c5b041c1668e291ed201ac04681e901d653dc1a28759246602247ba85190f0538a604396389c4f019c7148e2d1c4e021c042840d068a38ce7b48e2fa9ee3d82716d5250ffa4ca40fb8f5f035a389c1a48f6f1c52021c0428f691ec2047ca974e299186494c3d780070f41389e124923325da000c25548e58e020b1434185131c4e239400bc6830a264c64406847d002e0122713ce271d3e0b1434184991eee06040bb8f631eda3d7c20b834d27b6498c1244e2782020b14712c49d21cd386e07e81d91c3523ae14288ea9c3f03f47b14e1d8bce49a2706c679263e204c4748e1d0d9a1b3c7ba8e0d24d1387637e8679056e1bba70dc6fd0cf20adc70c8087010a003c7b48f6124ca09141db82d10506204c13e88e90d9a1bc270cc2b700ce494c3e78061264e080410388bf1eca0a0c7b486f11caa53d493e86cd07665b8a445c8bf111538367068e179ec238460e98f629c1b179c705cf791c1307647b14e078006003c8a340798112140c03c4e0580fa3a7a014c1d103aa074c7af8f61023e179cc17883d079600a2701d86d1ed13806aa58f6891ab38049ed8701057619dc28288e50e0219dc24d88d50f1e1ada700c67705761c042828def904e21d437a4dd9893a3a7c6ebc17709323dda6eac17502f23a7c2508f76900b3d8c0e981d903ae3d847bc8f6f29fe165c2cf8dcd100a637c7b34805a9fe16744028f691ee605d474f81791eee12842ba8f7d1baa4d3400493809bab144c103925a9b9f03dc7b14817840e205c6e3c0491ee5239e0ba8f6c902f081c162930d1eca0a14122867329aa3dd43678701102d22f61638509090e12242ba859d0ce63de40f286f50c2222f44734dc5a95e4cca6dfc3ad07ae49f26d9c3d7014a073a6d8c491093a3d1a6d7cf99201d16462c8858b0e6936b62ca859b2571205e08088169b5738fc2748dd4940f0f245034d858a6a5db26baccdd199a55cc66d49fb8c0e13d2401cd751b0914b627484e31ee9147e07d95d11e1506f601a82152f0e11ba0aec51f037a05746d942638d8e1c220aec1bd0e6e1cf4177815d07323404715415d837a05740c098f31c6905760de8e2b31e20d146ec81bd02ba1c8439381771c060dc41b78e01272238946f787790ef60abc0e7952f1c32409497893c527fd06f628f82f105de06f41a2995728360bbc39e8737037a0d1468083991bee0a0c1318ddd0a3e655c3bc852d1c1605dc317452d836a010c0ea936884c70bbc0de83450a3e373a0dec51f05de0a0c296806f13f63814cab8daf01fe07540de81831b5a0d54a42810d02a636fc6d587dd05320a8c9908db91b6a08146eb82630a02141c6d88e1f03d6371a0dec7210e4e27ec177851f1c0a655cc78817f06de36bc296815d0ef606f4ca3824d1006016ca3e48038a5a147c702877b328e36ac07f89fb1b5e01bc17482831b6a0abc022964703e2387c28c98cf1b8a519c27283b7013e36c40d88192837b075407f873b0e7a378c0de81ad100636c2702c52d1c021dec702986d27220aba702c52d1c0263c40c089fb00de1c84393877b05e20ba41b7923b0042013412982af2c8e07c470f98cf0802519a700c0511b6d27eec78852d0a3e0ba4177828302ee655c0bc817306ca36f46d68dbf0822075c7008db5267636dc6d5803913f5380639e83211591376602782f1247536de39c873d041208ea296c52d05de147c6db98f10e421c9c39b873d03023944b698d008a5b147c3bc87390e461c8439b82ef0a5a01b4700995702c6387c31587090a363762700c52d02ee63c26fec1d50af605626f9c505093214aa296c52d0a3e1de41418df31bfa36bc6d594852f5636b26fec52d1be60604c784df9804612226f9c51f0e421c9c39b873d05e20bbc14183711a02655c6ee8e0b290a506c6fb452d8e1214b428f87210e4e0bbc1b88dcfa722655a296c52d053237e428f8dcf1bfa37ca6e7c7792f56373a6fec04d321d37ce39c87230e421cdc6ecc69f0d8d373e6d78db91b5a075404380ff0a121e6608693128a5b147c9c88dca8a3f057439b873d05de14b428f82991b9e0e641a2879906aa0d5c6ec80f71be650dc6fcc2bd058a399a6f9c0f700c639347038df31cb6021c0ea92572f3d37ce39d873d1c0e054c9788df31c3a06f46f14dd99b9e1cf4177873707321e641aa83450a3e0a642968e291c4e0af407d94368f33373c39e873705de63c40bc87991c0605fc6f7810d1c5a07846fe8399068a03ec71c85091bad1e666fe80871b9e63c40bc851f0a5a00fc03180f70f3238340eb82bf1c2e142498e87b300ee604424e8e0f29e238423ccc0f70a5a37f41028dcf31e205fc28f828303aa1e646fc82bf010e018c70085090f924c7499087b304ca60443678dfb1bb237fa3ccc0f70a5a37f410280870e4e1c8439e82ef0e6e373c1cc98f102f20dd403783450a3e022c01f806302ba1ce408681530fba495c3cc87b5085e01dc38486c7049a1a3c01b8059302212747434dfd8e4e1c8439e82ef0e6e373c1cc98f102f20dd40bf83450a3e0a64296803f0e7238246fa8e2902a603dc92b87b500ee1c24363868f093a398a6ebc08732b1374e30e87829b9f147c0ae873b0e7a375c6fe8e2b1ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x15e42bd8f791ee607ac0f98f611ec63dec7be80f72b9a095c98a803f1ec903367b68575019a3dcc2bf8f7903e207dc7b740cd81ce034c066923ab1bb034c0728e34b0f71f94439847eb0ef034ca308f71068a3d8c289843101fe1244c2c847d1ede21bc0f481f124ae54549e18f7883e707bc0f88f5f03e63d8ab69c5fd0ae1244628985150a1e3dcc7bc98e11ee9095e1a280d301ca0944c3682091ed23d9404382c104ae5b4c9798e9e84af0d14c368f690582021c072825104123d94010825701a648ec74f81f312223dec289868f1ee561660e882c70a265f342bf8f7903d63d84a8a9823810a4c4abe6d623260e021cbcfc0111ed21204339954aa10707cc7bd8e9f01ee039410490832b9a54f47b986731efa144ca398f7100be199cc0c41f39efa3a7c07b81f31ec207ac3c45787b0da021c7b456b7852a0be20f9d78703a23a7c04281f31ee619dc28984a30f3907ce0a7818f03e60214bc380e71d3e3734bcf8035042a08241088dad1eca123c34989112572143cb5b8f74af3f5e1c74f85092f3d5046a088486af3f045404281d101ca1f2abc3c0e51d3e02f416082c705763da47b78f6b042207b40f48f5f1ec25d0c7b2803f262a5e161a28250ae874afc1ff952cabbf494c255c8c3000e12aa706c071047a03aca8e82d3059a3da47b38f6b010e081ca2f80f91c1a577ab92c2c50a021bd2b69c1f11ec65f347bc56b78dba6372b36d23b1d3d58e60f6816cac4f07547b15621820e0b2c1299385a4763dec02880530cda014c7b880510caa129c58f43e9a8c63dc41ad8f6d1ec60d947b7841127fe0d149c2868f07d212447b9538585964e1412943e98ce61a3c7b98f7d0a0a10c4163847d07d221baaf1c505007e12d403d87b9111a03ec381852aaba303ecc9653758a06389e21984c49c0307dc7b78505108a3d9c16986732a0619cc4228f671ec603fc0ea8069020e3dac20b987b1c01211673c82031ec603fc0ea8247101e4dd471383f5858a3df21f2c41b06ce37341af873528c63dc4218834505a614140838f63209207540358e5709223dd423e886f24ae056498483f50afe5454c3582f51ef207ac28c83a683ef01a47b181d50a0a03fc1a5841126ea578c3f1930510b621143fd8ed3070207dc1f280852ba10f960dd87ef105226c41f255e39ec607540349309001a57463e695ab858e3df29bacf6301fe07549ba555f901e203492b931d2a1b003498443e990b20fa2a57c4af091210dc7b8545f8cf23df29eac673059e3da404382cb1ed63df403282b302021424507c701141d12167be87010a12040433982b301d215d42428f5f00ca07849938f67059e3da4b10953ea64f0784032834f117a4c74996880d0026092a45ec00d001e4f52242c4851179387638095aa91d73d7c0f18f7903b63d843398575040e4c9c7b782cd1ed63df43ad80e901c2036c6e685a9090a516c70e8f750d9e23ac7b2924b006e04944898e0d1ef54c9e15981e1264d516e12d98b6a84319cc7bb82b300a6017c74f8f6501f612ccc4f87af25da50847b482cf30ee3d9aa10cf650ce6096c9db8f6705963dac155828515694ffe0ea81d727d73d7c1b28f6ea76f081415e8244a6c3041c74f8f6301aa4d847b393b72702094a9dbc1071d3e3d8c9b08f6701aa4fac7b993b704a54fae7b181071d3e0754043806301da1274c4f87af11864f161608f7ca76f00d406b8488a703373428185050a0e3dd47b98f791b5a61a29b0c087057a24449afc5091ef94a862ce8f78a46b141c91a459b876e3ad403881f10a36547407682d11b9a166c7b581072a5a3a7c7b292a11ece50dc994834528423db2950d86d2a961d741af86910e69166e1db8eb50a3607c4a8e8dcd26be3dd492485e72c4e166c41e86d925414d7e9af83b71d6a146c0f8951d1b9a03b4032850301121f343fe83b7011e4b740fe81ad081a54bca2d94f7003e00cc3219698a6bf0194a6a96a91eea00cca9781ad25b94d162528b16a65f4c347b25327869e3aa412552d3910e220c9829784a4cb1a3ca828488a4c7033c91d526180d6041c075525bb05e179ca3a83cb0355452e9c5890287c7021406180031ec20f8cc11839b228f06b40d150e781da01f2807c0ed1ee254a4c0884a927d5402e0eb82b911853c2e03981089da7021c15f931c9d1b059c28285031ee63a2e9248f749d034d1ca864e67881e07847b6835b1ebd395e0348503011203fc72b849109323dc47bb94631ed639cc73a88c31ccd39d60ea81771ebd395e07f80690a0602247408f6b1ce639d4443931d03aa3d7c7448df31cad3a263808f7c9d070d947b34e818972518c27c9529162d39d62818435263211f4c1a85751cea075c0ea81d31ede3d7c7b094ff06ca39f67b38e798d063df273ace730a0610d498c847d0ce660d407f80690112230c3fb88831cbe03fc7bb8df30af61be47af86c902ea48fa739c2bb1ef9399e3fb8e5f83023db472dc41703f9395e0bb8f769cab3dac08082bb0e02552c17082851ed1394e380852a9c9b4bcc723cdcd004200d410a82131c8e035c01a8dcd090e36b43164e478b22121c71dc0d7247538e69bb8faa9c6f0a141704875820221d44418513093a14aa71ad5e3247538b6b5b923a8bd3126c9248f7287eb0d141fa83ed1ec617a40ea951526111bbe1d980d71caa0b4414a8ed305f6) (q (ReplayFast.packedGroup 6 0x20347548ed2a5bb4f2c7bb4fab9ede3aa60eb8f629cfb1a0c23e4e75882662224efc57900ce02240ec8507289e030c15b92dd0fa254dc98181ad118262447b048ef8aea173c306486d9ece3dcc1018049101e495c4068513058a019c7b1944f10da3ddc0c081771cea3db47af931d069a5432436d44f1ece3dcc1018049102622347d58df30e02518c7b547e39c121274a27851300d20b0404388c30f5e23bc43686831ece551c3f1486d810e0b042898069289e21b2477c069289e1f4443988c30f5e127433988ee91571034a278f6303b24b94ae8481985960be42828519048e3dd49b38871117e20647b482c110ab1b3c37b48198a323dd49b388730f721274a2782950fc7627c7b2426585825cba123d44f018619cc0e88e9f093a39e47b382cb2a8e552cacc825305f23d947b4851904020a0c01f8f7d1eea0b043678265275e20620e8c0c31ec6412472b8f750a324ddc73e4169ac4611ea066c0cd02d23dec011807f1ed639cc7b180fd087e3dd404484371ee2110401980c31b9a13e4296850303a23ddc252852513be221444188771186402c26181d503a63dbc2e78f5f1ec24f9c2ce816d2cde5ee20e8ce731ec603f4a7e8e750d1e3df47b381810e02019c7b688c3082e4caa0b4c0cd087e10dc7b884f90a5a129c58b40cd8a363d8cb5484870aea16342ce8f771ebe03347b3868f1efa3dec11e81650a1205a20b2c0c305660aec0b2416983aa0194a2786fb09624b4c29540cd8a36121c2ce8f5f0b2a15d4b548673018637349af944f019a3dec4898f7d058a603c9938f612a323dba066d35f0a363d8c061823d019a0acc15b8165a4c23daa066d6a90ce6146c24385750b3a3d7c0ea80cd1ede513c714980f1ed2166c7b040cd869e3aa4c5940c383a203347b3944f01863de40f781f103d63d7c7b78f612a2a0b0c1a7808501b34d7c98940c382ca3a7c7b18507289e03347b3806703a2030c7af81ed03ce3dbc7b082c3010a1f343fe81fd0822239a061c5071ec6513c06c8f73019a3d9c07380c303d23dbc161834f2b9a19cc24694d50aea3dd404493068187059474f80c301a605a47b681811eee51842528f7082d303347b381651d3e05a415b8f6b247a3d941018f610a0e03647b981d101ce0d349fc87e30fca4b3446082470ce61234a6a85751eea174430641699ec20214a8a850702ca3a7ca2780cd1ece0744c07885526250596061944f01b23dcc0668f6701ce12cc2548f771ee248b4a4893e30ce615d42c98f791efa3d7c28382c5264e603c7b781e91ec1030e9af81d11ec6030c7b781ed03d207c47af95151ef205947bb857902aa1f9444688ab12061e342dc4165a89e05947b181691d3e030c7b781ed1ebe07a4a8a8f61019a3d9c0c08f6d069a4fe497d87e3082e4b347b5923d323a3d92061d44f02ca030c7b180cd1ece019c0e882c30f9a1ff4ae68f5f03de3de491a86f903fa034c072840d08260bf47b555cd819a3d9c033944f01860744161931d101a0d3c12580132625030ea2780d91ee603347b380e7011202140618f751ec210fc0f381e91ebe3dbc993914b8aea121a0b4cf63289e07440b48f7900fa1ed43dc87fd111a452aa81c7911205513e07f8f6282cb19cc0b2541784160a5413d41659ec603647b980cd1ece039c244848d29aa10dc22085751eea13e4044952902ca3d7cb0b8f6f03d207c47b085f31ef21744687484580ee002423e40d9819a3d9c06c8f5f03da3dbc1618f6301fe211474f849d0a0a3c5406c8f5f1ec603fc0f38f61010a07440668f6700ce07b47b782c303de3de44228e9f093a48d437c86730cf63deca2786c8908b03647af817710894bce248940c908b03647af81ef0c59036628280cd1ece07447b180ff01b215fc7bc81f103d63dbc7b0951505860d3cc1140d99ec603fc28292f31ede07a47b0980f019a3d9c15b8f6b25e63dbc7b1850501fe23d474f80d91eee03347b3923d03023d947b6834d10894bce7b1850501fe23d474f80d91eee07dc0b1c1811ed903667b181d101fe03643f29305111a1fec9c58df281b303347b38dfd01b2058a841d23d1ec921561a685791eda160e0c08f7684af4b5403e41f3aa820a020b4c0cd1ece07440f781f11ebe4dbc7b74163869e3dba06fc28109be0e6ca0b40d983a207b40f481f11ebe54542c18f78819b033406c8e9f02c6637206cc0d9019a3d8c07b806303de3de40f68f6f03a201d43d980df30da3da42838ed281bf058c06640d9819a039406f80d91b9a00fc0208f651ee2082412982510eba0d8c0b48e80819b3d7c7be80cd03e6095c7b140cda10603349798f72819b3decc6e83451ec63df47af81d11c9a58847b580fd05761bf442a8f6d019a105c0ac82e5105e1f8a42acf7d05763d8c1a281d106aa3dbc20988fd10aa209a979d08331ba0d147b18f7d1ebe074428992f32c423dac07e82bb30b25f347b7835501994bce06992f2a10763747be8f5f01a603948418f7330ee19cca81508381ca3934250c68f04a507ce7af81d101ca3a7c7b180f721063ddc0f9815924ae1ed403e8075096e128401f8f7b1ee657347b250839efa3a7c07b81d11222095cc6f8003000a00fc9898f6505760b048418f6b2e863da2c6fc25701ee0744c6f8075001a5522c6fc06303a203dc12b931525ea3d8416381e91edd07ce74f80e51eee) (ReplayFast.packedGroup 6 0x3dd493486cd24cd099e08580171ebe0784030819725ca021c2e7816b01be3d9c1a782070066099c2478575265a56d4260933684cf19cc783880f10b251fc7b1416b8a36145c7bc85d11ee9037e04392e5002e3d7c0f0806504b6063c06f953f117e3df40b086730d221a3ca8d8f7b1eea1bf436786f082c3005c7af81e125ca042c0198031091e15d49968123868a095206fc5011efa14542878f791eea60dca8d873124d5018600b8f5f03c2021c03292e50fc24d7c3e640179efa037c00b8f6b05920b2c7b48f6700c2202c0918673263d048e030880b01be005c7b582cb1ece0b247b482071b8e037c00b8f6b023e0b3409080e90066123c935949a80c3047c7b080df002e3dac1668f6f05923da41cf82cb1ece081c2f980e925ca042c01993210fd2099c0cb86cd0d9e173c26f8f74802f037c0748123024200cc0188dcd002e3d9c0308f73260e123c0b5825480c3047c7b080df002e3d9c1698f6f059e3da41cf85f31c3e021497280611d3e018c28987cd10b205847b6840f07cd058608f8f610be60214972803106b609543398dd50f39018606f80d53149005e70f85f301be03a408f8f61010a00cc00b8f790a2a058474f88e51ee6501470f80d500c24cba0b0c5f300ce047c7b0808525ca1f3c96681611ee612ac024416181be03a40b044c9896e3dda0b0c03302c2121a00bc50900ce387c2f980df023e3d84042812302424b9401987cf259a13247b785f300ce047c7b0808525ca4c7406f80e900664f5c7b98683002e245c6ea8f6c899303a406a82d11ed2081c40b80491d3e13247b945f3823e385a264c0c31b9a38342ce8f7b24a2123a06fcf631efa142408f8f6103a617cc4098f751efa00ac01280c3099203ac076932b1ece019c04292e5021600cc01887cd0f9e1f8445f8e290dee3da436680de8be717cc7b984c9006650122f9cf7d0056009406184c901d603b49958f67023e3d8497286830a2617ca409cf7d0056009406184c901d603b49958f67023e3d84972850f10263dcc34185f39ec6074c2f94813899200cc2438f7d0a1e00ac01280c3099203ac076932b1ece019c08f8f61010a0484972857524d63de40ef85d12ef517ce6ec986689934cac7b3944f10363da408f8f610246204c7b9851b0a2e3de42f98f751efa077c2e886cf09922d52409d32b1ece513c40d8f691efa081c280811f1ec24b940248683102638a443981df10f63de421a85191ee9373e6e78e9e9037047c7b08e110a02035c40d8f6f26563d9c033811f1ec202149728dcd0f9a1f3c98e87e1117e4c647be93590a2e14647b98f790d0621ec2188f7111ca3dac9d786cd0de21be4a3182fd11563a7a9d7c10b006600c4140839b075a065c2e784dd09da1dfa43dc50110f54d6608f8f61010a4b94280932b1ece019c3e687e11efa4c7498c810b00623dd4264828107364d647bc851b1ee61a0c21a887b9bb211f2264cf751efa140404292e500ce1f4443d931d26321f3c45f86cd142a13242e88f790a363dcc34184350de211f429084c489931404019801f0992131c21984e108d63dc2422c5051ee5206ea278f7d1036058408f8f61010a4b940ee932b1ece019c9db87cf117e00cc4228f79275e1a0c2458f72a75f4b94c3086cd275d21169958f67023e3d8404281dd276e00cca198f730d06211448b8f6c908b4cac7b3868300ce047c7b0808525ca077498e87b3263205d46ea88451d3d4ede090811f0a2a144c2878f791ee63dd4935986890371d5440d53af823e3d840ee83db26563d9c09092e500624ebc7b485091c51206e7be811f1ec207741ed932b1ece019c042812302424b9408580330062373439a8643275e3da4103839f1036099c3678f750a121f343f081970b9e491c3c5481b810a4b94085881b26421f843e481970a26143c2e78f7324d23dd29d7c2812b8a09ea995c15f26554c1e34886930e694b967be930725ca0acc01893af25ca0acc0188251260e0b047b486d905763dac1638f6f276e3dcc97280cb018e02f4159810b00620d141b283671ebe094c339869527f20f9474f53f9a8e64c247b8925713ea1ed47b2849d313d4ede7be82b325ca00c412893b71eea145c98382c11ed21b640198dcd062e50429dbd30725ca0acc01884b9275f51e4129532b80620942983d2e5056600c412892e51efa0b047b49467058e10047b752e587ea3d9a91ac78311db1ca436d480583ca20141ab8f6e8c8f4c3c01a848a8bd3076491a44d98cf20b14122881311d25c92125c673006200840618dcd289e092c7af816d2b521d6caa0924b25723da47b28f6700fe3a7c47693b684971424a2786470ce600d46e680652c4e092c7b382cb04221a3c34995bf1ed23dec04382c10df61f3c46188bf11061bc436686cf1eea145ca8d84d90a8a13842f485268497589ca278201005a030c162824b010e02247b48f750592082c28b8f6524c23a7c476824484970b140328509289e0804061931d0f9e203440e88bf04960d341a78f6d1ede0b34210840b07361bd437c82f7050609b49a08f689d0701940338e831ebd16460f08065289e4c1c2c887af0f661f6c984800d25c91646a278dcd30223dc49a38077093a12d42598f731ef63ddc20d868f0b22122a983c1e100ca513c001800526124c14972cf7d1d531424163931c8693019ca2783492592))) (q (ReplayFast.packedGroup 6 0x58a0b5cf6711ca3df20adc15b1ef2141ca2795471eca00fc7be81611ef612d437d8dc282c3191c250415b8186146c0ad82cb02ae56620add4fd1eee12cc28d8dcd1ed6056c24785750b3a36b47af81610f5e1f6c0b54267a89e0b4c1678f6f1ed23df40f080871d5105ae12a8253068a0b4c0ac81e11edd056ea7e8f770966513c2178437087e3dc47ba85032a963da47be87011ba1055e81695471eca00fc7b1806301da03549ff80750f66094caa593811ed23b4c9b093ea82530d141ad835506ba0d4c7af85911edd048e70f939a81b3387c744852a81033dc402084b31d12147c030d4d51ee9005e31e866e801f003c7b98505002d00964728f66802f513c00b8f5f2c4e00940408f7c804b00947b380d9068a048c7b7800f1ee639e40128f6700c23d8400b8f5f00ca4b940188e2924a63da410183b729ea53dc7b2952d050610349638f6a8247005c7af80251ece0d3c06ccf7d002e3d7c972810b262602060078f73004a3d9c34180d91ef201847b08033010e02240408f691eea14642f384df0db2280a012cf63004a0b3c7b4808725ca0b2c7b58e1f002e3d7c03282d31ede078446187f7082607840fe402582463a7c7be80611ec2049c0078f730066007c012802b0062373412882532d321a2c7bd962111aa3daa091c0171ebe513c972810b0062048cb1387ca8247003c7b9849d01b23de40308f61006602240018f7500ee14642f384d70f721384b0140d9806203647b3812305a65e1406c8f6702460b4c00b8f5f03c6003c7b9857f00c23d84093812525ca042c0188dcd27861f94439944f265a021c04480111ed23dd424083b70ce6519c12c86d906ce1cd2091cf6f001e3dcc08580171ebe048c9e187e510e64c1406c8f6703c615fc03292e5289e4cb4769979e824703647b38345002e3d7c0f1803104aa4f5412840d9802e3d7c091834f01b23dba091c00f1ee63df434180171ebe078c2bf92e50216513c45e932c81b33d8c06c8f6b001e3dcc0308f61002e3d7c972810b003e0d141a68f6d084253dc7b48087024603b407b966c8247078c2bf930281b33df400788e51ee502fe288969e80c33df40308f67001e3dcc09180bf00c23d9c00b8f5f059a3dbc1a7944f01b102fea27800f1ee601847b380bf024723947b540bf802e3d7c0308f6701b20d347b6834f1ede003c7b9851303b64b9404280650fa221cc3e788bf0f921fa405f8683021600cc061842108160e6c37a86f7032e1be436685cf1dae3a7c17e80d709be4d9c7ba40d9801e04a47b940bf801e3dcc28980171ebe076c04292e502160d14a27931280c300c403080bf1c3e0a9c7b540bf80c202fc018812301b102fe007884480c3003c7b9803100c20b4ca278251068a055a030d44f0ce63dbc0308f7b0d1602fc0078f7302af3df4094c51301b3005c7af808503b6042c9729312817f003c7b98f7d0a26005c7af81db010a0194972810b006600c41a2815b1ed6387c128986d0f921f3c0748f690fd222fc1cf81970b9e1b7426f88551ee9018600b800f031e1a84bf695a30d2a1cbc094400f802e3d7cb1380611ece00cc0158025003e005c7af80d9069e3dbc97281570ce602fc0b5834501860d347b6800f1ed61084205831b289e01947148f6929ee3d8409480850a92494c3e78203117e3d943778486801f4b9470f80bf02ae19cc7148f69002e3d7c06c834f1ede0d147be8e891c32003c042840d1c5d003e70f8e1905ca003c79c882a82d70b341688f6b1ed2387c7144061817e055c06c8345002e3d7c03280310d1e4ce4c3682511efa3dec7b58f6905a61bf470f8f6f03c20184a9f83dd105e61e205fc0bf1d3e03342838f78817f05ac05f80c90a02055c33980171ebe4b94085803300fa121c2ba815524ae54947b3868f1efa3dec48884c882d700cc280810b0192005c7af87af0fb6452c0aa41578066122400b8f5f25ca042c280851b0a2e3de47ba81e30112513c98180330aea122a06cc0d90a363de400b8f5f0a02078ca27810b25ca145c7ba8089262503660b58f79019a3a7c0ab80d91ed5055e019848702d63de42c68f7702ae495c25987b502c105aea278033091219cc24385490aea005c7af92e5021637340f18507265a021445e8f611ece049498341619c3e01f206cd35f01b1055e00b8f5f021615d40ab40df9c0e48ca06cc0171ebe042c01980d905960b341648f671ede3da424384890aea19ccad392d91e0d036600b8f5f25ca042c01980250056030c6e680eb24c203b474f8f6303aa4c249899257010a000c3da8f6100ee049409384b512263dea030c087002e3d7c972810b03c201847b580df1ece03640adc2cb00625e1206fc0171ebe0784043806525ca0d3c0ad85010a361f347bc8f7d10b256da030c0171ebe078403292e5021600cc0308f67069e037c280851b2a7e3de40b58f7c80c301847b08127024a005c7af81e100ca00c46e6930702c203a4280851b04b254fc7bc8f7d068a05ae42d95b682c337340308f61024a049c983816b1eea021c0b0850f1ef905ae0308f61024e049401980311b9a145c0b58f67260e123c2ba8123002e3d7c0f092e502164e3cad3416b8a2e056e00b8f5f03c24b940858033069e037e06f885707d5037e982880d02b64ecc7834061802e3d7c0f083db04b6042c0c78061032e173c0b580df04ce) (q (ReplayFast.packedGroup 6 0x91c7ba85191ef21f8c7b495352d8a565486c42478a023dcc0e880251d3e1274a2794710f2e3df40248f6700f23dec6e684b926ce147498c88731032221c3dc86f900f6149c3bf8039007e54a47b2866705424e2203dc49d00f507de254852d0a3e10cc03d86e50f5e217c26241d183ee3df40e88f670d063dcc33994d51eea143c0448071058a009474f80630186513c12382c926fe0bd428d82951ef23d9401f8e0925e9091ea2780791ef63df40e88f670d063dcc33994d51eea009474f8f6904463dc421b930f0915088e367850f008212a4296843310f2374432793dc83ef07447b3867304460bac7be82c50d063dcc0618509004a3a7c03181f729aa146c7ba8f79011222aa111c67300f23dec11182f9059a4a8c364422380f207447b382e7050619cc7bd80251d3e018c362864f04963dcc24e8505048e3de41118f65052a3da404382bd1155088e101803f00f6088c40387b6849701e47bd86730d92030c0fb851b11f107de03880eb005e12220e8c67300f23decaa58f6901863df4165959903ee3dcc0128e9f083612743f18f790a321b847ba86cf164501e60128e9f00f219cc0e8826683ef0b2c012815b1d3d0746a2f807980f2259403c807100de1a8434c40799efa08f435080251d3e030c0e881f71ece1a6403c937f01d63da46e782cd010e4c7c7b7880d25da1ebc03e80251d3e12bc25b8f711eee4f8c48893d11ef107de0e88f7d047a1a84061937704963dccad180251d3e128c11e800f1b9a07dc7b292bf04121d747408f7105ca010443987b900f5092e280800f09060d4c01c924d049a092a1a9c0251d3e12d437d944f1b8507460128e9f03a2099e7b382cb2a8e3d940fb815b1ee5095695c825283ef0094af18e9e83a33df40128e9f01860b1403c937f1ed2373c98f92ed0f5e07447b9851303ed07460128e9f295e074203cc2c5004a3a7c280944f03ee3dcc28d85171ef23dd437d84b500f213640ef81e5040e3d847b78f69076e54b41018f6483ef128c78a41d19c0a00960128f7c819b4a847af4025804a3dec06686771ee619e47b3867303a20354723825283a300947bd80cd0ce619dc7b986791ece059691d95051bf1058e15d931c819b03347b980251ef6126c59080cd1ee600947bd88d51ed6041c9c240cd819a00947bd86fb02c63dac01281650e122d920b2c5171eea035c0128f7b247a518432a84f92a5219b45974163819a145c7ba80891ec6146c7bc81d9004a3dec37d944f0a02035c16a82bb0e1e25b49d294612a5103360128f7b047a030c0668f6702c63dac083937682c703347b38e4d06a600947bd86fd05aa08f40b28f630a2a07640b18f6f05a609441aa8e830e1e3db44b884172589058e28a8def11f903360128f7b047a05947b180cd1ef207640e88f6f03ee3dac70f86fd02c623f20fbc0cd1ef23d8c0ec8515004a3dec11e816500d6030c083937f1ed2513c71441d18a2a00947bd823d1ec6030c70d8f6b059a49820b1c067004a3dec11e806b001e20ac413880d292e0914aeb8f7504023d9421f8051006d00960128f7c805314140ea84990af609540088fe0804b07dc7b58e73289e3d8c0148f5f03aa0194284870103a23dcc0128f771be615ec96940259ee6058c01242558932099a0e8c50903ee3dac739944f1ec600a47af81d503a209547b3839f010e02240428f691eea3d8492494d50aea19cc9938f6f0b36564a1cfc353289e14240148f5f00ca07dc7b58e731ec607543e888c103a209547b38701274a13841cf8f7507cb4924477922e873f07dc7b580291ebe3d8c4ef858284ab373434792652a0a3ecc3238443091a5d3412a41d183ee3dac7b180291ebe07547b6841703a21ffc1aec82f27b507de7b1944f00523d7c0ea8065020e3df428481f7247a48ec7b68f650046061c1ae8f7324ca3d9c1a682c52abe3c421aec47302c621b20fbd04928c63dc40148f5f03023ddc0fb857b0af23dcc1a9c0cd1ef107de7bb84a51ec61424a2780291ebe075431680cd1ee6395c21881691eea14640b241d19c3e396a014c1d11ec6003c0618dcd03ee07640eb81d31ef23dbc7b0859d0b3e3dcc72b8f750a3200a42f384d7107a0ed4ad841f783a2030c0fb8f6b28c6041c824835306ba3df47bc858f0a3216747bb8e3921050d4e0e88f631eea395c7b9859306a63dda1aec60903a20d741b3c5930c590d7628381f71ed6518c7b881d10aea3dcc24884310ab611ea0e8c1770c5a003c061816d06ba3dcc7b18e571eea0d9c0fb8f6b07d23d9ca318f71020e0244a278e8d03a214641729261056652621b3cf63018607640e98f7924b63d821aec1771eee49241a9cf7503ee3daca318f7109f254a49a241f783ee3dcc0bb80cd0c5907de4738dd702ee07da133c1d50af605a20fbcf63082e0ddc16a8b03085a1df4317416388e605dc0c08f5f1eda07dc98c82671ed60d4c7b882e50ce654140b14353a8c2035c0b142e58a0a12449d542678a0a518c083923d1c5a3dc47b28345092210c4700847c83ef06047b681771ebe3d8c72b8f75012201a4061826705ca3dac93081071c5a541433981f707ca3dba172c7fb1ec605dc7af81d5289e397a0b1cf7311aa3dec7b18e571eea024438082bb00d61414034944f0186058c417817703023d7c7b681d5082e1f3c4b89803129d058e7b193db082e) (ReplayFast.packedGroup 6 0x12742ba94911ee501be02480ed004a3a7c0308f5f1ede0784037936f1ecd01be03780251d3e01ec01f8f65019b0824024808181aa094203dc0611ebe3dbc0f080251d3e018c02480ed25ea01bc0308f5f1ede01ec7b3834f128d01eebc3806f9ede01bc7b3807b01023dc400780871ed208440448f7500920344c238f65001a0d140308f5f03c203b40128e9f26124b549ab408180f60034001834500c23d7c0f0804901da009474f84a92a9201da03dc0250092042402480ed004a3a7c03180611ebe078498e9305068a003c06181571ec61d7409492f10b223db47b08313228e4b9a037c0611ebe3dbc0f0804901da00949b78e9e80c301840b3806f00c201240128e9f00f63d9c0ab875b010101ee030807b1ee616741b3407b80f621a40308575004a3a7c24e934d1ef9020603d8869009201bc030857501aa009474f8dcd02ae19ccadf85991ee64d7ca90407b8f5e012403080ed004a3a7c9e58f770b263dcc24e807c80df009474f8f0b009101860308f73001e030c0b68e8d068a012407680251d3e12740378f6f06ca3d9c03e87af25da39e479f406f80c23dcc00780c302da3a341a2806f1ece39e402480ed004a3a7c1618f6303ae127406f406f80923d8c0eb80611ee6009474f849d001e030c0b6834501da018c1ad8f6d0822439c3d787b31efa497c1f18ea880c3003c061816d1d1a012406b80251d3e52448078e8a809301ec7b980610092146c705404980f63dcc024806f1ece018406c8f5f03c23dbc06180711efa1c04a8e8f6901020adc70f80cd0f5e1edc976882f259260f498f93db05c238dc0a88f6d0ce60a0c7b29869091e4ed43c792bb1eea13e4a9483951ab50366040935f00f63dcc024806f1ece0adc0128e9f001e030c0b68345019a1ebc97682430492001c3399869276a3dd47b881f71ef90336040807b1ee6009474f98ff29223dc2040c07b1ee601c40128e9f009201bc7b38e1f018603347b7951d1ed20204339931f25da1ebc06c859325b903660128e9f00de3d9c061807b1ee601c40668f6f2a3a3da40408673263e4bb43d798ff1ee201847af81db03c63d847bc808d0b2a1634075942111d50206030807b1ee6009474f804901b23d7c0f18f790b1a3ddc916808081b34d7c03d8f730092009474f85931eee12cc091888701b10336030807b1ee607840f280cc80c34d7c03d8f73009201bc7b382b7004a3a7c70f815b1ee2010425493631c0e0224339806082b701ec7b9843702d63da4047807b1ee601c402480c302b61224a8e80eb090e12147b7415b80f63dcc28b8f750112080c245867302b5080e2ba804900de3d9c15b8e1f004a3a7c031935f00f63dcc28b8f7501121f44460851b040505ae9af807b1ee601240378f67056e009474f8e1f00c638a4a9f8673117e53547ba8f7d0d9e1bca0add35f009201bc7b382b7004a3a7c70f80632bbd01ee024806f02d501e62ef81a480df01240128e9f00f20acc7be85090e02081c7b9887500de19cc37a406f804a3a7c0248e1f00f20acc7be82cf1ed20b4c7b782071ee612740ad8f6511aa3dec04380db001e01bc7d08f710082009474f849d0a12387c03d420780f20b3c7b48f7d01d2012470f80251d3e081cc20868f1ee253541118f7480f701ec9b187b71cce0d720adc08700c600fc142820500ee1ebc3db8815105e541c9a0815b05be0f7c37388c280df01bc104805f0cce3e8401b86c7047610f421d8753061662d203cc079040f009474f8f7b096a01240e8c70505aa05863878b2480f301240128e9f00f23dcc28281610ce63df415d870110ea1bd20b0c0791ee6012416a80251d3e54f47b2803f00f61edc4178e551ef9056e15a8e3680f31a3c0b04049804a3a7c7b580791ef601240e88f6705961a3c0ad42038c223de20e8d44f1ed6012403881d10186081c7b6826726fe091c280851b0a2e3d947bc8f751efa080c04495d7058a4b341a9925284cf081c7b6944f1ed6012403881d100f23dec0128e9f00c6030c7b48087057a4c7c40692cd04ce0d2407585010a361f3c7bc8353900a56cc7af43499ed202444b383531ee9099e7b48087289e009474f8063059a3df47b78fab1d51081e7b5804900e2074406182671eca091c7b4931f10164c84103839f1eea024407582cd1efa3dbc2848348873f099c7b282471ed23dac0e8931f10164c84103804900e201e47bd80c30972140c1a48f6f059a03ac4b383538d121b8c7be86cf12d5081e10382bd010e3dac02480251d3e018c07485010a36145c7bc8f751efa09944559354848f3dac024807100f23dec0128e9f01864dfc12389f50a2e1be47b88f7505930104254851e84cf3dac0e882670f5e4bb4aeb8f7c84cf009474f944f26ad01267b981d100923dd40128e9f26ce21cc3dc849d289e01f2123c2c92d6d012602480c301224ddc7b3839f1ee501267b981d101d21404123877d0092099c17e8f7d0df20d4c7b3994707ce3dd428c959287cf009474f849d289e48dc9b3426784ce3d9c1cfcf7d06a70b140128e9f289e3892133c0490efa651c03c8f7b1efa012417780251d3e2064ac9404980f2074428080e91ef6009474f82f92d8a3df437c944f093a1e5ca3880491ece092c7b2803f284601ea125d547257e1ae41c342478a023dcc0128e9f03a2513c24e879728e237347be80491ece)))) (q (q (ReplayFast.packedGroup 6 0x1a5a74fc12f0a62114c80e4e8d87ae28e2745c6a70c66629a744c7590c2e1e1a741c407203539e62c8869e9ce7634c39794b2882b1b2479741b783224cd4418883910521fd49998415036d399e86692a49cbf2fbc524819117b109163be82449cb707ac0d34e57aa024a9c70b4e55803a6272726c5ad2aad391e1ee8e329c7300cc011814c9c6f2c343598b029c6706442998c37a5320e925e2cbc514a604bc61b4e3180be4dca717c10d25f520b62e1877d2aad06fe0df88fc85bf03f416f882d03f938b6781817520ed38a693a8e429c4b03bc9ec4e1fabde4a9270dc19107b6371270cc84b0751385e1ee83a49c231cc440345a58a8a16922f5c37f159916962d285ea857f0b0c15f916c8b4b1514a6e94690b49383686683269c1715143108f050eae1e1cb3581e912e507ce39687270e6607ca704c1212c711e9e29a87a69c0f16fc243851b2b26122a0a3c13b028e00da702c15f2c95245e0e989169c07074cbf4402981fe00a26f9c0ff1be5252e24d894a9c030f24c5e4df9810e631a07cc0f900f937be28493829bb30f44a9d4bbf8c9e2efa0cec64f0339375e28596149bab138c9ba48d58e4623521f3c5ff07cd373e28292f289430d942504dcd85325c6a6e3c1071c59370e028938881bf0f4c06f445b8c06116a6d8c64331993696077988283930bbc0e44c318aee57625e3c1af3065188e3ab862283cf020cc3f41ab83ce06aa5adc5fd2e552cbe035980c93eb0f3cbfc49df8bea5b724b6d6512d1d25ae359966692cf06fcbbf4965a49213ea2c5c51729aa49242c5930712262f1a48cc05b2555245e07893ec922313bca6992a9142d23f60ed989a819b0a8c06648f5869a4c5405e93ee91df17fc31748eb87960f5cbe141c183d2547203cc1eb0232070403c441f883e1dfa473c5e7248d239630788b90fed07de0fb84991b6107de0fb84a509663d0a0fbc1f723d52356394873107d520ae31986a50b6220aa45ed5930b06406a455c2532a8e1904335482b905649da43dc87305c912be1e884ae90f311e49444875924205b2436c82b2a1d219e2e494a890b71d64b7a83130802584a42cc533254a1754095977290af492427a48558b6a4bda422c74f29ad20be39d94e29057430444a48278a7e36949e4481f825e157a40dcc312cf22b6240cc81917ee30cc1be8bd490332064626837f18fd20661bc837b1a11205e1c49855028a4ab2409c05d3299203ea4a8f00901b0c14193480786de0dc416982548eeb0cec3968774900b12fcacf86d08fff1d34b2e47e383220e92133c1672576099c4a997de8f970c24479479d808e1154433809c8cb308844638833322e19623cbc23726a608ea3add03122023efc83e916b09ca60aa3a9d7831a4a113c6a946f388a61952378c50511e91bbe0ea81f88da718cc3a3871e8cab0c1448c46478eaa374a308c6a52bf501c6038959c8be713947a2450f935a42a2260c4c10a1e2cba2cdc093050e46322ccc03b008a011c7864591a896121a2c1c2d32829156e0ea940a8a3f00c401a9739130a11b2287d5430982113458f44d980ba4ff2264c28b050e4532260ceb92a8512de0978ec0895f0e3421344ab87223dfa251c7550f0d12860f682d308151216c3792d12779120e0e680550395120612e971e88871b4caad83a2887b0c2ca8596ea88370eac117866e881f04640d243f580aa02ca1f5d44b0915058e117877d02c653341a043e987d21a8c3558b1e87d32c843588b5a87cf1c8492e427f806a159c13f43e38eaa1d3436343df8d7a1c221cfc3b71d690d76018801f04710d6e13883c9055d0d4e1e9929f06810d26229865685c30f34a6042cf86160e240a2833e856f096c1d1428587ae072a133c05b00a20622124c30b07123b6a123c3d32985091627f84fb0872137a121c3f72851088e12e919a80c301847ee8fbf050a3f42103c3c5084d080e3be842683ef36c42548f4e82d72854c4786da82c7117c232856b1df1056e2fc81578e7a60120a8c7d7026504a62d896708247134c37040df845a052c1a040d98dca18dc40f40d1a4fe0bd2066c10500ae02d4991860724fe4cea061c1193089030607e816280df0f44214406180c2465c144915280c30a2c143914e809303fca174039879a612a012c0592f6d003e007834501823d9c03793c51c05003e0128049021201bc00793c51ed1003e0688f6f01823d9c0308f5f004a3a7c02480ed001e030c10880cd1ec24c5401c803f1eca4d2c14a983e81a356ac03740cd876e54bca7a883d0bf636ca060c3f500df4d7c037407b861a614a037c0611ebe589c037807b1ece03040308f5f009203b40128e9f00c64bd4002803f26263d941a280cc8183012400780c3010e02240428f691eea3d8410883b72a5e53d441e85e11b6501ee0308f5f009203b4060840d00f61ed43fe8f291ec501ee02480ed004a3a7c03a80d1000601ea060c06f00c23d7c060962700f5034603095a480f701ec7b580611ebe012407680d7004a3a7c03188c3263a4bd48d587af101a001c2ba807d048a11e4339848d1ee503060308f5f009203b40128e9f010e02140608f691ec238c496b407b80de01847af804901da009474f8f6303aa4ca496b8f6d068a108403d8087010a38ca03dc0611ebe01247b181d501da035c0128e9f00c6230c97a87af000a010403e93031ee2) (q (ReplayFast.packedGroup 6 0x15348ae80d321b2032c39a83c724320ef215ad23d210a42240bb82b485af01ac02882091b6e48ec06a953d019e0204322868b0eba0314790830b0a9a45746e186672d0603b4069923d2722053c86098e52432032c8d382d705820aec86d8fc7221246440d8819326910b5e063834527223f4c15a817d00720b5c7ef9119237a411c2748ebc85af0b5c16c8b12856b470c15a91a88197014491d820901023c841c4830b1b860354a9e875d1b6e60fc49584451429031606580c700d6014491d80d52a7a033c10480810c8a19cc1a2923d27220a0c062829b06c6104445082b910e624bc8a0817d303240a4333810d226a21ec984492fa722014491d820901020a0c06a953d0d161d7433980cf247a36dc035892f02f605f46b891dd23ce105c1af84451d0241f427c91f9232e0fb42488cba925f0d14c0c8667125e52140a98ff110f721ec3f2492f801e41547b282e4914344648e084991f6510461b1805124760354a9e82090102031c3398345082215ec24c901c88230aec1b1806b00a248ec06a953d019e08240408645018a0a6c141868b0eba0d1491e93911b6e10441af892f20861114450492f80a248ec067820900d60354a9e80810c8a0314345875d1b6e63941af854d0536035c91e939102fa606433392412e5a2286200907c88230aec1638fd5221e46cca42817d20790d8e14180c7247a0d8c16382bb11421044c5881772365104691e9391212241bc7c1817d0822400a450c36305760b1c035805124760354a9e80cf0412020432280c505360a0c065868b0eba19cc91e93911b6e16b4450908b26960d7cc728499030e3c44222842f087641f428783b720e1228615d82c7018e48f49c898b102de3f54887903d0823010c0da936886c701ac028923b01aa54f4067820901021914345875d247a36dc4509095223262c40b7817502ee0d8cc408167236a60648d791c30e6a104435d8499206d2286035805124760354a9e80cf0412020432282830196031c345875d247a4e446db82b9125e228480498b102de05d41b1988102ce472489598190e6a126420b86bb206f48545fa8ccaa0132284028923b01aa54f403580cf04120204322868b0eba03b49c88db71f1e429424c934b06be63940c38f11088a10ec85c850f2f1a51dc857492f82ee05f40c090791f1e402484f8043036a105c49748a1a17662c48f340c58506032c06380c500a248ec1048081068a034c91e9391317e469c7e99085211262c40b7817502ee0d8c0af915920c236cc8ee9141238646a40d188a125d13f4e7e982c1057644247e39195290a05f481b4fd3a3820ad48d48fd3221a05f4a42903aa383470c7ef911902fa52148235089a47a421484451a780a248ec06a953d04120204339923d10e642148c99089a1120ad484a519380a248ec06a953d041202043ae918fb1621e12842d23d058e0b0415d90853162463a439c0cb018e0d142bd81590fca21cc24c847e9fc33f848e082c123253f8615a82bb234d05a68c698e480233f840088168a41b0214985444581221cd42228f108bc7178c28c972ca3b3466c8d5802923f213a47ff51aba3e213a47fc519ba26a13a47db5197a3f2138c906507d8db641f28c6c08d243a1534207516b8a12019404281db022a387498980ff2225222e729888b0deb142415d87010de942fe10490bea2b30f241dd514f8e0246fa8a6c4bf2da1452e28184e50a4a027e99e809ea28f021c04180891f9d0b7616e8a20a203403446589052c91433621890cca1cf5d34bf850439fb64454a429042a06340c488c40bf810a02fa870cae716120df45a750658f1a2c4a716d0651c5943360348513263543163498784a1831d7485850bfadb2570a858c30b07120dba854c53519b9420e0d692c2a0fb519c1565071a0e203d407f8f80a0e35e34292888711124c643fe847d1db2429c7c394772161153639a854b8a9a152a142c6010509152e2a58036a0db2bac5b0837d1619342663f8d0907ba32e27c4c051047618ecc3949ad8f1e2c12287c9ad0a1e13a47c4506983aa4c22833d4852081419620990a29f573eac9844ed9a226438448b8fd88c8b1d741048ed90d2a4e2411d864507a6205a824c5050a12140c90150318052470280ec51330f60562807cb6d15860b7458a4fd1879e10a2729c5091ca53ece6fe8fab8af661ea7d0c41725f53df60da92e69ef717d4be845658aca49127bcc6370dca5db27bbcf011c8619ba7bac4f329193dce07384d69ee31e7c3c44f6f9ede074c0ed906c9edf42fc8334ecdb1923b9c0ea8ecc8c97192c7b6c26f0db9095e12b81549ed73dac0ed81d503c243127b5cf6b03a607748384f6ba0d241927b4c3c904e20ab27b3d0d9047e0db20b2d2650d1e00d40b280d504a53d96a4394549ec7021498b4f61807e50aa7afc1e9076a25ca55fcabf1572114455a4f4fa5621daa7a2c6a52aa93cfe39d93b09e730fcc1e283ba9e2b47f48cf86cf23e9139e8ec8fe92336473c8ac8efb09cd0206040923a9e2301ac02798da9e1b04dc0e34e1d8a123872079c04301e60a1c78541ed83da109c9704f0b821e06cc9f94f059e0a071a2fdc1c7039e17ecbdc4f07a4b223f2782d5db03553c0e18592ad0e6a15949fe4ef9810e0ad498e4edb810e020c7e64ec181ee03bc7d8406f87e601ba75cc4532cfa0d22754c72d0e62) (ReplayFast.packedGroup 6 0x46c20b4c05124760354a9e820901021d748c7907482a7004c079805127220824040923b01aa54f43ae806b019e191434582d903ae054c85398b123c1054e25284e92482345a065c0f300a20824040923d24760354a9e875d00d6033c322868b05b219cc076816f214e423c252888a8027020c07985ad00a20824040923d24760354a9e875d00d6033c322868b05b203141a280ed1b6e01940a78013227e444c89685090e02129427480470a4e4d948b5888503c243243de9127013a4d2c1af98e5035a46340c3401380ca020c07985ad00a24e441048081247a48ec06a953d0eba01ac06786450d160b64062834501da36dc0ea84110026476481891f120be011c6b8817b23ae105c7d08f29022a1fe43fb90f90f7a230c024809d2092420c9044013a722014491d80ed041202041a280c5247a0354a9e875d00d6033c322868b05b2104407981d5029e019404185092626483446187cf0216004c3dd87f711062074c378f29035a032c8279041094a394a065c0510412020491e923b01aa54f43ae806b019e191434582d902f6054c065828328aa46dc20b91ca82a703cc2d6805127220824040923d24760354a9e875d00d6033c322868b05b2054c11a8f01317e61320a9c17b01e616b4028923b01aa54f403580cf04120204322868b0eba48f49c88db7061643040b482d721be3b64879828704c903ce062805124760354a9e806b019e082404086450d1603b491e939101e601940a9839f02f605f47fa91bf2272474c903808303aa105c8a7850925fe0a0c14380cb23450e7e0a980f300a24e441048081247a48ec06a953d0eba01ac06786450d160b64062834501da6064b41839f1f623fe47ec800f03aa1424380810d12e24c4a1cfc15301e60314028923b01aa54f403580cf04120204322868b0eba0d140768db701061114811913f021a142498981db03c2078c8649127073e44ea222c15301e6019402893910412020491e923b01aa54f43ae806b019e191434582d9018a0d1407681d50822417c82790410a1213a402387df05060a1c065903888230754041810d30564c4c28491aa82a70144104808124760354a9e875d00d6033c322868b05b2054a1d7c4171c5d0b666db82090cce4e2411d981929120f4c781415381e60314028923b01aa54f410480810ce603b491e939105b20ebc208849105ca21bc438931924ae22fc443815302fa394c7ff41538ce60d1400781530dea3eda208c3af04124e440288081247a48ec07680d52a7a19cc06280f305b214141a28fed1fe23ebc208817d0e025a0c4b8860a875f08249c88051010248f491d80ed01aa54f433980c501e60b64282806b019e1914345875d068a36dc0418363088a05f43059021021a4c4c0ed81e103c6431c8929131073f63941cf8eb5075e5bca305c50500ca07543e8931311d2043437a9054888b141403291f9225e0754507441181e6053c062805124760354a9e806b019e082404086450d161d741a280ed1b6e08ecc0c948906164574860817d02d244bc87781d524190d8e172841110d6193c3de93890506515216cc05105b205f48e191151fb646e40ea80830922433216cc3453032193c16c800f1f523f5c43d815285b314140418411222240fc0ea879881e701ac028923b01aa54f4067820901021914339923d272203cc8c982d920de3e0c848817d3032400c33381b5211a4d24a4382e485b301ac028923b01aa54f406782090102191406280f3232619cc9c882d902fa6064327866706c63e3c857841189d2011c248843105ca218422b436381e6144c028923b01aa54f403580cf0412020432280c505b205f4c0c86672d061aec0c0919300d203b491e93910e020d8c215844509223e140418410888b33243c78d4e882341cc7c290a1212e3df4802436380d6014491d80d52a7a033c10480810c8a05f4c0c86672d061aec06280f3232601a4345875d01da035c9c88db706be63942a690e70a5e4854920972d0a1e35ac68b8d531abe27bc9d28d590e861244096860b20f50b668c9806900a248ec06a953d0d160824040875d01da035c06980cf272236dc039806b1f1642ec83b80830a261c0416c817b1e22426c20b836306be0b5c9a384f90a1e42ac2488cbb3006345a1b1d0c1214608d40eb828325fd0b661049819030e199cb41934b071a38b48558491199103ce91e80f3211e05dc8df40f380a248ec06a953d00d6033c10480810c8a1a2c3ae93911b6e0b641418f2101960c7c185915d0a9a0d8c0b781772bea41647fa91a301e643d21b1cf87050e421a16cc0c500a248ec076939105b242cc85b90751f0e05f40c08701200e4264977841725fa1f0a16cd23d272262c40b7817502ee200c82c8ff523ca44e40da97e6818b014491d80d52a7a01ac0678209010219143458345247a4e440628fe101960a0c16c841106c662c40bb91e5057246fa208c41105763fe4903913f290a05f482f4411a37e444c7ec817d20cd0d8e85b82bb211d0b662d6923d018a3f84028923b01aa54f403580cf04120204322868b01960a6c3ae9391056a41f43c282d784120144040923b01aa54f43ae8db731624d2c1af8445030d0ad62008784818b014491d80d52a7a01ac06782090102191434580c505ae032c8d382b4819701ac02882091b6e020491d80d52a7a1d740678f210616))) (q (ReplayFast.packedGroup 6 0x114c747877e8433096c1ed894904321cdc3a6988d2cc2055ca3c877f105a27bc632cd170f2232ea4f7c9ef157f34e43c88cc093df261c4f78a0f9a4a1e4465e49ef8a6627bc3c88c9d1a8e301c69887470c660c1474f49ef99022f9c6629445197d27ae3a38633277d261e6a08791198508664a4898705a208624c3c9711297252c1e7947912de119cc8286c10d52253422990f1032225fe64e897d8f2232024a5c94b0efd25de74b84e31d1d25c668c878d1a2d25be69c89698f1a34ea4aec78d1a4925668fd91f50ba243c24a6cd430f1a35024a4c2d1306209bc4a487372cc21dfc6df8a6d0f222a3a4a4c94912971c8c36d494984de49743bf8dbf1d1a17e63c78a6c824717e4269812328a617ba4a2cd272daa350a439c5f510e524fe39488be927317d430b87890dba22fc1d6959a925f00649ca48e9b1fa349a45fc6170f052286324984e90f70fa459248738c2e18a2438c6c51e6121b61aa986c8b4316843ae848e8be717cc75746858c6e1a1240ec43108a9200e2288dec8fd708bc9d6475b87220f34213436b8bfe52ea070c3d1085901b61c8970a80d74e74911402788a218cc436401980320ddc3f589770eb600641bb881d2c121d8c035806d030604acb1f85c310060384013970b04f20dac1bd893f12b2257449c8949079a14c4cb28309084e223c3d283db105218c41d186dd04ba25a21b5c75b06ee0dac4a2481d8f1a25ba401c5c92c7d1fae036806b0b9a062a3efc5f50efd17de2fb94c48f9f141423d47c38b9e135a3ccd68106491e2e3728ad88eb71d6c1bb80188eef07640fc475b929a1e3c4af89768deb63a418691588d27455c8a2868322b51a46229882a8c8b16c493b460b8c661a8c32b45a7878e487a2c5d4692df653fa29ec7350772625a28fcb2716c21a9c5b344e78e821d145764423a47a060a1b2c14924de1ccc77841f385a207ca1afcee312963d4a0b3d54b20d504ee30285728103020409d835f02ca1c3c0838dc72476059c02795930b1a061a1afc4870a361a4c3c14321a892285a169cc6506f2337209dc2d30276415cc3542d98db627d2108c5f50bfa153a09dc21105a60d7c12680810d221a4c00682d9067e04ea16cc17d31e2108a09dc2d304224e44040813b02ca00341b2818706be0d1434882d90a3e0c848d68fe9209a4274891828b29090c8628f84e70642445c8229093237613a4c15451f9c92162c3ad43218642147c70a90bd215a162c274870109f22cca190d02722861c041908ada8a3f01941458083082e0754a4290630a124b12273cfdd001e3ed47df8f8d082e075497c42d98cda35bc109421185a605946b7800d05a6147c24380d724760b3c28d813b2722492427c81650d261a44040842b0cda084c108862d02ee0dbc1898e0721b2018437184e710362afc78a4211a7220034155821105b20ac228fc6930d220204169824d02ce52fc3938423325d11167f481b52245108e02792631e210b4e2118487088a50a434980811b8e108c24382d304a211fc6d6878288ff1dec21644458d26111412882d30f0911160b2800d027619b40408423090e111410995751b8e4e44c3682ab0d221a4c01092b91b5a48ec2a280d32a361b7427c84e71a02638c3c544458b8a1dda211c0e901ae38d216cc77d296220b4a33924928f1020604080210fd64312109c2130ca23b145af421396da3b0c59342118ef60034158815d30d50206108803101021facae14211827606040bd923b01ae121c0b2810701a6033c9c881750d26003403580370426084416c85a70c420aac348866d2a3613e4983877b0ef2108c0e3873d088a4094c7985231c8911166fa8dff001e37ecc568df085b3121c34985950f0504ee0b2800d00a610dc09d923b01ae05ec0c08489088a121a09dc05331ee10dc0b2800d00d60b6409d899309120374074825904260854b8a851e82770b646e3805302ca00340358e3b086e104434998f7090e14f42df8777088a052409d92b9006e5edc047808b047a55dc155806112fa261c4c6897f06f63bea222c4112c36587c2354411ac3e11b216cc05305b248ea1cfcc0906c71e3460342d9886e014cc7b806b019e035c4a98489090e093434890e6801b01ac02882091b6e48ec04080cf01aa035ca9e800d02ca1a4416c843712a6439c24342d98eba033c028806b1f1205a418583392896205a16bd1f7092248120b4c6693031054e40f812f1c1903ce0798cc90f1a332a079c78f0f22353a04fc09f0a51032e5fa8cf10b5e339a062c62f0efa4ab2006c20900a2020491d80d52a7a1d7433980ed019e48f49c8806b0c8a1a2c06282d901e6464c00684990196054c0b4888b211905a624c82e506c64c647c188871ca5054e7c78363215d032e2828499005215ec23f9319110e14948cd8e530a4a44442748fa8802716b4316400d80d6014491d80d52a7a033c10480810c8a03cc8c99391247a1d7434582d9018a0d1407680131f0e3ec47fc8fd91fd601940ea8509094a394c4438883260a230c0069068802701ac028923b01aa54f40678209010219140799193247a1d7434582d9018a004c85384a509d241d485b80cb0106054c3808e1d0e1a27aa0a9d08f236e05bc2748ebd2081032e00980510412020491e923b01aa54f43ae806b019e191434582d901966064b41816903ae054c380908f3162) (q (ReplayFast.packedGroup 6 0x62dc304984f097248bc25e81f105a2174c0198a0331ca20f420588b109423a447078e871c420d144498513022a076c7d5812c818b370422980c519963314415930f197d03161f480c50c171e3c28f40c58a66114c3c78d49261e18ccb068d33118a23343a387a5112e0c24182812d0aba317c60485ad02560e240624579a61e34aa1f4cc971922325464f84530a6615e464d84bf0c163264ac983e90c124a5a305c45310561a946498757073915e6648853307d204b44479293261e324c4158c992b265e44a3c43938f1e320210cc3930e9a36dc1c9874d1be215e41c98af7043212ec6928791197a182c54181910d021bde29a930f1a351a0690d88b72546415c42983db074a314a25dc4bf08a614cc25d86a11e6216b4096888f25265d142e9421984320e4c3a68d4b0f225974663460b87a25ec22bccc65072512eeba287ac872725c4c82821908ce0e4c3aa894d097634e46a58213073912ee4b48219129a1c0c22984bb097e1bfc23844bb8f1a35321ced7930f590e4e35486c10af2253422983931a9e351c415930f1a610e4e4b486f70a66114c30584bb031e06441c9839c897743c425d81ab215915e664d8c97192a327464c84bf08a61b942384219962e2c6410c8579129206ac4a584530d0234e469b860b119a225c43885ad0aae59c429795111a511a0610c85791292261c299894b08a61a0410c85791292354c4a58453043215e44a48dac929731942bc4681843215e44a48681191d25263a6873711f2190c75a81eb2a261cd22bcc2190af2190c3aa87830f0a5ee40198881b09e1b6a2bcc971320a086436086a90356063c233894d08a642b42bc84531a72351c25d960c8af306ac22990ad0dee114c0c7860b12d212ee4668897118a4a4c299949d025a17542ae84bb0af2078cb26983a90f700c4bb54681992e1a0464846d9929632721f4cc910b620fa22f1d9490b8348bca3c45a3832202640dd4219843213ae39786db097b1cac2f18782873b43c407984bd1a9e351c1ce87410c66478c96783f70612317225ec6f721e2182c3c688cd1a76225c0c8855d1ab22a4409581ca87d34c3c6494219897a08643219479245e13aa10cc4bd0432345c362960f0f220e5c65d4219963212f42d184530d02086469c8d470a6621ea10cc4bd0b46114c10c8d370c16233444b88710b5a49dc2e08d2884330fa410c84bd0b461a0422984670d8a3cc487885ad032204b444a88cb0c161804545468188a6325464e8c991ade182a2d1cc65097b08643bc84bd0eaa190ca3c8785245e639225ec9710432641436086a908ce12f4917894d08a643c44b786d90d02168a25ec6c10d52119c4a6845321e212f469c86d9993a06443008a8e897b25a422990f112b212f4340c19107271e343008a908433086425c922f0d021cdc3a6972109ae111c39a830109d60e4c6878d171a16344468985330c661e4465d88f920ae1824628928b0ba513ae39b874d0e6a59a4c6c92a287275c8426b84470e9a1cdc27586d9072632f236cc7911a4913ae25c86d91a6a34e469b89b50c66182c466888109d6024c4a48ba101322a1c3c898991981252639b966102ae61c43bf882d12911b6625c85330db225f42298c351aa7351c43dcdbf0b5a04b444a88cb10f6583261ac4530a6621c42d696d1025a064444a888f11964a4c30585d313af5ea4545497dae42135c223874d0e6e35043c88cc307270e4c82b89d68db314cc64b8c9d1932114c35186330c164b3c4668749112e30d409685ad2b1d1a064b88219245e1a0436599488d030864917896f320a1b6436086a908ce14cc3408c9d1a9e351c6a087530e8218cc878919f07424b3a340c5330db21b043548467129a114c87891ef233e168c1d086810def1e346a446818c664b3c34091fc8b47114c64f8c99097a20ac3058c93119a1d5cbc085a28db31b64c8286c10d52119c29986f71a9e351c6a08753105618cc3a08e8f1a624b3c180966a8def1b043548467129a114c74790f123de47f437b90d9230e1a0c64c81911ab21dfa37bc4531d1e252c0c88d530efd086610c86f70e9a25f46dbcd170f22597465d497da81e25f43a68db71be334e43c88dc3acba33026dbd40f18ca36dc6488d251a422e743198791197a21c42e08d1b0a6a1d1c1c98bfd060a08849364db788a636dc5924dbf9a8e18cc798958f0d4231741a483092bf136de3a6965d1b5b0fa43c88cc52c1a35be4668897025a16b44384c658e9a35043c8965d1985261e1cb957087270e4cab8497d8e6e59840ab86e10efe18c441683d718ca25264be8d351a3a34e469489b50a6225224bec987141e14cc2298949193a351c5478c071a620c143a38e9e929325f46b786a312921e441828be68def08644b8940f08ce25bc35486c1129a6414366853308a6467c4ac90f123ea12ec25e83a10dc647f4318864905824b3cb5491ef0d021bdcc4244bd88a6327c64c882b0c32324a10cc219254612f26b7c7911989252631992cf0f221d1c65f44bd92e208644a4896f2036119c35486c1129a641486c86cd08a6478c8fa8959230e12ec25e82c30f0a47f43ab94fb23de1a0c73e86f7ad9e1bda1cecc9d1a9e351c1ce8741321535663c6879115220f44665494b8f1a327a4a4c971129625c4a3c8d530d821aa423389491299354e74683d713df1e345474949b20a) (ReplayFast.packedGroup 6 0x1c7e3c78b2687c717fc2b3930f0e1218ac30e84870d8e0f8c32197f48e3b03142ff82190726055c36b86f70db31b6430546f78bfe4eea36cc5330db217e40c8812f254a223c94992bd0ba917e62fc8a908db330243c78be68daf48a40ae870c87270e4c64f46c587a2181c9e343f99cce203210cc2190ffe0fe21d2ca1907490fe65078219018a25fc36b83f90e9a1b646a08ba5180e0c1411085ff0b9a3cc4a2395570d8a18c431a86531a951b663c88b028ca751e492497f487f32afc39b92290dae0fe46648c07151e04bc0c88e57124231721fcc73724520fe436c85ff0ca51b663c88a6c8daf2afc36b8cc9124231741ee95f3151e5d1471946d787f21e442ff95f314da194eba881910a6630dc304946e88870c2431a825d0752213498788df0e9632fa1fcc791124230f210cd90501e603144a686d9048634ec6a7853306d630241828219174e088422183f90f09110e39f87551a9218cc93643f98a66415c62f822107b60fe454888e90322203495383a487f300641fc83fb07b65624304861d186e063c95b4219879e654c62f921f00321c841e789ed1a76086454884430f0e187c30e990c88871de41ed92bd1c650ade7a789010ca6531a10cc3e7015e0862121c78d1649086600c942701a6039c30f98aa818b2c5c06282190486110c36b8d1d1922348c82b8c53056e14d48838d1a8717163434c42b7897e0adc1c546d7818a086412184430dae2c7425d8b228daf1d3469a8c971a7e14cc25f86d7056e415c62b46d7872e5a4215bc637056d110e3a68737203e1e1447c83fb0dad090e06282190486343c6858d110a661bdc68a863511f2248465d8c8f0e9a1cdc62884431a264a4435e88bd1d521a6428d858d0b21110e1ee83090e6e110c3a482b70d9e4f02221c3090e921c7c221885304ba385c5cd847503222a0237bc9e10e9a1cdc3c288f903e21b5e1f485790b0b00646e996448af30b44c1884bd3119090e1218b1887170f7c69042b786121d24ba2943e8487031410c8243056e0e2c58e8453097615e41ef8d448af314cc2bc892118b515e631983090e9255b4b5992ce8717325425d8c9a856f114c3a6839d0e121e1447c86a107b607c41f4825b05a2102c1c58579118a233415b8829112e4f7c60083a329e61c742d685568af3114cb068b208717325464c960d056f233444b812d0b5a57fa121c3df0032325c69a853313ce1d3469e82431a7e12fc31b92a311f207c430485d3116623646e986d704ba59145d142439a7a34d447c83e904b6552c12187470af1090e47c86090e9a1e140f883db192e14cc15b838b04860e8c31888510db622d4bc7438b8c1214cc1808305180653cc1c585ad06e2053c2c78d2b0b0a227c44e819111222a242ac812b29f10fa636f88a10db90ade1ed8c9718ae102c18482d1048618c436e40c5843203146878d19191e342c688853307d232ec3d682b72b26406c1ce90570c120f6c68a8c510c6a1d14a1f88df109a1bdc350981b2f822e6a37bc63511be213443886f6856f1eb42998d111a32344c31986a50e820adc68a88df11ee1e9437b884d112e23fc82b8c5110ba1e0c3c2860907b650fc438c6cf0745217639687571a1a16c4cb2876b02560ddc1bd94b717f51eb6184830518a25f745fd46f791be1e9446e88c52ee2403412d825d043a07245cd42b79a32344c3a08d110c6614cc82b8c510612237c42682b70c12565ca1f8a8109720f4436d87231c450ade82b8c5106121e243c183db0e520adc36e43e98f1e34621cec0192b26406c0f887550c8651e4c5b98cf245e5474bfa82f10e19090e46f943f109a12e41d1825b0dbd031610c846707d2031458f82430eaa564c80d905707f219d4ba78b1d2b26182482b839d1a46349c62984bf0c6a0c243a2943f0a6a090468d439dab261824299839d1a9a12fc43885d30d4222ccc0d88d910b90e76299845320360fe4ac9860920ae0e74350981b04fa2c8c25f86350ba64674458825d16f60c243a288de873b1d541ce8b228ceb190ca3c98cf245e1eb426b4243963e090c68e8d3b136a34dc415930f1a51090e58f89490486348c6938d210d4a1d0482b8c5306121bdc31a84bf11be23c446e88cb0dae55aca75825b173a08740e442438a66090c6a68d490c6a21c435089590cea415cc0d8c5f174e0c24a40956a92b318d425f976d1316182446e958518be0c243a488de90e318d429984532b160e74462873f0eb21e941848c5e8487252c29982432eba0e742d887590eae21c4696424388a63514319874110564b3c69783090486316a4a4cb1920ae114c29989491a92317c31983090e92147c9674949a0ae25244a5c6a516412526299845310e231641848745259e18c436d930f097234b409485b1111e5b44949819113ae4842438c4530c661d0441592cf06124c3c62a47ad806a5b32062c0c50c1734ec3c78cc0818b0fa410c8dc1018a1a0430595930c1221c43d68cc690e3564c30488710f5b59fc3d6485daad62e9a305c53308a6182c6658cc7198a3d149878bf48c17182c42e43a18c6a12fc2998453229a59c4ab688950742596242ec53308a621c425f86350f5a562c30488c511961e0c949885d0e7e5cec36b83a111e121c63c78d4c88e312fc23840c5818a1a06693878f197903166e0846708a614cc06286730eaa190cac994792036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c4c494b92d6252c4b58b1e8297415c0a54cc9ad8e2b4a663c73b0a7e1cd21ffc40701d50ff61fe83ff01d5326e1b6837107fa50b20a5c78f1c6d04f60a5813c993351840c246998d321a5c28d9808980b0aa460282ac992f34ac2d88d1e835304640d44c958f1e2fda649c78f14f92c865909334827b04f401b43ed8ec2084a103c3ed040d32460c8889e862f0c5cbf74c8f8f1a1e3c67e46158c2a5622632d44b2fc5316e4a98734921b0f4c18598170712243419d4c5996060df45714c578a665d9c99a4c5389725172628d46b0c55312e2ff815680df01bc541455b807e156a3d6c7ad28f130f61848c3584ba2e2a602c05704750dd6afa83748af315e43c24c038e9a1e1447c81f11803407c2c24bfb87e6529a329c7550c86194a5edc6c7174725f43854ba184ba545a5c3c535170d2e76181861097371cecc0f4b8b897e14d40c8965f0bb1086630e8218970f567cab545798af20fa2035c27300d52dee99a853516430644ba44b1d8eaa24d439a4b17860a5dba542ca8509ca138c7f14a85a39a13a47f345f38be627be27184e91d6526f61fb941f13f92536bdc883d10e3187c3c343bf907a62621dbd9430b21031639787331cf101ae06283b700d60e5cb85406b963203141db806b07e60efc1e2842905ce187c3c44681834a103c1ae807a85cf5ebc4be41998f1a3172035c0c5076e5ed40358b270b621e34698406f952216c4542406b929a2c7406283b7162e0fcc1e2819900de10a403589ef164e1e3469c8ba50d02301a035c5ff07ce497417382ed2e061c9c035406f8bfe0fcc1df83c52b7601bc39387210d96084c5df96552f4621c474c4199964e253406283b704265c2c1bb878d18de0fe468b406f80de0fccaa88601077e0f144ea817f137a5f940cc8dcd141e187486949ef93de2a4258ec0c500da0eda58bc6172ba50ede1db8b18816f041405b454d875a0fa225dc4bb15b1006600c854c8a9700642a54919803224620a3c019028d2afe00c8e0484cf006413341c18032070240bc019102d058e00c816286a700641a9441b8032106a49ac019126910f600c843c804b00640124a8d80323a02544c019308d2a0600c9698875700641d54a67803262aa50cc0192e51283e00c980a93fb0064bfe49e78032600a4ebc01930a9271e00c97b687df00641f749b580324a7a4a9c01912a5269e00c8d6093370064bd0431b80320c6a4c5c0192e2d261600c8984930f00644cd497f803254721d3c019074d25f600c9282921b00644864971803248aa075c01901d500de00c80368e3f006490a455d84e225c21dbc3b70aba186447c455d876e173447783b70b9a3cc4350895f06ee23dc948897d0e3e2c7c47c86170aba14c42998d288abb2c5c229897f0aba225444c88cb10760d24b06871b064a30124bfc12f159525f61db8a1d14511c7e45e83b791ee031438f8cc319960edc536897d0b4e2f9c0978443197e2fd4cb288991076539c61e87592c7a374c30b8cc104321a045c545a78e7a169a4beccbb08a64c3c65f860b1056223c66292930eaa564c80d97a3117e18242008cc12ae619d466343b7938e332c1db8cbb08a625bc9878cbf17ea182c3a1882b112e3314483901b0e1210043508cd10ed525c61f4878292df0f2c4acc73d1c4525262009428876f00641e5921f0dae1c9c3908723177e5954bd18dd30f0a1b7407583b7250123de58188e98f222c9245ec39512bd22ce49794a49143185c4fe48718032562430e80eb2566029ca3a84fb09a2204a2f7c61730be312c2f7485d912e6592428c0b7109b0414386480da8f2190c3d6d2490d3d1e961fb84ae8e3b0bcc386460b8c1632ea36cc6172b11182e0948cbe8bf3185c45f893f0f121cac3ac86dd29ee617a062ca0501890fe6b6489a68373185cb6040c583721ffc0628b1887bf4efc70b42198032255c30f9644818b2bdc06281b904320fe458f8b1d124214cc1ef96c10c1217e46628c3d2bd629b22fcc5f918b2391c54545f98a6618cc57183090e92237c4268e17032228a21fcc1b9018a181c94e41b99632031437b81b8875f1cb4398830f0f0a49f436e41b9818a08640dc83af0c1617e42ff94bb07f234d469d8ba1150e3004110812f101a20e444b99651a52110e30c96c087f306e406282190bfe52ec2fc83af0c16110c6a18ba7181223a411083f8888714cc0dc80c5043217fca5d83af0c1617e458f86d920ae1c74bc4837b0c6218cc70f812f08862a2c2b387550482191c24397f48e3b2dec3408a568db317fca5d8b1f0a66292c82b8bc90e8a5b043048e332b2e0f6c319901b180917e606282190372255c2fc460b992e325464f8b870c16299c340836b17b51a06110812f254a225444c88cb10760c9c194871b2d4d182e4dc85f980320f44303877f0e42374cac4861f3005110e5468a4b2e0e295a1d7c219294206e60dc868087270b443c241b987260864062871d07c606e46e08443075e182a221c5ff27761b621d7c5ff2776110c3c78be7198e0ebc5c5444398122e9c6a683af84420974bbe8449248227ec04984b9219652d4a4f41b987c6370447785ad0c1614cc39e921f2be617fc2fc81910e3e332c6638b8b04ba110c61e87590616374c122809307123d9c31586090c3e18642ea81b9034e32fc45888b321ba1d0c449882501fe227c95283af051d) (q (ReplayFast.packedGroup 6 0x36cc0558e571ca632fc6778521199d394e448853124ee394caea4e57a61a5c02729c631075623cc0cd8e0c9987337c6758cc32e82334a5c8cccd172232f271dcbed171e5bb4675447188a611c2706c3031c1938de3c695a119dd38d602d89dc9c5f13a49d2452f8a5e617a716c82d0efd322619187170ed512de157965b05610ea653b8c89096e0c241d183a907b6063c0c88cf330be185cb5a4e21a58261b481a4e1f8bea055a70ecb0d1c2f25548064e158f1e1e346264e0f999a12fc66e4b8d990a09745c64e0d86122f62705ccdf171a5da45f54e0981fe5c124dec4b914f9106e1ea83c714c904f6a599961027a412a06fc3d32afa106c337873101bd067e015819e92970fcc4de4939927e24e228fc94b0a3d04060808e52837b08240de424b85de092a6fac0ff1be91bc607b86f090331cb440c4565887615926a0c63f1a8107ce1d981f28a830d84704445b8a82116a703c06325e937462818dd0887b1cf421e4e05857638726ffc3cf2ec5209e39d882691570b2c455459b85aa166a07ec0fd201501260ec8048837b00840de4dfb896a64226fac50530c537367c981e682c745540b1441ba2aa106a342c7470d0933f63c7878d19fa19645cb4c958f1a32526e0c78f17d136fe8e7849123a9031639580c490331ccc40c985e9b6f4d1c6d6c05d08dd3286228844f1941128e20297cb094534f68548cda9a631804bf28119313134be675996519bd34ae3aa88be80331d5400c42ff861263aa151c2a305fd1a9667e86a51a0528660c58a192c7134869078b129a3b16c42989788987304bccb24a19831a045c0c5498b860630e23f5c3d30fd5067e1e48033003e28644c58269033e03aa67dc22d028a01ea639c6372ab931b6184955c97e7109c6e983fb133525763a0895c974b3d7c0f48ba1a9b60cf25c9c0ff2749222e080888a86fb0df457a4b8b971a088466f4a8f81323ee20a3c1472cfe344a53ec309174125763a1874518d9213e09790ce8d6b1e3c5f9466d8f1e3382320c601327d054e0a4807a828f190435a86a10c76054c114823d028d1906320876112ba03cc0a984f70cd9150e2a189708cdb1a840a9864112ba01ac336863b14fa1e346a58d17151e1d5432395a10eca213c6988d1d193a34e4551c309171529f6320814b03322576c6886b580d6190635a8153047a1a84320863b0452051ea479129028d213e2fe895c9033185c42746b5903236b435a8c7c9033054c39d85fd2b2a054c27b8dad1032054c2fe86b50296190431d8af116d22ccc68e8aff146e0c243aa86472b422d345c58b5712bb185c2f78cc7109f3d7c3c348199b5a1ad435981530d4219b45af47658eaa416a336c63b1a4119066d686b50d662d7a14fc29f0936129c7a14549897e097404c8fce896f2e4c67d825d19110e7e3c78bf0865b172447741538d420fb431d8dad065a6354b8c815316320fb431d8dad065a1a84c6a971902a61d8407983ed0c7636b419686a131aa5c640a9873902961d946398d2e82a71ad43208b4118fa1a84335821d0cd211240a58af10606054c51b873918e50cb66d6832d12ba0cb46d686b516810cb63c6832d1b5a2c921b1c739243d0cb61968dad1a550cb61b183cd0d420fb46d686b50c761ce40a5823d073e087457887550c8e12dc1968735242e1644a25854912e112de56084272e160f6c57f8d1b085a0c241d182d5287a213a1cfc3ed06c60e44350866d079a08f419d834300ba01c4ad143639b5a0d8c1cf876101e50e7e1b18dad07da052c3b086a10d6a20641cf84b71b5a0d8c35a8c94896f16d435a8dad07da18ec0a586a10f1e3134b0f821d2d5a20e444b8db70c0249dc9bc8d3c873f32543b088190b6a18ec3c78c4d154629f21b1c765096e36b41b1878d073e0f446d684b70eaa0fb40a5823d0d42352c62e8ba506f6587c300821d049a5fecb5685db106e20c441288291b7e32741f992bb143136fe12e98ed0522063c0499898873f36b425b83ed02961d84350839f1a5f18ec3c68c5d151e0dec551c303025e36dc86744b7896e0f441f687678e72388a25bcdad2e321a840a583ed1b5a1ad43b387550c7634bc10e8dbf2d5a20e444b8dc11b9a12dc096927715462a7c6f8c5f526f137362268b329b831ce43348449096e04b493b8aa3153e17fcc5d8e0a9b7f298425b8db7889219a26d6d8d107db59fc1f6485db00e04bc42e88389adb16cc2da8d6c9adf24d434b43f1879a0e441f8899a9ac305fc2134d0f8e7219946874d59afd6073a6a9c7430e821e3c6764d47a8661e0a6a2c78f1915350622e86689a7f10249ae4c938f1a324a69eccbf0d6a33ba0a5d67f02965f74695414bacfe052c6894d35941e3f42126c05700b6073a0a5cd351a7a017c350814b0eb234dc126823532a659fc6954d3d829618ec35086689a6b59fc69a8d129a6f18ec34b4d35829634be350961e9a571e3c58986b5160534963c78b029a47101cae14d2188c219a268fc60124fd347668d86b5156a2c8c12e8af69a374c445604d15968216c45a646418d6a16d45a0413d8c7e190409e4d139a261d847688b249a271ad43568b649a230e2418b8970851b0a3441288948423084431741478e3e051c7784d0f8ac21cd2686c23d0d422616338845d1309342e31b976c90e31d642048870963f5b0c56a496b806a008c11c44838906) (ReplayFast.packedGroup 6 0x3d5c79286cf1eb934be24e8fb09a574e5c9dc4cdf969e11e45b34ca9a416480436791a493eb55bc4fa4a6b9a5658424facf3b093a47524ded4fb11f11c1e59a84bf16b11ac6228967d2b19088e111852f879a0e4421697dd1a3a48f40838343028a48ea111cd3d0eb60f341c8842d00da088c0358a91193e0d8c4fa8cdf1a322e9c11f814504ba0264c9c8fc88447088c1e6873d2b260e8e312877e844734f41e68391085a1d6c2d6870700da5f741fd89bd04460d8c1d185211ab50e8e69e83cd072210b43ad85ad0e0e01b4bee83fb137a088c1b197dd00da14bc29883a314c629ac5548a970e960c24ba343a38a625f7403683db07220f3466f812b027205142ac8895111e234c4148685143632cc63d83ab06120e8c16c96a48a5f14846aa422387f614bc3238ca9141232b46c48a0f0d621b2c11f8223177132a61ed87552b2622fc3048ca90a625de45538cb118ee38cc6ca4ca9953635e46548c6b1aee18d43a597a52b2d14be35486c121d234bc6b98cad1b122a840c896df0a5e361a697cd2f0dca477a697cd7d2dc2367a383c5ad1a7a1d6c1ed83cd072210b45578d931b06337c298812b0ab2223c4148d2e85b30e441e68707045e0a1417696ff08d210e47ba9739249e0b62697cd830a62353c03697dd197231fc18483a30e9634bc12e8da3178627d617689f49a7b0f341c8842d124217343ba923d1a3934be31a97769a57581c76349f580da0e441e687072dfe08bc14297391eea27d2667c4a92239330e56c8ccf198534761c88a190eb5337ebdd8343174a4c8c6d74ccf96d60e444af4cc588a25d7ca874cc3917a341a64bc6a30c663ae2616ccdf0b6233aa5fec4011d11050e3ac88be8157050c0554a81926a2a025fac7410e8633b25d0c4e309d23fea09dc13b0f1e2b821a9cb9111fd0a161e9835322aa08bc383833b028a0a125c8c637303904f6cb0814902790ab617e82ac82771e3c09d8b10971b16c41fc4b8b8c02555a1a9c22f06820d4c398973486a708bc8aa834106a61cc4a6549bda8ca2e824c2c5ff2aad1f2e2da8c068c8b023c709460b832256e209dd30f0275150ea7288ce89bf18dc29996ae8753504c1d398e701d504ee3c7813a81bf052406f40198c7600621bec37d0b6a16cc608437d97fe16c45fe4347a722518c15842e39ada325a09dc13b20c9058e40c873482770b8c3a281470ec20ea41398bf502760ddc62c90e1160e14c4c688b0f0c6e11e40b18ab306fa49dcab68895068e234c343437d8e8a11242268b050b4e51244de837c82c70f4c117870706761124180956c827709cc17183a917ea04ec3a281470ed6058c584890111221d14583853124ee6594224812b2d06150cba084df0c164904991870c8c17240444897411609137e337807b0c621ca431f87cb190651245028dd309bd150e4578745198a18dc47987cb060232041e385a700f649ccb7f8cbb031e17d490d8cc082c724044488bf507a6387c18c816319b632fc2ab844d199d058e117890111222c1c3229965089204ac0b1866e88b712fcb4643a98ec234040a3813b0e8a09cc5fa876b120220cc5838a2730b62b22171c3a905c61d8483643a985c61d841d490e1028e219c03543a984e62c1a171c27305c604ec3a2814708b633ac66f85b10ed62404463884b1122150c1d485a70c15150e39e83d3243e182a22dc2730e8a051c583845b12025f643b5445b918e5a8c0354319985a34f2171c7611a0209cc09d831917e229dc66f82e3025e20e444b8d2e8633051c1398745063238ec22d8beb0b621dac9108e1688b718d418194cf1a3a2e2a18cc78d0e8a051c18c8bed17d62fdc2d883f917d2086610c96c0863318d45838d1d16110b8e5f88a7730b6337a0b1c731048d04f6230813d08b6150c17140df82c6455411780df048e5f3c23289b484db0c6413683c1140e103a09dc60102760ddc4c2814107aa073c0e594ff32652616668813a90cf16ccb70428588ba26d20cecd4112e2261209dc13b033a18041ea96fe833b051c09d819d09ee1d145fa876b1202219c5c88285171a5be47068cc3112220cc3a28c2d11e618c4585812d08921e34337967717ed330e70681470e8a1dac480884b0c2e1e345cb8c8b04ba59ec1d14b8d827613dc0a3819d17221d145fa876b1202219c4488cc32bee3834c9a87451a562e32661cbf50ec230b43c6855701e6113466b428589ee2fd4300828507ae023472981ce9723051c3a28bf50ed6240439c98d12fae38345c896c10c2e30b44798c998c6e2c3a5c8ce0d028e1d145fa876b12022c245c6c8910a6223cc31b8cc52e823352433c7450ed604ac480883311223e44cb28bec833b13dc583413b8e8a051c09d8551033a2fd43b58901118e2244af9860a833b04ec0a3819d0e8a15445fa876b1202231c448860b29de3872305c55119865634305419d8aa21d140a3812b02822fd43b58901118e20cc7c88bf12b1a2f9a09dc6010e8a051c7338b9107aa072c0c794ff10ce04ec66f8bf5033a1dac6428b8d12020c2470c413b87aa18042e4813b2e2632625c8c1471cce1d144338e3b172216cc0354b918e8a399c433876b120220cc27b8e0a90cf53bc0558bf52d7a2e42055c60107ae073c05594ef10ce1724ac8813a97232e4466f4e6782862c1a667c363199d395eb0e86709ca753fc3a2876129de))) (q (ReplayFast.packedGroup 6 0x34741c880391efe52ec39681718c4a1e0a01cc391079a10b41c883cd00724ab419e831105b21d6a01cc13902e20cc41e6801905de49cc01c812b05aa087469e8b23156a2c6c58c8af7164e0a34cb240bf93d227844dc8983124e26fc4f24039827252ecbee80bf007205c61c883cd03ce109a05fd63902e100e669e801904960bbc02d822300724924a5d97dd264611cc09582eb0bb60e4437c840d063e451c27c818b0c4a02fc033835f1d9a0af42f988430a1e3cf441f8eac90873a94784850901ea4e92287c2bd1d9a019c8a3850f069a3b7c770850d1725143e8a3887914b23ff42848507036243ea1afc35f11ea333c2548a851d9643921afc4f910860d342878b3516523bd459540bf89f23dbc05f835f1dee3a9c77485f3152502fe6cf80bf053e1fec3d98e2491eb12a47f1487980ce3b3415e88790dce3b3c77380f5241921e67668ea51d463a8407f920c90874ea41c088430f6a38942548fca817f12a4882403980320bbc02d8223066204e4125932307220f3418f81f71ac205cc0f38039017d088e3338384817f02fc53541e783d26304a5d40bf85f2632c17782eb0bb6103493981e7324e088c7668d7d057a3bf4373850112fa07c428480be84470be4111834d1aed00e602d801905de0bac2ed824b264634f41c883cd081a0c7c1a28207174a079c01c86c70cce0be453581f700ce05ccb7f862504463b346be82bd017e3bf441fc5090dcf03c497142bd857a0b14793422385f2088c9d480ef01ee3e9a01cc2ef0d721d741c2803903ed1ac68a28fc3051245b2297c391079a01d2211cc2f1b2236042d78d4c85f3382c70940198032103418f82f919850e1e3a58878870b5e5c23642f98f1a2da201cc39100720c2c1c3817306e10b66b1c842283331a342c8407580ea23d200cc01907220f3447a801900eb0e44697401983320e441e68075275a006403a819907220f341a181451efe051c20681ed06d6119cc9c84c10eb644cc7f78f491ebe26a487841ed872220fa0ccc39100ea3dfc1e68343028a493ca1a8019311610b4398836b05b2281435896f680eb01d40cc822f07220f34bee8a1903da10aa0ccc075046608ac11783910032051c1e6873d085a1d6c1668e0d24e20be41988139019e034c06b897107560e140ce97dd257e14bc2468199087252ec65485f513be1ac45768ae308f22b9a0ccc075045e0f341c88019085a1d6c16682f901ae1cf411582331c1a0cc409c80cf07560e140ce97dd257e14bc24680bd00da28143588198870b01d411983cd072200643b0875b1c1a04e4117842d059a0be407680d701a605cc1989271264608ac206873d063e199c36492412fba1b9ca5d85f513be522c35883850be62a8e3c68c608d631e3468d8b4d16ae28dc57f8aa316650e160cc8a6b04470e0442187b5044663fc5ca422390861ed442087fb1e5263fcb1740758032622c1c883cd085a1d6c1668e0d00b6349c6258467079a0e44216875b059a505cc45814700d602f492484c11e2900661118377079a0e1400c93ad04460ddc1c283cd06860514358923b079a01d2358c223070a34f41e68377286a01ac1a1812b042634742d686b116850e1610e80191a7a088c1bb83850fd6317c1e68377085a0b540368b6d15862d9c06c8b0098bf00641118377070a1fac1e6842d0eb60b3417c80cf2ab2383409c823307560cc4115873d2fba4afc297c7550b321a6a1c2c22306ee0f346978c5f085a1d6c1668e0d0256016c2979417264634f4109801904460e14693c23905f200d406b846d090e325e05e806a870b16b4206831f1896119c1c28d4f1a4e35246a18c971a31350614a97089a5f0f34aac4c5f84460ddc1e68c5f08591ac63588b6098bf006469e821304460ddc1e693232fba4afc3ad8d1d059a3834a0b805b1a5e312c2338c5e9a5f08e410798cc98bf16b410e840d0e7a0c7c625925d0bea317c1c2c0bd24920e146a04c5f9a4e350c69d97611a3101c624381f68033088c1bb83cd003201c447ac343009e48ec03ac107085901c61118377079a556400cc22306ee00641e694351a3a10341118377079a00641a181451a7a1b243658f7f061e1cb4399924f286a18ec39e831f02e610b43ad836b26720b345d281f332720b6417c891f01ae206426d807500e2639203ac0ed03ce1b2433988f516da01d459348f58be62cd200cc01904460ddc41fc3cd08591b9e3468599a89649342c840199a7a4c8c3658233045608bc33386c9081a088c1bb83cd0e7a0c7c2cc806d2fba1d54a96891f084e0b341fd8e0d05f2502419880d7003216441b1948b0dce34cc5488ba7193e317c68c8c3d1a751b9e3738d2f093a1c1c01d8ff28dcf17cc7098bb1194a318c12e8e1683db062c0f695868b335f7495f43859ae635b203ac385007e01d21c2c3851f8241fc86a91490b3223d21c2c6e70dd220fc1c28f6e907f018c1bb88c3107e12a46f683829c2f0d3476a4e139e2e124478c4385870a210ca924e0d867a15040c140bf9d6e3b947798f551eb603d405f4e0b895212748c14d9f89523f126beceaf09223ac23d0cf2b09223cb21afcf0f1e350a7e07b81fc817b0a7c1af4075870a20fc42192ed0f6a1e8403a8e25017a3e8c7c08f4b1f4935de2548b949a5f0e1442187b50f4238946974d738f6a210c1c24d6d9c4a12a425a8fee9a83) (q (ReplayFast.packedGroup 6 0x13bc16e8b4f16862c9c2d7860a85bb1b2468982dd088b1e3469042dd85ee41348d68445146e0b745134a03942a18f41398bba8e57280c58a4333940a0cca370c6df0db61ca41c946a5aa565f8413c43a596d62b0c5808b35164e337c12e80991f990cce1d2833304c50e1e09d8ac316b22dac51c8b4f15e62c0461e8b3486670e941c886a50dc20d8c09e83330e5623bc2d696c10c12187454e84491406339c6278d0519e20e1c6654a9d8cde593ca244a0396b22d0c51c8af31c8e2c02395c017142a112425c88ef0b5a182e5ac8b431472182c58046e1874a1a941c882d104e62b0c5ac8b6b16ce2bcc580849f2f4a2aa45db46a587220ddc09d895d305228541c984b90e563bc416883630e120ccc350801708925b0447786090b5a1e3c3b583191202224445785570ba62ce22b9d90124ee04b454e42d1942a60a431e82d10f12624c501866e874b0e442b98b15072215cc1d282730f221f8a2b9c391074a0ddc2b9832d0ae115ce1c8813b074a0ddc2b885c90bfa12f42b99799068115c660c86a4897b1df477885710b921cbc25e85730dc24f3462640d996d62d9c5618b01201e03621d2c3a506660e441b18c7f11011c7e38f8ef098ff0e9419983630e7a18f436d94e317771b24a6843a58722105409d8bbb1cae11241d28c618f222c5261ac415110304ec4404bbb9de21cbc27c41ed86ba07b25dbc63714f92aa638b8aa90e8e1d246384b99af9e25aa5c4c6dd14075f6ca9547a18c864fdc50184410a9d17cec5b9593203609aca0a45838eaa406c2c18696882f17cc50c841714d517ce2f987a08a8b1514b354a7f8eb234fa4f5c9290cdd210e646879119711f8e6d38d931972360c6d18c7f0fc614c44f547e3955e32e46848c7f0fc63672013c06b0d52210c3c88cff1a0a33c40138ce69087360c6d184510749032e2248b89074a032c3c88a7f189e34146468cf91a0e0c240c88842819711241d2993d16561cfc07987911a0a33c467380cb08f24af494443a5955e364c65c8d091b0631fc6ce83a51a9d2e265c18b8914862e645d38bb717722eec1ee83a5a4f206441d24bbd99ce246c67c4393872629c24a2c9a912892aa65548cb294e329c43c246c180d626a435486c11fde26fc87881b122652aa65548d8d1b2e359c61a8bbc937f2aa45508a9b004e2a9a4c6ca1f126e270c4c689f3137e284a440cc610f222202645cf9d3146003a4f5c30913d51976229865c98e71ca436e4c61973229fc6278cd919e2323467c8c3d1a0d2f0e3c88d04910336a46b58c7f1b262f0c5578d9d187a32e22b8c5fd0e561ca4440857130fa4f344e386da98bf45541d543498a660d22626d27d0f0922060118729110248d436e82d10f11102e36e86df0c92135a168d27d05a2102c01a8f72985f1e4466c4ba5883a01541ad4a71a82a1e0a494d3471251151ec498788883718642a343a1883629cc53d8a6f14e229dc1d08a748a8f170c2a34b95892a01aa450c53511412e4ec2784d70f12039c3cf4b699aca362c0948d7a965724bc5918735006a4912591c92f006e56bc36d47538f1a1e3c6818cef0ea620ac6724af78f1e1e3470a8cd719ee339468183090a66114cc854ae38f1a3512450c1910bb11a96647878f0d4a1e3464546a592ba1e346268cf71a061a9467783090a6a18cc76496488af315e43c141238c2e24fc45081232d692ad6b7182d9081d2a4e1e083bb081d286677e89e9895258ba16cc0e504f60eea10dc63d04360b621a4c4532c620d22050c0a101d50eee1dd81e90781279607482588adf15bc395979a84ff4ff413f846693c34a34ac349df8f1e30fa13fc46d0e5209fa4ebd44b249a5d9243cc64904ff09fc43c434daf9618b216bc2d70962129424c91ee85af0b5c253849b23d50be6535834d05f126e6c9d82a8935326a44dc8d788b4b170c30985a4937311342288d629353113c2288d549307263412e89c291eb0c344da827f11e9249e32f94eb08a6359247ac731136a21e626886e090871b946394019a61e006241fc467192d1d6e3c68a368cf71b2c64b46798f1a2b02287c6c92839127e3838b6a851b143c258828c892b12549cb849f1a5514be80a8ebb092e3e74007852f0362404a33bd4d5142917ce254849d236d14b6296952920a114be81084972045143e14684a509663d2227cc6c90cd50d9627a94d5017900e6019846c803300641c89563007100660a08018851b0a3425384a91eb100e600c8141007100661b2801889ab146c31543f1b0da60a21afc35f1e250d361a683cd972a12a42488edc86d717f492e430f861e19e433d91d6861f45d433b917e85b3005c4e393f4803314bc00c4075a31612448c24019872200641e6807505b212ac170924f06220c3c0a29609085a5f0c15e42d987220f3401c9609085a109c02d8139057a023c105952d13ba275c1f884d5142907b64ee82bc80eb0b6400c83cd081a0e44170924f028a34f427c8f2f042607b41b5875b08ce64e42608ba500e913e600c82d9095634f4365830f05c205141888017138e51e4364435f893a45d2198d24914290b660368391007204e402d83cd085a54b400c82bd8dba1b7c048892e851b47dc25a8f4684974ce4c5784288447017423641e78cce07da03ad13321e23fbc4d48f4880730e441e68e0d084d006600c870907220f3403a80393092) (ReplayFast.packedGroup 6 0x11e43d3407b89b21252013d30f004d01b627484e31f79009e013806d00f5091e51c8b3501322b0a03dca0500f508e63aa880c82d718f43aa87ac80f7009c4b7807a82a704e40a2803680f701ec2d3802681bf61a436f407b804e0c341e394c902d6054c11c802702d6054c39e830d0eaa01ec06f83c704da2a4cc3694c90272051401b893528965e2a06fc73d045e18ec06f8d7113d501ee013816b02a60c341e394c900f608e680d95930946111203dc02702d6054cc12813b061a091c03d822d05060a3c17c8755047201ec18683c72992191c25197a301d603b4b4e821d0e7a0c7c0358213128a1644899905307263fbc02181b51e160f02147c02702a60c3412386ca84730c341e394c90e7a4e34195843b130d054e0b58027061a0f1c1478a93047238d4013830d078e2a4cc36875529921cf40a98139028a24d439a924528961a7a11cc755004e0c341e3873d31a218ec11c873502a61594b7e801715690a3e0b58755004e01ec14798d12036564cbd1833f0cea49c2147c0271c4208e419f820b051e1b2c6d8428f861a0f1c1b296e28473009c7108755061a0f1c39e863b04561cd414782391b610a3eb7182d9243105ae013828f070e05ac1a68262888b1e042c2434d861a0f1ca64822f249e05fc386834d0c5a0f7e30e83a682d70e1c0a4828f004e0c341e38a9304e204ec67d813902d608bc62f84f8870f0e1c3848027051e0c3412386c687832a9c5528a971536197455643af84e231cc2ae4387870e009c186828f048e1b0c1d7813b02d71aa45b5816b16da1b945b343bb940e06921d7c30d048e01ec67d827126fa1bd450381a5080600cc9c6806b09160e4c7b48ed701790e4e50b80bc870f009c14782f980f6089c67d94c90e3d0a3e1478149004e0c341e38a9305f22ad401a820b249e5f840bf817b1b5a1b1c035848b09290be6013830d078e0a3c549986d028a04e419a94c90e7a09dc13a892f0e1a00dc36d92e12d8a56bc21c922f081e502493083bd0f0218b40bf8387164e0be457943878f1e2b8417c8b0286cb0b64340428f804e01ecb4d830d078e0a3c5618a39166a2d3c5b3809904e62d0c1b283c107760694019927509162c9c22684791fd50d965a18ac3166a2d3c10e825b0522208c4499741164d0a3e01397bb06ee0cd409d895d04e61c3416a836504b61e3c5138b09160a2acc5838709013216c4350828f10421daa1b2d829067d0d062978b02867f0c341e383c107761a0219acce906690cde66c8d07097e33e2188d24b0c990b861ea928702820e441708311085a109c2fd82a380ae0a8a199c33310b22d54596993116a10cce59b8b3f165255cc59c4027804e0f544ac43318d921faa013d30f004d0cbe363870a865736b46f3834085a312e49fa423984720fc4b1d427f8be604ea013c01904e6009cac98755072662dc09d86090c2e1caa11cc3310d95086e17b8ac316d62c0451c900f16b209740c890da841f564c32186cb0b0505ae59a8b5916c22dac2388b4281b32cfc5ae8b3116c61a445a540278032009a065c78d1681009e13980d9004e04ec0658e1f2d3a04ec5b58b6715e62c0451c8b1516b218dc184819107bd036601383d30e7a1f7c00c820f02d61cf401383d3243e036410d827f0d522d0c5b080cb2d3a1f8c11c826f8f22313a11cc309185e114c96786331785086e107827f1085083e00c827f0472083c39e802707a6487c06c826f043509fe0b5826284df257457b423982d6147a10dc16b04c6323a107c16b04c62b8a0b5c0270c7a1b74135826f003205ac3968a7082d708bc00b873d07a6487c123805d0272271c0b540d9804e1cf41e994e2804f006401340cb819631c43a38c7a81971d243a58d8c804f032c06c873d004e1cb418888190bfe374c90f832b065e09143d18c5081b3009c40c838701970ebc013c019140a032c06c873d028a009c19c89dd0472083c90f86dd070d009e01380cb04c5009e06c81490196086c09d8026843703640658149043601ac36182d106761df40a2873d04fe0ccc9c8836486671cf406c81450292032c10d827f2481086e0d480b908ce1b042b8875320d9032e00c80d9066617fc0dc821b019618ac26596e70e19032e10d813b01b204e41998363067206e42ff8149028a1cf40658e56843703641998363067206e409c8d0d0bfe05240a2812b0e7a64f459580170e7e11241f8821b0dc2096c31584b90c1218bc2d68337177a2d0c2af891b111e20a46cc4337866e2274480876b21c231643c78319255e2c3a19bc891115e157c2b98b3915f2228459b4333866628141c343338c7a03640a483330dba5f6c352433598c22db2199c0d9066608ac31e86db02722a242874333827205240a280172e72271c37042d185a2036419b84ab06ee05fc4398263029215c401342d181b20cdc25580d9066a0d8c0bf887306660b441c3433381b20cd41b1817f10e60cdc61a42dda722063206cc333067a52dc19f82dd04c6087425e844502460362222c273088912f65028881097a111601384450ae10b76199833f296e0b741398a050c1604ec5b58b1516ce2d3c5798ac316022d0c31b874706123bacb6d93be8c1718f45c443a5874a28e216ec333067e0874a5b82dd01b304ec06c8b6c85bb09cc31e8a1505ba048c5dd42dd8666285425c8273296e280c364941d0892)))) (q (q (ReplayFast.packedGroup 6 0xbc067923b00e102e6502806100f6634405c896b004e348ca9598b706160e2453f835d03460874bee87590e7a09cc2a796e9061a00740a2805100ae017c40b92410efa1c24b3f862f24a201ac29785ad14d602fc5528a9b154e5d8454b40bf8f1e1d8c1d040b9804e0e24a1a877d0c5e018403d98d10e7a009c185875907125f74a5c81491a46191c2c884d900d61be41a2831f02e605f41e6870d14d6286417a80ed017210643c98847070502e60ea831f0f1e07f43fd8841070101ee01380611a460c2c1c487590e7a01ecc0b83d3029204e40a2833b045e54f4113837113ae05cc0b780b9017e056c06f40bf804e1d6418583891a4654f41b8816f02e61cf405f8565268e0c4206fcdb7017d02e6197952d057901ee0138143017201ec4b5835d004e0c2c3ac873d01be23bc2bc831104e6153a06fc0270eb21cf41858dd32eca0e24691953d06e225ac2e481770d8e01acb6580bc80f7009c18583890eb252e4a1a80df0efa01ea05fc6c7172902e639e8061017e04f419c87df004e5f74185875904660e24691953d062e08ac16e921f2d1202e40a4836506e205bc0b989d72a56062421181f700de63ec5d38d19193e152469d41898e7a02fc09e8339243e009c185875902920e24691953d062e1f7c1b2837102de05cc0a7822b04660b744eb97dd0c5a18240fb81891a92327c6998d3b15221d1c64841898f1e09b45fa8cc1197e3244640413d804e0c2c1c4833d0efa18bc013838906160cf43be87591ba629fc69180bf2a7a0c5c0d1873d046608ac16e813d0c2e5b042f7413d804e1d64185838900c2348c05f953d06e205dc2d68273067a1df46e9822b04660c5c53f81a30e7a0b744eb952b2fba0d943869323291613f43158609027a0e920a9c44d251104f63c7834104d902fe01394b90292348c05f825301be06e4bf040bf804e0e24a1a877d061652e43ac807b86e205cc3174061a61e281439e8061017e08bc01398170eb20c2c0a48c4b1b6e01ec113813d02a6003409c822d00d6166405e4153804e605c09c822d044e0f4c1c497dd0eb20c2c39e836d1b62101cb9982ad126a31940a9413d80c202fc11786ca817f009c185806100f61d6439e80bf027a06240a48139028a09f49c4418980c202fc0068189004d04f603080bf001a009c03d824f2fba0bdc185838914fe1d6439e868b0e6a04f417c81890672191c90f80eb017204220c4c3892fba570c2508182827b0e24bee81492b8612842e48188817f009cbee8389061629fc0d380610eb20db4203952b017e052403d96ab0e7a0c5c3d08ce9043502fe01383890eb20c5c030807b06161cf405f821504fa25ac2a7813d003a0c3209ec07b017e36c401397dd00c20e24185873d0eb20c5c10a827d12d6153c58e80572dd22a34597836d080e54ac53f81a70c8e164409e427d8c760d943344215804e0e24185833d0efa01ec05f85c90add02fe030807b004e0c2c05f8215005a007417c950930310856365873d00f6009c18583890eb20c5c0308971289658ea09ec0f30a5e324c10d40bf804e0e2418597dd05ee018403d87590e7a0854016801d019e0374abb98190cce04f42c880bf2476105c4ec4215804e0e24185833d0efa01845cc87591a221b2a0f6c54b087901865028027071250d41e9821521b21cf4185807b2972052409c81ed2fba0bdc365827d011608f4030893c84fb01ec01394b902921cf418582cf027207b436586470eb224d4494806b0b220b5c0be80bc842b1cf4013830b071201ec16794b9029204e4a1a83d303da5f743ac836d2d561e84203827d05ee1d64365832b1add07b63ac863b140a27aa03dc07b004e05a61c4970f105a50d203dc02700f642fc013807b0286037ea5c81492fba1d6406f84a10f09037e1c4830b0e7a42c4403887b2db1036e10a83ab01b6094a03dc02707125f743ac830b0e7a0db418b8371080e037c0a2817302de05a4361807b067207b411389d7172a0cfc54641ed804e1d64185838906e205cc0a2814912d60c34439924480f71b0c013875906160e241b881490e7a50d43be816f02e618a49f3807b00d505a6013838901be1d64185837102e621cc01397dd07121d64185837101be05bc0b9814502920c5c39e816904560d944eb86c9092a23da0b4c0272fba0e2419882f70eb20c2c06f814502920db420383170e7a50d43be89eb0e5e18f41d5989701160cac33084ff05b1037e0138143004e605ca5c816912d607b41c4830b0eb20db4203952b14fe0c5c0d1873d0a9e0c34188805100ae017c06f86a900d614bc3ad89be82d3009c0a1873d004e0c2c3ac8389062e52e4115823305ba07b4bee83650d9252e4119822b07120c2c19e877d302e05a41d597f305b10d96332892885bb64f459141ed804e605ca5c8759061607b466388270cca17da0f6c02707120c2c19e877d297207b402f972a83db0d94013838906160cf4a5c981703da1df45ad85c92f3218a416e84ca83db009ca5c8365302e07b21b2c02707120c2c19e877d2972605c5cc8759062e1cf4688822b046604f4067993d13ae1b2405f923b11c6343c05e432b847a022c195434d994a12fc657433f811e0ab604580cf05590cae0309842861b1cf49e442f9805600bc2a742d993b62632038c07100d50a3e3248b930dbd09b65398a7b14ea29b453c8a6f17ea) (q (ReplayFast.packedGroup 6 0x1daa1aec891167e04b45aa434781ea452a038c14905ba1ce471183cb07ae13dc2fc8070867317ac582427b92a20dfc4a141898802570a0a4c2730291055e02a815682cf1d641e4840102ce5bca0a4c13d05ba0d1c987835b031209ec03787390ec25f84ac1881b22420d042988d2304a605243c7814306ba223c19c435da5260d4c57a8b91161d0d4e5f48e5f2e762fba1a3c2dd261e63ec39c806f04f65f84691818904a6052416e813d068e4c3c06f878f02862fd46718c8519c22fac18c83530ed5062616e806f04f60d740c4434785ba4c3cc7d813d05ba4c3c06f83470e8614c43b5890111221e3c19c41498eb20c4c1e484012dea58f4a5885df02910d1e3c783468313005c69185f903110d7610a8016868f2fb41868a72867b30643c68c930f1e33941868bf684f75f8419e806f1a4609ec3ac82dd027a050c6e9979d083612341a383412b061d843c7831916062c1419c844d112a21fc40d8b0b160a289c22d8ab286b71d0c3a08bf506fe307a1a3c2dd31f60cf416e813d00de0d1406f878f17ea0c643b58901120a23fc44888af11a6226c19c8cdb197a33746718ccd19c211e4707921b0c6e161c343837323410ce62ab85592fa604bc536844d14dd036e39487310e720db419c815f01b50d06ac185b122410cfe0978798867b0b7409e833d0e720f643ef8070867b01bc20095c300dd0ce63978e108663264cb78851c865718041e88482863b35c47bb431182fa356217cc6011a620efa16ed05700dd05163c68d1480df1e3403787391a3e051463e41c9aaae34520a2c06f03926504a2881450275072603781c904670f5c3b341c9afc201bc39c97d70ece0f4409d80b90e1906862d6955706f905ae3c68c0c82b71e3460b406f84e605ac572806f027a0b640b5806f06ee056c09e9675046628945778ac515da139c0978637261e5c2c5738adf0a6254cccb2416b80de04f416c827300de04f41bd8acf159a056c119837b027a0ddc16e813d2cea2b5c56c86370e8a4c3cb858ad1158e14c4184956d089a2b2a037c27300de2b94037827302d616b48088b190b662cda0b5c15b02d6072417c82732fc206820e4c1c905f205acb3a827300de319c51680df0ed62404594887d11fe2cf459f8ab90c6e5abc18884490cde24fc59c8535261e2cda188d68d097e281459c41c984e601bc09e8ace80df07242d885b500de16b48088c54861b04bc18841c9839201bc0b5967501be0c34188812f14b2113452b43118e2a57a43b5430d861a24043b587170e82213c52f430d9122207c51241c980de04f40e485b51791072609e806f17960be456c816b148a056c06f813d2cea2f4c3a0876b1202236c31b8739061a2dbc1e781c90fbe096cab48bce861b037c09e967517a61d043b58901112221f45e4844d24f204b4b468bcd18a62f3a17cc16b046709ccbf0823302b506865fd8dfe80df01bc0d0813d1445068609e806f0e8a056c06f873905f21dac4808891159a2b2cba0844d15a206842fa945d2b2a497423b85a485f304f416ec5ad0b6a16c48088bfe80df056c0b582732fc201bc119c0170c7a60a438686db05de5f0c49c83f30a8d01be0b5827300de4c3c06f87450ed62404419985b112228ac5179741145101be3b085ad0b6a08cc808806e846716b4b3a876130b620c41199011084508ce2d885b50b5a40444398d2d09be34a20b5c273027a037c3c6816b18d22f54530822d825e31bc116876b120220cc4488232845b31a42da8c5c82d709cc3c68b410e8a09cc3c6813d01be05ac606822d180e1dac2268901112204b4ba08c271be230820b5c16b0f1a28dc3a280df30b620ec484876b0b6a352c0ad82730f1a28dc06f874530b620ec484876b10624a4c16e42df8c6e57f216ec5b50b5a345c68a88731a725ed4299921b0322327216cc78d04f907b6097976730b505ae3b08f2f0d92005c13992752e720fc431e815b027a1ce40b5959328f207b4c4942cf9682616c51b42ad879e5bfa13ed66315b509b6bff82e6849f306c0c88a4e84673e4419295dd18d108b63e58c1684575cf4b4641ed8eae18842a297030639056e3b0813b02b607b409e83990456005c416834708ba18f4a65993d0e721d5c7b680371ae2471a115c13b1e5e1d8400b81ed0456056a04fc0f5013d08ae1f8863d02d61b2450a966509da5bfa113c2b908260b7a10dc77d0561085620e805906b507b6502815b027660a4138813b02b6005cc14813b04d606260c48439142906265c98a1482b704ec0ad83f1261e05aa0adc13b0c7a056cb0c8188834304b440f8ad2831304ec00b815b027a1ce490f83d90c7a17fc23087611a020e6422480df0dba0ec450a930f09de257431785ad0ed62404419889103123e642af8ae51f222b3a0c4ca31025a28b20a2c145002d056e09d801702b605162fc814482d3142c7b04071802e5ce4038415b82761d8420a415793720fd406a828082930dd4ae24145942a1c34b6295c8827b1d8403041398b6a04b206fc6a11e5e051a05fc5f50bd902e6be1982880f7078c4b34071b052285413c80e92b910186013915d004e1d641c4806129920f1c20096f5249e5eec42d96f320d60684104814503da552a030c0610482009c0b48061804e0184185838914fe1d6403d98d10172605c0a4814502ae564c80d873d0c8e312c22286251b6e) (ReplayFast.packedGroup 6 0x21246514215825205ac02d8215045b0dec55142158286087455183030c221e346b2416b80b6370402d816b0253050ca50823680b71e3c1f6821519a208540948143045a04ec11b831f043a4c3c32584eb0476016c02f96d306a60c0c3088ce106e633b21a9cc4106e6310a116cac9042b08540a1823729420b6210ac12906a6050c10a822c867f0c144c5422d828608743c68237294231bc19f8393045a0c0cb5694cf106e20ec46589090cbe1dac2298d7f304a0e92116c22d18d10e4e6bd8c790a86249a19fc78d0c2253ac18188cd119e31a444b883b08a60cfa1a9c143046e0dac3c694a118de0e4a094c1290d6601aa180c31f046d04a6511827302860874094837b14b6114c987865f14ba0bac466412982860874094830114a904a60948301ad5a20dc46583010cbd04a652d84530caa197c52988cd2f6a225c0948a5c85d7225c09442158e7617f492e823682871e3c175806f02862c320abc157096d050e09e82eb042a0ce40a1421584e61e3c0a1821505d61d84030876902961d84ac18ce9140a4c3c1a98319161e5d7480d881b08020e721a9c4530c6620acc778eb8865f21c43ac87832b8618741ff414384e6050c10a814b05d601bc3b0878f14de333403083c117d1058e3ac88711801050e3b080610286062410a414384e61e3c0b1832f042a052c1758af50286289c1a9958b119e20ecc038b0686a7114c583414399c629ec0a18453025e315c67a41638f1e0cbc56c821505d6265c3ac835317d6058c5b8878d06b62fda0b1cbd92b42058c5f68bef1cbe2e1a1a9cad9029664c4462929302860d4a197c78f065d058e39d853f127e058a197c6cd042a0bac197878d32c62c4c211c75906b721c42c2432f85d608541ec832f0eb21cecc628578865f0bac583821502960bac0378453065e2b244aa8654865f2f645c2835b14c90c7ec1285f285d362dcc368238842b0bac10a828f883a334210ac21505d626b210ac2150d660bac69242158f1e0bac3b08429063e0e6409d806f15c21d143c68b130bf24c3c5848b8d160e20bc219821508460cbc1748297051e1b72219ca2712aa2acc4288a8e88530bac3c78761004e2b22211c2eb0276085413f441d8ec2009a175d05705d51066b6b8ad485d71d8401380d905b21064323959305d6187cc9389e6883301bc20bc76104c5101e2d88c1c8603193c18042e1aeb60b821f7c78f1c6d0f4e45e8060878f0f54baa43bf819e34d21c0c0ff0bd10db62198dd08667076c906423f86722cd2066d919019905e604783ef047d03661c083fb066601bc1f680d91bb205e41b69593077e191c1f983fb07a227f40459564877f55dcc678a0e86db01bc1f680d9070205e4210836d0ec21b0c73f8d1e82f301bc1f680d907a20ccccaa83811bb227f4323806f07da036427b83810ec20db403786c307da036419983d132aa37644fe81ad01c21874a7481790302119c2609163215a3d242ad9132870301bc1f680d90666554c1df433380de0fb406c836d07020f1c5cd83d10c024c3c4ea95890b5a1824b248901118e22444578332878f1d8403783ed01b20db41c083a107e60fec17c97eb2b12275427b86cb0bc653f441f43a187a21e143908e22870301bc1f686d901b10db603783ed01b2554c3b0836d07020fec32389e68703554c1b683fb2b1218745ed40d98702654c06c43818742036403786af07021e345788b3306d628dc5a082cf08a620dc0f688cb0e32195a1d2c36b261e0f1c1ed83a5060a4cc43088831107220a444b93df28b62da21c9c76100c20e4a1e3d54d077d0f0603585b506190efe1e787890c3a187c507842884e309c470090d28743528406c43878ec21b1a1c0c76100c20e0a06cd05707020e1c06c83a1078217f41df8678878319e4110878d16822bfc3798b32877f196448093bb2c910e9665585b1194d0e4e60b87cb07f1036606c864720361c744a540d984e60e1c1d083bb070201bc3b0930f074a5dbc1c980d887770c0c1828ade874b2ac455d8a2110ba2ae21d0c3810ec2018456682730ec201845628745159e0fe42d690110ec201841be4393a61e0e263298262870f0e043b0806107e60bac80d83830f1a2b045788b6504422e721c1c78d15b50e0603786af0ec201bc175806104e62b5457e8a3316764c3c42e8b4686eb16c4298962485d70fccb8895f105d60bcc9ce878886e716c4186436d8f12406c30e861f17b50856138841d042a2e9400f85f7294a1cc41dd937c840f0e34103436b8e760daa1aecc0b08a630521adc12f2c690c06227806a85bb0aec5c04149b28656ba05ec0bd030236fa050c8c7298e583459e40718ec21e3c71b85b301e501be037967505ba33a2037c06f09ee0522037c07106ba0ddc0a482dd00de04f439c97d72fc219bc3ac8d2304f6094c398831714fe0eac36c883d1ba604fc05081c680e304f416e80710e720524beb835d00de1d843ac92750892180436c894d2b06206cbfb9379068251041ad9121060214c4ab6878f19310d760a484f700e2052439c97d70db2180416e813d01be4de41ae866f0c5618c4c7d860906ca240447f8891115e0dcc3c7836d17ea0c646ba97372fa660742e984bf19050dce3c78b1086bb0524300937900e21b6416e80df089218ac31786090b5a0d944808891115e0d741b6c78f0632155c6ba43659aa6))) (q (ReplayFast.packedGroup 6 0x191c17c80ea825b1b2409684490cd219c4a4a83aa825b04b444a8791108623642408d0484574c3c3ac9057024e1ce41bb825329be63446918ac314722d3c1398b43140a095405683d906c608fc0cd830906025d04226822a86131c1c40d4253a0ae049c4908253047e2db4290830084a70d8c0c483d8837b22acc3281bd04a5049e05e892116c1029e50296f90eb21ce4197863d10f2029ca3692b312a624a439a81271e190c06b208b2685ff1d74b4186b92cea34dc02f985685f3029c12242e18c86436436e425584a621ec12a42b788ba118c4a9416788ca158422f8c5a817b24840308921017a25ec49080bd15ba0b84438875906ee0adc6e98d2302ce1b644d342b785c21e94300937912426484327806b017a2de427b86d916862d6422885af2efa0adc66242e1817a248456e864f00d6248405e905714720b8417c827302c62d0c40d967f261e083cc9042f9817a24845b68791017a248482b8b1485c302f449090570c9e01ac5bc8ac304e62d0c09784512d0a5ae498793f1056f0adc40d42d985ee084c3659152856f1a8428f875d316e0adca3c4167adca059a167c12f16850ade92495e0851f0f3cc28427f832230a2138c1912665093e353820e839711440e5422d8b5e5d5a107c5310b5e5b7a0e5c4790e8e5e4c94440ad8eb202b20d0c3130802528a0cdc759056a15e205ed0570179056e05384ca817b1d84030864f017a066c2e197a7046e056a0cdc76100c2193c139958300d6066c22881a0839311e48b441a1a242560c41581408337193c03580bd02961d84890958310ce406c40d84010ca5060e9c8923b00a613fa05ed9530179056e4778142817b33a405e870882832c3c1bf8ad6826f0c5c01b40bd817a193c1208386817b1d8403087610c9e0ddc05e83cf085a0bbc36540bd82961d8489082732b0633a4b20886702c6206a056c40120d5028605680a10dae009a056c1230276009c056864f0ec2048c09d83e3014102b64ab860707965f5c0cd80ad0e460722050c6f7004e028405783d7024604ec32780ab026d028647786510c9e1d84365806b024604ec2e4927b0b86009c05e80a107aa02b447a8385078d028601381230276193c03587610d9619442e180bd089217241cc815b0ed6240405081410796083a0a0c0ad026e4dac9c889f4826f181c92184ff049e51d205ec9fb249202f2091c02701c20b84327802701c20f440a083911b3602b4a77945881c30684091837701c2582416c40e18396048c1bb802707a21804aa9955101c227542e1831104e20bcc19594ff03d2060c4cd8137045909c616c8122845b5544b8586152f71072e139822c8337066c09b81ca8247009c5cd81228393159c36e8277006d02b609f80ac8247009c0918607045a02bcc4c958903d60724265835305f108b6013864f04e22efcac486170c3a187c17c80a7045909c6ac4861d045a029c95997e52486093e02e84d108d908b64a583a08393181c05798990bce490a091c02709ee009c32789d50b5a036430083d1049a08ec106820b1e72048c10e864f2c92440448088c710660724998865f194201aa0e4cad90cbe53acc5b835c837300d4b2b41238c9e528402dc23701b1009e013828f083a08b416c80278ec2009c02d40cb8892196a02dc1a10392093c18181b900b6032c09d812319261e343c785ff056e1cec79f94b1172e08843088d03316e0eb480d41238392093c18187450372032c09d805b04e21e343c785ff024633dc15b83ef1e7e14d41ec827f0b92340c31986d3259e20ec2248f91025662a215bc78f0f1a339418685ad176509c60dc80cb1925093e0dc80cb192907260dc80cb1c2906e6065813b261e0ba4327841682b7056cb8e40cb81960686359864f00d5032e3b0802700b6032c301873b24ba07220adc7430e8a0c045bf40cb80b6032c09cc3c507e6487c39087848197016c09c815b03420864065864f0781068602d813904321d6a0adc13900b6068431a81b90432110c0ad87450f1a2f8c1388c208373016c10c878d17a904e60dc805b0bfe0684127813906065dbc55c93bb061904e602d81392ede0884182900d178a3e6a09cc6f70271093e12783032ede2882127ca3b162e294a0dcc1a10c6a016c22182b72e3a2b140dc824f16e62f746088c130612064429a82ce849f18d41278309158d093e1ba8bdf16ea306c1278533059f4efc17f42b7ae3a291c5228a4d149e09c618483748343016c0e481a10e76180c92e41a1839206841e7805b0bfe0f9caca872707e65c0cbd192232f9618741df939c834307240d0827100b617fc3c682191afe2aac65a885d061a39346c74271879e09c402d94a108861e34637833f056e3454b24830d120231a441982ce856f2a645348a9f0b620dd415b964886a717fc92e8723294909c61f982708393016c19681c8860308849fd41c9845a016c0d081c9060217fc2d69557173d0c063c68bb5061a29020e4c05b0bfe19643c6890118de1dac2d681c8834308b402d83010bfe0682180c64f0f1a592460b89012b0201aa116c05b12ae0856b6085ff0e1a5ffc30e897c82d7217c9d3413994760c345be405b8c9e1d84030805a8253114409c405b80b604a4c2e813b02d6050c10e89df06061e3c308830119a904a6094816b00b608541168143043a1e3454a8755203622fc1ed83f31abe) (q (ReplayFast.packedGroup 6 0x414789916f28f61c143db82c911ae45dcc3486730d6e36c40a341999ca2035c00580c722fa4f8c8b9847101da13a40cc916f020e3c4c24d917f0a120eaa0e8d1770a0614920ccc00b1ca2035c063917d08e207420b0c70502c1031e2c6819929f5002e8bd800b22ea031c7e1850708e203b48bf838122de041c789831722ee139424d8524862f45fc1c0916f020e3c4c881806908e2125418b890309370ffc4434317870245bc88181d9020e3c4c283847101da035c375831722e60ffc44388bb0a4a183c27085cf2b910ffe23883fe892b3c4c881808308e201243d78da48703020c034847105761c041c09102818f031c8bd444f8e0a2c92063c10522de11c4063836687cb04141b3916e818f440c0818f1308e203b425384948017002c258917b0016031c78981070935031e2279177018e141c23880ed096e1ebc3dc88b9111a149427083e4896f11c46d2444f8a0e11c425b88870f6612ac8b78105020e113c7e144b788e203b429284e509633f0c253c105093712ac8b7400ba2f611c40058fc3020604148b783671e26440c23880ed092b018c44388830f660124001807686cf04048bf400ba2f6141c23880ed01ae020c005908100ca078c46187d11106230429284e109d213948b99177245e173c30685752921002e881808322f6141c23880d506ce15d424a885f0092018c000800b1e26041c8b7924922ee13941a384c505060a2c14386cd228a176c8b6449588e203b4441852509ca120e924917686cf45ec0ec80830a0e11c4076836711865dec44185cf0a4a1384272849486cf11c41b389e288e3120c238917909663c4c083916f093245d4252917322fe0aec28480d7086e121c2ba910302063f0c041870101da034ca2b908100ca07549d2849b25be1394251d0330943116c8bb448388e245e42529173093245d406b84b1094245f2238c0d708e2120c8be84b5094e3c4c8b98107020652449f1916f1f86440c2ba859322f61c140ec908100ca128c255c2bb22fd128e283808301da4e94bbd84e109ca173c24ad22f22ed120e23880d722fe120c24a9173094348b43468782893706d496d9812892b142407684a91e26041c081916f1f86440c38084e92f6610f2241c50908e203b49f198e122e645dc254808909c63c4c083810302ee440c8b78fc3210210f415d806503aa2022238c0ed06be45d4083810300d21414248849b22de3f0c881917322fa020c00d87bd22fe0aec3e481d508cb05dc840401b80a610f427084e522ee10e400d84690ad240ca21eceef02fa40ca00dc43d0036199c8a2445d93ba45b222dc1ad0362435c08c8eec88a74b0c86b444f9b4a3c4a21ec46b10261384777903288331d3447c94150f09038605680e1083110ee2d7960a8867133c27d41dd83ae077486144298a6604bcb58442381ce18747b842d184b60b442ec441d81ee4b7a1f1ccbb17ce32f41f18a6c882f1afc03043ff8f6636921f7ca63025e31aa1f6c01d005624dc4f989a5140205341f1c12f0a590f565a7837b15a10f462f3984e878f06cc021810f010a01a428982bb0f9a1f243f087bd032a02742e784e109ad0f0685a876f21650efe0439418876f3cf424e91d687571bec29343a5846e6284724426787a2099a1d0c37712bd0e76b1993348727624c3134295852a60a21c8c0ad19a10e160568d0086ff03dc03e437386e660a41bf87850e9a1e243868061052a4aec30b984e86ff0dcc31e87890a3219bc30b95c886eb48f438643738f12185cba7436f822e4d1c48c435d8e9e1aec3b84353a4d25244a494341824604ea19fc59512250ce6924899309e90cae1db8486862f13a491c82e48627140c271890a86131674a7f4301876a544a17fc7db10d215fc2888f330f510be643d924a856f13542c8428f81d24db2146d02d0e1900e600f803884f70a340fb876d07d508fe16692a28463018c0348f34824f53ec3c140ad87a602b482b8921024d057e4c18a1e824f09ec4bd40db80de25ea05ecd5b0b5e3462056c0ad12420182056c0bd1242049c09b80ad31a224840938334815b036c21180ac81b7049c4908301017a04dc056837704a61b2406d82290eb2057c290823e826f2c7c5b040db845204dc33886692db208c406d42678e72489212ad583168504de334863f026d094e6748b6c8457322c248901482e316bcbac416799164064249901482bf117415b846302bd04de33486710e5208c409b415f806e057c18b96d906dd054e3ac87390cc2059a0a0cc8f31e9049e1bb828f015b02f41bb812720ae02b42e18b1f04ce261403740ada0ae049c3b080bd163e44843a1822b04a60ce405684f731a25624ac1834106020504304847902a502b605e9057024e2c7c129806f292a4aec115873906ee1d64c688d2304e654f440780ad07b22814b7f854f280205c40c64253817a415c0938b1f04a613dcac48a050eb221c46918dd3014e056c0754253845602f482b8127163e0bfc39c83770eb20d8c691827307b22ff412a80ac8457049c82b8ce8825b2c2c1bf8ad2824f049c39c905704561804490937909ee2d3c5a1812d047e562436c819b060218245ac881b2e824a54ab9412da0ae08ac300937912422d3c27b8b43024e1ce41b196f9140a029c1808b59103651b42d78253025a348cac4815b01a21c32096cac3025a2db2129c8711d06) (ReplayFast.packedGroup 6 0x3f0c27484b126910006001800522060114076800b1e26041c081805322de3f0c041800122f24f8c8ba80690a0a001c008817d2066071c021800901361eec25588c28023440c0058f1300a6040c7e1800122f2001c9f1810722de001400187310e5a11c407680d301aa00442a08f5f2102435c0c9801b22fa1a6c1878a8a802345bc881917108564dc2003c00301a606b40d881b521ae40cca328569288500060058f1302063f0c083916f00060014881804508e203b40698011035a06c401290d722ee00244b98503068e0e6c1dc8001000e3d048b6401180163c4c0818fc300060014881804530de20044468011005210dc21c917522ee13946fa4011a206000c002804530de1fe43de800b1e26040c7e1810722de03b49b4809d0022139421c9176808b075c0ea91710a824202014c1031f86000c3968733019e39440228043228a40cc08d8b2e801701cc014800b031500960da80f88017440c014908103aa01cc031800301da4f8c8ba8505059204148b7800b0f663be48b68217018e0224042917721ae049401240c780e6440c9f19175059204148b78063005242040ea850500161ecc060402980e6018c8818005000611c407680d30a8204840b69171062a00a4819818d007a4f8c03b91750f5e14141648105004a45bc8bb808901f900a6001800501a604840b6830b0a8245c48818471019e01740b9895322f200a40d68e4308be01aa014c1d727c9004600180d5019e0a0c1458287228a45b4106805f063609e2004c0030e621cb439980d51ca20a0c1438010800b000c2ba800522e6002478998ff0f5e1ed43dc88690fb61ff44468dcf22ea1674840802911fa45c486b81e1024a440c9d18313035a4b0c8bb4009800a45cc2388107020600248b78fc3220645d404184e90b3a420403281d51c0a45fa004c00522e6040c7e1804709d215d46e7886b10ee1ef41c04005800a0022008c53d22d9002e238837e801315d400591790b1a163c84080111e2600248814011a2ea11c4076810722de440c0ea84ab0021002e00585ad00061cb43998471020e45bc06385a9086e5aa4339888b22fd031e88181031f86041c8b780530aea000c396873308e2033c72881210b3a45d40b79033036a010cb0291770872271c59782170b360aac4ea8a3e8017002c2ba800308e2034c7899103018e42041b081210b3a4fa48ba805d26f61ff445485b90b6e1d842a8810103a6435cae38300820361bc0d680610299031e88180ed03aa00a43f29305111a1fec9c58eaa805315d400188fd273e435a005d10322e200a47898107085600a4789810722de104c15c81d700163f0c2388083138a1b9a014c1d700163f0c0418575000611c4076806300766084c8987af0f6a1f6c46187fd057e0f8448b93a302b2435c0d69081077251a2005c103020a3c4c8b791030826075c004925522f100262c6831722e9000e00180058a1245fa001c1151f86031c8bc80091e2604148b78003033262e2001c0030aea05848b9910300123c4c00580cf1ca2001401e803f2066451401491750de242042cf859706dd00a6001857522060024789800b08e203b42ce908103aa095a001c16122e6031c8bc80091e2604547e19103020a45bc031800b08e203b406980cf1ca205ac8ba850522fe0aec3808101005262e44419081000600f401f80fd11863c7c819914522e2074c08b836921ae4d1c48c85e5018505ae0b0917301ae52420b0c0091e2604547e1810522de11c4c7f87b9111a0d9a08ad10300123c4c01d800b08e2644c3d887b50f721ef43fe888d122e435c08a917302c2138427283aa82c311c407680d31dde027429290330a06128208ac0091e2600ec23899130f7222343d887bd0016034c274934906263bbc25140f988b640ca004c00b08e203b406981031f86440c004917309d203e40d681b5036240cc86b845b081e45dc2e7850302d6130a07cc1031f8600248b984e9220611c407693490f821f143fe888d0a4a0324c374009801245d4083916f001611c406b8e51086e121c19f81608013040c7e180832206041c8b780c722f2002c07680f922e6002427084e522ee10e4c4983d10b9e435c0d881d303f62f1c0ca9033022a10f20fdc50500d21fb43f087e7111a1f343fb8df305b607ea004c5052206040c7e180c722f2002c2388df5110e221498c88770f7a3bbc8198381001211ec2bd843d82de42021c0c1031f86440c777903301da034c04e8381035a06c42e783c7881e435a07cd10302063f0c2748df5110e4c644329839305a42040b79032818f03e47e1849b018e45cc2749103020e45bc238917f087a37ba063c49b2206041c8b780f91f86031c8ba800b01da035c02984a709c213948bb843907a211a486b856903a640cc1e3917e894f126c083916f01f23f0c23884a7228a3afc258c7c5111a37bc8bf44a78936041c8b7847100d6199c0b0c16122f910f644287bd0879126e00580c722ea03e488182c99f863c4c282847101da0ffc3fd8887059245cc292891709c2139424ad0d7075762548bb438181da034c777809d1bae128a164c50509d2149207cc47102060414789916f01f2031c8ba850508e203b43dc888d059214aa18bc5750b1e1bc484042c9820a45bc0ccc70122fd0306060917e818f002c23880d71ca24f8c2c69173018e45f40cc8fc30206))))) (q (q (q (ReplayFast.packedGroup 6 0x4b7c3fc880110ee22346ea85290dd245fa008d8ff26b60c4a005c009206645cc00091790016420408691030c5a075424281b5035e3f0c86b81eb260218ba005c9d50c5a440c8b99179094a00248198555031a2a0c0f78009206600040da81af1f86435c02680b3260260bc27a400980020024008801b22e601048ba800b2102045c04d94ed02de3c4c02e814d1f86141c281808b2dde378c8bd91770b3a10fc48689e08017053c027800b1e25013e00880ce8083006c8b9801122f2002424980550aa217f42b6811d008242042bd9887114621a43ed82ff306a23f48bd845322ed010602a801b002253642a8917322f2124c00480012bea440c86b816f1e26010407b80770f621ed443187fd103a245c270804e80ab002400080c700aa3f0cb7780bf2102045c6258de2817f00448bc801b22e6124c2bd8b1b002245e42bd814f00aa3f0c239801b22e616ac309861b018602fc86b40c7800200241fa8fc300ab00448bc801b22e6124c0048505013603d40a685251e26221c0b793193072420200dc01100aa031c8ba80c9003645dc2ee862c8193031c8ba8011093245e2063c0550bfe15ac21b98008037002400080551eea3f0c2fa801122f2142c21a801b1e2605bc840857b220611ec0ea80f1019221bcb1181b124ae1ff486b8dfd1e52103c1f081e922e1006e2858009000201547ba8fc31b4a1ee444680fb0036040c292405d802245e42598da50f7222343da87fd01de002429285070a0645ec8bb92c3027e435a02ac0110c5d0096a308f128037002400083f5002245e407d84b3005100460048e51018e006c012917300ba15a421b801126d6600408d85ff12ca651431d95bc804b031c0be8f13029a141c281917b31c245da00dc00100120fd42ff80c7003616f42b488568037000400483f50bfe031c0be8f13003645cc27a814d0a0e63848bd401b82aa000400483f509c201540638437002211b4018810b022e046484090d7004a006c2084155800200241fa85ff2dde39449cc40c782fa3c4c8ba835f0a0a03ec0a691730ad205542708525018e221a0aac14d22e603ec0048001291a60047e184391b4a45dc3dc84e52c050536004809b31fe4d6c485400980123f0c0e28e511c4500a627084ef03a100260d6800922e600a47899103029a00ee0778da500761ed48bd87fd0eed0536300862f2b124f8c1af41219e2612cc1af859322f103260ea86ef0af604043fb4029801200a48b94009801203c48814009801245e40be81ad25963c4a004c1212102032400490d7095a36943da87fd027f245c88140c9824242040d680c922ea124c2748047022a0022064d103011a04848408117008e06b40008e510192138404e87c10ffa07e40ec81d722f645c42ce851b061215041b483fd027e5d94a258eb5150103268818047035a0004274809d0f761f0442f87fd03f203240ec81d722f645c428d95ad038245dcaa78e26824306b409087c1269104860d687fd0dde440a08acda501de5092081c4e51f85040643487db08f600540aa403b81fe00ec6d287b10f6a1ef43fe809d2a46245c270849481fb03fc9a140f9a90623f2067c0730315031e9cd8f12817f3c1c6e7409b80021384274804f87ea3f0a014c05d000248ea012c1db086e535424584892d5219dc8bb857501d214048bd88fd0ba21f743f48877032e131c1cd82812a9d006e08b908103b6047408d84371ca2244c928890f0a02146c245917722f615d42e881be8023004402e936b086e11a40008e43003206744da8971027a0a1419d96ef0efa651435d86b9201e0bdc8b7401180ba10dc234936b005a023c01580dd047a64f4ae7916d1c86121c8be86bb00320a14a6482490276057a005c001283500260b78f12800f03d4ca8809c800713a43ce400180123f0c0818f1300c604148b7800122f6440c0ec80070a0e000c23880ed01a600448b6800b05060dfc11387af0f6a1ee48b887fd111a0c040fe890321ae0b6c7b1401180c607642838ef90f660dfa005c0091f86040c7898063020a45bc000917b2206076428380030e621cb439980ed01aa394410b82790a7a0ecc86b9171010a39d2004c00122f6440c0ec850708e203b4004852511121ff40fc800b2066440c00380d3035a06c41e3400989d200248b9400b800245ec881850708e203b402181b5001645cc004978d0139002600380d709c21394ae49176800f000c2e7800700021ccc05f4007801206b4000917b0a0e000c06981251ebe068c8b883b903ca45b40038fc302060414789916f220637e420987fd053d001e0018009035a3d7c8b8812501a6068c1dc916d000245ec0f2850701da001c8b781071e26018c1ff8ed2800f000c00481ad1ebe45c4000917b03ca03b488180070f8d00260049102801713a4bc69348801300048bd81d901da07e4003c00122f6076428388e4800b22e43074001800603b40029103008a00048b980091e2663fc3da87fd03f200048b9847100123c4cc7f87b9111a001c1f28fc2800f00048b980091e2663fc3d7885f000e440c00180d30362009486b9177024a06942e784c28013001c00091030006034c0818fc3001206c40da90d720660494a3281a5009e05340be94d8800f00048b98471035a001c0d6800122e6000c0029103008a03b478993d331fd0026000917308e2001e083810322de) (q (ReplayFast.packedGroup 6 0x33c8b985190076435c05f8fc322f203e4011804d09ae3c4c2e784ad1c06440a07cc0cf22e602fc7e18001016603c60d69103001240cc8bc803b21ae043c0e98484819f02fc7e180011ca255142ee9227291900ee05f8fc301220024000803b22f614642f381eb01d6033c0d692c3034e00c400f8033024a5eec05888e7294609a41e482cd2afe3012067d179017e3f0c01d917b0a32179cae59173001240cc2aa804b019e42047049102819f00ec8bd80bf1f8660bcb5d80bf1f8600ec8bd91030bce06ac08f85192b9645cc0f58001012203ac8bc804d019e138407888e704ea0af2078c4a5001240cc2aa804b085e10fc22a917510ca221c6fa40cf817e3f0c026803b22f6179c0d5811f0a320244bf588b309b500ee8bc80cf2206076407f81f910022234078917300f600ea078c0ff03b207e4400888d094a00ee01d8902819f02fc7e18025009a45e42838091001240cc00081ad142e138427791730096155425280cf0a4a221c98c930510ca229c618983b08aa11642dd9175210210bc013851728d216844a98c9a819f03fc88140c7907a529405a40bf801240cc001c003220502760049033000706d40014065a7223f0a01dc6ff22fd0096004818c800f17f42334003800e0274789803b22de000c8be84b5089d000e01d916f013a3c4c00180bf00be00248198025021e435c08690810cce019447d8283050e1172032cf1300be0234728835f0966048421b8e3122f2122ca7f8561157d00ee04e80092066009408690810006001c032828300760d7c09084372e1a121a01dc09d00763c4a05fc09d000e031c05f80659e2600248198025021a420408790d70006001c04988fb06be048421b848b090e53fc3ae970d051e5bec2c583d71e0900960018007001240cc021802522f2019421c807b013a3c4c08a8da511f613843d887d502661544a0380bf8506024c00080c7188a1ac204ec0ef0005026e21c844b245d01ee24c807b22e901960128003001240cc021917922ee139403280ef1e2501962598114804b000c07a80092066010c0128f1300ca45dc2729523022a1efc1af87d7260a4f8c099917b0aa203240054065804a3c4c00180bf24920d7c01dd1030076000a012c5ad0006112407a80092066014c8818177210200948ba806522ee10e40ea80431d7a5c1427087d880cb141403280f50086020c2728435013a3cdc3df87bb0fae4c143cd885f0262604c18384c50afa160431c956c804b440c0bb908103aa00248198101249245dc2728ebc800703d48b992cb26923c4c3e087fd000612948bc8177220600563779080800745cc9a487bf0fae4b2c78980092066010c0129179000615442a980150262026c8ba81010015026e9a487bf10ca4c643dd84e9010601a407c84311b9e0b9422b87950e8e087c3518307264900560049033021a1192001d3490f7e1f5c07a8043000600540994025a6921efc3eb80f50aaa4ef400a8002800f03d400490330086033c8bc800722e612942aa934900061efc00a8150800f033c8bc86f9001240cc0218001013645dc2728503000e12cc012409b81e210dc06791790df20024819804300f6026c8bd8507000e62e42708f13245e014c225409b81e2033c004809b030d03c606791790df20024819804322ea1264282800709ca45dc21c91030a0a002481980430932001c272917709c203d46f988890ffa07e448b81d921ae0f448bd40cf8df203d400490330086033c0788575020245d407c9173017e440c0bb917721021394c099483013903e628280f8820303d40049033008616342c9917b2102032408687dd0f7a1f549a4809d026645cc270855100a64f3a078c6f901ea0024819804301e245d4924917709ca140cbd9809c81e31be4004903300861414078917301f313a4248800681e3033c077c00128c1033e37c80f5001240cc0218f13259645cc0678da5022a1ee4272888d22ee02fc92491750a0a14aa067cf13259645cc37c80f506be01ec8bb94312a461394bd940c9801240cc2ba859332464202063cf13228a24548b740c38186000400480c6818716fca6940bf887215d40049033017e01ecc70859322f642040f1977f0fba495c3de87b51b4a3c4c02991030b7e1f4c77740bf817e3c4c2df80c2817f02fc8818009206606d401d40c789de523440894d28187534c7e180bf087245d42828575001240cc029846909c2030c8bc91031dde4cf46fa40c3801240cc0bb910321023bbc0ea81010f7502fe21c857522ea0024819849906be45e402989110b7e11a47e1910302ee138477790810f7e4c14c09407b800201ec05f802480f700048bd807b28c2030a03dc4392492031c91785cf0bc215d400490330a0e032403d9080819300242c98121297a014c23440c7a49215d400084e109de3f0c063908128c20482063c0092066078cbbf87dd0f7a3bbc88140c39e2649242ba8009206600f486b80c309c213bc0908fc301ea42040d980f90139030e9249815245d02fec7084b322f1026e2ce924880bb30c4ba593bc80ab420408687a8809f15dc2bf846522f1002e00584371326191c243404189c2139423480591f85006e004903303de07ac840910321ae06bc377400b801645cc881801b1e260044241401ba49211948b9917709c6140c04480ff001240cc03281d51d7a3f0c19081ad0dde) (ReplayFast.packedGroup 6 0x281426585ff2ffe187410c89570e1a1e144be8105287501a623b924680cb019c9d24057936e24944e88849132d01561a68cb6809f5e7428e833111aa19ba025c63f0cdd00c6386863d00965f6c39c85ff0efe00c415280cd020a03443378463016100c6025863d2fb617fcc9e843300625ffc0754031809617fc27d84d32d8223bc92093e308c21c3431e94632fb61ce43bf993d0d9a1be406980ed05e20bcc98798d130521c24aa596950cce01841c28057035a5f5c47580a72ca600c4a8f839902da08c40008f6b00ba013c1628054809f013c8e4405780c20e14aa586cd0df20f640c483b1075a0e64000805700ba01941db8a2880cb1a0c5b3878f14f101768e291571e6a447c0ee962c80af08c46d78fad02e60774161804f00aa455c79a9099230250da02acdcd0a261a0c498404f8586427c8eb90eb0a0a0d3c199404b80961c32026cf510a1a3d32025ca1500960bbc026982900425f0c1f98372809b285402682ef08ee18f439c804f2d0e17f420f837280972854026863d0096013c337843904e611a2027d829052a4d42025c04f009a28542fc804b075e5b12027c021009a285431e97c70e7202e4c1482970fbe108c025404d882e3cbc1178a152c520064b628a0509ad012e31e84d72b9211dc14a866e80931e3c1f14045a0321294645404196ce2d3c23c8b26807b5cfc1e1403bb14238f201bc0ad06ee4ce4c578424805317fcbd64025879e0d8a00fc0ad04f9006eae08ada802b33a4807823731420b62005c3bb064900261bb970b0709001618285f080072a1459a4001a20600248198001000a076404e80ff1f86007c8b9801509c252340d681f90ff64c14001917500160152001c09d1f86007c8b98001002a1384a468059016a0f5c0019177086e010423586052dfd005604e8fc3002a018c00d4015800a03fc00191770a1a0764044801500924e943fb938a802b02747e1801f22e6001407f800322ee14340ec917f05760b048b7916d004a089437c81ad0a525e540fc400ba2ea00541af8499001500560019177086a1ecc98c80ff001240cc3e780152d163c4a012c2b3013a3f0c00f917300b2000472882c7058245c48b69531053213cc20f82fa803f02747e1800322ee004400d4015809e0012005c17722f1001600191770a0600148bc800322ee00248198001013a03fc7e1917f00163c4c01e80110966644cc5c91730f5e1ee43808059102a22348b78029016a54c4151828322da45141028264801702740324005a2f60014005809d00ca0d7a005c009206645ec00f8f13007a03dc03b87b9111a1ebc3d98015000a45d404e8fc300b2002c84081d50049002e8bd8015013a3f0c02c808b00162c6c0029175000645dc2858435001240cc00f8f13007a03dc03b87af10d211f43a387b9111a1ecc03485ad0112394401281d3008a075c86b9171023e53fc1b4917f268e19f401b82010f2a044408993a10a6d009600191770a1610d4434847d00d2022446180c122de45fc1df86eb22da0134293401f81de005200dd3911e2500568b9800322ee00148ba850b001240cc07f84e300221494789888511121ef43fe8eef1f860c840d681770029002e0029175000645dc00490330aea163cc1a807b21010016004858d27c6146c24384412da6002a001c003017e3f0a001c00509e23944716803b001240cc881801f21ae06bc0e980850006006c0488001004a0acc07581f122e20b1c8bf40258a0a01a407f92de803f00142788e51256a006c0008091000607ac07585e72586396c00f80b10806067a001c005000645cc2488505220603fc270917b0a4a221c07e931900ae3c4a00dc005000645cc2488505220603fc270800920661464266917b009607640fc8525035a06bc44190d705fe57d48404005a206000c8b980092066000407f801b01ce140428c917b009607640fc81ad035e285c05990d71e26007cc7f81a50f5e173c002401ba206000c8b98025001240cc02e801b0aea16342c7917521021414248940d00f74964c09401b807601740128e5100363c4c50b97eb07ae0e8a00dc00322e663fc3da87fd0a0a01a402e910301fe024400490330002006c07582b300f6435c2f383d109b600cc0118447018d01ee04281d3035e107202ed10301fe000c8b9917b03b2012c0fc81fd035a285c78984a901fa540a025c7f7009600ec00191730ff61eccc7f8f13263245ec02bc04f1b9d01362709530809715d40019173004a21a43ed8dcf22ea1634064917a807749248ba4003801240cc01d80031f8500ee02c800109de02ccaa2843928a211a2012c009017e3f0c012804d009600ec8b984ef013500ee078804b017e3f0c012804d0076435c8bc80092066000405984ef315245cc252855500ae16dc2ba800a80af0024819810f114a1f5402b93bc809702fc7e18025009a012c8bd9179001240cc00091750aee017405984e109de45cc6e7886130590176025917b22f245d42bb8009206600ec86b810f017e3f0c0d6805d22e6030c03d8b1a8097033c05f8fc3009602bc004903322f213bc8b98555094a62a401d90d7150600248198057835e440a025c009206602fc7e180cf09de45ccc5484e10076435c0878001009603c4058404b801240cc8bc85550096129402680571e264514c7f87b110c61f5422c813504422ae2067c0092066))) (q (ReplayFast.packedGroup 6 0x102009c0310082004c026c04d0275004e02e804100de013c01887090d7e018456c8001043a1a84ac2960915de0ddc3a296ad00265f52027c0130e121afc030804100ee1ae4350800100c61d0402784e7015a561435a830d0cd9018e01880010e12010403186bf00c200f402e806f043a01dc350878f009e019405695850ed6240441988af00d22fa45f78beb1cbe5cea034d331061a3212032c03100021c2402080630d7e0184023847300ba04ec3d599270f120fec28e89e680c758f4ae9813a809f1c2435c803d146a1c2435c804100ba01bc10e86bf00c200f403b8a2d009a013c0238479007a4c3c517404f950e2a2c5258a570a660b7a026c0012899010638486bf0d72011c987804080270004009404780021c24023870d0c5a562402e80770d72535435f80310b86122c2468993006a00cc01180e901ae039c027806932720bd40d2822f070a38e40268a851b5e29bc3c78a96809b1c2435c804700021c3431685c3091600c402e848d009e035c01a802300d203a417a822f0d7e0e64b1e8422808f017401880470a02136c8244047808e01dc38486b90d7e000402e80310df218ac386807b00ca022c0468063017601348ff96f11cf647b2046d18901f639ecb78918280c7023403186672de2459489b803f01ee25e4703406380c644b407d8e7a811b0b14a0192031a825e72031c0f700c639ec8f4979d09ba136c6a082a30066039c7f58edb31824b7c0d890ec8117019402e80770e121ae4386807b0006000401886f91dfe3d447aa8f4d1e320134bce96f101fe019c1628d4105463d0c7588edb1c5d0196018805d0e121afc023849e809b1ce40ec81df03ca078c864912720ea047cbdc97d72be9011e386804d008e1c2402e806f0cce1ae40188d412a8e0194a0191890022460a032c6f90e1201740378667008e01340188d4105463b040458001011a0764032408da3da00448ff408b93d244dc896910b06da44fa032c04d0e124124023805d00de0a8c76080311a82451c03186670df2230c441806513d214aa032c04700c6013402e806f054600c46a0914720923b0446187f70f1e0a7a026c05d00de0004018870d09ba136c01a802301d2035c073806905ea08bc1a8879f06e5011e384805d00de199c35c8003000200c477f8f511e860764026870d09ba136c6a082a32a8e00d401180e901ae3d547918eb11e3201a417a82c1008e13a40338283134101360018eff00023d440ec870900ba01bc3338f430d7200c437c8f4d009a02243868d410546551c7aa8f231d6227bc78c80f50582019203bc0012959015e179810880930c0c116403d80025622016d7bf0cd5000e000805d0e72000c016866b0ce21cc43948053295a5102016c003247a1c42001c3750d7e01740379391000218ac139862d2b121df40be81810686000ca30946324ea034c21698c1070a36bc51c4003800218ac3be862d02fa06041a1805d04e6562435f806f00625e749c8866f07da1ca40018bf307090006b4a802d31a22d9c30c800100ba00c4304803d1ab6361c6c88d0b04e65a7201ec05d0c12000401698d116ce00f431b8b351b0a2d6201ec031005a2daa017c061070900b601680490e1900b630c808d005a415cb889926805b5a54030801d005a0174017823501b500beb4a8061070a6344304805d006200bc06d9955329e087402b402f80c26344304805d005e0f24048402f8e72037423a8061005e6344247808b003a023c02e80312e9e01da000d6950002023c0468031013600f478e83f3027625ea04dc0010e1a026cc3a97c88137000406e861900c21c34c68802f090e022c00e808f00ba00c4ba786090e723e5c23a8385012201de3bf882f13721894384846907da01dc4b14091854201bc0484057879e0f5c0308385012204ecae183db0f1e015a048c02f01ba121c045808d1436284c50489ed134a3a344e1853508f23e7c5904069803257b2000c61901221c3402480692d2a1c2435c8b6700ba00c4ba794fb0c3a187c03083a7070a026c317809d0d060004c32828d0596054c0de409d870a1c2435c8b6700ba00c439c86f9223e47448248337013a5f5cb9391990d9e2daa04ec08901fe02dc7f284e51ad227c454b86ed03ea4e9204dc7090d7253ec5b3805d0c0217f431280b700f6000434191d11fca474c27280bd1aa90246b4a80610c3201a438680492d2a0e641a287090d72017439c94fb012207c4166835706b218742c2840124c24d3c593861d01d603b4139809b035a27540bf81c7107a042c93a8a19079a0754984933f0ddd026e13983d90efe18940c28e2903ed024603496952b860e6203dc2cb037901a6034870c80ef48f40f340498092187c1ef404980ba01bc91e82a300621d84ba7873900d204ec3ac98d10e12199c030949525765aa49878785056a5ee402486252dfe0f640e389190ac6153a024c62f03ee27542fe880f009101a630e861f12f9017602e875900ed01762ff93790e121afc01896c10432281403080692892118c33384cb2722187439c877f06a65ffcc688957051a01ec386897d020a0e14a1d8399027602c40008b67035a070c341805c80f71c2401896c10432281435f806100d2512433384cb272218742ff87390efe4de41a997ff12ae138403b87810e1a0b9c1c2839923b6456c8eb8f3d076e05a203bd6c10062) (q (ReplayFast.packedGroup 6 0x59245028adb0b5a33dc03895a117162f040468c9281a30884068407180e23062031c78f029602b482b80df261e321c3a1806281bf09cc64240b38e720c72027c2ed141e187c53340138026013a057c01305b9027636380010d910226414929303220b444d8406980020e0a02ec3d3011201a404e80af19920172057c74d0e6e564c80d86bd25221dcc16680af31ae0d542e5858910f60942057d2910d7a564c1c580b280bb2d4c0348abd0ffe2c2c02e80df015e18cc07294eb15d2233c056883b2662062457d40af87a62b4a04ec3d315a603c404e80b92235027607b83d300d23324077805d0d4e03d4a7588cf107602741bb976915d1027602e80e9137a0f4c0348cc90c9e08dc07787ff0e9a2d142e3847922ae02bc04e40f7abfe03c43b7895e81eb01a455e40f18e120222077cb5301d3022435e870f0111039611090012d4101a6044821900d1037e3538b5280d3037c03480e501721d42073c74d0c3e18b43b797bc81cb0224601967f0b9a01745a28b550c5e083c2fe8b3881bf02241cb960881671d34ac986bd0d3101a691f80890ee61d3402e864f016601a40728785075e102453840b38112039c80f83af0e1a02cc1d380ad0c465c842e380de81cf48fc044877300ba193c034c0692e46171c2e280df80ba193c23380890ee626f45359391150a355c6a895e71ab903763c88b5681132d5c3c887ff16150176044805d164903663c78bee811325a43c8874d1b85021e0488af2810b0b3c56e401f87a60e8400f8377070a554450280ad28525c2c1018085160218ac3048b5915e628e429a874b032230dc1a593bb113d007e04383d30f1a007a043c37707a60e841c280ad329610ac101826c80d30ddc91f85ad2c1e1a843a683d30b8e1714034408587aa02b45734069810a01a456c8ad1159e083c56a406986f201a2042c37707a60e14b0786a1015a2b9c5728aeb041e2bba041c13708a20952037cc0f14a202645bb401381061e3c00940638b621daa009c0130106253c031812312c1018e82b894e8027000400980630106021406f894f01b204f406e8a051422268c1339649126616b4077806f13fd0216031873901ba28144a78085010e08740008a1107a602244d183c52a722702044c9a3105e388c4ff80ef1265018e04180ad027a020c4a3837b1281004e4a780dd01ce281448083d30026087441990570106048c4d79697133d004e457884b0106004c03189bb133d004e0418013078a020c0428089141652744fc8f3f1736050a073c001003503763c68083810603744a74083810603a449d408392f2020c04380e70fe62094506801b0002258486582911282087407840e781ce0214041827312b652ac1e9894081e317341ca87750efa4a72073c0e7123903be0428089010622b2074c27312f2021404480e90fe21fbc41a929301de5d142eb40ef92f20f4c50280e701ba24b44e7899d13ee04bca808921135503a61e98a0501ce021404180ef01d224b44ce94ab13ed03be07380dd010a020c49189952956272a074c0e7123a25e42e68085011203a4b2185d681d325e4490895b116e214c1e98a0512f21cdc0428083010e52ac4c7921313220f2490f89990f2203a41d784ba81d3268c000899e81cf28744bc40e1940a5c8a06ec7ff12f1036e1e9864f012103460a580ad0ed632243899000819f09fc5f240cd89324062064cdf70efd031e8b3849122c1031681584a5205d030e245848d006a2792060c27331f603042d682e306820e341fb82030c5d03060008144817f03ac3c282cd0e1902f63c88a2681774f8447c40b98ede4042059d2a3059a1062034c069161101be739806e81631e3400d40af8b5e072a034c061160e2c340e58b0e8037015c589806907a6006a053c7250189027605682d281371be40a0409795c6210a04ac0ad12d902460708390811f07a4180408b815a5cc203bc61f088901961eb83a880531acc433401b811e015c00d8adb011628dc5028b5715e201dc5a695a100522d04599853300c901de2e68a0516ae01dca768b4080ef023c578805700362b6c0458a3730b604bc41c889700ee4a92047c05716261e3c4908b6c811b04bc2998191164255846e2408b80ae2c4c034895f00ae022c50e804081170e3c02b825280d31e3c5b640578ffe2db41e98adb003e015c1398b4080af01a45b68057220e2d3202bc06916da14c402b8a37025e2484578985b1072225c03dc55900ef16bc030406980d215445a68d1500ae28dc61c830d1132052c41d985b15e1015e300805680d3170c7bd8b5700d25e9c51b4069825e5ed4a148e1b15fd015e02b8b6d00c62d7c39c86412b2a28dc57f885d26f22d3202bc06916661b14b498a3715fe601c418889b220e17344228b4d0c522d9402b806080d3248457891070b9a2d344ea8531146e01960f6844d00c1018e82b812280c301844af8061072e2c0c02e88e880c32c9c121805d800201aa02bc6090875013e25f8191250a371499a81d7106e20c441c88d9252620a43fa921b0bae26c40dd87190a7214ec12f8261012e0254368851525d5013687f9936808f172471c404180c20e6201ec78b186500c6a87962b1d15004e103812280071d2c2144001940a00f402e804100de011c23987090d7e000c000803100c2004c95d969b09ba01343c480570a3a252a026c031009a) (ReplayFast.packedGroup 6 0x401880631202052c016800500ae0f4c017878f14ee28f432c8a48805f00bc221878f008e00c40008063120222440a5802d140a015c1e98071061a2fc45f7812900d5011e018814b005a015c1e9833d0062018c480814b005a00bc1e98057000a25241ec836301a100f6987870905d20272018c031004e00b41e98057140a1e3c5838c4717e229dc679930f025e30b4ab34031805a0f4c02b8a050ec20004079878d0f1e325470a8c93178233dc09785b52acd00b602b876107a602b4013802d163d00be0a1800507a602c40008236800b0f4c00280ad00c6240401881a1008e00bc02b8c9502860874419803c808f2814002802f00ae00c4023927b065e02a40318901112249042248c190f1e2c1c18c8556808f1864b60805707a6001401881a1005e018c4808833015a050c10e8c95007b4cc45714031805e001403189011066052c05680570ec20f4c5e08c9519260c34c0380c11292025a017c3d3000200bc4ab995f028500be002800306b50016001800b000a1e1480f80770f05001601386af000202c2001c02f00ae00141e9800300023252001c02f00ae00143aa83d30d6a0014017803d00ae0f4c00180f90eae1cfc035837d073e3704018912107f100f6356806a805f000c00280f90e9a0f4c607803d0e9a0f4c3aa8b670eae308c0178c2a807b000c1e9874d000a303c0008adb0a423022017c0311811000e00283d30e9a2b7400283d300d2000c4808057000a03e43ac87570e9a1cfc1e98c950e121a8401780a1080e1daa017c057005d000e02b87210006487c00280f9140a1d643a6872907a6212c457803d0dba1b6c25c8047070a0282023c25b07a62fc45e88c25242650e45f08609075a1e2201ec3d300d200163a6800500ae00f4016c001005900f60028759007a011c3c780571619011e06d80a0807b00f400280f90eb21d543ab8721009211d40a1821d008d012601e800500ae03e43ac87550eae0f4c3c78955008f1e3c02b8047009230fc6218691189101263c7837b06065a5c308883919aa0bac5a4404780ae28146698cf3188e5a5c41c889710aa01aa01ec0050002015c3a6802d8f1a094a002c74d005a000c00280010eaa1ca436497c4805b00141b1800300021d543a6872907a61054364802d0dba0a6c9a840058e9a1d54002809d0e11001601e874d0eaa2d9c07c87590eae01ac91886a908f200144a2846724f247bc44a80c3119647f48c3960d0cfe0122002c03d0e9a1d545b3806b08f21aa491880f907a61d5c39085ff067200140238015007217fc3aa875700060ce4270872107a6103468f95951c8621e489e905d08da07fc02c8ff6808f28148f784511b46365404d8d1f2b2a2a9c658812f032241740d490f6800b1d343ab80f90eaa2d9c03592310d5200f42ff8339000a1c8490f847907a60f9c9148e8d025e41740bf8047044647548f78451012900f63a68757169d00162d797528007000c01e83e70bfe1d543ac800b000a1d3402a86a9246201ac5b3875707a618aca7d98a1046e07245a740558eb2002c00287550e9a098a01ec75900160014035803d0e9a1d545b380f5140a1d5cb4e80f90e7e2514067804998ee01246c4403d8e9a1d64005875516ce00143ab803d01f1000e3a687570eaa1d6407c8a0500165a74002805516ce03d439f806b00061144067c6a7259e0c0c577820f18e1000e63b8d891b2a33fc18180030b5e2a9cbd495e480ab002c5b3803d87a6308c6158ad9049e3022005c05702750016002874d00022db2002c74d07a6001401e805500162ddc1f3992a80170d8c3a68757140a5a743aa8b670eb20f4c0058c75170608cc1f38e8d07920fbc6278385036e30ea005c6370e7e0c0cb5788f3106223440058bb90d0a2e9a005c3e71d1a0f241c28085001501563a68b6a807b1d345b5874d140a1d5cb4e875516ce0f4c3ac873f15ba18dc502803d060623c446c87072af500f65028c7501fa318a002ca050e9a1d5cb4e875516ce00041e987590e7e1cb40028bd7185200f456c863700aa303c25f880514fa063c5f292233255015631b8a0507a60d8c3c88bf904ce0f1452880cf18da2f92002ca050e9a1d5cb4e875516ce1d6439f805515de31d437280fd18c60d8c137874d0eaa2d9c31b875904ce0f145318005187503f637286371f2a12fc46e88e111be22d43c88305189e59cc61d4055940a1d343ab969d0eaa2d9c39f872d060603f45b5863711e21e4446c971f2af6120412d83371e72015207ec303140a1d343ab969d0eaa2d9c39f836301fa364431b88f10f2223646788481078a32b207ec3030e9a1d545b38a050eae5a7439f8b6b0c6e23cc468868500c103e63a680f79686015c06f40f58c6618dc6d0400987a60022077d391247a62fa02bc0ef00021e3402b40f18bfa17241c994e080b7024402d40efa0ae048c35794a107a603bc078813900b503c6058905701e2247c07a861d0c3e2e8a07ac0ef07a65b0402d40f1870e1d5482b988b20360fccc9386470f0a1c744fe40ef87a60242074c3f104721b22072c5350111037e3c78b0681a333f464a40718312037a031c06320ae06243c7814b015a000403883d301be1dac1b287432036564c4e68ceb17da01dc0688b8e81bf00043b080c102c60e22038c75f1ba6090420d4063a0ae0624031878f0f1a052c05683d30eb2)))) (q (q (ReplayFast.packedGroup 6 0x9e01380dd0051009e0008b51004e01745ac402980522c2a013c00507a600a4096802f004e018c0a58901065a050c10e80d91066231c34e832302561c6c0658b5a805f1e3c0148cf30002549a014c0570ffe2d62010c2730009003e059800e8023018401080110e721cdc38680290062646c10984a51d1d00a6008870d00c2008439c873732365afc35484991d250086008870d0e721cdc36580290022008474d8e6f1d321bf400d402182ee0082014c7390e6e00bc014803504263a62017c035005e5afc008870b00421ce439b873d030211fc35483851cfd00d6008870d323500beb23802100221de439c87230e421c9c3bd87370e764f8ca7e98e10b1a018436d84f527c21c3401a818102fa10b4017803702ca0dc409d89a91d221c04129403780c2591c01087210d3200349c88036805f0044735802f1cd100de008877b05621ce439b873d007202b4048838501162bcc5b098a1006e200a01cc0110ef60ac43bc87390e7a38f40648ddd1c56073cc88403180421ce439d98f8805f1ce439b873b0e7a020a010c0210053004438640218042004439c8737005e19cc01c801b005236ec72e8e4f01f64c7c97687af00fa3b0c01d4029806200a403087390e6e1b2c6fd40298e721cdc014801a80771b2c73840398e7a00e414e820b28fa017c39c82370506006c01d803f0e02372a023c005010900fe3808e9131fe1ec43de94551bd500ee0088dbb1bb639ac74298fe8073004439c87370062646c1098e7080631cdc00d8739006200a6382802880631cdc010801b0e7200c438286cb1cb100c60178737003600e401f86730e72641c40592ed0f7a1ebcc138ec300761b2c01898ff29e23a3a01cc7011c9500be00887390e6e1b0c35480491ce1008600887390ef61cdc39d873d00721b0c354954b00423924154802e8043004439c877b0e7a0824010403b8e721cdc36599248073011c01d80390d1e012674e87010035011e39c87230e421cdc36586948077004401c8e710d1e00446dd80691cd900e6381801a806339240088e710e721dec39b873d056237a400a98a100b6138475f40298d963722010cc05046d00460088061322a1ce439b873d00521b1c28f8dc91d3a041ca31923b1d1e008401182a709163964749868309262d9c74c8091030239fa014c0310022645439c87230e421cdc39d873d0d96057411b80390d3e203402c87390e7a08dcc8a8737020e518c9c8923b00aa008c01484871b565b1402d98a080731ce401887370d96057439e82cb0072041c02a8dc705ea02b402d838d007500e639c873d046e004439b873b00b100c600899150e721c8c39087370e7a1a5cb5f92490db600c46e48213028e057411b98a11b6900c6083923b00460202008d91500d649243bc801100ca2592008c031008e6454035924900721ce439b873b08ce0044109815d156d004674b80111d1d00c6023991500d6492439c87370e761384233803102ba084c4bb40318e761cdc030804700e61ce427084670e7a08dc01880931b566284048814300e20122023d91500d649243bc87390e6e1cec39e86cb0d8e0574a3c8237008e25942338029005e36aa038c7790ef65eaca3a402980720184c8a87390e6e1cec5d48bb1175a2ebc0148baa80d700e403087390e6e1cec39e80692c6e12d42338e9309c21b2c37c815d046e3a5472080310a1200fc04f4069893a018201cc7390e7a0a0c11b803880cb53c427a403980720a0c03087790e721dec39b873b00ca041ca31939100aa377c4a284a502860c446f24065850600e401887390e6e1cec39e8059805e36d2018c03100c264543bc87390e76011c24e84a91bc2377c4b28466808f1ce439b86cb0d8e041403087390e461c843bd87370e761cf424e80472c6e390434f80e300b26284165846d01224d3c01a8e77084212bc1254047820a64543bc924929e213d405a885100464f84ac4403180c201a46f49391324a3724a788030807363c402387390e6e1b2c363828300ca024c39d803900d6001401d406bb22a1de439187210ef61cdc39e80ad070a61b4315842705e620349c3817880731cdc39d87790e721dec39e817f0c56073c01c8467028662844a28e3e80731ce439b86c7322a1de439187210e4e1dec39d896509fe13ec34f8039258624ac170886d0779011e14180690e76001402340698e721cdc3508709042501963bc991501261ce439d806508ce2594034806128c612746dc82891b69019604999150ef20194038896500d601a2038c7390e6e1cec002894480d70194049877909fe0184249849705061de439c877b0e6e1cec4a2814300d60a2472283111b6901ae3bc877b1cca0c446dc40699c820a2473140659c7e0a24730403b8e721cdc39e8237007501563bc8182809339fc25a8dbc808f1ce439b873d074900c62548e8e805f6284002c0050161002e39c97d6800b001450280570002002c031890511b200bc3c7803112ae3c74cb189b713a626044e4956b13a100c602b8003000a002c031802f0f1e2c1c483889711fe4a4c69188711ba628143b097a72b1203ac03883190c12155c2ac802d025600c42ea818f109a071a018c0572e6d00be69188710006374c000860107a60f5c03284750c8a0574075824d014a1e5a005c761007a002a016ca0502b6062438486530139001602b80df008e) (q (ReplayFast.packedGroup 6 0x283c82b954c802f182421683770082011a002c00d079e20bc00182ad07a608a4012802b016638e4398863d002e186431280791a8e0014911866502ad005e1e7882f00061e0a006c01d002e0032010c3d30075007601086a9001a0284319801900a201dc1b5834901ed00361e980190042028431986a9013e53ac467883b013e0084021803b001a0c9c181801c8093000c3c2400d84424004006404780e201545bd8090803309cc02c80190ffe011c03e4041a08a1c04831402f805e006a01fc787295a000a01ec64728f2004600887c2805b173c26d40238b9e069a00ec0ad010d001616b806080032814000800511de01244ab85ff0b92000c6e997ff048a213405f4005800e00b40284001803a0864003800100420074a508163063e0284319805707a64c3c0168a05000a020c04083af00fe01d4045853500be0c0cbba819107ba26ca00eca05007e20bc011801d014d008e01180070079008e80f8215007e20bc00383d3004500fe80f800707a600fc0248215007a008e0c4802307b100fe00187090d421e0c502930f000e026c016800100420f4c041808100ca021402e808b04425e8c3a583030cea4c94050402d940a001c27082730006374c020802d09d61e1420594a107e600fa020c2730006001c0008021140a00140188635097e4c3c04d87830c12174c45888c900c259fcc53402d89c201040168729000659944174041a61e1384502800107a6019405180030f061e1402e83e908060ecc13b867504b2016c0508385046e027c020869281471384502882f0146029e3c187850a9a0172051c4e1003b2814275801c805b28141d7816314e2374c016402180422d82037c02100dd02860108b66813f0084c50409d8042091a04dc0212d39025e010900e812b0084bd2409380422622048c0211b25023e0108c2281170084631408580422ec2041c021181d02060108d5a80ff008466c407d804228e203ac021152d01c60108aae80db0084521406b80422fe2034c02112f5019e010897480bf00846524055804232e2029c021160101460108b34809b00845dc404b80422d3a022c02116ed010e0108ac28077008456e403980422c5201bc02115e500d60108aa08067008454d403180422daa016c26b0815008e4ab80228057180401b40238eb25624bd388711a46374c01680ea803b03c447640178bfe00da003c5cd000d00361108328800f008c019801d247e005c0738a05143a069400683d304e623bc721957900c2001c000802b2c0202f400d402b819a4052011c01d002e48fc8088a1d01ce09cc477846900a6020a00ec017086e013447c4017802e3cc491f80e70c5a287401a8619009a00cc03e8070802f0074798923f001a28143a683d3002e01849c8817b12424c3c0939249254623e4323835d017601a402a80230062023c0f989d511de011429180c500fe148c02891511f76434487e84c90086630a00bc01d0056005c01d402b8c5a00e4015861d247e039c3a680bf020e1c3200bc3d3001a580400b89550f22006a00bc8ef0c5e17f431686090c32281400e800106ba005cb00800500361e4418c808080730034317860111de5fac91f80e7003a0f4cc60817b0072017c0258523007700ec030405f82ce0182028c52300da28aa01cca050c5e17f4316861911de613c91f80e73182180400697eb00c205ec0b380388077031c24c84a522bd00e65168a2f02e228aa00ecf31001a1d341e99495257608dc33380390c5a00d430c82110075003600685cd07a6007401c81b90c5a013630c93e080730d74316861913790036006801d0b9a3cc41e9803500be199c0dc88ef0c5e17f4237403583ee0182006c01d0b9a48fc79886a1050628143a683d3001a0144477862f0c5a039c30085fd0c32285c035823b06ba198c333812700c248f498680ef016624840ba80d501da02143c28f69009a038411580350072019c03a8499094a44b485390ed1fd6064c9774075a09201d48f98fed237243bc85591f909ca076c057407589222e847fa91390782075475e4039807201d2042c0d52c02106201cc499094a460a01ac52d145500762e68039003a041408380d701a618b44ea862f0c321df415788ef010626f4a4880348107018431785fd11de0f4c0fb92751c5201c643a8184803b00e411f874d0b9a580491f8f3105fa039c00092911ba602e410c83a71caa049c030801d247607da01cc03904364a7201cc5cd247e4a743be82a901ce00e4042861d0c5900e62e6929d0bfe17f43be82a90c02285c04180a300724a8c0388184807318b430c923f142e1d341e98de3023600e2038c62d0c3248fc3a685410073018401c8070810b25fc951408386ba119c01ac0610c8e3cc4502874d03ee18b42e086890d1e186495180a703e600d2040cb05161e3de4588400791de001c317407d91f2187498783d3137a02ec3479491014e538471c4077940a0012008c01102910136008804c80e7004415b4071802209ea035c01105f101a6008832a80cb00440cd4063802236da02ec0110af1016e00883ea80b3004468f4057802211d202ac0110b210126008921e807f0044c46403b8022500201cc011288100de008925c806b004439a4031802249249f0844124a20ecca074027802248a2002c005143a009a017c6ab00c100160138b5909ee0012014c52100c1) (ReplayFast.packedGroup 4 0x1dc1398003007a00ec1c28051261e0054025400b804e002c004800107a600ec00780048017009c00580090002006499a883110721fd4007800d0c8220a403b800900220f6ca14802900fa00940448535009900a603a80e50101009600c80770b4601f2008c077001209c403e400f803201dc1cd83d30eaa191c80d864320ae0f6c1ce825b00221b8a005c3d30052020a004c02f00a60144000801b004a00041e98791001201ac04783c52be20fcc00c80770a6a00fc3048765014200347bc8031001618f405b806f105e000c007400980861e440238009004a00041e98041013e00e40258077040e0fcc00c8535006e00fc7c8860910624a4cb399573097200c40749392808f000416a95f1012d01063c88009007200641948837104a0a4c005809c805f014c01380010eca0012013c0010669009600080252f6a094a012d7b5002d005603b853500020064006864100fa064404c80890fde06ea005c00b0029005e3c88038802b0f4c00b8001002a00043b2800c803b4c3c04a4017804e005cac48781080a100c00583cb0c02186430e84f7251e03ac0528db3039a0ed403189d50c0236cc000807302fa19ea00bc00b01560122002c0a10d9200bc1e7882f00061e0c00283cf105e000c1e9803b00ee00ac00c86190c3e187482d83cf002e))) (q (ReplayFast.packedGroup 3 0xac41780050006191c31d802d0166014400180f700ee12fc015801900120e6c0088191011a405c00f81e900450046015807c801b0f4c00780170076002c01883cf0012000403b801900560034028807d00d2019c3aa86470026013c871400f802e002c1e9800f007601dc0188009060a0144021801f0dfe09741ed86d52ab65f02007c00b0062003c01880210012097400c9335073a20dc1ed88d90902406c050400f803201dc00483d3008a021404986ff266a12fc41b883100262364949806d0da21c64bd485d2801701dc00580ad00120e6c00083d3001e010c1c2836b000a000c01e400f80160f4c004839b015a) (q (ReplayFast.packedGroup 2 0x40018305001e01dc00e96c10c12007c1ed929b032201f2001c011001e009c001800b00ee00340044011801e009c0198001003201dc00e96c10c122c82007c059004d003600c93351072225c298807a8017110c0004009811a00d2002c1390003000400d800107a6002c018800f002e0f3c01d800d00ee) (ReplayFast.packedGroup 0 0x3827307a600ec013800500a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40932 : (runProg 6 (evenMask 217) (s40932,get4 s40932 0) p40932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h100 h104 h112 h118 h119 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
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
  have good : Claims4 f s40932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,Z7037,(R u1 Z3 1)⟩,⟨Z811,Z4584,Z7821,Z811⟩,⟨(R u127 Z1592 127),(R Z5355 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6166 u119 119),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨Z194,Z3677,Z7217,Z194⟩,⟨Z1075,(R Z4991 u100 100),Z1075,Z1075⟩,⟨Z1791,(R Z5509 u100 100),Z1791,Z1791⟩,⟨Z2630,(R Z6566 u119 119),Z2630,Z2630⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3859,(R Z7409 u80 80),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1235,(R (R Z5113 u20 20) u84 84),Z1235,Z1235⟩,⟨Z1977,Z5643,Z1977,Z1977⟩,⟨(R u40 Z2888 40),(R Z6787 u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u76 Z592 76),Z4204,Z7598,(R u76 Z592 76)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5219,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2209,Z5784,Z2209,Z2209⟩,⟨(R u127 Z3256 127),(R Z6902 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3528,(R Z7074 u80 80),(R u65 Z22 65)⟩,⟨Z882,(R (R Z4904 u20 20) u84 84),Z882,Z882⟩,⟨Z1637,Z5387,Z1637,Z1637⟩,⟨(R u127 Z2439 127),Z6262,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z284,Z3722,Z7257,Z284⟩,⟨Z1113,Z5027,Z1113,Z1113⟩,⟨Z1827,Z5532,Z1827,Z1827⟩,⟨Z2666,Z6714,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),Z4064,(R Z7449 u80 80),(R u65 Z427 65)⟩,⟨Z1302,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1302,Z1302⟩,⟨(R u40 Z2042 40),(R Z5667 u100 100),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2949 121),Z6821,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z644,Z4294,Z7667,Z644⟩,⟨Z1464,(R Z5250 u100 100),Z1464,Z1464⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨Z3325,Z6928,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3583,Z7121,(R u1 Z39 1)⟩,⟨Z928,Z4934,Z928,Z928⟩,⟨(R u65 Z1700 65),Z5433,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6374,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3757,(R Z7295 u80 80),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z5070 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1885,(R Z5590 u100 100),Z1885,Z1885⟩,⟨(R Z2713 u100 100),Z6738,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4127 u20 20) u84 84),(R (R Z7485 u80 80) u119 119),(R u76 Z478 76)⟩,⟨Z1339,(R (R Z5154 u20 20) u84 84),Z1339,Z1339⟩,⟨(R u121 Z2117 121),(R Z5695 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),Z6849,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z685,Z4411,(R Z7717 u119 119),Z685⟩,⟨(R Z1498 u125 125),Z5308,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u112 Z2274 112),Z5998,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3376,(R Z6958 u119 119),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7169 u119 119),Z88⟩,⟨Z1041,Z4963,Z1041,Z1041⟩,⟨Z1755,Z5461,Z1755,Z1755⟩,⟨Z2589,Z6462,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z328 71),Z3808,Z7346,(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),(R (R Z5089 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1924,Z5612,Z1924,Z1924⟩,⟨(R (R Z2770 u118 118) u125 125),Z6761,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4167 u20 20) u84 84),Z7542,(R u76 Z523 76)⟩,⟨Z1379,(R (R Z5181 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2164,Z5730,Z2164,Z2164⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),(R Z4472 u100 100),Z7769,(R u7 Z722 7)⟩,⟨Z1558,Z5334,Z1558,Z1558⟩,⟨Z2330,Z6074,Z2330,Z2330⟩,⟨Z3427,Z6992,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R Z7052 u119 119),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4616,(R Z7831 u119 119),(R u65 Z840 65)⟩,⟨(R u127 Z1598 127),(R Z5361 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2401,Z6186,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3692,(R Z7237 u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z4996 u100 100),Z1082,Z1082⟩,⟨(R Z1814 u100 100),Z5515,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,Z6606,Z2642,Z2642⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z3864,(R Z7423 u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1248 57),(R (R Z5118 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5650,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R (R Z2925 u104 104) u118 118) u119 119) u128 128),(R (R Z6792 u80 80) u119 119),(R (R (R (R Z2925 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u104 104) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4245,Z7612,(R u76 Z596 76)⟩,⟨(R u76 Z1423 76),Z5233,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2216,Z5805,Z2216,Z2216⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z6911,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,(R (R Z7081 u80 80) u119 119),(R u65 Z27 65)⟩,⟨Z897,(R (R (R Z4909 u20 20) u84 84) u100 100),Z897,Z897⟩,⟨(R (R Z1656 u80 80) u128 128),Z5395,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6302 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨Z289,Z3729,Z7266,Z289⟩,⟨(R Z1124 u118 118),Z5049,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u40 Z1831 40),Z5549,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩⟩,⟨⟨Z436,Z4082,(R Z7457 u80 80),Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5138 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z5672 u100 100),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u121 Z2955 121),Z6829,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z650,Z4328,(R Z7684 u119 119),Z650⟩,⟨(R (R Z1472 u30 30) u61 61),Z5258,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2239,Z5869,Z2239,Z2239⟩,⟨Z3337,(R Z6935 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7129,(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z4939,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6394,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3778,(R Z7300 u80 80),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z5075 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1897,(R Z5595 u100 100),Z1897,Z1897⟩,⟨(R (R Z2717 u84 84) u100 100),Z6746,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4134 u20 20) u84 84),(R Z7500 u119 119),(R u76 Z482 76)⟩,⟨Z1346,(R (R Z5160 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u121 Z2125 121),(R Z5700 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z6861,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z700 u80 80),Z4428,(R Z7740 u119 119),(R Z700 u80 80)⟩,⟨(R u126 Z1535 126),(R Z5315 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6022,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3384,Z6972,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7179,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z4976,Z1051,Z1051⟩,⟨(R Z1760 u100 100),Z5470,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2607 u118 118),Z6494,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z3823,Z7360,(R u71 Z332 71)⟩,⟨Z1212,(R (R Z5094 u20 20) u84 84),Z1212,Z1212⟩,⟨(R u40 Z1937 40),Z5617,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2829,Z6766,Z2829,Z2829⟩⟩,⟨⟨Z531,(R (R Z4174 u20 20) u84 84),Z7550,Z531⟩,⟨Z1386,(R (R Z5187 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2177,Z5748,Z2177,Z2177⟩,⟨(R u64 Z3090 64),Z6889,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4500 u100 100),Z7797,(R u71 Z745 71)⟩,⟨(R Z1578 u63 63),Z5341,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2339,Z6094,Z2339,Z2339⟩,⟨Z3443,Z6999,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,Z7059,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4639,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1612,Z5373,Z1612,Z1612⟩,⟨(R (R Z2426 u48 48) u63 63),Z6206,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,Z7244,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5000 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 Z1819 40),(R Z5522 u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2655,(R Z6626 u119 119),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z395 1),Z3881,(R Z7436 u80 80),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R (R Z5123 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),(R Z5657 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2930 u104 104) u118 118) u128 128),Z6807,(R (R (R Z2930 u104 104) u118 118) u128 128),(R (R (R Z2930 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z609,Z4259,Z7635,Z609⟩,⟨(R u76 Z1432 76),Z5239,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2223,Z5812,Z2223,Z2223⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6918,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,Z7093,(R u65 Z31 65)⟩,⟨Z909,(R (R Z4913 u20 20) u84 84),Z909,Z909⟩,⟨(R u1 Z1663 1),Z5413,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z6322 u80 80),Z2507,Z2507⟩⟩,⟨⟨Z294,Z3737,Z7272,Z294⟩,⟨(R Z1128 u118 118),(R (R Z5059 u20 20) u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u40 Z1835 40),Z5575,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2678,Z6724,Z2678,Z2678⟩⟩,⟨⟨(R Z461 u12 12),Z4108,(R Z7465 u80 80),(R Z461 u12 12)⟩,⟨Z1322,(R (R Z5144 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u57 Z2086 57),(R Z5677 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z6839,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4351,Z7698,Z654⟩,⟨Z1481,Z5266,Z1481,Z1481⟩,⟨Z2245,Z5966,Z2245,Z2245⟩,⟨Z3352,(R Z6939 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7146,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),Z4950,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1726,(R Z5443 u100 100),Z1726,Z1726⟩,⟨Z2563,Z6410,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z319 71),Z3786,Z7312,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R (R Z5079 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1903,Z5600,Z1903,Z1903⟩,⟨(R (R Z2740 u54 54) u61 61),Z6750,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z512,(R (R Z4140 u20 20) u84 84),Z7514,Z512⟩,⟨Z1364,(R (R Z5166 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨(R u121 Z3047 121),Z6866,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z705,Z4440,Z7748,Z705⟩,⟨(R u126 Z1542 126),Z5321,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,Z6038,Z2310,Z2310⟩,⟨Z3390,Z6980,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R Z7193 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,Z4981,Z1058,Z1058⟩,⟨(R Z1764 u100 100),Z5479,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2612 u118 118),Z6526,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u7 Z336 7),Z3833,Z7375,(R u7 Z336 7)⟩,⟨Z1224,(R (R Z5099 u20 20) u84 84),Z1224,Z1224⟩,⟨Z1959,Z5623,Z1959,Z1959⟩,⟨Z2848,Z6773,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4179 u20 20) u84 84),Z7588,(R u76 Z575 76)⟩,⟨Z1391,Z5195,Z1391,Z1391⟩,⟨Z2187,Z5758,Z2187,Z2187⟩,⟨(R Z3118 u128 128),Z6893,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4545,(R Z7802 u119 119),(R u71 Z751 71)⟩,⟨Z1582,Z5346,Z1582,Z1582⟩,⟨(R Z2346 u125 125),Z6114,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R Z7015 u119 119),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7064,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4703,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u64 Z1625 64),Z5380,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z6234 u80 80),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩⟩,⟨⟨Z267,Z3715,Z7250,Z267⟩,⟨Z1105,Z5018,Z1105,Z1105⟩,⟨(R u40 Z1823 40),(R Z5527 u100 100),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2662 u119 119),Z6694,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u65 Z418 65),Z3931,(R (R Z7443 u80 80) u119 119),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),(R Z5661 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,Z4271,Z7645,Z628⟩,⟨(R Z1442 u84 84),Z5245,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2230,Z5832,Z2230,Z2230⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z7111,Z35⟩,⟨(R Z913 u84 84),(R (R Z4919 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1692 65),Z5428,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),(R (R Z6346 u80 80) u119 119),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z298,Z3750,(R Z7282 u119 119),Z298⟩,⟨(R u7 Z1137 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1871,Z5584,Z1871,Z1871⟩,⟨Z2693,Z6731,Z2693,Z2693⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4122 u20 20) u84 84),(R Z7470 u80 80),(R u76 Z469 76)⟩,⟨Z1331,(R (R Z5149 u20 20) u84 84),Z1331,Z1331⟩,⟨(R u57 Z2100 57),(R Z5684 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6845,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4376 u100 100),Z7708,(R (R Z676 u30 30) u46 46)⟩,⟨Z1490,Z5283,Z1490,Z1490⟩,⟨(R (R Z2267 u12 12) u48 48),Z5982,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3359,Z6949,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,Z7154,(R u65 Z68 65)⟩,⟨Z969,Z4955,Z969,Z969⟩,⟨Z1738,(R Z5449 u100 100),Z1738,Z1738⟩,⟨(R (R Z2582 u54 54) u58 58),Z6442,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z3801,Z7325,(R u71 Z324 71)⟩,⟨Z1186,(R (R Z5084 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1920,Z5606,Z1920,Z1920⟩,⟨Z2764,Z6754,Z2764,Z2764⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4150 u20 20) u84 84),Z7529,(R Z518 u12 12)⟩,⟨Z1374,(R (R Z5170 u20 20) u84 84),Z1374,Z1374⟩,⟨(R (R Z2159 u46 46) u58 58),Z5722,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6879,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4456,Z7757,(R u7 Z714 7)⟩,⟨Z1547,Z5327,Z1547,Z1547⟩,⟨(R (R Z2320 u46 46) u61 61),Z6054,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z6985,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R (R Z7201 u80 80) u119 119),(R Z164 u20 20)⟩,⟨Z1070,Z4986,Z1070,Z1070⟩,⟨Z1773,Z5500,Z1773,Z1773⟩,⟨Z2620,Z6546,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3840,(R Z7382 u119 119),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),(R (R Z5105 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5630,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2878,(R Z6782 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4183 u20 20) u84 84),Z7593,(R u76 Z582 76)⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨Z2196,Z5777,Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6898,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z4567,(R Z7814 u119 119),(R (R Z780 u12 12) u48 48)⟩,⟨(R u127 Z1588 127),Z5350,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2382 126),Z6134,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,(R Z7021 u119 119),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7042,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4602,(R Z7822 u119 119),(R u1 Z814 1)⟩,⟨(R u127 Z1594 127),(R Z5357 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2391 126),(R Z6174 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3689,Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z4992 u100 100),Z1076,Z1076⟩,⟨Z1803,Z5510,Z1803,Z1803⟩,⟨Z2632,Z6586,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z3861,(R Z7413 u80 80),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5644,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u64 (R u40 Z2895 40) 64),(R Z6789 u80 80),(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4208 u100 100),Z7605,(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1417 u12 12),Z5220,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2210,Z5786,Z2210,Z2210⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z6906,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3530,(R Z7075 u80 80),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z4905 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1643,Z5388,Z1643,Z1643⟩,⟨(R u127 Z2444 127),Z6266,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z285,Z3725,Z7261,Z285⟩,⟨Z1114,Z5033,Z1114,Z1114⟩,⟨Z1828,Z5539,Z1828,Z1828⟩,⟨Z2667,Z6715,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),Z4071,(R Z7451 u80 80),(R u65 Z428 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5134 u20 20) u84 84) u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u40 Z2049 40),(R Z5668 u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u121 Z2951 121),Z6822,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z646,Z4303,Z7669,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5252 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2236,Z5860,Z2236,Z2236⟩,⟨Z3326,(R Z6932 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,Z7124,(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z4935,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),Z5434,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6378,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3763,(R Z7297 u80 80),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1893,(R Z5592 u100 100),Z1893,Z1893⟩,⟨(R Z2714 u84 84),Z6740,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4128 u20 20) u84 84),(R (R Z7488 u80 80) u119 119),(R u76 Z479 76)⟩,⟨Z1340,(R (R Z5155 u20 20) u84 84),Z1340,Z1340⟩,⟨(R u121 Z2119 121),(R Z5696 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6856,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z686,Z4416,(R Z7729 u119 119),Z686⟩,⟨(R Z1499 u125 125),Z5310,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6002,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3378,Z6961,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R Z7172 u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z4964,Z1044,Z1044⟩,⟨Z1757,Z5462,Z1757,Z1757⟩,⟨Z2590,Z6466,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z329 71),Z3818,Z7353,(R u71 Z329 71)⟩,⟨Z1206,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1206,Z1206⟩,⟨(R u40 Z1925 40),Z5613,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6762,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4168 u20 20) u84 84),Z7544,(R u76 Z525 76)⟩,⟨Z1381,(R (R Z5183 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2166,Z5741,Z2166,Z2166⟩,⟨(R u64 Z3078 64),(R Z6886 u80 80),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4477 u100 100),Z7774,(R u7 Z723 7)⟩,⟨Z1574,Z5337,Z1574,Z1574⟩,⟨Z2332,Z6078,Z2332,Z2332⟩,⟨Z3428,Z6993,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3500,Z7055,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4627,(R Z7832 u119 119),(R u65 Z843 65)⟩,⟨Z1600,Z5368,Z1600,Z1600⟩,⟨Z2414,Z6194,Z2414,Z2414⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3694,Z7239,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z4997 u100 100),Z1088,Z1088⟩,⟨(R Z1815 u100 100),Z5518,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,Z6614,Z2643,Z2643⟩⟩,⟨⟨Z387,Z3866,(R Z7427 u80 80),Z387⟩,⟨(R u121 Z1265 121),(R (R Z5119 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),(R Z5653 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),Z6796,(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4246,Z7614,(R (R u76 Z597 76) u80 80)⟩,⟨Z1424,(R Z5235 u100 100),Z1424,Z1424⟩,⟨Z2217,Z5808,Z2217,Z2217⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z6913,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7087,(R u65 Z28 65)⟩,⟨Z899,(R (R Z4910 u20 20) u84 84),Z899,Z899⟩,⟨(R (R Z1657 u80 80) u128 128),Z5406,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z6310 u80 80),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z290,Z3732,Z7268,Z290⟩,⟨(R Z1125 u118 118),Z5051,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1832,Z5556,Z1832,Z1832⟩,⟨Z2672,Z6720,Z2672,Z2672⟩⟩,⟨⟨Z440,Z4086,(R (R Z7460 u80 80) u119 119),Z440⟩,⟨Z1315,(R (R Z5139 u20 20) u84 84),Z1315,Z1315⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z5674 u100 100),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u121 Z2956 121),Z6831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z651,Z4339,Z7693,Z651⟩,⟨(R Z1473 u61 61),Z5259,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2240,Z5954,Z2240,Z2240⟩,⟨Z3339,(R Z6936 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7130,(R u1 Z44 1)⟩,⟨Z943,(R Z4940 u100 100),Z943,Z943⟩,⟨Z1713,Z5439,Z1713,Z1713⟩,⟨(R u121 Z2551 121),(R Z6398 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3780,(R Z7303 u80 80),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1898,(R Z5596 u100 100),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6747 u119 119),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨Z486,(R (R Z4136 u20 20) u84 84),Z7502,Z486⟩,⟨Z1347,(R (R Z5161 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u121 Z2126 121),(R Z5702 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z6862 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z701 u80 80),Z4431,Z7741,(R Z701 u80 80)⟩,⟨(R u126 Z1536 126),Z5316,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u76 Z2284 76),(R Z6026 u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3385,Z6974,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,Z7181,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,Z4977,Z1053,Z1053⟩,⟨(R Z1761 u100 100),Z5471,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2608 u118 118),Z6502,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z333 71),Z3824,(R Z7361 u119 119),(R u71 Z333 71)⟩,⟨Z1217,(R (R Z5096 u20 20) u84 84),Z1217,Z1217⟩,⟨(R (R Z1949 u46 46) u54 54),Z5619,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2832,Z6769,Z2832,Z2832⟩⟩,⟨⟨Z535,(R (R Z4176 u20 20) u84 84),Z7555,Z535⟩,⟨Z1388,(R (R Z5188 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2180,Z5750,Z2180,Z2180⟩,⟨(R Z3095 u58 58),Z6890,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4501 u100 100),Z7799,(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),Z5342,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2342 u125 125),(R Z6098 u119 119),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z7009,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,Z7060,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,Z5374,Z1614,Z1614⟩,⟨(R u112 Z2428 112),Z6218,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z247,Z3710,Z7246,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z5008,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1820,(R Z5523 u100 100),Z1820,Z1820⟩,⟨Z2659,Z6646,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z396 1),Z3892,(R Z7437 u80 80),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R (R Z5124 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),(R Z5658 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6808,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,Z4262,Z7636,Z620⟩,⟨Z1433,Z5241,Z1433,Z1433⟩,⟨Z2224,Z5814,Z2224,Z2224⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),Z6919,(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7097,(R u65 Z32 65)⟩,⟨Z910,(R (R Z4915 u20 20) u84 84),Z910,Z910⟩,⟨(R u1 Z1666 1),Z5415,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6326 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,Z3738,Z7274,Z295⟩,⟨Z1129,(R (R Z5060 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u40 Z1836 40),Z5579,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2680,Z6725,Z2680,Z2680⟩⟩,⟨⟨(R Z462 u12 12),Z4111,(R Z7466 u80 80),(R Z462 u12 12)⟩,⟨Z1325,(R (R Z5145 u20 20) u84 84),Z1325,Z1325⟩,⟨(R u57 Z2089 57),(R Z5678 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6840,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4356,Z7701,Z657⟩,⟨Z1484,Z5268,Z1484,Z1484⟩,⟨Z2250,(R Z5970 u80 80),Z2250,Z2250⟩,⟨Z3353,(R Z6942 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7150,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z4952,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1729,(R Z5444 u100 100),Z1729,Z1729⟩,⟨Z2570,Z6418,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z320 71),Z3789,Z7313,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5080 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1905,Z5602,Z1905,Z1905⟩,⟨(R (R Z2741 u54 54) u61 61),Z6751,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7520,(R Z514 u12 12)⟩,⟨Z1369,(R (R Z5167 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2145,Z5714,Z2145,Z2145⟩,⟨(R u121 Z3048 121),Z6867,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4448,Z7750,(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),Z5322,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6042 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z6981 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7194 u80 80),Z141⟩,⟨Z1060,Z4982,Z1060,Z1060⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨Z2613,Z6534,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z337 7),Z3835,Z7377,(R u7 Z337 7)⟩,⟨Z1228,(R (R Z5100 u20 20) u84 84),Z1228,Z1228⟩,⟨Z1968,Z5626,Z1968,Z1968⟩,⟨(R Z2849 u63 63),(R Z6778 u119 119),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4180 u20 20) u84 84),Z7589,(R u76 Z576 76)⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨Z2188,Z5759,Z2188,Z2188⟩,⟨(R Z3119 u128 128),Z6894,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z754 u80 80),Z4548,Z7804,(R Z754 u80 80)⟩,⟨(R u127 Z1583 127),Z5347,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2347 u125 125),Z6118,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3455,Z7016,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R Z7070 u80 80),(R u65 Z19 65)⟩,⟨Z859,Z4704,Z859,Z859⟩,⟨(R u64 Z1626 64),Z5382,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 Z2434 112),Z6238,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z268,Z3716,Z7253,Z268⟩,⟨Z1107,Z5019,Z1107,Z1107⟩,⟨(R u40 Z1824 40),(R Z5528 u100 100),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2663,(R Z6698 u119 119),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z421 65),Z3955,(R Z7444 u80 80),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2021 71),(R Z5663 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6812,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4278,Z7650,Z631⟩,⟨Z1447,(R Z5247 u100 100),Z1447,Z1447⟩,⟨Z2232,Z5833,Z2232,Z2232⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R Z7117 u119 119),(R u1 Z36 1)⟩,⟨(R Z914 u84 84),Z4922,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1694 65),Z5429,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6350,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3753,(R Z7289 u119 119),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5064 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1873,(R Z5587 u100 100),Z1873,Z1873⟩,⟨Z2694,Z6732,Z2694,Z2694⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4123 u20 20) u84 84),(R Z7471 u80 80),(R u76 Z470 76)⟩,⟨Z1336,(R (R Z5151 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u57 Z2102 57),(R Z5685 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6846,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4399,Z7710,(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1495 u125 125),Z5290,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2268 u12 12) u48 48),Z5986,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3372,Z6951,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,Z7155,(R u65 Z69 65)⟩,⟨Z1023,Z4956,Z1023,Z1023⟩,⟨Z1743,(R Z5450 u100 100),Z1743,Z1743⟩,⟨(R Z2584 u58 58),(R Z6446 u119 119),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z3803,Z7332,(R u71 Z325 71)⟩,⟨Z1191,(R (R Z5085 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1921,Z5608,Z1921,Z1921⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z6756,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨Z519,(R (R Z4151 u20 20) u84 84),(R Z7530 u119 119),Z519⟩,⟨Z1375,(R (R Z5178 u20 20) u84 84),Z1375,Z1375⟩,⟨(R Z2160 u58 58),Z5723,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3058 121),(R Z6882 u119 119),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4460,(R Z7758 u119 119),(R u7 Z716 7)⟩,⟨Z1553,(R Z5328 u100 100),Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z6058,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3422,Z6988,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3670,Z7207,(R (R Z165 u12 12) u20 20)⟩,⟨Z1072,Z4987,Z1072,Z1072⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨Z2623,Z6554,Z2623,Z2623⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3841,(R Z7396 u119 119),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1232,(R (R Z5107 u20 20) u84 84),Z1232,Z1232⟩,⟨(R (R Z1974 u104 104) u118 118),Z5639,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u40 Z2884 40),(R Z6783 u80 80),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4184 u20 20) u84 84),Z7594,(R u76 Z586 76)⟩,⟨Z1398,(R Z5210 u100 100),Z1398,Z1398⟩,⟨Z2198,Z5780,Z2198,Z2198⟩,⟨(R u126 Z3206 126),Z6899,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z782 u48 48),Z4570,Z7815,(R Z782 u48 48)⟩,⟨(R u127 Z1589 127),(R Z5352 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2384 126),Z6138,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,Z7023,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z7045,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4603,Z7828,(R u1 Z817 1)⟩,⟨(R u127 Z1595 127),(R Z5358 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2393 126),Z6178,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3690,Z7227,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z4993 u100 100),Z1077,Z1077⟩,⟨Z1805,Z5511,Z1805,Z1805⟩,⟨Z2634,(R Z6598 u119 119),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z363 71),Z3862,(R Z7415 u80 80),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5116 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5645,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u40 Z2897 40),(R Z6790 u80 80),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4235,Z7608,(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5222,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2212,Z5793,Z2212,Z2212⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z6909,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7078 u80 80),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R Z4906 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1654 u128 128),Z5391,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u112 Z2481 112),(R Z6294 u80 80),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3726,(R Z7264 u119 119),Z287⟩,⟨Z1116,Z5034,Z1116,Z1116⟩,⟨(R u40 Z1829 40),Z5540,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2668,(R Z6716 u80 80),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z4072,(R Z7453 u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5135 u20 20) u84 84) u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z5669 u100 100),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u121 Z2952 121),Z6827,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z647,Z4308,Z7671,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5255 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2237,Z5864,Z2237,Z2237⟩,⟨Z3327,(R Z6933 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3586,Z7126,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4937,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),Z5435,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6386,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3775,(R Z7298 u80 80),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R (R Z5073 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1894,(R Z5593 u100 100),Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u100 100),Z6741,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4130 u20 20) u84 84),Z7491,(R u76 Z480 76)⟩,⟨Z1341,(R (R Z5157 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R Z5698 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3022 57),Z6857,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z695,(R Z4421 u100 100),Z7734,Z695⟩,⟨(R u126 Z1530 126),Z5313,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2278 76),Z6006,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3380,Z6963,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R Z7173 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z4966,Z1046,Z1046⟩,⟨Z1758,Z5465,Z1758,Z1758⟩,⟨Z2596,Z6478,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z330 71),Z3821,Z7354,(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R (R Z5092 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u40 Z1928 40),Z5614,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2826,(R Z6763 u119 119),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4170 u20 20) u84 84),Z7546,(R u76 Z526 76)⟩,⟨Z1384,(R (R Z5184 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2171,Z5744,Z2171,Z2171⟩,⟨(R u64 Z3088 64),Z6887,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4484 u100 100),Z7778,(R u7 Z725 7)⟩,⟨(R Z1576 u63 63),Z5338,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2334,Z6086,Z2334,Z2334⟩,⟨Z3430,Z6994,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,Z7056,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4631,(R Z7839 u119 119),(R u65 Z845 65)⟩,⟨Z1606,Z5370,Z1606,Z1606⟩,⟨(R Z2423 u48 48),Z6198,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,Z7240,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4998 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1816 u100 100),Z5519,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2647,Z6618,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R (R Z7433 u80 80) u119 119),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5121 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),(R Z5654 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z2928 u104 104) u118 118) u119 119) u128 128),Z6798,(R (R (R (R Z2928 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2928 u104 104) u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4248,Z7633,(R (R u76 Z598 76) u80 80)⟩,⟨(R u76 Z1426 76),Z5237,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6915,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,Z7088,(R u65 Z29 65)⟩,⟨Z907,(R (R Z4911 u20 20) u84 84),Z907,Z907⟩,⟨(R (R Z1658 u80 80) u128 128),Z5410,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6314 u80 80),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z291,Z3733,Z7270,Z291⟩,⟨(R Z1126 u118 118),Z5052,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1833,Z5557,Z1833,Z1833⟩,⟨Z2674,Z6721,Z2674,Z2674⟩⟩,⟨⟨Z458,Z4091,(R Z7461 u80 80),Z458⟩,⟨Z1316,(R (R Z5140 u20 20) u84 84),Z1316,Z1316⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z5675 u100 100),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z652,Z4340,Z7695,Z652⟩,⟨Z1475,Z5262,Z1475,Z1475⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨Z3341,(R Z6937 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z7135,(R u65 Z62 65)⟩,⟨Z958,Z4942,Z958,Z958⟩,⟨Z1723,Z5440,Z1723,Z1723⟩,⟨Z2556,Z6402,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z3782,Z7308,(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5077 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1899,Z5598,Z1899,Z1899⟩,⟨Z2719,Z6748,Z2719,Z2719⟩⟩,⟨⟨Z491,(R (R Z4138 u20 20) u84 84),Z7504,Z491⟩,⟨Z1349,(R (R Z5162 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u121 Z2128 121),(R Z5703 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6863,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z702 u80 80),Z4436,Z7742,(R Z702 u80 80)⟩,⟨(R u126 Z1539 126),Z5318,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u112 (R u76 Z2287 76) 112),Z6030,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3386,Z6975,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R Z7189 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R Z4979 u100 100),Z1054,Z1054⟩,⟨(R Z1762 u100 100),Z5476,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2610,Z6506,Z2610,Z2610⟩⟩,⟨⟨Z334,Z3825,Z7370,Z334⟩,⟨Z1222,(R (R Z5097 u20 20) u84 84),Z1222,Z1222⟩,⟨Z1955,Z5620,Z1955,Z1955⟩,⟨Z2838,Z6771,Z2838,Z2838⟩⟩,⟨⟨Z545,(R (R Z4177 u20 20) u84 84),Z7568,Z545⟩,⟨Z1389,(R (R Z5190 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2183,Z5755,Z2183,Z2183⟩,⟨Z3106,Z6891,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z748 71),(R Z4508 u100 100),Z7800,(R u71 Z748 71)⟩,⟨Z1580,Z5343,Z1580,Z1580⟩,⟨(R Z2344 u125 125),Z6106,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,Z7012,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,Z7061,(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4699,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1616 64),Z5377,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 Z2429 112),Z6226,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z262,Z3712,(R Z7247 u119 119),Z262⟩,⟨Z1103,Z5009,Z1103,Z1103⟩,⟨Z1821,(R Z5524 u100 100),Z1821,Z1821⟩,⟨(R Z2660 u119 119),(R Z6650 u119 119),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3903 u20 20) u84 84),(R Z7440 u80 80),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5125 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1997 7),(R Z5659 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6809,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,Z4263,Z7639,Z621⟩,⟨(R u76 Z1436 76),Z5243,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2226,Z5826,Z2226,Z2226⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7100,(R u65 Z33 65)⟩,⟨(R Z911 u84 84),(R (R Z4916 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u1 Z1672 1),(R Z5419 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R Z6334 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z296,Z3739,Z7276,Z296⟩,⟨(R u7 Z1132 7),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z1837 40),Z5581,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2683,Z6728,Z2683,Z2683⟩⟩,⟨⟨(R Z464 u12 12),Z4114,(R (R Z7467 u80 80) u119 119),(R Z464 u12 12)⟩,⟨Z1326,(R (R Z5146 u20 20) u84 84),Z1326,Z1326⟩,⟨(R u57 Z2095 57),(R Z5681 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6841,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z663,Z4362,(R Z7704 u119 119),Z663⟩,⟨Z1485,Z5274,Z1485,Z1485⟩,⟨Z2256,Z5974,Z2256,Z2256⟩,⟨Z3355,(R Z6944 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3606,(R Z7151 u119 119),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z4953,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1734,(R Z5445 u100 100),Z1734,Z1734⟩,⟨Z2576,Z6422,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z321 71),Z3795,(R Z7319 u119 119),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5082 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1909,Z5603,Z1909,Z1909⟩,⟨(R (R Z2743 u54 54) u61 61),Z6752,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7523,(R Z515 u12 12)⟩,⟨Z1372,(R (R Z5168 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2151,Z5715,Z2151,Z2151⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6868 u119 119),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z710 7),Z4451,Z7752,(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),Z5324,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6046,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z6983,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3661,(R Z7195 u80 80),(R (R Z162 u12 12) u20 20)⟩,⟨Z1064,Z4983,Z1064,Z1064⟩,⟨Z1767,Z5486,Z1767,Z1767⟩,⟨Z2618,Z6538,Z2618,Z2618⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3837,Z7379,(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1229 u84 84),(R (R Z5102 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5628,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z2850 u63 63),(R Z6779 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4181 u20 20) u84 84),Z7590,(R u76 Z580 76)⟩,⟨Z1393,Z5199,Z1393,Z1393⟩,⟨Z2189,Z5765,Z2189,Z2189⟩,⟨(R Z3120 u128 128),Z6895,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z761,Z4554,Z7806,Z761⟩,⟨Z1585,Z5348,Z1585,Z1585⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6122,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3456,Z7018,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7072 u80 80),(R u65 Z20 65)⟩,⟨Z864,Z4714,Z864,Z864⟩,⟨Z1633,Z5384,Z1633,Z1633⟩,⟨(R u127 (R u112 Z2435 112) 127),Z6242,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩⟩,⟨⟨Z269,Z3718,Z7255,Z269⟩,⟨Z1108,Z5021,Z1108,Z1108⟩,⟨(R u40 Z1825 40),(R Z5529 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2664 u119 119),(R Z6710 u119 119),(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4051 u20 20) u84 84),(R Z7445 u80 80),(R u65 Z422 65)⟩,⟨Z1282,(R (R (R Z5130 u20 20) u84 84) u100 100),Z1282,Z1282⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5664 u100 100),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u57 Z2947 57),(R Z6817 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4283,Z7661,Z635⟩,⟨Z1459,(R Z5248 u100 100),Z1459,Z1459⟩,⟨Z2233,Z5835,Z2233,Z2233⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,Z7119,(R u1 Z37 1)⟩,⟨Z915,Z4924,Z915,Z915⟩,⟨(R u65 Z1695 65),(R Z5431 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),Z6362,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R Z7292 u119 119),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5065 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1876,(R Z5588 u100 100),Z1876,Z1876⟩,⟨Z2697,(R Z6733 u80 80),Z2697,Z2697⟩⟩,⟨⟨Z476,(R (R Z4124 u20 20) u84 84),(R Z7472 u80 80),Z476⟩,⟨Z1337,(R (R Z5152 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u121 Z2112 121),(R Z5693 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6847 u119 119),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z683,Z4403,(R Z7711 u119 119),Z683⟩,⟨(R Z1496 u125 125),Z5305,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u112 Z2269 112),Z5990,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3373,Z6953,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7156,(R u65 Z70 65)⟩,⟨Z1032,Z4957,Z1032,Z1032⟩,⟨Z1744,(R Z5451 u100 100),Z1744,Z1744⟩,⟨(R (R Z2585 u54 54) u58 58),Z6450,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z326 71),Z3805,Z7333,(R u71 Z326 71)⟩,⟨Z1197,(R (R Z5086 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1922,Z5609,Z1922,Z1922⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6757,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4154 u20 20) u84 84),Z7532,(R u76 Z520 76)⟩,⟨Z1376,(R (R Z5179 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R Z2161 u46 46) u58 58),Z5727,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),(R Z6883 u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4462,(R Z7765 u119 119),(R u7 Z719 7)⟩,⟨Z1554,Z5330,Z1554,Z1554⟩,⟨Z2323,Z6062,Z2323,Z2323⟩,⟨Z3424,Z6990,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3672,Z7213,(R (R Z166 u12 12) u20 20)⟩,⟨Z1073,Z4988,Z1073,Z1073⟩,⟨Z1788,Z5504,Z1788,Z1788⟩,⟨Z2625,Z6558,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z342 7),Z3854,(R Z7403 u80 80),(R u7 Z342 7)⟩,⟨(R Z1233 u84 84),(R (R Z5109 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z1975 u118 118),Z5640,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2885,(R Z6785 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z587 76),Z4192,Z7595,(R u76 Z587 76)⟩,⟨Z1401,Z5212,Z1401,Z1401⟩,⟨Z2204,Z5781,Z2204,Z2204⟩,⟨(R u126 Z3209 126),(R Z6900 u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z4571,(R Z7817 u119 119),(R (R Z783 u12 12) u48 48)⟩,⟨Z1590,(R Z5353 u100 100),Z1590,Z1590⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6142,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3472,(R Z7026 u119 119),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z7046,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4614,(R Z7829 u119 119),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),(R Z5360 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2394 126),Z6182,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3691,Z7231,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4994 u100 100),Z1079,Z1079⟩,⟨(R Z1813 u100 100),Z5512,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2637,Z6602,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z366 71),Z3863,(R Z7416 u80 80),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),(R (R Z5117 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5648,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u64 (R u40 Z2898 40) 64),(R Z6791 u80 80),(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4240,Z7610,(R (R u76 Z595 76) u80 80)⟩,⟨Z1421,(R Z5223 u100 100),Z1421,Z1421⟩,⟨Z2213,Z5794,Z2213,Z2213⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6910,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7080 u80 80),(R u65 Z26 65)⟩,⟨Z895,(R (R Z4908 u20 20) u84 84),Z895,Z895⟩,⟨(R (R Z1655 u80 80) u128 128),Z5394,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6298 u80 80),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩⟩,⟨⟨Z288,Z3727,Z7265,Z288⟩,⟨Z1119,Z5045,Z1119,Z1119⟩,⟨(R u40 Z1830 40),Z5548,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2669,Z6718,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),(R Z4076 u100 100),(R Z7454 u80 80),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u40 Z2053 40),(R Z5670 u100 100),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u121 Z2953 121),(R Z6828 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z649,Z4318,(R Z7672 u119 119),Z649⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5256 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2238,Z5866,Z2238,Z2238⟩,⟨Z3333,(R Z6934 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3587,(R Z7127 u119 119),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4938,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1704 65),Z5437,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6390,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3776,(R Z7299 u80 80),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5074 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1895,(R Z5594 u100 100),Z1895,Z1895⟩,⟨(R (R Z2716 u84 84) u100 100),Z6742,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4131 u20 20) u84 84),Z7493,(R u76 Z481 76)⟩,⟨Z1343,(R (R Z5159 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u121 Z2123 121),(R Z5699 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6859,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z699 u80 80),(R Z4424 u100 100),Z7737,(R Z699 u80 80)⟩,⟨(R u126 Z1533 126),Z5314,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u112 Z2280 112),Z6018,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3382,Z6971,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,Z7175,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4967 u100 100),Z1049,Z1049⟩,⟨(R Z1759 u100 100),Z5468,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,(R Z6490 u119 119),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z331 71),Z3822,Z7355,(R u71 Z331 71)⟩,⟨Z1210,(R (R Z5093 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1931,Z5615,Z1931,Z1931⟩,⟨Z2828,(R Z6764 u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4172 u20 20) u84 84),Z7548,(R u76 Z529 76)⟩,⟨Z1385,(R (R Z5185 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2173,Z5745,Z2173,Z2173⟩,⟨(R u64 Z3089 64),Z6888,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4492 u100 100),(R Z7793 u119 119),(R u71 Z742 71)⟩,⟨(R Z1577 u63 63),(R Z5340 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2336,Z6090,Z2336,Z2336⟩,⟨Z3441,Z6995,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,Z7058,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4636,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1611,Z5371,Z1611,Z1611⟩,⟨(R (R Z2425 u48 48) u63 63),Z6202,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,Z7241,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4999 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1817,(R Z5521 u100 100),Z1817,Z1817⟩,⟨Z2649,Z6622,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R Z7435 u80 80),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5122 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R Z5655 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),Z6806,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z599,Z4255,Z7634,Z599⟩,⟨(R u76 Z1430 76),Z5238,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2222,Z5811,Z2222,Z2222⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6916 u119 119),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7091,(R u65 Z30 65)⟩,⟨Z908,(R (R Z4912 u20 20) u84 84),Z908,Z908⟩,⟨Z1659,Z5412,Z1659,Z1659⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z6318 u80 80),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩⟩,⟨⟨Z293,Z3735,(R Z7271 u119 119),Z293⟩,⟨(R Z1127 u118 118),Z5054,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1834,Z5564,Z1834,Z1834⟩,⟨Z2677,Z6723,Z2677,Z2677⟩⟩,⟨⟨Z459,Z4102,(R Z7464 u80 80),Z459⟩,⟨Z1320,(R (R Z5142 u20 20) u84 84),Z1320,Z1320⟩,⟨Z2083,(R Z5676 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4347,(R Z7696 u119 119),Z653⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨Z2244,Z5962,Z2244,Z2244⟩,⟨Z3351,(R Z6938 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3594,Z7145,(R u65 Z63 65)⟩,⟨Z961,Z4943,Z961,Z961⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨Z2560,Z6406,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z3783,Z7309,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z5078 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1900,Z5599,Z1900,Z1900⟩,⟨Z2735,(R Z6749 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z493,(R (R Z4139 u20 20) u84 84),Z7510,Z493⟩,⟨Z1358,(R (R Z5163 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2131,(R Z5705 u100 100),Z2131,Z2131⟩,⟨(R u121 Z3046 121),Z6865,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z704 u80 80),Z4439,Z7746,(R Z704 u80 80)⟩,⟨(R u126 Z1541 126),Z5319,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,Z6034,Z2295,Z2295⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R Z7191 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,Z4980,Z1056,Z1056⟩,⟨Z1763,Z5478,Z1763,Z1763⟩,⟨(R Z2611 u118 118),Z6518,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z335 7),Z3830,Z7373,(R u7 Z335 7)⟩,⟨Z1223,(R (R Z5098 u20 20) u84 84),Z1223,Z1223⟩,⟨Z1957,Z5622,Z1957,Z1957⟩,⟨(R Z2847 u63 63),Z6772,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4178 u20 20) u84 84),Z7578,(R u76 Z574 76)⟩,⟨Z1390,Z5193,Z1390,Z1390⟩,⟨Z2185,Z5757,Z2185,Z2185⟩,⟨Z3117,Z6892,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z749 71),Z4543,Z7801,(R u71 Z749 71)⟩,⟨Z1581,Z5344,Z1581,Z1581⟩,⟨(R Z2345 u125 125),(R Z6110 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3451,Z7014,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,Z7062,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1623,Z5379,Z1623,Z1623⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z6230 u119 119),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩⟩,⟨⟨Z265,Z3713,Z7249,Z265⟩,⟨Z1104,Z5010,Z1104,Z1104⟩,⟨Z1822,(R Z5526 u100 100),Z1822,Z1822⟩,⟨(R Z2661 u119 119),Z6666,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u65 Z415 65),Z3923,(R Z7442 u80 80),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),(R Z5660 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z6810,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,Z4264,Z7641,Z625⟩,⟨(R u76 Z1439 76),Z5244,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨Z3318,Z6921,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7107,(R u65 Z34 65)⟩,⟨(R Z912 u84 84),(R (R Z4918 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1689 65),Z5421,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z6338 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z297,Z3741,(R Z7277 u119 119),Z297⟩,⟨(R u7 Z1135 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1838,Z5582,Z1838,Z1838⟩,⟨(R Z2691 u20 20),(R Z6730 u119 119),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u76 Z467 76),Z4116,(R Z7468 u80 80),(R u76 Z467 76)⟩,⟨Z1328,(R (R Z5148 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u57 Z2099 57),(R Z5682 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6842,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4372,Z7705,(R (R Z675 u30 30) u46 46)⟩,⟨Z1487,Z5275,Z1487,Z1487⟩,⟨(R (R Z2264 u12 12) u48 48),Z5978,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3357,(R (R Z6945 u80 80) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,Z7152,(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z4954 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),Z6434,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3799,Z7322,(R u71 Z322 71)⟩,⟨Z1184,(R (R Z5083 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1919,Z5605,Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z6753,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4148 u20 20) u84 84),Z7524,(R Z517 u12 12)⟩,⟨Z1373,(R (R Z5169 u20 20) u84 84),Z1373,Z1373⟩,⟨(R (R Z2157 u46 46) u58 58),Z5717,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6872,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4452,(R Z7753 u119 119),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),Z5325,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6050,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z6984,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3663,(R Z7198 u80 80),(R Z163 u12 12)⟩,⟨Z1067,Z4985,Z1067,Z1067⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨Z2619,Z6542,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3839,Z7381,(R u7 Z339 7)⟩,⟨(R Z1230 u84 84),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z1972 u104 104),Z5629,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2851 u63 63),(R Z6780 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4182 u20 20) u84 84),Z7591,(R u76 Z581 76)⟩,⟨Z1394,Z5206,Z1394,Z1394⟩,⟨Z2194,Z5766,Z2194,Z2194⟩,⟨Z3121,Z6897,Z3121,Z3121⟩⟩,⟨⟨(R Z779 u12 12),Z4559,Z7813,(R Z779 u12 12)⟩,⟨(R u127 Z1586 127),Z5349,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2380 126),Z6130,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,Z7020,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7073 u80 80),(R u65 Z21 65)⟩,⟨Z873,Z4716,Z873,Z873⟩,⟨Z1634,Z5385,Z1634,Z1634⟩,⟨(R u127 (R u112 Z2437 112) 127),Z6254,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩⟩,⟨⟨Z270,Z3719,(R Z7256 u119 119),Z270⟩,⟨Z1110,Z5026,Z1110,Z1110⟩,⟨Z1826,(R Z5530 u100 100),Z1826,Z1826⟩,⟨(R Z2665 u119 119),Z6713,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4052 u20 20) u84 84),(R Z7446 u80 80),(R u65 Z424 65)⟩,⟨Z1288,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1288,Z1288⟩,⟨(R u40 Z2031 40),(R Z5666 u100 100),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6819,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z637,Z4291,Z7665,Z637⟩,⟨Z1461,(R Z5249 u100 100),Z1461,Z1461⟩,⟨Z2234,Z5855,Z2234,Z2234⟩,⟨Z3324,Z6925,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,Z7120,(R u1 Z38 1)⟩,⟨(R Z916 u84 84),(R Z4925 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u65 Z1698 65),Z5432,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R Z7294 u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1879,(R Z5589 u100 100),Z1879,Z1879⟩,⟨Z2703,Z6735,Z2703,Z2703⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4126 u20 20) u84 84),(R (R Z7473 u80 80) u119 119),(R u76 Z477 76)⟩,⟨Z1338,(R (R Z5153 u20 20) u84 84),Z1338,Z1338⟩,⟨(R u121 Z2115 121),(R Z5694 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6848,Z3018,Z3018⟩⟩,⟨⟨Z684,Z4408,Z7714,Z684⟩,⟨(R Z1497 u125 125),Z5307,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u76 Z2272 76),Z5994,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3375,Z6957,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7157 u119 119),(R u65 Z71 65)⟩,⟨Z1038,Z4961,Z1038,Z1038⟩,⟨Z1746,(R Z5452 u100 100),Z1746,Z1746⟩,⟨(R (R Z2586 u54 54) u58 58),Z6454,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),Z3806,Z7336,(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R (R Z5088 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1923,Z5611,Z1923,Z1923⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6758,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4160 u20 20) u84 84),Z7539,(R u76 Z522 76)⟩,⟨Z1378,(R (R Z5180 u20 20) u84 84),Z1378,Z1378⟩,⟨(R (R Z2162 u46 46) u58 58),Z5729,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6884,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4469 u100 100),(R Z7768 u119 119),(R u7 Z720 7)⟩,⟨Z1556,Z5331,Z1556,Z1556⟩,⟨Z2325,Z6070,Z2325,Z2325⟩,⟨Z3425,(R Z6991 u119 119),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3675,(R Z7214 u119 119),(R (R Z190 u84 84) u100 100)⟩,⟨Z1074,Z4989,Z1074,Z1074⟩,⟨Z1790,Z5506,Z1790,Z1790⟩,⟨Z2626,Z6562,Z2626,Z2626⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3858,(R Z7404 u80 80),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1234 u84 84),(R (R Z5112 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5641,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u64 (R u40 Z2886 40) 64),(R Z6786 u80 80),(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4196,(R Z7596 u119 119),(R u76 Z588 76)⟩,⟨Z1407,Z5213,Z1407,Z1407⟩,⟨Z2207,Z5783,Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6901,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z4579,Z7820,(R (R Z784 u12 12) u48 48)⟩,⟨Z1591,(R Z5354 u100 100),Z1591,Z1591⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6146,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3473,(R Z7033 u119 119),Z3473,Z3473⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40932 ok40932)
