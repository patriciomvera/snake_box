import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s32970 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227927) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 864774695634042904) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732417495893935505438) (lf 8634085142770878251080) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 936849887629803542) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 106507) (lf 3227975) (lf 106507) (lf 106507)) (node (lf 12416491657) (lf 981884780365135900) (lf 12416491657) (lf 12416491657)) (node (lf 13490495683) (lf 630578720528236552) (lf 13490495683) (lf 13490495683)) (node (lf 6778806309) (lf 7453340377673756033056) (lf 6778806309) (lf 6778806309))) (node (node (lf 10403094675) (lf 1026904286984699928) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 114362699792520) (lf 7674728314962298044424) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192090855) (lf 7674737344151785357360) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 828750302635262088) (lf 1026920779927552054) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 15101206673) (lf 6051207677487115059220) (lf 15101206673) (lf 15101206673)) (lf 17181909238))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 6644129827) (lf 8633913979596758794264) (lf 6644129827) (lf 6644129827)) (node (lf 12819292335) (lf 8412724221582542372950) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195735) (lf 8781559988681230073878) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 774698310208405636) (lf 3539301) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102815948431523) (lf 1026926274868150300) (lf 102815948431523) (lf 102815948431523)) (node (lf 56629748359235) (lf 8191029983444245594120) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 7010555471708161441828) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 99516071190661) (lf 109960223064092) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030849709) (lf 8265042163909842763828) (lf 132503030849709) (lf 132503030849709)) (node (lf 15906513093) (lf 6051198665889813790732) (lf 15906513093) (lf 15906513093)) (node (lf 7584211025) (lf 999907981276201030) (lf 7584211025) (lf 7584211025))) (node (node (lf 981886983952621706) (lf 1080966174479351866) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9076626847213796245654) (lf 8855419042361449857082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698602707) (lf 7305631310497920057364) (lf 14698602707) (lf 14698602707)) (lf 140753998954686))) (node (node (node (lf 4630814725) (lf 3178801) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 9150548914451132366872) (lf 11611185315) (lf 11611185315)) (node (lf 106115557105825) (lf 8855464095949909688410) (lf 106115557105825) (lf 106115557105825)) (node (lf 8265145767599913156766) (lf 828755800259641370) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 1008926169741606940) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7896134315035445444742) (lf 828752500516749320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584129097) (lf 936849888703545382) (lf 7584129097) (lf 7584129097))) (node (node (lf 7895918115861830975622) (lf 819749699509993516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 6375989319) (lf 7453178237092054122508) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011597390000) (lf 891820484265033796) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 2214846487) (lf 1035937874518523976) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 8043744292016778559552) (lf 16711688377) (lf 16711688377)) (node (lf 48934106488855) (lf 7305793440084505690132) (lf 48934106488855) (lf 48934106488855)) (lf 3219847))) (node (node (node (lf 1122439) (lf 3473723) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 819749693805658140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6644392003) (lf 8855473108646722584676) (lf 6644392003) (lf 6644392003)) (node (lf 1859683) (lf 7305658338692754096160) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 83572212072472) (lf 5436219409) (lf 5436219409)) (node (lf 130303739076749) (lf 1080990361923141660) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 7010555456314998652936) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071985919098699946) (lf 936849888971980842) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10330573015638421454856) (lf 1026919680147488820) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 169328347856916) (lf 8412616117599299239990) (lf 169328347856916) (lf 169328347856916)) (node (lf 62127843434569) (lf 909828289194442764) (lf 62127843434569) (lf 62127843434569)) (lf 8121147447)) (node (node (lf 12819095703) (lf 1117012563415990362) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844155546) (lf 9150620994035402981440) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769431) (lf 720658409657204758) (lf 66526963769431) (lf 66526963769431)) (lf 3178765)))) (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 1080947480969052184) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405487) (lf 8855464086054305038408) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 7453340372176197894166) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1155211) (lf 3178833) (lf 1155211) (lf 1155211)) (node (lf 96768164659336) (lf 1116992771199516700) (lf 96768164659336) (lf 96768164659336)) (node (lf 15369543875) (lf 7305577260705321746440) (lf 15369543875) (lf 15369543875)) (node (lf 129757741859012) (lf 7453376406470775062560) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 12013723795) (lf 1080947482513244184) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 14698537163) (lf 891787498916200456) (lf 14698537163) (lf 14698537163)) (node (lf 16175194343) (lf 8191264192615101841456) (lf 16175194343) (lf 16175194343))) (node (node (lf 32437673615379) (lf 1080963975187660854) (lf 32437673615379) (lf 32437673615379)) (node (lf 11437512784544503578662) (lf 7896107285733515526202) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132505178546321) (lf 7453160227091591118868) (lf 132505178546321) (lf 132505178546321)) (lf 2105581))) (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 7896107267041817853976) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 8855464093750886432854) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025162959) (lf 6493974574551758274586) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 963880277192015900) (lf 129204361715875) (lf 129204361715875)) (node (lf 47834057990211) (lf 7305604282303086018568) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108016365720846502) (lf 7453367401470543560740) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 810731505810817156) (lf 119855827861532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460909) (lf 8412679166894570913844) (lf 12953460909) (lf 12953460909)) (node (lf 129756332376260) (lf 7453151215494289850380) (lf 129756332376260) (lf 129756332376260)) (node (lf 1657386792661942320) (lf 1071967774337515594) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888236557) (lf 981890281211904064) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 8855446063959214129210) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 7453223277486374420500) (lf 14698569875) (lf 14698569875)) (lf 2105585))) (node (node (node (lf 13221568645) (lf 3375413) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 9150566928849641881624) (lf 12148121765) (lf 12148121765)) (node (lf 141300197630113) (lf 9150639022727563657306) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510223393) (lf 909828290133966874) (lf 6510223393) (lf 6510223393))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 1080983764853276700) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489704943750) (lf 6272640657369000624136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 7453367402570055188518) (lf 1925227) (lf 1925227))) (node (node (lf 1253401) (lf 981879286095626284) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 9150620987438333214772) (lf 12282405043) (lf 12282405043)) (node (lf 14027448523) (lf 7305631306099873546252) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 909835982286176326) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 1117002668079775816) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 8412697187890150195264) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 891794095985967124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3318163))) (node (node (node (lf 1122313) (lf 3277119) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 1026915279751708700) (lf 11745419427) (lf 11745419427)) (node (lf 15235326147) (lf 9150639029324633423974) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 7305676353091263610912) (lf 7181492323) (lf 7181492323))) (node (node (lf 14026940557) (lf 819738704125280280) (lf 14026940557) (lf 14026940557)) (node (lf 8707709976289488486540) (lf 1117024657037197340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973352521) (lf 855785093397463048) (lf 5973352521) (lf 5973352521)) (node (lf 15906726061) (lf 7453376411968333201450) (lf 15906726061) (lf 15906726061))) (node (node (lf 101715094462613) (lf 1080962875676033076) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740197) (lf 8855401025763917086774) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078771728) (lf 7305793435686459179020) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2040055)) (node (node (lf 35736342732825) (lf 1117015861950873696) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107381) (lf 8412679177889687191624) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882073) (lf 828753600967917590) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 8412490000317058220056) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691372703) (lf 9150620998433449492552) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 7453376400973216923670) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3178841) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1008908577555300380) (lf 1400875) (lf 1400875)) (node (lf 15369576645) (lf 8191020976244990836744) (lf 15369576645) (lf 15369576645)) (node (lf 129757741613220) (lf 909815091565248544) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 7748434236364146507923) (lf 94567328481308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 7379535397975390371892) (lf 16040583343) (lf 16040583343)) (node (lf 15772377291) (lf 8191264170624869285896) (lf 15772377291) (lf 15772377291)) (node (lf 16040943847) (lf 104465953390654) (lf 16040943847) (lf 16040943847))) (node (node (lf 85232590957989897477251082) (lf 963872583899070522) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015777091735) (lf 8486403096093294919738) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107619411) (lf 6493947549655459119124) (lf 6107619411) (lf 6107619411)) (lf 17248936159))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8486403077401597247512) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 8855491115348650704982) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 7453205266386399789082) (lf 15101321375) (lf 15101321375))) (node (node (lf 1187975) (lf 3342703) (lf 1187975) (lf 1187975)) (node (lf 8633913991695816810634) (lf 1035937872303685660) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98530627489893313900199942) (lf 6051252706886319079432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 7674755351953225105444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517438318590189256710) (lf 126452897726492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 8634058110177997701172) (lf 132503030833297) (lf 132503030833297)) (node (lf 129756332327052) (lf 7453160222693544607756) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507191877809) (lf 7453376422963449479230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946378253) (lf 1080969472745799744) (lf 1946378253) (lf 1946378253)) (node (lf 136902151184567) (lf 9150611983537613340730) (lf 136902151184567) (lf 136902151184567)) (node (lf 14094467220) (lf 7010528441314304147476) (lf 14094467220) (lf 14094467220)) (lf 17249018081))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 9150593950447406153752) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595480224) (lf 8855464099248444571744) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 7453376403172240179226) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1053965465221333020) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 7453232278088559411208) (lf 4899528773) (lf 4899528773)) (node (lf 131407546245323) (lf 7674755353052736733222) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 18143619768329) (lf 819754097556504628) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550856883) (lf 7379535399074901999670) (lf 12550856883) (lf 12550856883)) (node (lf 13893198023) (lf 6272640659568023879692) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 999907975236354118) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 1026938371845161046) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 8412724209487914467392) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976533143) (lf 8781559987581718446100) (lf 122609976533143) (lf 122609976533143)) (lf 3547567))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 981883680853491740) (lf 15503646887) (lf 15503646887)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 7453277327278972731424) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879587985) (lf 864774700399067160) (lf 11879587985) (lf 11879587985)) (node (lf 3288719399) (lf 7379535393577343860780) (lf 3288719399) (lf 3288719399)) (node (lf 114912455614661) (lf 936849886690279432) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941733) (lf 909820589123387434) (lf 1941733) (lf 1941733))) (node (node (lf 88520954912905) (lf 837769595577647158) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 8855419040162426601526) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948559) (lf 891789697939456012) (lf 16174948559) (lf 16174948559)) (lf 2023655)) (node (node (lf 35736342700049) (lf 1080989263955099748) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058221) (lf 8265123239698251857992) (lf 12685058221) (lf 12685058221)) (node (lf 66526426767385) (lf 7453250300183650320406) (lf 66526426767385) (lf 66526426767385)) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 7084387477402337886232) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 8412697199984778100822) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690001951) (lf 8781541974282720559126) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884532267570048622602) (lf 900825483422728220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1613957) (lf 828744803935240200) (lf 1613957) (lf 1613957)) (node (lf 7986798663) (lf 999887084515426336) (lf 7986798663) (lf 7986798663))) (node (node (lf 83417800140907063963435012) (lf 100064886702108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 8043645206227906461748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027415749) (lf 999873890375893000) (lf 14027415749) (lf 14027415749)) (node (lf 16040911055) (lf 107764488273988) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073901723) (lf 1026922978950807610) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 8265105217603160948794) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761491) (lf 6051252713483388846100) (lf 1761491) (lf 1761491)) (lf 16577716415))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 8265105198911463276568) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 8634085152666482901082) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070927) (lf 7453223280784909303834) (lf 14967070927) (lf 14967070927))) (node (node (lf 1302667) (lf 3391859) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 1008923970718318620) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520195) (lf 7453205256490795139080) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121098343) (lf 7453250308979743342630) (lf 8121098343) (lf 8121098343))) (node (node (lf 118209782161559) (lf 136348502523932) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607889) (lf 8486511179185817124916) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449747535) (lf 6493947545257412608012) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 909831584239665214) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1946329101) (lf 1008916276754251848) (lf 1946329101) (lf 1946329101)) (node (lf 106115288703129) (lf 8043681241621995257920) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106587207) (lf 7453277320681902964756) (lf 48934106587207) (lf 48934106587207)) (lf 17248821441))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 8855473066865280729112) (lf 125905692565637) (lf 125905692565637)) (node (lf 4765294659) (lf 9150621011627589025888) (lf 4765294659) (lf 4765294659)) (node (lf 123709957996704) (lf 8191264180520473935898) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 3288473609) (lf 83571943604235) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 1053967664244621340) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 7305676339897124077576) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 999890383050309670) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 48930482233365) (lf 900818890580885556) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550824083) (lf 7896071254737473241142) (lf 12550824083) (lf 12550824083)) (node (lf 16040714439) (lf 7305676342096147333132) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 999910174259609674) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14966595743) (lf 1008926172627337306) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 8486529200181396406336) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108003719927611542) (lf 6272613643467817746454) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3227913))) (node (node (node (lf 10268844169) (lf 3547567) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 1080962874132037660) (lf 12416589991) (lf 12416589991)) (node (lf 1459205866317692932) (lf 828739306377019400) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15772442819) (lf 909828290536620064) (lf 15772442819) (lf 15772442819))) (node (node (lf 1543675923) (lf 981868290710913048) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 8412616112101741101100) (lf 7449468971) (lf 7449468971)) (node (lf 114362699792580) (lf 7453340364479616499720) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129856929895) (lf 7305766433879904206896) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6789122479188201341064) (lf 981884783385329718) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163571348) (lf 8855446061760190873654) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101206729) (lf 909804096448970764) (lf 15101206729) (lf 15101206729)) (lf 16577781943)) (node (node (lf 87046200935750735069642768) (lf 1080992562489983082) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356211759) (lf 8855419050058031251528) (lf 35738356211759) (lf 35738356211759)) (node (lf 6107521051) (lf 855785094336987158) (lf 6107521051) (lf 6107521051)) (lf 3277077))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 286725) (lf 286725)) (node (lf 123708011454623) (lf 900803493189877784) (lf 123708011454623) (lf 123708011454623)) (node (lf 11732417495893667069982) (lf 8855446071655795523656) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244874) (lf 101165136805910) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 221195) (lf 3293511) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 1008906378532012060) (lf 12416589961) (lf 12416589961)) (node (lf 125907571876035) (lf 5534689829625983565832) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778560549) (lf 855771896036704288) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 1026904287253135384) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 9150566939844758159404) (lf 12819243183) (lf 12819243183)) (node (lf 114362699776136) (lf 882780299661443080) (lf 114362699776136) (lf 114362699776136)) (node (lf 16175194347) (lf 891809489148756016) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 9150620988537844842550) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 6272568606372032331796) (lf 16174948497) (lf 16174948497)) (lf 140754200477880))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 8412580072309605793816) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 8486511197877514797142) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195727) (lf 999881586957287446) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 139275) (lf 3309929) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 1035933474257109020) (lf 129204227498147) (lf 129204227498147)) (node (lf 47834058006599) (lf 5903651732698609958920) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 7453277329477995986980) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10268876933) (lf 109960491499548) (lf 10268876933) (lf 10268876933)) (node (lf 12953460911) (lf 8412616116499787612212) (lf 12953460911) (lf 12953460911)) (node (lf 14027366541) (lf 6272559594774731063308) (lf 14027366541) (lf 14027366541)) (node (lf 7584210993) (lf 936859785516154954) (lf 7584210993) (lf 7584210993))) (node (node (lf 981886983751221386) (lf 1116994971498381370) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076653869361651826838) (lf 9150566947541339553850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134467) (lf 7453205263087864905748) (lf 14430134467) (lf 14430134467)) (lf 140753462083774))) (node (node (node (lf 9463472261) (lf 3211569) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 8265123213309972791320) (lf 12148056227) (lf 12148056227)) (node (lf 106115288670369) (lf 9150612001129799385178) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 7010528444612839030810) (lf 1843297) (lf 1843297))) (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458380) (lf 1026940568519524380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8486430125394151096454) (lf 7305649318299359805448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121000009) (lf 101166210547750) (lf 8121000009) (lf 8121000009))) (node (node (lf 7896026202252887867526) (lf 837764097751072812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187619) (lf 9150611980239078457396) (lf 3557187619) (lf 3557187619)) (node (lf 7449731143) (lf 6272613637970259607564) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 8191246189211708604484) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 1053952273028038728) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 8412679173491640680512) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232641372183) (lf 7453367392674450538516) (lf 52232641372183) (lf 52232641372183)) (lf 3227907))) (node (node (node (lf 1237127) (lf 3162431) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 837764092583575580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13356277955) (lf 9150621013826612281444) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7453232291282698944544) (lf 6913040483) (lf 6913040483))) (node (node (lf 9731940489) (lf 774702708119928856) (lf 9731940489) (lf 9731940489)) (node (lf 6936768500368374268044) (lf 1117019159478976540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286981) (lf 7305703361494888349704) (lf 5973286981) (lf 5973286981)) (node (lf 16175177963) (lf 101166478983210) (lf 16175177963) (lf 16175177963))) (node (node (lf 10330573015638421438472) (lf 1035926879402246196) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1387137825643986964) (lf 9150485880549023481910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 62128917192783) (lf 101164465717260) (lf 62128917192783) (lf 62128917192783)) (lf 7986798679)) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 846779546229620890) (lf 9150666030031676768320) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287348761) (lf 828752501456273430) (lf 53332287348761) (lf 53332287348761)) (lf 3195149)))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 1116976278524887064) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405471) (lf 9150611991234194735176) (lf 106115691405471) (lf 106115691405471)) (node (lf 794715) (lf 855766398478565398) (lf 794715) (lf 794715))) (node (node (lf 1269899) (lf 3342673) (lf 1269899) (lf 1269899)) (node (lf 101166211170440) (lf 864793387331960860) (lf 101166211170440) (lf 101166211170440)) (node (lf 1646789) (lf 7453151213295266594824) (lf 1646789) (lf 1646789)) (node (lf 129757741858980) (lf 7674737335355692335136) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 14161207443) (lf 1116976279532273688) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8043600170231632674868) (lf 16040452267) (lf 16040452267)) (node (lf 15772278987) (lf 8191246156226359771144) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058031) (lf 8781560002974881234992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 50031738740763) (lf 1116992772206690358) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437512784544503578646) (lf 8043681238323460374586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 132506252353681) (lf 675621313871790100) (lf 132506252353681) (lf 132506252353681)) (lf 2105533))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8043681219631762702360) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028272) (lf 9150611998930776129622) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321431) (lf 828750302701420570) (lf 15101321431) (lf 15101321431))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 981894675969933340) (lf 129205167022243) (lf 129205167022243)) (node (lf 56630151012419) (lf 7453178234893030866952) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071983720075411622) (lf 7453376408669798318116) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 119856096296988) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 114362766885004) (lf 5682272791614206427148) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192107217) (lf 114361558040656) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214830107) (lf 1026926277217255488) (lf 2214830107) (lf 2214830107)) (node (lf 101717107974297) (lf 9150593969139103825978) (lf 101717107974297) (lf 101717107974297)) (node (lf 14161584277) (lf 6272640663966070390804) (lf 14161584277) (lf 14161584277)) (lf 2105569))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 8412724187497681911832) (lf 11611185285) (lf 11611185285)) (node (lf 7121298999747529801888) (lf 9150666044325327929434) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 101165405241370) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511147) (lf 1117012562409111580) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 6494001586253917896712) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 7453376409769309945894) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 18143619768341) (lf 1116987274648551468) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 8855491096656953032756) (lf 12550840499) (lf 12550840499)) (node (lf 14027448519) (lf 7453205258689818394636) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 8191264204709729747014) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375596059) (lf 981902375571374166) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 8486484164185122619456) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 7674755343157132083220) (lf 122609976631495) (lf 122609976631495)) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 3309887) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282290339) (lf 1080958476085461020) (lf 12282290339) (lf 12282290339)) (node (lf 13624729795) (lf 9150666050922397696102) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 7453250305681208459296) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715081) (lf 819738704393715736) (lf 10805715081) (lf 10805715081)) (node (lf 8707709974640019669132) (lf 6862999537914772619308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 882806691161735176) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177957) (lf 7674737340853250474026) (lf 16175177957) (lf 16175177957))) (node (node (lf 88520954929289) (lf 1116991672695062580) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973740181) (lf 8265123229802647207990) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298454544) (lf 7453367388276404027404) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130791)) (node (node (lf 53328528777241) (lf 1117015862219309152) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107373) (lf 8486466154184659615816) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769417) (lf 7305658333195195957270) (lf 66526963769417) (lf 66526963769417)) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 8633850929201975492632) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575607) (lf 9150639012831959007304) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034775) (lf 7674737329858134196246) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 1026922976333217820) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495621) (lf 5903633718300100444168) (lf 13490495621) (lf 13490495621)) (node (lf 1892455) (lf 8191264183819008819232) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 98965106622492) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8043618184630142189620) (lf 1450033) (lf 1450033)) (node (lf 129207314800843) (lf 8781559980984648679432) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411994831) (lf 891820490707484740) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85232590957989897410068490) (lf 963872584167505978) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802102669463) (lf 8633977048683239768122) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151171) (lf 828747003763834900) (lf 5839151171) (lf 5839151171)) (lf 17248936127))) (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8633977029991542095896) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 9150666042126304673878) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610245099727) (lf 6272631660065350516762) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 8633913990596238000266) (lf 1053952271081603100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217785703672605851654) (lf 6493974564656153624584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584145509) (lf 909817290588504100) (lf 7584145509) (lf 7584145509))) (node (node (lf 84023517546408279848181766) (lf 128651921014812) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953460881) (lf 8855419039062914973748) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 5903651734897633214476) (lf 1695823) (lf 1695823)) (node (lf 132507057660081) (lf 7674737351848366751806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888187405) (lf 1116998269764829248) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639129) (lf 8855473085556978401338) (lf 12416639129) (lf 12416639129)) (node (lf 14094467220) (lf 7453250299084138692628) (lf 14094467220) (lf 14094467220)) (lf 17249018049))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 8486529178191163850776) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933327044768) (lf 9150612004428334268512) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490593) (lf 7674737332057157451802) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 103915460059277) (lf 1080987063388209180) (lf 103915460059277) (lf 103915460059277)) (node (lf 40136939708425) (lf 747672310840082440) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 909818390100131878) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 48930482233367) (lf 837768495797583924) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 8264979114614571089974) (lf 12282388643) (lf 12282388643)) (node (lf 14966972619) (lf 7305658327697637818380) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 1071965570348023878) (lf 1859795) (lf 1859795))) (node (node (lf 10805829787) (lf 1035945571099918422) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 8486511185782886891584) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951430) (lf 6051225692985136201750) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707))) (node (node (node (lf 9740205143286557491204) (lf 3440961) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 1008905279020367900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235375299) (lf 6051162634893771505672) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 7674638256163890004000) (lf 15772475619) (lf 15772475619))) (node (node (lf 14027071633) (lf 900803497418096664) (lf 14027071633) (lf 14027071633)) (node (lf 4228259887) (lf 8043618180232095678508) (lf 4228259887) (lf 4228259887)) (node (lf 110514274869385) (lf 101164197281800) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 8191264189316566958122) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715631349909) (lf 864791193073483830) (lf 101715631349909) (lf 101715631349909)) (node (lf 101716973625493) (lf 9150566945342316298294) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573321) (lf 8191246158425383026700) (lf 123709085573321) (lf 123709085573321)) (lf 2023639)) (node (node (lf 53330676293657) (lf 1117018060974129252) (lf 53330676293657) (lf 53330676293657)) (node (lf 864795044787683500) (lf 8412697192288196706376) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12691900407449987383320) (lf 765694405930991638) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3244321) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 7379535382582227583000) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 8486484176279750525014) (lf 12819325111) (lf 12819325111)) (node (lf 52232909938767) (lf 7674755344256643710998) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9731940485) (lf 3514795) (lf 9731940485) (lf 9731940485)) (node (lf 90068884532267569981440010) (lf 963875879145439260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15369543813) (lf 7305586267904576503816) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 7453232293481722200100) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182728842672787832836) (lf 102263641554972) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333678096) (lf 8412580087702768582708) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027415693) (lf 1071931485487562760) (lf 14027415693) (lf 14027415693)) (node (lf 16040911023) (lf 909835988728627270) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868947) (lf 1035930177937129530) (lf 120409073868947) (lf 120409073868947)) (node (lf 7010591510958326464662) (lf 8855401027962940342330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794259) (lf 6272613642368306118676) (lf 1794259) (lf 1794259)) (lf 16040845503))) (node (node (node (lf 4630618117) (lf 3391789) (lf 4630618117) (lf 4630618117)) (node (lf 55528894275589) (lf 8412679151501408124952) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197744801) (lf 8855446081551400173658) (lf 141300197744801) (lf 141300197744801)) (node (lf 14967070879) (lf 6272640667264605274138) (lf 14967070879) (lf 14967070879))) (node (node (lf 1433739) (lf 3424627) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 1026938369496236060) (lf 26941055131661) (lf 26941055131661)) (node (lf 127007486189767) (lf 720650713075810312) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584145481) (lf 7453277330577507614758) (lf 7584145481) (lf 7584145481))) (node (node (lf 118209782145171) (lf 136348770959388) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827497320592) (lf 8855446060660679245876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5302214727) (lf 828747003226963980) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 8191264200311683235902) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10477894764999764770828) (lf 1008916277022687304) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416622745) (lf 8265042170506912530496) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 909828289731313684) (lf 48934106587159) (lf 48934106587159)) (lf 3162371))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 9150620972045170425880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570601027) (lf 8855491120846208843872) (lf 5570601027) (lf 5570601027)) (node (lf 140752589668512) (lf 8781559990880253329434) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 5435957257) (lf 94567060045835) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511117) (lf 1080989262411497500) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286983) (lf 7453250292487068925960) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458690218) (lf 7305703380186586021930) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 48929945329673) (lf 963869285364187188) (lf 48929945329673) (lf 48929945329673)) (node (lf 6863008549520194945170) (lf 8043645207327418089526) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16040845519) (lf 7453250294686092181516) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1071967769371279434) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 1026940571136852058) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 8855464081656258527296) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553853078) (lf 828750302432985110) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3260681))) (node (node (node (lf 13490069641) (lf 3195205) (lf 13490069641) (lf 13490069641)) (node (lf 11879637129) (lf 1116991671687872540) (lf 11879637129) (lf 11879637129)) (node (lf 11953940559313576148996) (lf 7305541231908302716936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772442787) (lf 936849888300892192) (lf 15772442787) (lf 15772442787))) (node (node (lf 1812111379) (lf 981868290979348504) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 9150485875051465343020) (lf 4228243495) (lf 4228243495)) (node (lf 936859236700815496) (lf 855758701897170952) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856897103) (lf 7453340386469849055280) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 720660063086346376) (lf 981884783653765174) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 828761849185206420) (lf 8486529194683838267446) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16174948553) (lf 8781559983183671934988) (lf 16174948553) (lf 16174948553)) (lf 16577650871)) (node (node (lf 87046201075363972919820304) (lf 1117024658043895920) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356211743) (lf 9150566955237920948296) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232909840411) (lf 882806692101259286) (lf 52232909840411) (lf 52232909840411)) (lf 3326229))))) (node (node (node (node (node (lf 548869) (lf 3293463) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 1026904284635299864) (lf 106113677861009) (lf 106113677861009)) (node (lf 11732412989545260630046) (lf 9150593976835685220424) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489244826) (lf 999900282413105174) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 352267) (lf 3195211) (lf 352267) (lf 352267)) (node (lf 828759099600830600) (lf 1026920777309929500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 5903624711100845686792) (lf 1614019) (lf 1614019)) (node (lf 1603336999258325028) (lf 7305793446681575456800) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161191059) (lf 1035911486239457304) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8486511174787770613804) (lf 16040468655) (lf 16040468655)) (node (lf 1663051) (lf 7453376393276635529224) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 7674755358550294872112) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 32437673631771) (lf 1053942377423388726) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 9150666024534118629430) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 828744804740546580) (lf 132506252353737) (lf 132506252353737)) (lf 140754200477880))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 8633941001194523066392) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 8855446079352376918102) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321435) (lf 6051252716781923729434) (lf 15101321435) (lf 15101321435))) (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 1080969471201902620) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630151028807) (lf 6493947543058389352456) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 909828290805055524) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147957909) (lf 117656804573212) (lf 12147957909) (lf 12147957909)) (node (lf 16174686383) (lf 8855337974269622157364) (lf 16174686383) (lf 16174686383)) (node (lf 15906513037) (lf 828743704692031500) (lf 15906513037) (lf 15906513037)) (node (lf 62129856716849) (lf 111063023157322) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618172539877081226) (lf 900825487650652224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653868811560468630) (lf 8412724206189379584058) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 720657310145576980) (lf 14430134419) (lf 14430134419)) (lf 135255903944894))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 8412697165899917639704) (lf 15369281699) (lf 15369281699)) (node (lf 141300197695665) (lf 8855473103149164445786) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018337) (lf 7453250302382673575962) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 1351104630041640972) (lf 1035947767908483100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8486466154191170060422) (lf 7453223270889304653832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098313) (lf 7453340380972290916390) (lf 8121098313) (lf 8121098313))) (node (node (lf 7896026205551489900678) (lf 837764098019508268) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187603) (lf 8634112153373526245428) (lf 3557187603) (lf 3557187603)) (node (lf 7449862223) (lf 828750301761896460) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 8781541999571487998020) (lf 974899) (lf 974899))) (node (node (lf 6375612447) (lf 1080973870792310856) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 8855401031261475225664) (lf 16711622809) (lf 16711622809)) (node (lf 103367511432038939215151174) (lf 7453376399873705295892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3252619))) (node (node (node (lf 1368199) (lf 3211583) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 900814488306286620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624713411) (lf 9150639028225121796196) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 747685504979615776) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715085) (lf 810731504870522904) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488486564) (lf 1080992560946429980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 7453277314084833198088) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 7453340383171314171946) (lf 15906726117) (lf 15906726117))) (node (node (lf 88520954929301) (lf 1053941277911760948) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 8043744286519220420662) (lf 169328347742228) (lf 169328347742228)) (node (lf 12396644407632502259728) (lf 7305766414088694906892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986798647)) (node (node (lf 14966841503) (lf 1026943869403299936) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 8043744296414825070664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882121) (lf 7453223278585886048278) (lf 66526426882121) (lf 66526426882121)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 6862963498122637312024) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575611) (lf 8634112164368642523208) (lf 12953575611) (lf 12953575611)) (node (lf 745501) (lf 7305793441184017317910) (lf 745501) (lf 745501))) (node (node (lf 1400971) (lf 3359063) (lf 1400971) (lf 1400971)) (node (lf 101166882275464) (lf 900822184887795740) (lf 101166882275464) (lf 101166882275464)) (node (lf 15369576645) (lf 7674512142180183867400) (lf 15369576645) (lf 15369576645)) (node (lf 125909249589412) (lf 891800693055733792) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 12013756563) (lf 1116976279800709144) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8486322028001467220020) (lf 12819226791) (lf 12819226791)) (node (lf 14698504387) (lf 7674755336560062316552) (lf 14698504387) (lf 14698504387)) (node (lf 16175194319) (lf 891817192172601406) (lf 16175194319) (lf 16175194319))) (node (node (lf 85231410240267290920763402) (lf 900822189115768890) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512780695877238806) (lf 8265042167208377647162) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855446076609906933904) (lf 6051225691885624573972) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1941693))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 8265042148516679974936) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028256) (lf 8855473100950141190230) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025162911) (lf 7010483408616565243930) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81605370723245044590002182) (lf 3285391) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6862972516324592599178) (lf 1008916274136809500) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687883331) (lf 7674539163777948139528) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 7674737337554715590692) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 47832447000599) (lf 123154631229468) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686381) (lf 8412697181293080428596) (lf 16174686381) (lf 16174686381)) (node (lf 129756332376204) (lf 828744804203675660) (lf 129756332376204) (lf 129756332376204)) (node (lf 141303419363537) (lf 122058139484248) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15944730714125) (lf 1026926277485690944) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 8486529196882861523002) (lf 12953526455) (lf 12953526455)) (node (lf 1720516) (lf 7453232284685629177876) (lf 1720516) (lf 1720516)) (lf 2105537))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 8486511163792654336024) (lf 15369347237) (lf 15369347237)) (node (lf 9445602264933595545776) (lf 8486529217773582450784) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738332016672) (lf 7453340374375221149722) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1026943867054456860) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453701) (lf 828753600028393480) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 7674737338654227218470) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13745439023113) (lf 1116987274916986924) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 9150639001836842729524) (lf 12148170915) (lf 12148170915)) (node (lf 14966989007) (lf 7010501415318493364236) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 936857580050448454) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 981902375839809622) (lf 4228112407) (lf 4228112407)) (node (lf 32439015923739) (lf 8855419045659984740416) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 909808494495481876) (lf 118211661586583) (lf 118211661586583)) (lf 3482023))) (node (node (node (lf 9739988966106397196292) (lf 3350935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 1116987273641295900) (lf 15503515811) (lf 15503515811)) (node (lf 14161600707) (lf 5534653800828964536328) (lf 14161600707) (lf 14161600707)) (node (lf 15772459235) (lf 765699903489130528) (lf 15772459235) (lf 15772459235))) (node (node (lf 11879456905) (lf 837753102634795032) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 8043591158634331406380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416009) (lf 891813890416492552) (lf 5436416009) (lf 5436416009)) (node (lf 1974509) (lf 891806190613872682) (lf 1974509) (lf 1974509))) (node (node (lf 101715631349911) (lf 1116991672963498036) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 8412697182392592056374) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078722576) (lf 7453376395475658784780) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16712130775)) (node (node (lf 35736342732817) (lf 1035953267681312868) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953559221) (lf 8855401035659521736776) (lf 12953559221) (lf 12953559221)) (node (lf 53332287234073) (lf 7453232285785140805654) (lf 53332287234073) (lf 53332287234073)) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 8855211858086892765208) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 9150666034429723279432) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034767) (lf 891795195497594902) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90067113590792198824411146) (lf 1080966172666970140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907571875973) (lf 6051207670890045292552) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024039) (lf 8781559994178788212768) (lf 6913024039) (lf 6913024039))) (node (node (lf 15944596496403) (lf 98965375057948) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446957) (lf 8264979113515059462196) (lf 62126769446957) (lf 62126769446957)) (node (lf 129207314768067) (lf 936823495189987336) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 909834889216999492) (lf 16040943823) (lf 16040943823))) (node (node (lf 102815008776339) (lf 981886982677020730) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841239) (lf 8855337977568157040698) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151123) (lf 7010456383720266088468) (lf 5839151123) (lf 5839151123)) (lf 17248805055))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8855337958876459368472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744825) (lf 8412724223781565628506) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070935) (lf 6493992588950267789338) (lf 14967070935) (lf 14967070935))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 8633913991695749628042) (lf 1080973869248479260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 98531217821735768159698950) (lf 828750301493461000) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121016421) (lf 8191264186018032074788) (lf 8121016421) (lf 8121016421))) (node (node (lf 84023517546408279781031942) (lf 128652189450268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174817457) (lf 9150566944242804670516) (lf 16174817457) (lf 16174817457)) (node (lf 5436465223) (lf 6051225687487578062860) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 891817185730150462) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214830101) (lf 963880280480464968) (lf 2214830101) (lf 2214830101)) (node (lf 16711622839) (lf 9150620990736868098106) (lf 16711622839) (lf 16711622839)) (node (lf 1605780) (lf 765693306419363860) (lf 1605780) (lf 1605780)) (lf 17248952545))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 8855464059666025971736) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 8634112177562782056544) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 7674755346455666966554) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125901) (lf 1117015860944044060) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852103) (lf 6494019600652427411464) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 8191264187117543702566) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 48929945346057) (lf 837768496066019380) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 8412553067204515938358) (lf 12282388627) (lf 12282388627)) (node (lf 16040714443) (lf 7453232280287582666764) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 936859779073704010) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 1080981567373705302) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 8855446067257749012544) (lf 105016045559979) (lf 105016045559979)) (node (lf 999917328870719638) (lf 6272586621870053474326) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761))) (node (node (node (lf 9740205143287027277830) (lf 3473729) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 1026919677798285340) (lf 11879637157) (lf 11879637157)) (node (lf 8338874188302428700867) (lf 6272523563778688778248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 8781442900588476366880) (lf 15504007363) (lf 15504007363))) (node (node (lf 14027202705) (lf 900803497686532120) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 8043681230626878980140) (lf 3154468903) (lf 3154468903)) (node (lf 114912455614601) (lf 999900281473581064) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941677) (lf 8781559999676346351658) (lf 1941677) (lf 1941677))) (node (node (lf 101715094446217) (lf 900819990092513334) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 8412724203990356328502) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178595529) (lf 8781541968785162420236) (lf 132505178595529) (lf 132505178595529)) (lf 2023607)) (node (node (lf 53330676293649) (lf 1080990363466727526) (lf 53330676293649) (lf 53330676293649)) (node (lf 1564735) (lf 8486484168583169130568) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 7453277321781414592534) (lf 1794139) (lf 1794139)) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 8043618169236979400728) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 8855419057754612645974) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 909809594007109654) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11611021453) (lf 3391845) (lf 11611021453) (lf 11611021453)) (node (lf 102816082665643) (lf 981890277923356700) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630279) (lf 7453160220494521352200) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 7010528450110397169700) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10268876947) (lf 102263909990428) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 8855301945472603127860) (lf 11879702701) (lf 11879702701)) (node (lf 15906463941) (lf 5534689831825006821388) (lf 15906463941) (lf 15906463941)) (node (lf 8855513644349823500462) (lf 936857586492899398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 837756402512576650) (lf 1053944576446644282) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653869361651925158) (lf 8265123232001670463546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 828750302298767380) (lf 1728707) (lf 1728707)) (lf 140753999085790))) (node (node (node (lf 2483200005) (lf 3440941) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 8486466127796380549144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115557171377) (lf 9150593986731289870426) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967038159) (lf 7453232287984164061210) (lf 14967038159) (lf 14967038159))) (node (node (lf 1695883) (lf 3506547) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 1035945568885194780) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 8191075019440519381000) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121016393) (lf 891813892429758502) (lf 8121016393) (lf 8121016393))) (node (node (lf 118209782210711) (lf 810742500255236140) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 7010456379322219577356) (lf 6375989323) (lf 6375989323)) (node (lf 9445818464107209818288) (lf 8781560010671462629438) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1302559) (lf 1026930675263766600) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 8412616123096857378880) (lf 16711622837) (lf 16711622837)) (node (lf 52232775721031) (lf 101165002588180) (lf 52232775721031) (lf 52232775721031)) (lf 3187075))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8855491081263790243864) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 9150639026026098540640) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 7305649331493499338784) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3288604689) (lf 136348502523915) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 1117018059967332380) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964745) (lf 765686709349597192) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 7453277332776530870314) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48930482233353) (lf 981883683873701940) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 8043681236124437119030) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7305703363693911605260) (lf 1712209) (lf 1712209)) (lf 8121147495)) (node (node (lf 12819095707) (lf 1053962168901124186) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844221098) (lf 9150611986836148224064) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9076798001593970114710) (lf 7305631311597431685142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293449))) (node (node (node (lf 13490135177) (lf 3342661) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 864791188308672540) (lf 12416589989) (lf 12416589989)) (node (lf 11953940559313576148996) (lf 7453115184498247565320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8634112179769926238370) (lf 101165807894560) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812127763) (lf 1008889888475185176) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 8412679162496524402732) (lf 7449468967) (lf 7449468967)) (node (lf 936859236700815496) (lf 7305793433487435923464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110620845065368920025317422) (lf 7453367408067613327408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 828746454143238280) (lf 1008906381418037302) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846776247694688404) (lf 8855464076158700388406) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14027399313) (lf 5682272796012252938260) (lf 14027399313) (lf 14027399313)) (lf 2039929)) (node (node (lf 87046201075363972919787536) (lf 819738698689249304) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 34638576148511) (lf 8412724213885960978504) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245066955) (lf 891813891356016662) (lf 122610245066955) (lf 122610245066955)) (lf 3162391))))) (node (node (node (node (node (lf 286731) (lf 3326231) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 1035911484024258584) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405495) (lf 8486529204579442917448) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489179290) (lf 7305766419586253045782) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 614411) (lf 3440975) (lf 614411) (lf 614411)) (node (lf 101166882275492) (lf 1080963973643681820) (lf 101166882275492) (lf 101166882275492)) (node (lf 15369543875) (lf 828743704423596040) (lf 15369543875) (lf 15369543875)) (node (lf 125909316706469) (lf 7453367399271520305184) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403111059) (lf 1053925885017407512) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 8855446056262632734764) (lf 11745452199) (lf 11745452199)) (node (lf 12175328513094792527882) (lf 7674737322161552801800) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090799) (lf 909823887658270768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50031738724379) (lf 1053942377691824182) (lf 50031738724379) (lf 50031738724379)) (node (lf 65424633159703) (lf 8043645209526441345082) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085524113) (lf 7010438369321756573716) (lf 123709085524113) (lf 123709085524113)) (lf 17181909176))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 9150449835259330035736) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 9150593984532266614870) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 6272613645666841002010) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385041) (lf 3441003) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 1116998268757737500) (lf 102816082649251) (lf 102816082649251)) (node (lf 56630687899719) (lf 828747002958528520) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 7453340379872779288612) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 12147925125) (lf 117657073008668) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607919) (lf 9150485879449511854132) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906414733) (lf 7010429357724455305228) (lf 15906414733) (lf 15906414733)) (node (lf 7583965233) (lf 999910180299456586) (lf 7583965233) (lf 7583965233))) (node (node (lf 18143888236565) (lf 963875882433953856) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719541) (lf 8486511182484352008250) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569923) (lf 6272631656766815633428) (lf 14698569923) (lf 14698569923)) (lf 2105593))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8855419023669752184856) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695649) (lf 9150621008329054142554) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 7453277323980437848090) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 1351106279510409228) (lf 1053962166686400540) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8486466157489772093574) (lf 738665111585325064) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1621361844068057160) (lf 7305793449980110340134) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 7896026205551422750854) (lf 963864887586111532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 7010483400919983849484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811059) (lf 7674755370644922777670) (lf 811059) (lf 811059))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 9150449853405433594008) (lf 8265123235300205346880) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 103367511432038939215151126) (lf 7674737328758622568468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443))) (node (node (node (lf 1630343) (lf 3244351) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 963864884028997660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 828755800662294560) (lf 6778806339) (lf 6778806339))) (node (node (lf 11879456909) (lf 810731505138958360) (lf 11879456909) (lf 11879456909)) (node (lf 8707655931444491223180) (lf 1117021358502264860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 792708307113869320) (lf 4899512329) (lf 4899512329)) (node (lf 1941739) (lf 7453367404769078444074) (lf 1941739) (lf 1941739))) (node (node (lf 84122774184073) (lf 1053941278180196404) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447603) (lf 8486466144289054965814) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396716465226540187664) (lf 7453340366678639755276) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7986667575)) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 8265105225299742343240) (lf 12953559227) (lf 12953559227)) (node (lf 48934106505241) (lf 738672808166719510) (lf 48934106505241) (lf 48934106505241)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 7379472332187444281368) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691372719) (lf 8855473093253559795784) (lf 106115691372719) (lf 106115691372719)) (node (lf 794653) (lf 7453367393773962166294) (lf 794653) (lf 794653))) (node (node (lf 1663115) (lf 3490135) (lf 1663115) (lf 1663115)) (node (lf 101166882259080) (lf 981886979388424220) (lf 101166882259080) (lf 101166882259080)) (node (lf 13490495621) (lf 666607517547266056) (lf 13490495621) (lf 13490495621)) (node (lf 1062975421309026468) (lf 7674755349754201849888) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14161240211) (lf 94567060045852) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8855256909476329340980) (lf 16040452263) (lf 16040452263)) (node (lf 15772246211) (lf 909801897425715208) (lf 15772246211) (lf 15772246211)) (node (lf 16175194287) (lf 909831590682116158) (lf 16175194287) (lf 16175194287))) (node (node (lf 85232590831888008332066826) (lf 900822189384204346) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107957911) (lf 8412616119798322495546) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 6272586620770541846548) (lf 1728595) (lf 1728595)) (lf 17181802684))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 8412616101106624823320) (lf 15235080355) (lf 15235080355)) (node (lf 175926222913568) (lf 9150621006130030886998) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321423) (lf 7305631313796454940698) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187979) (lf 3309935) (lf 1187979) (lf 1187979)) (node (lf 8633859947400709554314) (lf 1026930672914726940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 56630687948871) (lf 693629115311538184) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 891802892078989348) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 84022336846697872777953286) (lf 125353654517788) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 8486484157588052852788) (lf 132504104607917) (lf 132504104607917)) (node (lf 129755929673868) (lf 7305586270103599759372) (lf 129755929673868) (lf 129755929673868)) (node (lf 141303419363505) (lf 7453367415764194721854) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1946378261) (lf 1035933476472012864) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719513) (lf 8855464078357723643962) (lf 106115288719513) (lf 106115288719513)) (node (lf 1720468) (lf 6494019607249497178132) (lf 1720468) (lf 1720468)) (lf 17249018097))) (node (node (node (lf 13221601413) (lf 3473717) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 8855446045267516456984) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545760) (lf 8634103170363527299168) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490641) (lf 7453367395972985421850) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 103915460059301) (lf 1035951066443415580) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 891803991590617126) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48929945346069) (lf 819754097288069172) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 16040730831) (lf 7453223273088327909388) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 8191291226307494019142) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 1008923973335646294) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 9150566950839874437184) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068487) (lf 8191264177221939052564) (lf 135804653068487) (lf 135804653068487)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 900818886352863260) (lf 12282355879) (lf 12282355879)) (node (lf 15235342531) (lf 5682227753418909384712) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 7305703374689027883040) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940553) (lf 837753102903230488) (lf 14026940553) (lf 14026940553)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 5973286921) (lf 909828288926007304) (lf 5973286921) (lf 5973286921)) (node (lf 16175177901) (lf 7674755355251759988778) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715094462601) (lf 837769595309211702) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447589) (lf 8486484158687564480566) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206735) (lf 7674737324360576057356) (lf 15101206735) (lf 15101206735)) (lf 16712130743)) (node (node (lf 53330676293661) (lf 1053967666190827620) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559213) (lf 9150548940839411433544) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769369) (lf 747680007421476886) (lf 66526963769369) (lf 66526963769369)) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 1008911880453030032) (lf 7379508360984463310872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12953575583) (lf 8265123247394833252438) (lf 12953575583) (lf 12953575583)) (node (lf 53332690001999) (lf 8191246163922941165590) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 9887652990688889487364) (lf 3342687) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884478223274941366282) (lf 1116994970222805020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1876165) (lf 6493929528659879837704) (lf 1876165) (lf 1876165)) (node (lf 7449927719) (lf 8781587015776552484896) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004497941) (lf 100064618266652) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8855274923874838855732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8634058124478159274122) (lf 8191291192222633558024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 936856486981271620) (lf 16040943791) (lf 16040943791))) (node (node (lf 120407194820755) (lf 1026922978682372154) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 9150485882748046737466) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586627) (lf 7453178241490100633620) (lf 6107586627) (lf 6107586627)) (lf 16577847519))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 9150485864056349065240) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 8486511200076538052698) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099679) (lf 828752501724708890) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695889) (lf 3359091) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 1117002666804314140) (lf 1417261) (lf 1417261)) (node (lf 118210990497987) (lf 7305631303900850290696) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913040457) (lf 8781559996377811468324) (lf 6913040457) (lf 6913040457))) (node (node (lf 100615582834835) (lf 131950724382748) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686353) (lf 8412724202890844700724) (lf 16174686353) (lf 16174686353)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011731837136) (lf 7674755366246876266558) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2214830093) (lf 981894679258415176) (lf 2214830093) (lf 2214830093)) (node (lf 12953526453) (lf 9150666026733141884986) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 7010555462912068419604) (lf 1761367) (lf 1761367)) (lf 17248952513))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 9150611964845915668504) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 8855473106447699329120) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 909811793030365210) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511141) (lf 1035953265466703900) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416071) (lf 828755799051681800) (lf 5436416071) (lf 5436416071)) (node (lf 129207851638955) (lf 8781559997477323096102) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 18143619751945) (lf 864790093561856052) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824099) (lf 8633913996089433210934) (lf 12550824099) (lf 12550824099)) (node (lf 14966972615) (lf 6494019602851450667020) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8191291228506517274698) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 1117010364392734806) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 9150593972437638709312) (lf 105016045559963) (lf 105016045559963)) (node (lf 1108007568553951382) (lf 7453178242589612261398) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529))) (node (node (node (lf 13490004101) (lf 3522881) (lf 13490004101) (lf 13490004101)) (node (lf 12416508069) (lf 1053941275965161500) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 891813892027105312) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 963853892201398296) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 8265042159511796252716) (lf 4228243499) (lf 4228243499)) (node (lf 114912455598217) (lf 7305766411889671651336) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 909828291610361904) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349897) (lf 963870384875814966) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163571364) (lf 8486511180285328752694) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 132506252353743) (lf 7674755338759085572108) (lf 132506252353743) (lf 132506252353743)) (lf 16577781975)) (node (node (lf 87045020344130017658339344) (lf 1117019160485757030) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356244535) (lf 8634058121173113978952) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087579) (lf 792716003695263766) (lf 6376087579) (lf 6376087579)) (lf 3227925)))) (node (node (node (node (lf 1204363) (lf 3293473) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 8264979098121896673304) (lf 2886000675) (lf 2886000675)) (node (lf 12819325087) (lf 9150566962934502342742) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393488019486) (lf 8191264178321450680342) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 11610988677) (lf 3424613) (lf 11610988677) (lf 11610988677)) (node (lf 129204361732267) (lf 1008911876090232860) (lf 129204361732267) (lf 129204361732267)) (node (lf 47833655337027) (lf 675614716802023432) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 7453250307880231714852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147925139) (lf 105562444922908) (lf 12147925139) (lf 12147925139)) (node (lf 106114751783085) (lf 8043681235024925491252) (lf 106114751783085) (lf 106114751783085)) (node (lf 13624713357) (lf 5682263784414951669772) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 108863999901766) (lf 1974385) (lf 1974385))) (node (node (lf 981871590588432522) (lf 1080966174210916410) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651925142) (lf 8412697184591615311930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 7010483405318030360596) (lf 1728659) (lf 1728659)) (lf 140753999085758))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 8855401009271242670104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171361) (lf 8486529214475047567450) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967038111) (lf 6494019610548032061466) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 1080981565829988380) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044291) (lf 6272631650169745866760) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121098341) (lf 909828290939273254) (lf 8121098341) (lf 8121098341))) (node (node (lf 6715326495144419672198) (lf 819749699241558060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 8486529193584326639668) (lf 3691421747) (lf 3691421747)) (node (lf 7449731147) (lf 7305604284502109274124) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731607728) (lf 7453376426261984362564) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214846491) (lf 1026930675532202056) (lf 2214846491) (lf 2214846491)) (node (lf 12953526425) (lf 8486403099391829803072) (lf 12953526425) (lf 12953526425)) (node (lf 52232775720983) (lf 7453340371076686266388) (lf 52232775720983) (lf 52232775720983)) (lf 3195139))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 9150666008041444212760) (lf 30239724199971) (lf 30239724199971)) (node (lf 6644359235) (lf 9150666047623862812768) (lf 6644359235) (lf 6644359235)) (node (lf 140752589553824) (lf 7453223284083444187168) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 5436088337) (lf 83571943637016) (lf 5436088337) (lf 5436088337)) (node (lf 103915460010125) (lf 1053968763756265500) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899528713) (lf 828759097586614280) (lf 4899528713) (lf 4899528713)) (node (lf 1062978719843958954) (lf 909828291207708714) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10330573015638421454868) (lf 981883684142137396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 169328347856932) (lf 8265042165009354391606) (lf 169328347856932) (lf 169328347856932)) (node (lf 53331750412361) (lf 7453277316283856453644) (lf 53331750412361) (lf 53331750412361)) (lf 8121147479)) (node (node (lf 14966579355) (lf 1080983766665396314) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221082) (lf 8855473088855513284672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287348809) (lf 7453205264187376533526) (lf 53332287348809) (lf 53332287348809)) (lf 3326217))) (node (node (node (lf 7379382255801213173892) (lf 3162439) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 900819985864507420) (lf 11879620745) (lf 11879620745)) (node (lf 1459221259681832964) (lf 7674476113383164837896) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1876069) (lf 7305766425083811184672) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 1008889888743620632) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 8855401020266358947884) (lf 11879702699) (lf 11879702699)) (node (lf 110514207752328) (lf 7453367386077380771848) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503521126143666798638) (lf 7453376415266868084784) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 828750302635278472) (lf 1026920779659116598) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846777897163456660) (lf 9150611981338590085174) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16175079633) (lf 5903633724897170210836) (lf 16175079633) (lf 16175079633)) (lf 206716307161176)) (node (node (lf 106113677910169) (lf 837753097467166744) (lf 106113677910169) (lf 106113677910169)) (node (lf 96111964126363120197550110) (lf 8486511190180933402696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 909828289865531414) (lf 122610245066907) (lf 122610245066907)) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p32970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0417250eb8fde02b2824c03901a24122850c05d214143a607a854b0195439e07a90e58a9a032a871c21b04c1438619180caa1bf0c9406547f9915a1fe286ec3851ffd159e05685670fd1436e0a6806ca1b321fc3ea50d7856e0c5a86ac7d500e9434e044808f0a594346001806ca19f0bd47ff488591a62212866c08d05fe032a198c3310195432e078820ea05b02b481681308a2f023c28b506580ea41940fe50c9870a4032863c29b00120632862c2bb2181430e0738530a18300bc04b50bfa0c620d285ec05909b212ca3e2c0d90a821a6c3e2508380b200cc10e9083053542ee02c8151026142e60c690b78c1a064a2b3c8d11112159a3e2c4df00b21f1285ac2b9062d42ce3f480aca007400c13150a3a14602b245cc8d511721d2a854c059215142c61e583fea15f418c42250ad88c61302855c05900e942a6019806ca14f054406b82f12019429602c803509ce01ba18dc429063515ae323856aa01b016481c8895105a09840048003201940e602c87dd100a40e2851c7ef10d322b443450a181fa071c04283cb070a0634849909fa05e203a84ec8951071426e07f9072a1331fac0565097a10a10ba84ad06503ed424e07e812e852b021414a485d91aa2172848d02f1035423e4568836a11b0a5c845c093211320e444a87e6a10f022407382d920a542164638872a10720e400688950f8d42068178834918f232446347f18fe202b283fc34106c13eb64188fad062d413e10f886fa09e3ffa42dc42b10de216a83ec27507393fb67f6835ea0f70d041af507981ca40a283bc54f019541d607187bc916702cc05c88b2a0e7018c0f08391027d41c60bb843301d60832830c34120c141be14b9019815a4064419506d91a220c2835c15100d941a6213831aa0cf230441450659036418e46087d8a0af017482b506186be08bc1e8505f91ae216a82ec4650a61416e04082bf012d41662bc8214a06720cc81983189f4701147d15057806201b23f1c8d30fc53fee7fd831883171fa441880ad03160a6a82ac0e920a701340505051810a017410f903b209f0a5c413904d91a620ca825c05d207541260df81a90f9302b404a87e911a21f823dec08900860282002c825105a1ef43e487d511060012823c7ed01591f1605687e90fda1ef43e287d5110200160028070a08b23044405043904a40ea820c459207612cc81fc82d112a220a81ec847063140ee10f8262896b11742e184b4a07301b4000812ea06f024c81ac3170fc640ce4698842a06340b4056502f91822002816c80111821fb2423c7c9108d001600284b2a057121c3445029811222ca813c8d10ff91f0602d87c0a04b016c01980d702a201b47fcc0ad1ff21f52811c8ad102140268048824a043071c097501f861a0e8280ec8d11049406e469880c90ff234443f501991a61faa80bc81703f140560fb9013815a3fe440b41a1811606823e0c0fd015a1fa43f587ed0f7a1f043e28817101a20040fc818f0c2604c2808c0ff027d403e40188ad10554036097806d20171ff4804c8d10fa9401e46987f4a00302348004f9b811e3e6a802c7c91059229646a88a4a00720b405687c90fe1400618482b09fff087c1304ffd862e3fee05688411ff323443f448b3809602823e6c7cd11653fde24b8688834b022c0d24ff58af21cda7eac7a90e121e7a42cc77b075e04e41a9839e8fa31f4442c422f9faa216a116c22d045e1d6203cc07902fd3fce09c83a09fe30d047f7c77f06c23fb6462884b91aa212a446c59b1fc91f4e44687d311861dfa7f5c763094e17127f4c34906f13f9e2cd85ae9fcb122c2d64fe382260d827f0c1130b5d3f7e3d787809fbb089c015486f8fa621ba7edc1f308593f66216838b1faf21bc429c8d710a53f4e1e28784909b0fa47e947cb909a10b43e588729fab235c4244fd387763f3a7e8c33f06c13f3e1a5812506f13f36096838a917722ec3a548098b061cf23e7c7cf10113f2e46b888c9f930f7c1f08357055d3f1e7e187589f8b2324426432786720c9c0654fc3804a009c33e4fc186120ab27dfc307055d3ef637884970a511ec63d887809f771b9c28885289f730f7c1f1808d044a0c241574fb7844a0b3c1564fb5881a0f7a2e5c5d10b9604421b6c36d020604a27d9c08f0aa211ac28b4fb1876e0fb41bb4faf9f5e345426b8d089f5f13a426d8d069f5b23444204fab87d60f8a7d4c55703c61744320486391a2218a7d3c7ad1f4b0fbc3c74fa380c203ac0b8807e9f4322b44014f9f87d20d2c1bb42298ee63e3a113c22704521d622eac7770baa019c2a884c29f3b019c2a884c09f37154c28b4f9982e63e5e1b981289f2b03ac0ea816b04193e4e2ad80ca9f2315347c7c1d90c811e1e3d987869f1b03ac0ea816b041d3e2e0588217817e084a108c217016608427c4c7690f093e1e2208f8581e20cea2edc5db0e9e17527c1c6550f1d3e06327878e9eff0764106820f1efb1ee43c74f7b8bae17543bb84f18a96019c278846309853dd62a58f749ef301842a584f5098513de03080ef09ee01fa7bbc54b09ea13027bac4f50b193dce3b085ef0efd3dc618582b09edf08ac156489d91aa22727b6c6f50f1d3dae3ab874f076609c41d04f698ae6161c0654f678ebe17a43bf4f65821e067a7b1c7610efd3d862ce859f00553d7e1a383f7079d3d76115830704e5) (ReplayFast.packedGroup 6 0x21ba849c385043e021402e82f307964472835c2f31d7238f46f68d55010a07241e5805b01fa034c15d8299106620e446988950fd6210c40980ad031a06a40d68e631b5a03ac0b88fa3062e109c10681d91daa43bc2a088259da213d4765480385e612c44408e451be207241c28803104a39ac0a98ef0904b01840718043029201fc07e805d1dbe413c412882d01c22254777880509ea04d477885c11dd120960a4904f104a2344420804300c2038c03f87bd056e0c5c18c84270e4e08442bc8eee90070e143f68803115a20ac1798edf209f017414090e31d3d220617988811bae0e1410f808500ba3ffc41488c1106a0a5c15c8f919c720a047244881843e021402e82f307960a6c41a88331182234c41488431102038406e90dd043e017402180e305e601846ff8e1b1bbe05dc03f84f504c61a6c708488180ba0bcc7ff9103070a22041408ddf1bca10a485a488181c61ef402186f5056e0184140817705ca01fc1f7831904221c9c2bc8e1a8fdb072402e8385212512c602180e300c23ae471e8ded010a0f2c0e4805b0fda02a407080dd1da2398c769904f106a3e444608149110201fc27b84cb09ea3b2476585c108b212c2827c3cb01c60bcc8874f9181fa016c41a88391182225440088130262064c2db85bf0bea3b54407c6511f211fb675c83cb0fda052440750439d3620461408ebe901f010c03080e300fe0bcc3de910f056e20cc4698843062e0c6421384291cc608442bc87271da11fb66f680fd03923ae41e5808501c60bcc3f6910f1072225440990b68fdb37b407e805b03920f2c04282f3031a203c40888c1115a200441b90930536440c10e855f85023a6a0c5d04f20d63b1477d8e4d1dca33e47048f0f20a6157c07e81c701b2087c04182f100ba062c6df90430fda3a02821c0e502e640a415b86f5052e436c79d81d91efe0fbc1064f99838e03643ec88c110361ff630581f880eb036403680351e5e01d42918f3709d63ce20c5c0fd038e036410f808305e2017401890570faa23443dd87fd104a062c006813104c614cc22b84ab0b6e3cc403384c88abf03f40e380d9043e020c178805d1f323a040a8855f034e36fc3f6c7ed20a20a5c34988351066230446987d90fd6210c0368075015a0c6401a84a5222d1fb60a880d9043e0bc402e8089056e0ae4753804d014202c405b80e906e63cdc85c88c10fda02b429a8f31222a13242db81311e721ff427588d121a9132602e90ad09921f5434988d12085445601491139f7a096a856c06d00ea00d426590ad1e5d42e60a8805d0fb2200441480752176098c26584d90b6e1a4c2638f308ad343bc29b86470fd2234440b888903fa0c542b4455f82a203f40e3808300ba063c407880d1182234c3ec880110521fac40c806d00ea42ec13180ad03f200d425186930abe44527cccf9920a7055479c4f9981fa071c06c821f01060bc402e905320a20a5c34988351066230446987d910021fac82b90a900da01d409880ad1b7e3a9c01684cb094614cc7cc8f310032009c261505381ca022415b82b920a63a9a858c083222541ae82790b11d763ae46688e3d1bda02141e581c901fa41ac85c510f810a022414d8299043a0adc8298e9aa1b720d441988c111a620043f59119026141ae06c805907960214179880f1022230445687d9106e0a6c14c8003056e436c8358e62a1b7016483c90db1b59434688281c901b201641e582f321261ff446887d500b2021481c88951072434414d510582aa3b4a851d0a3026a2014433c8670809428e30d90a3080942c6827805d05f642c488183851bae37d464e8df1010607241e5821f053620d441988c111a61f6441487eb10ca098c34991051c3e443c6ef911b88521002887c0d9039203940ec910f084e08340a4817320ae3622887c2fb0801441606c80ad21de150470d8e1109e2383c01a807109ca3872858c2fb00ba42c46558e471c8a375c06c8085043e07348538fff201a38c4414814d1182365c41a9079056e0a5a858c2fb00ba020c88f81c905f6443c76e504fa162413c8828ebb1d72334471e8d5505e602141e580d905760a6441c88950fce4302882c385220a375a827d0b1209e42c404181c922363aec75c8d5505e60f2c15d8299224f20cc46988650809446e0e4808300ba0bec88d8ce51dba37d46af83cb043e03f4067802f053620d441988c111a61f0c40088290fd6003409a8267015a449622b84ab0b6e1a4c29991239dfe448603384c8a2370bec02e80832236447e1e5821f223b0a6c41a88c110523ffa88dc2fb0392443e8878df0a233186c05650b19d8a3bec7268ee519f2359c1788083043e036401782bb21620a5a88bc561222b3cbc79884f11e6d413e71e8e471a82391402e82fb01020aec827511383264446847829aa21f336c06c910da01a442e0aa8ef0a2131c0c883c7a90f45423e8478810a20b020c17d83851bea32746f88d3101b20f2c10f802f05760a6c858c83910d722543f3809690cf2254435445385f601740e490b11ffe20a446088668897114c3c5844aa2073afc880c3851bfd43fe2bd85289017234440550fd9182234c4118829108608fc13190fb8d660c6287cc0f9029604ba87bc1d5019543d625e85d8a033406414d4f71811a3dc227bc04909ed43ce15f80d31ff943c602e8262a1df038429b80aca1db)) (q (ReplayFast.packedGroup 6 0x214179808902ae415c3ea87d911a223043f4883110362114056829703fa0c6c15b82b90ac638e482a8e548b9b087c02e808505e6018c0e483cb053620d441988c111a61f6441487eb10ca458c8b080ff027e050c0f185cd01b202b481d869322ca10a474990ef0a823a3c74484f11d223a1c8b3c03509ca01c28b2c1c905e610022e6c1e303920bcc65c8d1101ba43bc0568d0d0a8234142e685230b59458e1798085043e0f2c14d883311a61fac41a88c110521f643e181c900ba03ec87681a71972036401880ad2076003403885330d26115c25084cb09863a228b0c2f3010a087c1e5829b1066234c43281c922bf446c6d1515d85e6018c6688e3d1cc603640e483cb0852456c6d680ff027e02cc8ae88d31066443a8aec8650801456e0ab81a7101a07da506c08505e6098c0c58a0d043e45540a4816d02ca4564460883505360f2c72451598fb233bc6dd915781b2415a8aac1d500c604fc00981d52299454e2928f82a2a3111c3c786f1076e096a8a7c21f00ba021441a88331182234c3e187d910521fac0068071207602b425084cb0d2614cc2618e50a29b039404480a1041a3df437a83ef05c944d607280890142083c86e820c9f4b1ee47d24a0d84c6062c6688e3d141a44ce0b68ebe941b07540728063027e28340ea9118941b004c06c80e5141a08747be8e9aa1af056c7694f7d81ca0224050820f041a1bd416f8f7c941b004c1e5808505e6022414d883311a6028442190d684c7062c1318e471d763b7404181c907960bec10f829b107222544098a0d1abe438c8798e7101a206a489a82bd1d460a0477b50f380c607540b5813ea1c7020c07b80ff031a06b46dc4a0d9dba0bec041821f07960a6c41988d30fd620d4460882903923e347388ef70086038c02e806302de01fc81d869b1dfe13d478280df015a14dc78481e30ba20512131c18b05e6438c5068e45010607248998e6b01ba10a41318d5b035245348798edea29b00b40238e9f057e40da879c16f1ab63914041805d00c6453407f813f0166078c03f82811de63a7c8a390f2a29b356c6d980371cd639140d480dd010640dc15f914b85023a7a131ce6b085239140e482f31dbe05bc140826301fe1ef28a4c6451de1451e29b85411dde13d477447bd8086038c3de812907e2451637a82e484c7010c031816f05023a7c10d80e300fe39ac06e8e45010636cc07d803d04c60adc3de5143821616ba899c1c901060bcc03180eb03aa05ac09f801301ee03fc03f8f8d1ab63b7c6d9803701a603ac1408e9f04360afc88c826380ba0c5c7fe884511821f0c4118829001a08fc13184ab0d063ba42798ee6a2631db43c050fd80ba20d487e8832941b0bcc042821f141a44c48998d411c620aec8a0c2971066234c421912aa267087c17991331ac239e489fc0d3057606a489a512da25a44f615d8d60a27703dc07f90ed227344e40d481a71a5144e66a581ad1b4544ce10f913305760ae489bc2811a9d44ce0b782f3010a0f2c14d883311a6210c41a88c1104644ac6a580d3226a06b489980451b4544d604283cb053620e444a87e721da0004049512b85e644aa899cd4b035a368c07f812906ba0dcc72f8039047944c6898911f9c92087c04282f3050238e415c911f052d44c610f808505e60f2c14d80e3043e1ef415b911f225944be73c81a71b7544b641988d310860bcc73c912b81ba10a418b511f9066234c4218835118220a402180e300ba0bcc031816f00fe098c88f80e101ba3a3c894c4f50d363a2288fc2f3062e0c64214869b0e4e3a2427a8e8e941b087c04282f300c603ac0ea816b027e03dc08480ff07ca3e345068d4101a6447615d82971066234c42183172233109c1064a0d82d6087c04282f3079643b414d88331f2a234c4218a0d1ac206b46dd4a0d884e0a0421f83b705c62834575c2bb0572353a506c317141a2bac06981171a5144461408e3905721a6c82850ed810a07241e5911103193e360758f951f1a1ef43dc83ef0dea43b422650e385e63ae471e83cb21c6398c88bc42901ba0f2c17991171d7d431e3238ed4901b021440e8819115a234c41b880d218d445e04282811d36087415c8fad0535438e042806303aa05ac09f80ff1b5a438c6aa80d3057600dc0d6908ba1160a62871c0eb1f2a3e343de90dd8f7221be1f78f6c8317062c4378ec51df63b947048f0f1c9a424c400ce8101fa071c04190b901ba20040a98f38a1730ae41408ea69003087c178805d00c20a5c828883510661a4c46088d310021fac4218131015a0c642db84af0a663cc426384f50e4e3cda849c0832172359c84990d59d4e0a04787509385e2020c10f82bb052e20cc4698843106a230441180d30072424c82850b981d60bc403080431e1e0a040bb90b51d4e01fc07082b91e6e414427a90b78d363cc285ac04301d6087c1788061050205dc753807f0572414434d82971e6220cc27a88d31e6e210c393831890df21bc7238ebb1dba37d4856c08303920f2c17d821f070a449c14d486f85e6200c835886f1c8a37c46ad8083070a20b4435ce9f05023b7a416c0d300ba086c15f803904c221ac416486f85e6021410f886f1bae34c41e5829b106a20cc46088d3104620a44218dff0576034c10f805d0502379401c903b21270c64359823e90df0e1410f808500ba0bcc8498d410576) (ReplayFast.packedGroup 6 0x164036407380b201ca037c05900dd0636041818c84c3017413040978102025a14bc085052d063e041818e8327020c0c944b380be12ca049c0810125141e04385068323020c0c8426780ba099a132c05d04c904d602d81348263016c098413380b604ca097c05b025d025604080948133020404c429b810a0a6a14cc0850531227e46488ba90af232442b489b9192227a41dc8d51075205646a88148f8723043e148239182208a3fbc8c10fed21e646890b28f7723443dd487790f221da428c87910a1226644d8898911f226c44748a9916a22a23e3c8d70f8d21b643688b0912f21b444b488b90da222a43ec86d10f9225644a88ae914722544514893915a224a40ec8ad10391efe46987be90f7234c43d482191a620823a5c8bf0e95221e45e874a8f8f22dc3a54547910e151a006c7c700191f0e3e1800c8f7f1efc00647bb8f760032845c0d700b2422a85ac3cb03920bdc1ff509b80b206fc06c81570062069c845509580ba433a810c0fd00b64082846c37300a205cc0945071837e44d281dc1d720e13f3e3b687849f830fa47e74fbf811a3efa7dbc08d1f810db6028836c9f5b02347db4f7780ce3dda7bac0ef1ee909ce0328272856b023415a42ad811a0ab2157c08d055d0ac604682b09edf02347b742b3811a0aca261c067098504fe031813e828b018c0a2414780c6051a03fc06100fd028604480a08287018c0a1414180c605027b2c08b1ec9067e045819e833b022c0ce41a38116068a262c0670989131e03384c68983019c2604f9d82d2426a7aec46b1f3920e60328f5c9067010c0b8914c904b14943c748198f561e3a2e5c7230e4e3b5c768818b862241da08ac0610a66032c1888ed70a72150c41240ad831604547628efb1c9a3b941788083043e206474080dd015a359c15d81a9052e20e444a87e7012600bc01c90d519f102b677d88191d0239340df8ee50106172c67c8a0d1b7e02b40b48f0e8fd73eb414b40ad81fe0374031813f03c63cec05682b711651f660ae8f38815b087c178805d052e414441a88330d26230446987d90fd602b487785411e6e3cc42788f2f22ce3ce2506c0dd01f6055c0d380311419172e2e5816f1e1d172e02180e31df6206474080dd1c9a06fc772821f01060bc402e806300fe423440c90950086018c071807f027e05140848e811dca3bec8208e4d01ba06fc10f808305e2017414b90511066234c3f5903b1e76172c85b50958086018c071807f1df63a0406e8e4d037e3b9410f808305e2017407f813f211b078c79d903b0fd6234c4198297208342e4787503b815a43bc2a08f3709ea3cc240ccee5043e39340418efb05e21fa46df88191ace034c15d8037035a423240cd15502da3c3a18dc15b1e71098e13184cb05e2017405480e11e6e13dc27a8f2f1e621a6c8204263a16a3c3a08ac18b00c6098c18d81151c8e339475d8edd1abe020c0e4805905f60f2c10f80cf053620cc41c88d3112a1fac40c8813015a438c77b8fff1ce206a489a81911b7205a409f81e322d23c227ffc06303aa05b409f411585e604547ff8e3d1a82391471880810576087c8a04fff83923ffc02e903b19b6356c73580d9005e10a40d4916121174254036503b81060bcc03183cb043e458c88d913b053620d441988391182234c44a87d910861f9c81d912d21160364041913f218a352c0ae8d78a27f0174854806d005a00bc09483731a9d422e6d18d29057644aa81dc2f3197244fc63e4fff81060bcc75c8cd11cc635541e580d9035200bc15d908a822b04547228d5b1d72336c3f48db31ffe40460ad8ef09fff06b4414c0d9006203ec50641158fd207541798063010a40446cb8e3d19563504018805d043e036415d8297106a20cc41c88c111a622543ec882910861f9c8ab8fff062e024c0a4811507f604fc013914ea02302143f481d505e6018c0e483cb2022087c14d8835118240ec09f814902da456281dc2f3010a0f2c10f829b1066234c3f58835118220a43ec87c300ba072401380f721da45bc06c80ad207614cc3499171035a00c400680710956132c2618d6ca2e31a4c2998d29005e003403884ab0996130c6e2516f991606b463e5011810a35546d682bb01f606b414c908f03191fa60ea806302ca404218dc18b0636391c75d8edd010607241e582fb043e0a6c41c889510263bdc82b8e71226a36e40b491351b7203fc03187e9027d45a630a81f902ba3c1a89ac08301f6069c0c6505780c607540b6813f0fdf004c89a431b84c6062c18d8e451d72336c04181c900ba45a4735842920ae36cc3f7916d82d23b7a832c64b09d641928b5c67900551fbe07f8063027e1fbc8b0c15d1de11fbe0f18ef3085203643f7914903f91fbe06c82f31036207446088ad0fb21fbc03690ef006a458282bc0d902ae069c84a9056a2d345548b2c16d1dbd4586777915f8a463b9a8aec03120ab0364506d057107f1f5c3fac8d30fea046a2e6c8b5107d0c6e131818b141a173482a911b195638c418d8d9702d2392288dc21f010a0bcc03181c90796458c14d883311a621948ae8169223639e28aec3cb03920bcc8af505585e6334471e8e6301b207241e5842922b636b40b48ebe8b9b018c8ae85cd195638c418d8d9701fe04fc72480ff0fd120c60ae8e568fd3012c09488b306e60dc48a2431b8852070c06c821f00ba))) (q (q (ReplayFast.packedGroup 6 0x38c06e81bf00fe02b46d681151d7d204604282b9043a1faa08ac0e301120bbc04282811f3a3a6c6f682b9043a016c14b904d1086426418c81150e4e07947688ed509ea150476540ad81ba02b475f44698c3604c2056c2ef05023a6c15c821d007a0a5c41a904d1046210c11f83190d0602b21d1c0750746355406982bb08d23a6c8208dad035a00dc04987e520c6204466890d700d941068208ebe815b1c9c05650419aaa11a474d80d30576075c17784331f3a05cc1408ded19a200bc10680b501e63b448208381220a402a820c425079213b414c90bf00e111a606982bb05de0e3e01c821d052e42743f3838e88cf11a4233875894270b8482086e714260c5451250418dda1b9c52e5039a072408484e8fa1052e1f6c001806ca01701b4805902087470e8c75f50259d92148c76847c98f4e3e221d1c3a319a2036403a81d70f9240946d6903782e62192812ce9b009a10cc07281d701f600c47fc814902da01b46f68ed30faa071c81381310142084c2df82e105be3b54329878e9ff310cc77dc0e511a3075c106486ba0e6051408483e3084a0c44420c7ab0ee618ac3ce483390a621223e4c0d905de00cc15c821d052e20d4831806d0292219486b8dac874701d40eb88331b5a0e8c75f45cb8b4e1822258c82310690e8e03080e50112075c177817705023a6c15c821d007a172c14b8835209a208c421823f06321a0c07080ad9d9213dc7684075815a12c403a8e471dba3bec10f82f707270f2c132c3811101098e0d6900280eb01d4258826504c63b9476f8d5b1cd610a472281a903920e4c66d802f22c2422a1c9cd5b1cd610a472281a922960bc40698039057e2342132c0ad0962098c72280751ab60e8c77283811082336c1328ede86db3fe48ab4265805e034c13288270fc60e4c74f836d01290e4e01780d3104e1f8c15f838f8362024a132c38f072605b401781d501a6072404182f100ba0e0413082650432086c74f836d10d636cc07f837300a205042cc87590f9205b40ea81410b32409415b825b0d0e16b2812c693005e034c04987e50fce418c4238071063212942b085ad1dd213c4777486b805e034c4358f918fae3df63f1809490d74044036436d835a0db46d9484190d6034c178821b057e098480e8841062e109c7ca43a39dca0e6c6f88381010607241d18cdb01a60bc4886482d8fca0252415c5b7098d200e02e8261105640147d087dd0fe204d429985b700e2003426584a308ae130477443a385e20a044168e9e86db03fc84642638962087c1788075015a0e041318d4105760a5c41a90672129098e10f82f107460a6c14b83cb0576359a03ac4b1015a0e0403a8f9083870544810407584c612c4056838100ea39147728cdb038639ac21488b5213637c46d9916d22c20e0445a8df11dca0364178880304c2000c10d806d1d3e1f741b68847056e44aa401c381116a37c477280d9200a40743ee8841215244ac74f82b706d9070e06c82f10386459417880d9038607541c0880304363a7c433c04d1ef9200e0ea88651b660bc413090050fba4044401486580964532401c0d900da00b48a641c39dca07241c0910d1be101d62588263015a0e0440181c319f23a0484a90050fba1f6403a44038536413443241c3843e0bc41c09095104e20ac826886905360f2c71884290386100a1b6c0ff009a22cc1b6812902820dcc3bd839c9007087c1788381100633e484a8827200a41343ee8297056e41e46df831b22ad200e1c0821f05e242544139005209a1f7414d829707960adc65590791b2e455c400c15b1cad098e25880ad07023e4413184b1015a0e0440088031cd63b9476f8e45037e10a443348039006447c726500381f622fa401c21f05e24254413904d05360a5c1e59040900312c413180ad10060e6c7048ee510023932131c4b1015a0e041318f919df6391c76e8f8d85ee0f2c10f888185360e8e41a906704c10e6e1cd87510745098e02180e309620174056838105e2098c7228ee50106072440181d502d601fc2658f8d1102109c76f8215209e190c417900511161fc48a38ef30ca23bbc393856c9f1b132c17880a901c23bbc27b84f51dce3ba422c869b04ca234e81f84b291033b7c0e4886785e2413c41588690805098e25882f1015a0e0410f886702d64254413904d05360a5c15c826307963e42131c04301c601fc042826290cf12c444090931c9912c605683811c7a3b1475c8ebb07960bdc2588d550576034c14c8837213a21a43f390b5084e10a47318867115e3342433cf9520d512c671e8ec503923ae417b83cb1d7602b41c080890962334406c90d11bda018c4338e6308520ffc80188651b5a413402580ff05360a6410c821d056e00ac74d910f01d2234c1b98ebe90cf38f48688ded226638f48688ded03aa07241e580e505ee08348878427106e21a41ff481390ce204a258ce3d1d8a3ae475d84b1222e3e34731407580b201d22b4c0e10ad107460e890a2a00706fc8ad48d7839e436a3e0c1cb0f81235602c90648fd70bbc3f548d3802e4452468c081206d232602e90028f8b0214841405f85e21f12002c05f000923060e090248bab17542eb48bf85ee43b22b5c5370ad512d629e84b4917b070487c48bb80ce43a245bc1c1217522d60e090a6916314d485e48af81024302456c2f520a101c602c807080db) (ReplayFast.packedGroup 6 0xadc07d91570062071c05087d50f7621e400b804f204e40742998ea90262412c22c85b70d264484755486783ae219c7fc4dc381b2455c03680351b853fe67fc8ea5222b036417782b92111221e0eb9118905310ec15c88291b511fae3e388488877036410f82ef21120a5c6d4883520c6455a173cdcb1d6203ec820403b815a0bbc03a803b08760b9c6a58cb90576034c44342e782920b9c07080d318fa35dc27b8d6b1ac2087c177828115d6353c14b8041106a208c1c7c683047d0b9e0a4821f00ba0bbc042911518fa0aec45682970fd640cc41a904d213a109c83387e704c20b9c1c0838f0fd233bc6628c9d06e6071c1e390990df6344c3c987690f0144560a480eb20764454023807f22663c8c27a913d226b42e44565133a27a087c3939032a22b0bbc5758d61071e3a92469d0b300fd21ae6bb904f1d6110ee01d8149015a0bbc21d8cb901c6010c03f84cb10d602a40708e8f09ee13d47438e8908b21a6c469904a90d7052473c80e3043e0a0472f82b9115a40cc88a87271d1d10ee01d807510d610ec677912d81ca075c0a4911988660832421c3110f3910ee07080e500ea075c0a4804300fe210c871843b223144a634d8f48a1731a6c78d486b80ea075c01d8149015a42e44328c8b2252331467790e301ca075c0a48433042a44ac64e839110d544ae0a78d0ea253087c17782b9007a43b687e8296a173039403a81d7011202b403090ed050242dc85c443b8af2149410a843b0f1d44661408f22a22f36ec6ff814f1e4942e610f90b9206543b60eb903b21da0ae475250ed81ca052410f80850b9744643f5403b80ea00ec06985cb1a9631f4069903b1ac1172e01d80e1014a033405685cb19723a3c876821f05de021415c88ad052e20d473c902f00ba44540ba816f1b46377c74880fb007a04c43e185b70b82115c7bb8e88a22b010c894807e8b97038488a8d0d0b960adc83c90c08b9701d40569115222e038468680a5019a087c17788ad052e1a4c41a902f0b9633ba88fc6ff1a25284e8a982128b97075c2199037191603ec509816d193a343c09885b70b7e17046888d050a9a203c2e591209427438c5098f830429445e0eb821f00ba331415c88ad222e322c81b8ceea22f0bbc66282b9052e20d4817869301c23434052808501f600f467787c308ae445c0b68c9d026216dc2568d052237152c89051178866075c066820ca22b42dc03a80e1015a22b4421828121c63c8c29291138f1e1a5c874c7931e51223e3b9879c908740ec143403b815a0bbc03a88430076352c65c82bb110f0e3c876403b843e01741778085110e31f415d88ad052e1a4c41a909d205e419c3f3826107020b9c3f48c9d038e03f409887f10b6e12bc2998d052242115c231800d007633fa173cc7d22de0b9c645488783ae221c447828102e2444a447c17101d6087c88c888ea167087c575903305de0a5c45690b3209e43f439380411aee13dc6b54887a1d20a046b082bb043e0bbc443511381d6075c10f8085041a4436213913d0fd543e61888559019543a610f8aeb206640ec10f888f05de0c54443c297213a1f9c443488f810a20443f582bb1a9d221e6dd8d61110e0b9e01b809285c70b9c3c682e2908702b403a8843111e32e487c90e90f7943e60ba8e788f7b038c025807f0f7a04147f2488f843e02140eb80e520f20adc3f58427041a05c40b98cee908702b4421888f197143be2bd8740a0670bbc8198296911f368c4479074a1db43a472f488f911e4514874c2811cf1410610f82ef05724102447c21f05de0adc16f82971cbe00f487e4843815a01d4447884319dd438e02680e521b70b7c05048439916039442182b70572435e662804d0141434629b85392189433e8608d0c9df71b9c3c74843886603ec10f805d05de02144568297106a413484e902f10860c6477d816d193a343c0e381310fe216fc37d90c59a221e6c689488fa16e223a860c5230b6920964128e1aa17b42548079020a1770c4406550b7856e41d2447c075015a087c17788ad052e41344218319111e42dc03080e503ae022485cc7270e463c8c0c58f28a16f0bbc82688430632010c072828102ee01fc83280fb0fee42ce393869b1d6213d475547f7906a1fdc01e811aa0cb1c9c34d8dcb09ea3712447d03b110f06bc6dd43a3911e221a110c3c9084e1092056c3a31cc6037403a80ad19a208846aa82bb035200bc04987e51d7e418c832806d1b5a05447ce8dec8443088475f50a7a0c642aa18bc2ef010a0c5c3f588450006428e831806ca04b06fc0d380312115088606e82ef07ea41946d6804b1f3a37b40a88ed30442409481cc4ef2155409615b815101ba06fc3ef888b014203a476884eb0c96235418a856c844305440df903904421f5403690ab006a13ac812422181fa409c83688b705320a5c3b385bb079a08841c4874b8fa21d2a7ccc0fd02a206fc3ea880b1f32063a849c04b0252028401280e92225423603687d50fb6202c40e87fd031d10d621a87a7078d422610e803321070a5c835d0bf00d9419606e81a702ae03ec821c031107f20fc03640ad8746398c06e82ef00ea02b46aa82bb0352413c82150518dd20ba2827c039043a157e0499089052d02b673180ad1d7e05240b781751bda36b407e81a70abe0bbc15c821d208300f414b8835022b1fdc08d40ad8086)) (q (ReplayFast.packedGroup 6 0x43443f88879213a205c14d822103f9424e06e81bf043e0174177808521a21fc484e8297056e0ae4662906586e6424a3dec075015a00ec173804b01ba06fc10f805d05de02143de90bb0292343c8418f9d193a03f40259119043e0bbc4568297206620d437d902f1a2604c42df9064a19f02240429069210542ee03a80ad00760b9c7ce87bd193a42ec862c1531a1d42ee03a80ad00760b9c3de881f086a0a22841c7f1213a44ca834c5330a6e14d429c8d111a0a344c7abc1e500ce42ea3dec17505021ef27a5c5371c36054c7aa4597857240ca173c1bf043e0bbc17381491e96038c0748c8b1a1a069c07d914d0b2d3d2e1738149037e087c02e8f4b1eae433a30bc6170c2a04c484f818ea08306fc41a8837209a40bc811881d2132063c0fc85330bea18543218d1103ca1e6c3208d130b6e150c0988d050ba232727abc0dd05de02147ab82970ad234443cd8d130e4b14e439287f1112a1bfa7abd04d21a242627a5c1490112087c177804302de44cc03080dd037e01741778085106a20dc826902f20ce408c40e9099209614cc3498f572106069c07d81f9031e190c2fa861520823d2c0f282811d693d2e349806101960c4483481311e9616dc3208f58a0d31a5c7104f4b826216dc2e0864120d23d2a841cdcd1b1203f409885b70b823714834c4f5098d3d5e0df874b034e03ec0fc818f0bea185483481e51eae192c7ac50698c8614cc065831120d214e43258f5aa0d3386c7ab81310b6e19023a5c5331b9614dc29c8dcf1ba2079485d42e7837e087c17782e701c603a46458d0d034e03ec84783c90e96165e05980b501ba06fc02e82ef010a207c212842703ee205c2cb88790e4a14dc86250658f36344240fc381072242f464e4597816602d4177881f102e0f36423906922b50b9e10f82ef05ce0f3414b82b90b2e4192421c8430849165e1408596879b0f34832cc8b0e97056468743cd87ea010c03f8281079a165e6d481591d650f36177883520ce412c10f82610eca20dc811882301ba06fc02e80850572204481981e920ca03ec0a59071007a063c1e6823f0f860e2c33185970e950b9e10f82ef05ce0a5c15c82b720ea435a3fbc6df0cda19ec12d42e781ba06fc02e82ef010a20d441b904d20ce408c40e909920960b9c3fb8c8b034e03ec0fc818f0c2a34443cd86971a251fde177883520ce412c021807f050213d43fb869b1d551fde177883520ce412c06e821f057240cc83281a701f61fda173c2ef00ba037404281bf209a426417390d11a190b9e10f82ef106a419c82580dd037e0174042804300fe0a04173903305723ac434b85691d6e1e6c75a42e785de20d4833904b00ba037404281bf209a426441b881d20ca069c0fc856305cd172e2319120862f05cc106403b815a087c177803b01b20c5c2e591631a95172e18b803b015a01d42e580b501e6036410f82ef210645546b0916385760a5c84e87e7115d45568b381d701b20bbc2198f9d22b61f848b19154a2cf087c177916d1ac20aec8b3906d052d45b60eb82ef0866456c8b391699a52056c6bc51678fc203648b1c2bb115d420e06c821f05de458c841516580da00bc6b0516383ae0364177843322b61f5403690ab005e35dc2758d78a2b7087c80e906d223b098414d8381079210922e5c31700760364056821f05de01d42e5911d029205cc841cd61057600bc84151559a62452e0aa8d78a23b087c0eb911d229544362778d78a14f036410f82ef115a0a5c81988350d76429a2e5c317007602b4886814922aa172a8acc5d1224145560a480d9043e0174177808502da3fe415d8d291a6235e407d803122ae071c3ea8879204e40743dd85330262412c22b85b70b82454e34991211ad93fe610f82ef115a0a5c349883520c63fe2886c03b062e44328a5c8871ac1447606c82ef010a4472886c07503ae02b4443820d01b2087c042910c8b97087c1778d611b760aec8ab90bf052d0c5e18b8e79062e01d401d85cb0c36368c7ce91479bbe0554748461b82b63a422e5c317007602b403a914b1cf2445472f804d01b2087c02e82ef010a3e746ef81c701fa3a4430d82b7014203a474784eb0b9642ac3ea906d228e0a6a8a7c5231d0d172e07e81c709d642ac3ea9027101621e409885cb031d186e10f805d010a22b414b8693106a4134831902f213242ac0988533099613742db84c71d11172e30d85390b9545361e4908f831a423c14d443586e6424c17082df086a1e3a8a5c3170076445472f804d01b202b410f805d05de021403a8da301f6455c01887d50fae41b4803829705360adc08d9147830a028443c80e9225b3a3c29c85370b973a543cd8e92862f00ec06c80ad043e021403a81d701ca0c5c0a4912d228a41e415b85caa28b36ec0ad8f24a283089c12d4dc39b8644f60a6815b1c39370e6c481551b99219e2ac843b88c6130a18bc1d701b2087c17788670876438c6e1913d20f20adc18b8297084e20d483190ab227f03947928a1309d63c8a89ec8671b8610ec02680e5043e0bbc6dd913d22ad370e21d804d01b205cc89f90050fba455c8558dc31b9a13ac2918dcaa27f039410f82ef20961a4c7fc913d8faa41b4899c29722330adc0504ff981b2455c8558dc31b9a13ac26e8dcb09e2371221dd1151d4a445407280d9043e0174177808502e605b421d8da91bca) (q (ReplayFast.packedGroup 6 0xc34a825b0a4619fc77384e708f51a5615b816f06321c8c3c98ef48b7716dc299901d00ba43c434984af1dd2448427884571dce00d43dd4567a14a457a2b0c15100ba086c854803311821f543eb87bf0a66409c80e8457026243c42db84ad0d264484774447d9f3a37c472281c701060b840a888790faa42ac2758ef086db075c81b41fb9c8a03ec01881fb1cd6069c0ab905483f707ec77780e91c8a036404182f100ba02240eb843305be37c40e3814d22ae1f5443c836d1dea151477984358ca2084a1b6c5330622032c033879b1dd2150477941fb81b2391404182f100ba07ec73581bf02ae455c3ea887905c314e429b8ef50f363bca0fdc0d91c8a020c178805d011203940fd82df1be2071c0a6836c85bf10cc07281d7044305b410641fb908a14d40338ee882df0b8416f878e807f07ec0748f09001a01d401f816f195621f46cb804b1f3a375c0a881c1086905be0fd80e9007e3c2403a822102de3e742b48f9d009606fc0748435a232037410f805d05de021414b88ad106a41343499063205e426403690ab0a66000401a84cb094a148c7078f3f105622da0b7c47d0fea0134074816e879b079c0bd403f8ace00fa0fdc43501ca3c240068075105215846558e5503f6365c7ce8dd702a20f320fdc0cd016602d410f82ef07ea055c8ab87d50fb64074836915b103a0984825829b084e1d941a383d110be215c1c58649036a07040fd4561886a039441480cd1e1201d411085610292221c7ce83cd037e0bbc70d8f5501fa22d41c383830a8f017404284ef21561f54813901d10f222dc82585bf0b8216ec34b8695113e151a443c1491d6e06fc06680b3016a0bbc4438dcd11ab235427584270e4a42aa75bc0b3016a0bbc84d9157084e1c968ad87d48ac33d5c7ce85610ad305740a88e1c8ac33d5c7ce91150ac23e6415b81bf019a017417780850ad2419475a879b0e4a3ada7cccf9d0ac20adc88a90651d613d5e443847d079b033405980b505de13b439390ab0faa0f343ee4829807638c221ac43502923c2410f805d001a01d42b380dd1eae32ac72a887d1b2e012c7ce8dd7038220a27abc4350ace0524784807504423d5c025804d0fe93d5e0a48f571f3a44642b047fb81ba3e6427687fa9f3303747aa8f99207115860df80dd043e01741778085052e22b42b08835209a1a4c70d9063205e426407e90ab116e14cc25284cb0b6e131c7a34f57837e03740a4821f00ba20a4443ca0d1b95159e0a48f09001a00ec6558e31222a05cc71c8ff9009a446221acf09001a01d401f8567195621f46cb8f9d1bae054445a9115070210d471c487d843e0bbc0ab9157222a1f5471c906d009a44ca2b3c03f1e1201d411085670026012c02690730fea055c0a88d88905344642b0c2ef010a0a5c8198835209a418c84c856121551fd688a8829034e36a22b3c7f51f3a06fc06e805d05de0214044816f02a2386c27687270ace14cc29a85390a6e38447108f571c3d1fee7cc90aa8feb05bc23ec157071f05746e6416fa232429a01fc0750076221c718400d80ea0e3c0068ebb1dba391c0b781751b7203ec81d8e71034e3c1c0a485231dfa138c01f828102363a8c3fd868310fa11fa0b7c2f50086038c03f84f70502132c27a8efd1d463bfc34180410d36116423e904a801b0e3c02180e300c2022403a800d1d723914178903b1cd606fc06e9017029205d40b78db31de237c40d380fb05023a7c10d803d21223bcc0f2854d01960c4477a869705e243c43fa8826a12319142df81f9212204c2841c131204e1fca80bc07f09ee0a0426584f51dce3a7c77480410d06086c34d845921e211f6413887b08f900361c7804301c602141778f0900ba087c84190171c6243040a4817502de365c85d8e571bae03e414b81c1106a427481781310b6e17047288f770502115c71c803d0019430603f828109ea38e472882b921271a6c456501785de010c071817700fe444427a8e509e1302b471e438f81c601840448075071e3aec7238edd1e0a017417a80831e163c240a4817702ea39c46dc8f07037e037c80b4f09811201840718f0b1c8e020c76e82f5043e0174021807f099640ec73881bf01be232443c9093111207942b286471e113c2e29b8f0b03ca3c22785c5330a72032c1888f0aa1271a5c34d8f0b21f23bfa1c7c0e300c2022403a90931d723914777805d05e2020c0708845071e05240bb81751cd636cc77881bf202f069c3258879202d211629b8844871f038402180e300fe0a0474f872722320e3a422c84503ca3bca422c5330a72032c1888ef4871f086c1788319108a208c83390f10d363ba42798ee700820e3a849d0831c7a395410f9092a1770ae41408e38a12703841408e390b2f1c9c2cb508380d2088252ec04300fe087c52e80432232205e06e90330e4e3c8a2b1c03b015a205c8608149043e010c02e911901ba06fc1778085052e413484c8dbb034e158a40bc0ad008601fc40b8a5d89ea446489a4817808600ec06e81bf015a087c02e82ef010a420c0308089007601d43a58817144b05647924817807601d404480610e96069c02180ad043e06fc88c85628f7b289418a8a5c8ac703741778297206620dc40e8f2305cf158c0fc4221807603740df80ad043e0174177808500ea0b9c3de80b50166038c0748d0d2126052440f8d0f0c96) (ReplayFast.packedGroup 6 0x1b403980db1da21b1e27385231d911a5636e8b56807700ec75f440b8816032a343c30303ca439a2e5c6ed0f1d12c610e8297096208fa2ddd07505b60b742cbc7930f1d158e2cc8fe48ac31c14065403b85060036006803b1ded062e0f08063031500b617a88ad20960adc80280a10fba00b403942e18702425201dc00d00763b7a04cc55722b1024e1888f9280eb19b436f403f8dc61b7a01dc00d1c9200fc10f82f100ea0aec14b909d0fce034c01d81a9013101d60068e49001a358401d803f001a01d40498cef05c211f60ae8f2485c306fc23e82e101ba0bc46ff81e10ac602d42b04563a22a3a9402580dd0142087c04282f100ba0adc0b78297206622b482690990df643a2170c1bf01ba0bc417080b5016615860748f2311aa3c92170cf2501fa11f402581bf01ba4464170447d941a36ea049c089007606fc06e803f05e2003403a80e30086024c0a4807f0ac60a060fd828086db3d6c2a28f5885030184042805d1bfe078407f813f0702425480287f10a66032c1888f290a72150c79184f51e3507ee0a98f248127024c1408001007600fc006807503f606fc06e8f25216e0b8610f808505e2017414b9033115a20d4826902f213204c437d85bf1e521e6c7934093807600fc006828103f6003401f803b216e024a140c0e3001a158a0fdc0e314ba059c6ff409380ba037404281bf05e2087c14b904d213220d481780fd02621f0c2db84a908ae3c6c7bb8816801b01d400680931d76391c76e8d5f01060b8473881bf01a20a04672836d005e07ec6dc8f9d08fa37d20fdc36d03f5151e0688f908503357c75d82f51c8e39c40d480d105ce0a0475142e7857a413a170cedd1c8e357c81d8ce5019e00bc1708db91f3a37d40e3856102aa3c1a170c1fb02b63c1a0fdc1ad01f600bc067883e8127003403a803f05e207ec06e80931c8a350410f82bb052e20d483182e11b2e3e746eb82e7195600bc0a8806c85cf0374722821f05e2350415d8297050238e401c90fc85c303740d9803705c1024e04982e71ab6151c0ab81511b663e746f84547805e06a406e84af9f2201b223dc341079d0b9e178821f05ce00bc23d42e7941a34a47ce8d7905e203740df8d3101fa22d41c1838702a2151c2ae81ab0ff505d60a8821f00ba01b43ea9027203a21e43dd88b7209614cc22b85b7095e454a049c0dd02ea356c66d81a90502024c01c8e9e81270bc41408e9f04360afc04987e50fce208c8338847047e43ec878417585ce05d22afcf9d1a510b9e2af821f01ba0bc4173859718f90b9e000802d043e037417882e70b2f0aec0d48297213a1f9c04c455f843e0bc423d8c7d0abe34c47ce8d2902b235e22afc2f1043e11ec0a58d29008a03f4173d1370292087c0df80dd05e208dc15c8811052e109c0f48835211e234c83383c9016a02cc84a8381084905d610f80dd03ce0bc402e85970abe00b42e582e701de16ec7ce81751a6201fc0d482812165172e63e8c9d006e3e7464542e781ba0b9c7ce8d31057606a482782811bc90b9e06e81e705cd165e10f80dd03ce0bc402e855f005a172c2cb80ef0b7605d4140807f15d6234c27a88ad03521a6c6b645bb85e244e42dd9137006e0a046d445cb81fa020c06e8c7d057606a482082968b2f087c06e82f105022bac819859703521c9c43545979aee165c6a742e7a27216ec1738037226d0b9e0f39139037e020c06e8d291b960aec14b9033106e413440e82e7213116ee15c904f007a34a22afc21f01ba0bc423d8c7d226e087c17882b921d911ee06e81a905c30aec2af41fb807e0bc4006807503f639146a08e31043e0aec0698297213a1f9c81d88af195507ee01f800d00ea00ec6ad8e6b2076336c0fd910b1be23e7410cd0111b6507ee81d8cdb005e10cc0eb80d305e201b43eb87dd0fc6401c45181fb1be20e440b68f9d1ffe05146d98025002603dc0858109035a0464049835d056e0afc1e38e9f0efa1db412d87590cfe1a1c3368ee70f7a139c38f86c683f700bc03687d7200e1f54813843303ae020c02e81c701fa04c443c82e11dde03cc0568db302e608543288ef10b7e3bca056c1ad023500fe71e80ad1d71003603a800d007e3aec7238edd19ca0864738836d03f611ec782456786be212c438842a88f70db406b81bf08f601b43eb90070ac237d47ce8db901f6069c08d4561810611f607e847c88f700d423d447d85ea087c02e806d0faa409c80e88790f7604c4892904a86db055c0a88db91f3a37d20fdc0d7037e02241b68df503c23e746dc803101ae06fc04182f5204a01b421387d503f602d48ad436d81fa020c1b680351dfa11f43ea84ed215511f617a805d204e407443c8131209614cc29a85b70d26172c77f436d85ea087c02e806d0faa409c80e88790f7604c482585330a6a115c2db85608433391c76e82df06da37d46dc814d0062020c0e3821901fa10cc0eb82f5043e017423e80730faa409c80e915b0f7604c482580c908ae16dc25685618d26448a23ec5231e0e139477e447b8a463bf210cc43301ca075c0448f0503f7036c17a805d00da1f548ad887901823c2a01fc00d00ea00fc75c8e4519b60174178808301b207ec6d98f9d1be2071c07e836d1cd6054423e8eef0ac23a7c1b9804b1f3a37c406c82f100ba159c3ea87d70fba409c43c887b108e04c42dd82190016))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c0fb81f9056e109c323833b1e461c7c39886ff1c4120460f28e1f060615142a085371c42384479187311eea1eac20b882505b60cea399c283011215cc030830305ea087c042805d1cf220340f28f270f821ccc2a28537052e3ca479182b70e62105c19d480d85ea021402e80cb0a661f7c21390148b770a0c2b9830305ea087c042805d0386016415b81e5052e20d4826902f213215cc4068e1f0a8a16ec710480d81fa04c479385bf1e491cce41b902301fa235c0c74573837e071c6ef45658e661fec0eb843702d60854321806106060bd4044804305be032c03f84cb0ae6456c44485648fbf0bd410f808500ba411c3f89067213a44722b2c3030112032c29985651e451cd60eb843706060bd410f81c701fa423c1e48425070242f2399c1d7060640ec6ff82f5043e01740e38d6100b30184042808920ea032c15b853320dd000600482f5043e003402c80ed01ce03c46558cf9197231f42b683cb035200048474059801a0164363c1911955185602e88bd100a401484a4597888639220c8c2831c910166004821f001a01640c880910b2e33e445f80018d8e00043f080948b2f0bd4173827f05063a92170c27f1bc9024604882f5043e06a489c8cb91d0201141e5829b106a40bc41187ed1bbe44ec0b3827f0252397c1ae8039057a08f20c8c2f5043e05940c88cf90796098c850829b1916327441a85970fd1064617a82e721aa0bd410f83cb117e0a6c07b883520ce064417090f282cb024417a821f035a150c67c916f07960a6c41a8837205e21a43f682f9193a07540b2820c8a871f7c17a821f07960a6c41a883720ce21a40c88f9508860be46dd4191850605de881909480b3002417a821f010a0174006817700b215b43998cf918fa32e41e590a10112203414d8c9d03f220dc82680630c86408c84c81910a6617d430a8d1103c63ea40658d05060a150c6894733801a1fec004800d0ada1f7c02182f5043e021402e83cb117e428414d80f701f620d4826906721321ccc1418dbb02ce01fc84a904b070242e40a184f50ba21cd2399c2831bfd01660bb800905ea087c006805919f20f2c45f90a1053603ec64e8837191607540b2886905f208322cbd06705c101662cb805900111956787821f117e03ec6dd4177801a002417a821f02ee19542b6873319f231f465c83cb0386069c14d82db05ba322c41a883707c240bc43487ed193a1e3c3d5840103de33bc0b48a1e8e671ccc3fdc2831ac11cce2b682f5043e021402e9075056e0a5c82690990e661f7e1418f0e8e67018404485330196087c17a9075056e0a5c41a9067210e1ccc29187dd85ea0a0c7528f150d06010425847338e66078c39ac2831e4e14dc7914733a12a0a0c8804695865241d232ac17700120bd410f808500ba165c67c8c7d07960724044829b106a413481790990fda14cc64e806321ed165e00482f5043e021402e800d00c2165c6b383cb03920a6c41a904d205e42643f685331a6207540b58f95019623bc22083e08b2f0bd410f9075056e0a5c41a902f06523e541418f0f0fda37fa257c1c9038e38220bbc00905ea087c006830500b205dc67c8c7d19720f2c0e181a705360b6c16e8c8b106a0f8436e902f14421fb464e816919dd05de2b6830505ea087c042805d095e05dc6b38d7b22720f2c022829b106a413481790990fda150c6988d6d02ce13d403f44af860a0bd410f805d02ee12bc6bb456d839206fc740431fa05e1fb20e1d075014232e402581a71915016600682f5043e017418f8059001a0c1406282130caa19443d14059818a08340068305010a0164257817719f2070c6894177863a41d202cc00d1e6e34346bb805907963e540bb82db05ba0e6c88183e10d290c7e18f84431ac241d467744af810a359c6bd81c38796072429c901880b3343483a8d768013003471e803b19a2070c6aa800900b2033c01784ae85331cd4399878e845300bc0364059835206b47318dad01e210dc0eb820d02e63afa004c03b19a2070c6aa80cf1d7238f476287dd1c7a3ae401d8cd103863554067802f001a01b40d48e6301e206b46d68ec503920f2c17b80cf00b2020c3ea87df101641b4431887911160a6c14c8009056e064c2fa822905f20cec38f856d1da21cc476b85451daa076421a456d89da14dc2b68ed50c86076410942f9884e110c85a83810fd2440a114c53301e203141828ed70a7215147688ed50ca208a4109821d8f5a1e7a0e1c00d01ce022401d8cd11c7a3ae410e8e6301ae165c3ee8ec50606070c01990871d35070e06b81bf00b2020c845806d084e1f543ed9063204e202c40e81f905f237b407e88b7038606340c7861307020f2476a87f583ca109217cc06303c2032c299904705f23b5c0c58093218e3b423eec6c70faa01b40008003117d1b1e1e582f7101641b436380090535165e06b80e7034e421c6d68e9b0096028415b82db05ba422417b82f91d8a165c76b47bd886e0c0c07390e305b20cec3c9c6ed0df71ea43c746c7879607240c6421d9d7e003471e8eb900761bec762843703ae0c0c66890871d3600cc10e808905be37b476981c701fa1e4c06d8ed10d8e22ec0398ecb0faa170481381308f2703f40e3806d20161f541c0902720da109409883c90b7e0a6c76a82f90f363b5a37dccd1210e3a6c01980e705ee0f2c887883520c6) (ReplayFast.packedGroup 6 0x69c3eb8db31042012c0b480ff014204a415b835d047905d6073808905f607248648df100c6020c02e827d1d3e086c01990a90faa1f5c80e8879104243c429986930d2e1a6c77a8ee9060a032c0ea81e31cd63bcc29b8eef0e6213c47738683047e0adc19d8427204a22cc6d9411986920dda04cc001001a336c049c2831dbd0006004800d0002061404980991a8200bc17a821f00da1f54836886a8133024c72480e706060bd4218827d1c7242a404c87d5037a456a04cc30305ea021402e908921520adc3ea833b10f2456c17081e51cb1024e08c81cb037e0bd410f808500ba024c0ba85731a963a4c017806d0faa4074836904b05361a4c0c487bb0f36115c74a869f01323a220bac09302ea04640de830305ea10dc114409382ea046421d83fd012502ae3de8eb08127039c04481cb037e02ac0de830305ea15cc749806308d2024c34385571d2a3a3c744869f09b20014825443b837e06f418182f521521f548ad84371cf105d608c81c7037a0c0c17a843122b61f54854806d215600d401780310e4a157c6984119823210ec0ba91650fae1f8c6b08e79094b00bc252443b823205d418182f5086e075c114d15b0faa45920bac21f05ea10ec14d83c9060610c4399822904fa087c17a843b052e05d4042805d09921f543ed887922b620740f28e5f0956379430b8eb482eb0bd40428033057a34c46a580fd02e91326854806d005e353a114c73308620c0c17a81d722b6109413e87d5070242a485e8de4823308a417a88450faa087c8368297056e046473c847f099236ea23fc0e7205111a603181e10195046642287d5203a42541c082f52096087c8368297056e0a6c1e487d710f6401c02e808510f2202c81380e701120c0c21887330676109413e80bf03ca22cc3a5803108d2069c08c8e5e88d303ec0c784c91bbe11a47494119856e028402786ed0d2203ec34b847f023208e42648ad90e063a5223fc1a708fe3a1a30bc1f901fa185a3a5c74b0d2e1cc46e84845a15201b485580350e4a421c752472584fa3aa427685231d6108a618182f5086e075c39290a904520ff63de8ea4845342a40eb843701ce022418187df215614cc065806704fa137c75541858002002400681851c9a2114436822907fa1f52114c2291a8121f6328821490db00040c2800d001221146a082f5043e10ec435c297057a38e413e8e4887fb0bd410f901d20da42541fe829a908b039c17a90871c72422485482b70fae028443d804f1c9e11fe019868309ce11fa414c7730f5618ac3d0418580020024006818501ce03c44148d671d0206a417a82e71d4e09f478748298ada0bd410f83cb08760a6a255cd4f0352397a254c8291ac107de0ea81f684c734c41318d888443078c09f41f7888608820c2c00100120bd410f800d095207240fb8d67005e01b43ea87d720da1f8c14d8185012907de0e4856d05ea087c0fb90791b7e03ec018806d0faa1f5c83690070536061408d44a9801a002400084a905ea087c255843b05360f2c6b3802f00da1f543eb901d0fc642541c0883f1b7e1fa474084a58352025221dc2f5010a017441a904d20c6419c84c806d2156412c2998035005e132c25286931ad610ec6b644ab801a002400084ab09511cbe182833b0dda1cbc3c744ab908a0bd40fb84ab1d0213248148dbe90c71b9c36f48479fae10aa264c0fb0062069c84644ab8112018c17a821f010a01740ea90791b7e03ec018806d0faa407443c87bb209614cc22b84ab01963cc418284c91e7a17442a28f3a908b0bd410f808500ba0f2c14d8835209a421c8319067213242a403690ab209614cc01a84cb094a1a4c754843b1d5520fe0d68094905f087c22983811ac21fa4414c2631b7512a617a821f095238241e5829b106a418c854806d1bca00bc41444a985ea12bc80683851e1e03f4254882b84fa3a9a254c2f5201a0e1410f808500ba00cc85487d5204e407443c87bb0262412c29984570b6e12a434991211e6120a68438d3083ef0adc16c90891d4d0006004800d000207dc36342e18a8a14dc72d87311ca907de17a821f03ee02cc07680e701e203d463e8cb91a1a06a40df82e1104b32746778f9d0e66322c1e480fb211d0b860df830305ea087c042805d01fa423c1e482e1084a0e048108fa121a243aa170c43119dd07de17a821f03ee0b8440bcc9d19de20360f084311f3a1ccc64583c9053620dc8119071044232e2170ccef05ea0b8463e85bb19721f060d482e704fa33122ddc43103ae1cd418b916e85c310c407e81c706060bd410f808500ba0b8465c85bb211e0f248208297056e0cec40f842503ca34443e085450a6e344c3988d0c8b7710c417081ab19710b860e3830303ae1f7c0eb8089060614cc83480cb1a1a003c50982db014107de0fb82e105ea0a0c40685ba902319b4344480d835239e2170c43705063e5417045bb85ce09fc75242e183ae10dc17a856505ce1cd41704565835a08340b88dba83ef15942dd81f68e6707841818431072210922ddc5650b761fea37fc6e30dfb1c0c36e45bb80c207841818089019614cc17a85bb037e072c74980930d0e155c74a8e8f1d121a7c825882f10da1c8437e45bb83c20c0c17a821f00ba01620fbc7fb050602242b9806106060bd410f808500ba16ec3998ddf101a079470f88110fe243ac84e8895103a)) (q (ReplayFast.packedGroup 6 0x10dc0eb90790396456c16d82d91d4a1f54019913f00e502ae04c80010082036c06b8009043e029c066800d01563a041e5829b106a40bc41187ed1bbe03fc73c81690096421c05081291cbe0adc1ae8033047902ae10f9079056e0b7416d8297106a40bc833909507021fa405580fb22063c3a07dc44302e603de7c1821081573cdc3f68e1a813300040208009001a026406d80d70146029405380cd0156368c7478e79006203ec016c303086203dc039802d0faa377c0f0915a81ef139c8a7402d843e0174039802d0faa1a4c81387bb22b604c422b80c70b6e12b48908e888157036c05280a7019a02ac6dd8f230606075c04488bb014e10dc8ad87d5006201cc78d84d30a463c52055c4370606075c8ad87d5011209f407b80fb006201cc055830303ae22ec21b820d03ae10dc181821f076610941e4829b106a419c82584ef225102ae26582df03ae10dc181821f0156386c85e8381084a0f2414d87c51eaa20d422b84dd205e419c7a38131209616dc34984c481ef075c1818dcb1b5222ec0198dc500e613746e640998002010406d80d70012087c05180a700ba02647408da31d1e0f2c07d8031053620d483190670f86115c039904b0996128434981671d110266000804101b6028c05380cd0012003407b80991b7603ec01881891e1d070e22484410f1d062610f805d07960a6c41a906320ce1f0c039904b08ae132c250869302ce3c6a04cc0cd03ee02620c2c21f0796099482b4099819a029c06d80f70146026407d8031030a3824415821f01460294053805d0312005c0278f2f09ce01cc3ea9027203a1eec098904b08b216dc349911b1e61062605380cd01420adc29184b10d063cba0c2c21f00ba0f2c14d883520c640bc83387c300e61fb48258457099612843498e1102cf152c26140999b7e02646c440f7843e3cdc1e5829b106a40bc3f68e1b03ee3c8a020c00d00821b1a048c6830961010600080cd001200340488167008203dc63e80d1197233bc7ce85bb193903de1418185019a10dc0eb8171041902a62cc85ac8083059c07b8cef0096044c06684311f3a32740e58cb901be343407e8303086209f4662821f0146029405380cd00ba207c85e83870706010484783c9015101060e182b70a460a5c67f88350082208c3e1845b03110c7e16d907482eb10e43c74167843e029c066816702ea45bc63e80d119721cd440b4175850605d40c241af81a235820c2cd6101a239e20bac283086e3e540eb8437019a35842b287351bfd059e07b8c8b02ce0b8467780cd014e02940b38cb901be343407d821f211e0f241818431101a327430a8381015310940f28d11015240bc09885bf1a1d02a605480a7019a20d44558297056e0cec38f8731223d059e67782df193a06bc39a41659cf2037c79140f7814e0a0c10f9075056e0b7416d8297106a419c889904a81230004004800d02ca02440ba8167087603dc63e80d1197103de022828301ed059e0ba809102ca002400080a9014a029c0068167197233bc10f8cf907960a6c41b8893106a419c0c280ff02d242541c0813f0286078c68885b71a1e191430f416780960a0c78780f7843e029c1e588bf053603dc41a9067014e033484a904b0702440434981671cf201fc0a180df217212dc7bc8f2282eb059400680090002029c066817483db42541c087e882eb044c18f409182ca044c0048001014e0334006831f012205d43fd8c7c82eb00340048001019a029c0b28113063e070c16d83e103da33bc05380cd02260c7c0e182b70096421c089831f012205d40b387dd091601fa0f6c0cd03860b6c16e80a7050633e465c8185079607b40b48a19088a1e3a18fc543063e33ba21dcd6701a23a020b2c009001a000406680a702ca10ec32a44ab9e1e087c254443b8012087c0068001019a029c0b2828307fb33e48018c8a863f07dc1418185843e33e464e83cb0fda420414d4165830a44bc0c28cef02ca05d47ca84270d2a20bc6b34175843e05d46b09075056e0a5c41a8f0f063e37fa0c2c18505060b8664581a7197106160fb828302eb33e464e8099870a42f2000c009001a000404c8175030a3b7a0c7c70d0f39061621883031c8a06146d98f9d1be2071c07e818f1ab600bc036900b0faa0e0440582e1031a0f242a3842503ae39aa170c431035239ac07881cb83ae0c5a0c7cdb31f3a37c407e81c701060174073827d00963a7c10d80332152402c3ea87d7070e0e0c81387bb104204c42c9818981420adc11e823f06c2199c3f5418588620c0c722803100da1f5440581851ab606b40c781891be1063e07d843103c20e4439983c920e2063473581cb01e205b477982150c5605120c2c03100da1f544058e4508620c0c0c281891be20b7c3998e6b079241c20c4c03100da1f6c40e87d5101603ec0e3900b031a063c1c083c9084a075c3fe8e6a830b039c044803100da1f5481380fb08620c0c0c281a71be239ac0e3813103ae084c77885bf0b823bcc774862f00ce032a0bac0011dbe00040048099001a391477281750312356a114c1ad035236cc735816901e2110c0ea820c831300bc03687db103a1f5c3f181c905f643246f8827d1d3e06241c0883f1b6605a407f87e9027e39ac0f181a903f2452477941759dca05d47224189843642a48048260830b039c84381f71d3e39ac10d80332152) (ReplayFast.packedGroup 6 0xd6006800100760164140826502ce00d418b81bd03aa076478782f5043e017404283cb22063c9c0e88dfe806b03c418b80c5037a07540ec803520a6382201ac2f5043e01741e58041053620d483390ad1c3e15142a08e211c22412c3988693067613c415b827d1c1e379401a80908873449c14d426585ea087c21b826482cf0034000803b00b20a0421c8166887719f43ac443983ae10dc18bc0f10875059e0788149062e10e421d81bd03aa07640b38f0e88770524106443985ea087c02e8085063606f40ea81d902ce3cdc79d85370fe2427414b82b720f2359c13e82bd1d4d059e17a821f00ba0f2c020829b106a419c0b381fa87ff386c29c8e20862f0bd410f82658886099478742e1a0f20b740e1428181e2052418b828103aa0b841fec43704190b8618b828103aa03c40a48f0f041a087c17084a8862f03c40a4844311a2110c0788149041a06f40ea81d9227a0bd410f805d010a36fc6c483171b9d074607e81d085030a046ff431b81e20832170c21f05ea0f2c14d883710d2072421383ff070244040ea87ef027d0a060a68dba847b031410641fb9c3614dc70f4167870a4252039c31b1b7d016601d82f5043e0004006807300b232ac65c819119de32ac0b38cf91f3a431464e4167847a0bd40b381bf043e01740a483cb008207ec14d8c9d106a20dc833886905c20bd407f83fd00c614cc07a80890a4a032c0f18d110a8a344c3988401084e0cec16d82810f1e100e3d5858c87fb031409f838108090a06292808900c60bd410f909521e20e0434986970d3604fc0a18d131a0a031425b87310e3a00ac33d86de847b33bc686823d19f20bd414080e705c10a0617a8167037e0a04170c7c118f90a0617a821f00ba433a0b3c04b00a231f40b38cc4847b06fc10f805d0292010429b85351a2234140fd8c9d01fe078c2e8814083f7087c17a83cb053620dc43480fd070a22fc0f490b4832332e40df8c8b05c2052c41283fc80b300ec000800d00b206440a4827f01da0bd40fd8045050601fc27a802d0502022411e43879a96397c74482bd21250a060768283050100b617a821f21723c3c82583cb005a209a0fdc27f05ea0a0c0fd814901da010c03f84f5216e44d217bc57b06750b9e6dd8a251cf1016600682831c92003401d828304fe0b9c0068001007603b402c828301120bdc140c149008a01fc17a8e79037e0a0217bc059063e0524076804500fe0a0c13f856d070e03b410f805d1e1e3c8c17b804109e614e43ee8f29056e1cba1c3c56d063e0524076804500fe0a0c10f805d089e1e2429484f305ef3c3c7918f1b0a6a0102173c2f5047b358473c8ea502cf06a41734059832209fc07682f50506059c181805903f744e411e405982ce0bd410f805d010a41d415b8297209a39e40df81fb00b242640f081e51e96387a0b3d12f0ca901ce01d82f5043e00040a4800d01e201cc0b3818919560bdc10682f5043e017404281bd03ae07540ec8cf9193a344418bc3cb05f303f41c281d183a242c20c4c03b0002052400684f704fe0bd400481771a8238e47278039057a02420b3c189191633bc07881f702cd06260c881490311098e3ba879c831303c41418189041a08440eb84ab008615e403f4189886e1a542554073801a03c401d82f5043e017400081490312098c6558d0d00e6083417bc43719f209961e5840305f1098e01d82f500020524006827f1f46098c71c80091a8200e415e84b1115a1a0c34d8e4f09e63942131c00d000205240bb803a847b35841738ea482ef3e8c141827f01e200240bb826304c905de17a821f079608f414d8427106a3e54833817684cb0bd46b38ea700720af425888ad0d061a6c79784f31e6108f6417910308a50626006803b00020624677800d000200ec0c48e49001a000401d8189029203c411e84ab04c710dc468423d8d2a3e5488b4189831207b61418caa8313110c05180f1043e01740a4828300e608320b3d12b193901ce0de81d703b233e40398d10814734341418f228077000401d8cd10146398c0ae8ed2815711bc2368758814f41e416e82db1f06070c10840a39d7e0034000803b19a203c40fb91051bd901ce29b8041810a0bdc1e59018805b413414d400981da011403f831f20f20b7419482111f06122c2944001801a002400080cd014e00b4722804119b6035c06d80cf1cd63bbc6ad807320f2149416d82d90386284c74f81d703aa086c77280a31be101ce72280731d3e09f476f40739b6600c4044821b01560c0c0eb88bb1dd2137c34d8073201243c2055c21b1dca028c6f881f71dbd028e1c287ed201e0982020c00d012600b600080a5014e0334004800d043e010406b80db019e00b47188e551a82028c6cb90790a4a0adc16d8f8303860a5c5098211106a075c0ea817320ce05dc72640a3811200c40518303086e075c45d915b1ca21f5403984d30a46393a051ce4d0132375c0fb8e4881330e1407c9095201e04ba016c0010082033c06b80a7019a0024006802d1a9602640518d671ac2075c21b83168147087c1e5829b106a40bc83387ed03da34c204ccd290132359c0eb8437060600c48ad87d5221a01ca04cc21f07960a6c41a902f0fda098c0fb84a8805b000402080db01ae028c05280a7019a002400680990156059c7478e791f3a09f46ef8e5f01fa00cc01641678606))) (q (q (ReplayFast.packedGroup 6 0x40c409944a583ba0f6c184842489433f144394439841210e223ec3c10f0d11be124837688db04941dc837888b71684302445782020672229c5ad0ea61a22222c6e30f1d110623584c28873197c32d84550d0e113a21ac6eb0e81101624585b488030d2c1f143ff8b3616ca1fec59b0727125c2d9438f84a20dea1c3c77b0bb90db63bd839e86631edc19a8738863f16642d8431b87da09441bf43178f72195a17cc7b50f1d0b9e3da85850cbd0b862cc85ae85bf125c2da42dd87da1e3a16dc34906f50b661f6837885871444304429b892e1a3a14bc2a51f550a0e288860285031dec09c85d684ff01f428142678f6e0cd422a42618b3616b210cc21906c108a6338866f005508663a2877e83ef166c30141ed86420cc20e8c70f0195072e842842c838b15fc32b41bd862a0b0a0d7c6f503230fac3c7418987ae1e3a0c2c4970b5905de15286da82eb231c4534167865211320b2c54d0b16032a09ac6650d9d01763b987a4800f01744419045200a411c00390f081f7021c29f887881ef022407280ca81bf1e3429440d5a0ba145a066c0f30869029e25990d900e102960ec80f321c9028e33986d8812700640cf40918c66020e2d0860280eb076c083819c80e71bd4297406b8bfe3d9202cc3b3028d01060e68385025d00ee2d086210c0500b608081d3033900363728074801306740d0810f0c050006006800100123ae40498cdb005a4584735402d805a3b7a01ac0f105c20832016c09319b60524221802d006a036c0678eef00e6356a01ac02d0126336c72280351ab600bc01d8df11f3a1fa41148ee507020bec13e8e9f043609847be88268077024c8858cda806b110c078808320f2072c16c81f71dca3a7c6f884af05f6086c01980fd070a200a016c0930432336a004c001001a00ec01a80cd0012035c06d806b019e00b47478d4b1cf2010402582f504fa397c05082b70a4612c43418e868083186c6d1402d805a01040a48059014e3582039d07905ba0b6c07b4059a28a01060208d4100b220046cb404185ea087c0208059229634c47ce87e90726359a02cd07905ba0b6c07d40419b8645a417a82df030a01ca016cd771e4600b470d81551ea900b672a82f505be061479b4009801a1b1c004803500760004006804100b202446778035019a00ec0008149001a09fc022807f09ea00b405181af070d028e0008149006a0334022807f09ea003401d831f0a4a0c0c85c88ad056e15ec0ba833a8123029417a821f050632e40f880a3193a3e740488cf881470a0c862405985ea087c0c8828305cd01060048035001a059402c828301be3432004c0350002052400680a3008232ac00481891a82035472a4041801a000401d80a3008205da051c0411c92010401a80cd007600040a4800d0146445c0ea83fd19de12ac0a4804300fe13d401640a3806a01040e2800d008233bc05186951f29010600681ed001a00d4000813503aa010209ac0a3006a0294066803b00020524006844302ce062464e88d10379028e01a800d026a037c05141bd85ea087c67c83cb070a10e209ac0350076000400681bd026a016473c4135829204d40bb41c59e4603546b04177829205dc6774135814a033417a821f0506110c64e8d0d1a1e03f406a8c7d20f2072c16d82b705ba33e414b8f7f070a20d4688902f0b7e04d20ded11702cf059c0de814f0506343a0dec2831939059e1418c8a80b30a0c65c4041819a0524221820c806b000402c8035008220c47184041806a016400081670082115c2b4914680830034000803b00b200d40e8828102ba3ce40de8167038a0314140815d0ada087c02e83cb0082087c17a829b106e21a441a906720c603d4229836d0e62099c19d82b704fa412c759803309621adc038428185ea087c74083cb053639e441a90631d2209f42778e5f006601c2133c427080107162b6814904ce03fc09f8381038a057479c82f5043e0f2c21c42678ada0bd410f805d05020f2c020829b213a1f9c13381511c3e15142a08e211c220c1445d8089094a34c2133c3cb05ea087c02e80851bbe0be474941d1806a15b4000803b00b2059c0e881e305020c5c0a881e302ba38720fdc67b22d5074617a821f02920c6c07f813f02820e042e881c502ba3ce41e5829b106a419c8948266838b0bd410f84051d0106f617a821f00ba02141c78303038a02cc0de81e103ca07440a88e1b1bfe07ec70f84310fe221e484e8889052e0adc19d871f09da15aa0e8c0851d1e074473c904720c609f472f803309da01c20e2c38f02ce0bd402e808502920ffc22080ff1f3a05047938e791e4616dc0e285370c8e43ac44985f70c3911061818573088a05446ff81fb0881111618181d108890ffe1c7816707fe115e7ce845388fa39e21ffc38f060615cc1ff845302a211046ff44538606111673c844188621f7a1ffd12d02a21e6c1ff438f82ce15b4220831b03c60e3c10f805d008207440ae8f550a6e3d62220c149063603fc09f83811f1a0e3a202c3cb11010e3e3ec8e8086370a042b68569062f087c17a83cb053620dc4348ddf070a1012140ce8102a23822132c59b0c11059e0b381570c35074674785371d25059e1c78da281230f2c14d883710d2100201ac0590002052400680350b2e0c6c0ea8dd702aa395a01ac00d00b200ec000828104ca00d4078814911a1) (ReplayFast.packedGroup 6 0x1d2e3c487330002051c3a58787139a17a42f288fb102e26da2fcc733125a24ac40e8001011e023404586e7126a0a4c72085f91dbd207604780890fe214bc49b84970d7e24ba40bc07d02fd1bf637186fc901b1bac3c748038c1e1ccc305892a90030cd43a047ef8e021ce20b4cd9d1b2606a469241598e66252430689108003051c00081690fde25043998949076e24f41df88e3011624440ac8117030e35f409682e1128d1fc6376880282d300041e08169011202344a287df13421afc1948999049a0b8a3efc3ef01120234197880087970cfc08b836082b3007c00883bf076e04a2000c3c102d2051c000815912e10f0e3bb90f482b31d84047801f002202341df83b711de255419f8129123a045c1b088491f961ccc4ca82e1132617a409685910b8e360c6c485fb103d00061db83bf056e0f040b48147002200840008443086610fc0ac87df0796205c8a883c28797007c00881290112061c1e5880d1a4e0aec6db47df887e10cc221801f002204a415b8089011a00843ef895111d6045c6918daf057e45446d347df803e00440948089011a022c3f88187103a203469182bf0fbd203639988fb022e257a3efc7df1b62369c1c282771b551fc669b8dd51c7e390c1c282bf1c7609dc7194159811202340458919122a0d1c0ac87f107a634dc71f885f057e1fee7e2907a8fe30adc0478011011a00841498817126a0f0c006825a82b3238405c80af041e023c0468829124e17a409687f105260f2c49a800d02b11fc60468df282b3245415b808900220234010825b125e08e44068e9c8003007c1df8011076e04a41e08169028e023c046808b0fe2246448a88e10ec20d1c3fd815905260f2c49a800d125e08e483d884910a2214c467838b07123dcc096825d125a249c000803b0bf224aa0acc8e1003e0044094808d02b2366c6c181531b690566470808d02b237640a78e6c82b3052c0ac8df28ff7023c046808b0ff6003449a82931baa363c0a58e268ff7245415b80110042022c12d892f04723634712814b1ba51fc600f83bf00220edc09482b7028e023c044808d0042022c3fd82930fe2207c4128d2b1a66052c48388e7001a096c48182391a691fc61df83b7030e1ccc4af8187003e004409487fb05260adc0478089011a00843f888fb001a045c12d89db047236640d48d20904b0aec15e81b31c5209f4712481f8112022c68f82bb057a364413e8d8c903b02240468d57035a36ba40bc08901160af415c8d38901b353415d8ea09007023c044857f0a591ff6047808b0c4a181a3fdc08d0ff61ff40d481ad1b351ff63fd8089011a348c0d38d428fe31fc449a47df8fbe1ff42198d868ffb35f468e81a91afd1f7e6c183cb1af91f761a3885320be0f440c389cd0f8b1d9c7e64169934605a449d81870e6b278c399c08f011609920b4c16912750f0e044808d011634d471982bb1c6905a60b483c30112007c008808d01160efc1db890d025225b408b8d1f1b1a0af46c743c38112007c008808d01160efc13e83b7121a04a44b681171a3e364415d8d8e82d32534044808d078625341f78089011a09f437a82e8828f02e400f813f02d20efc0b480b90fbe007c0a387dd0e661c9649d860d13c50f0e19482e282db1eb43d0416987861f7c00f80b9027e051c05d842502da05a41e2893a82db05b449d860d0fba278a363c3f10e4905b63d38fce82d305b40b486c687871cd405c801f028e04fc3ef87fd0f8a18341e147ef8dea0fbc044808d0fdd200637782e88fb322a443043c3923224ec1fb891f0fb20f0a3fec01f01721f740a343c387863f3a3e2c9e312f61f141fb8fcf078626a23fdc089011a022c69b8e270366363a3f8c18713b91bf6047808d0df91fbe19482e88e4b092417546c78112022c36387248fbf02e400f81470fbe0b823e8c7610fa11b1e3638d9f035a351a3f3c85d10a91c963928e2c8fa30e2c3bf87d1119d1f7e05c801f028e1f7439a813f025602ec3f487e707ea10943d687870fde18343ef47ef822625ec3e0812512bd1f9e00f80b9028e1f743f3892b1052183c4ec47e7803e02e40a3860d0fcd1fb62c6852c8fcf20a43efc60b12591f161fb87c48fbb023c04585a10c111f663d6891e8f8b1eb44d447c18ec20d1c1b0883307151ef62bc865e8f7702340458e4b1dc60f2c78847358e6a24723c3c62b0cb51d2e044808b1c96358c0d48e7c8e6b02e400f8147011e022c2cc86090c1a2652399c76d0e5f1ecc3c247259b2a06cc69e46c7834e06a46934695846208cc3ac44f381fa13ca333c0870a7a21e232ac0d301ba31c2319c1dd07b6067230fc0f10c37075c065461781e20764065461585fe0b242fbc2250559165e7468f351e06165c2e8c1d70a7116ee0eb8303086e10922cbc44308663be2023c04700fd15ce36186bf181d15b635c86bd0d6a30222afc0630abd15ae33286848ad314cc065808b07c5072e0e58f628acb16642ec455f80ce176a2a6c5590f39152e70c86971bd5151e17782f11aa1150e31585d68a7f118c2d645398606109208ac1150fc914de85187e48a6b1bc43444533811a0c2406545258dce1b6a27ac7570b5d13ce02d902c831b03e40d681c7031a427c09844c9a17e0a5225bc2bb0963087c14a44af80aa00aa256c7ab0f3912ae33a87790eb112a604e82e88883154422041338382)) (q (ReplayFast.packedGroup 6 0x3e0421e82bb99c6136c67341fd884e0c4c0fe83ef05d907f615c80610caa0304033806300ae006c15688db05760bbc1ea8cc3192a331c6588cc5038207f429d901287ab00e481a809683fb054c0e081fc85df019403082f105de332215dc0610caa019c032806300ae31ec6388c7d18da151c0e0853b1ff90ae6060806100360adc15682bb18e60ae463a413380ce0194031806100ae338c6658ce71966325c6728c7703821704043853b01a204cc67083d707aa329466a82f509e50aee15d82bf197d279e03380611a32136c68549e58a421e3a45ac775116925264a484df0d5e1e044f489e50d7a279a4f2c4cb018602c4033806111a216347d7494993ca030c05f806714263d442d6859912912796357878113d2125c36189e494271abc3c08a1313d12866462884b1fa1284e2f28945139d266627684ef1e990f361e6806100ce3224457c4ef1b910f3626f82e100c2324426583cd115e246464748af80c2018c64188af190a323c4cac1530b8223da457c651191e135464643cd80c232440318c830d5e0f346428c8f09aa17046468651139d0f36030806307991abe4cc8643115e019c0308d090f022654457864b09961e0406180b100ca018468a8cd30b1a134434d86af1a0528363a9874d0bb127ae07d87d49183021c46049dd85f643224b8c60f127122be3258971115d268e3bb856492e3132c27784df018602c40338f4d11a21632457c9a31342192c03384df09de22bc4b88e8c915f035c27384ef0f02019c0318e151e823d340a885231ae200bc03687d70fc6025445781ef13ba242c35e890493bb0adc033800f0036125c092825b1d5e250435e83bf135d276e3db883e9347137c4d149a990960d924d1c64b09961e0406180b100ce371c2c684e71b82268c357c8d10d5d268e35b86bd092e27ca357c9f70d86125c4f646ab8d5e1d3435549a180ce264a4ccc781132b17ac2ef894513ad264e27784df1e3d261e2698f1692fb0a64146464b80ce018426b864b12f733b42758f1e92db1ea40c841158366045249dc93b1c5e06b46a4493b8366069c69f464b92da251432584eb018602fc49d8fe70c8125b64b6897182e6239a4b6c64b09d6135c03386491d19257e0a88d8a92ab019c0318ddd029a36821c9c599072525463bb88b2929b144436c4133870a0bec099464b89ae1e040338061129a17ac2f6864b0bbe275c4858cb702e60b824a6c4d700c2019c68449498b3619024a3c6ed0e6d23463b888d0812702fc04949458ee615924a0c94b12d608e44f9493d927a31c40d68ca2927b06cc0d38c6e822b045404a490389c233b2053c7cb20fd002e1da87c88007002c00180a68edf1bac344472f80c6018448144e189b2138478943b18ede0ec4397493b80ce018468c84d91ea124d61e287c8924f019c03085008acf0cfc2b3491f8fd60d7a34fc06700c2346c34f8d08863342bc18c47818ed21e9c3c0491d80ca018c0308cd31bde05447324919923224744e785ed136924762f185e71371246647e88f30bbe23da2b2c06700c6159248ac48b09fd2446033806300c2346465085c11a15243667981531931240e47d8903190e018c030890782963262481c06311f6018465a48fb91f605440ab8d8491f736740a68dda91df1e3c475c0c301621bb42c648e7817e02c410748e380ce3c82470c60b11f1235e007801b0de21bd412d48d590960d82469c3130511234603380650e121aba45fc3e90f1d22ee20683e708a122d6032806308360d441d248b380ce01943b1c66b0d590e8e3b183a31fd522ae032806308260e6a003c2f1000d001600290f08393071c0e48fd891473f5c216489f8ea61d5c11a4895856a0abc1a8889387d60f7a445cabb0bc22b32071c21b05fa43c2021c04301c601fa444c017003a008c01485b19ec216c2443c5590985220e33986e0831f1ea40c748818e2619cc353486d8eea1e7a435c5ff034921862fd8192902f039405047878b461cfe23987588e771cec3c4873e8e8b17d41e48187034232b2048c50901211d0e32b855f1ed113c63a1875b072b18ac42088290f560b843c388170cae1fa41ca85990ba616b427886a10eb11d0e3d5875d0ebe1d843ad8b69185a218460e86250f421e741fa841b0dee1c445cd8c310b361d143a186050c06060c28283d10fb21b2a434c5810cbd21863af860d157d215606a852c908b1ed42bf865e907f0f9c3c748378e1220d63b8879c906716643bd8758906313fc88d850282db1dd4209816c8a67075c299482f8a2214ba415c66b0d11209e3bd85d2904b0d3c08f837c892b1be433486ca8907120c24a802a903f0eec03e817c903b0564044808d06520924171480384920dfa2fcc49109fd05660ac891d0c1a1ccc4ca4159800217e43dc8f8902b21cd639a860d127517e60ac85f90fef27ac399860b13c51f761fa87b38ee23f523c2c3f50f3d1d2e047808b0c0d17e63b487b300021e120acc00102b2200c2fc891912fa1ee4399897b030e023c0448011011a022c7208d3b05260af44c38e370dce0b743fb45f982b2200c39985f90e9618344ec8733011e022429787f1092e1eee4ef86bf13b51d2e0ac88030bf218340008159100617e439989d90e96082447d87330fba1eec2f885e9136e158c4e647dd8e66051c1fa8817139a1f744618f66902f166431587730bad) (q (ReplayFast.packedGroup 6 0x2b4003806300ce055c06b803109ce383403685230fae34bc3f18094813302b400384cb018602c404c88eb0b1a07e408a82fd01f50e0e01890a281f7055c06b803100ce015c3c782990e5a139c03687d50fae1f8c04a8d5d1aea35a4178851901f635b217ec0c30162132c2c688eb0a46146c0ab80d70062019c02b878f0e5a0f5c17e84e71e7e27ac0364115815a019c0038065022a354c29184e71d8d0456031806700ca37ac07c815701ae00c408a41f9815a139c0fc80ad000e055c06b803100ce01941c18d530a6e02521c1c1f9015a001c0ab80d70062019c03687d50fae202c3f18095074635a428c83828747019c1d183c907b241c469f43a381820194030801b055a3eb416582888707055c06b803100ce018c02b806d0faa1f5c813901d0fc602546978d6d1ab203e445b88bd09de0bd4042904b0706199c2c98461074507e606180b1099602642c6800f21b602c400781f9065a02821ebc4e71e8907e6032806105110266056800702ae035c01880992146206a04cc643015a001c0ab80d7017e019c0328063003207e40d9853d1aa624ec697819d09ca0f5c1ec8d6501323562272c067000e02b429e81b302ae044c2a385211ad213946b8454780c6019c69780611f0235cc0bd8d710abe15162df88f68a7b148c0fec1130b6902b60338061000e07f40568d0889d3191c325409583660252042c085043e1efa04ac0d10129138e376868a815b01840338113017e00647f380ad033e32a2056c06100ce018c64d814f02263f9c0568c7b01f2030c058800f038e04c43ff901b01421bd427184e905c2272c2da81870a3e264468283eb10c21e3c68586531f1d13a6170892489c7018403380631936053c0898cb702f6069c46f40ad80c2019c0318c9b01f2024c65481c7210602b20fec06100ce07f468384e91a1102b601b80ac896b02fc00c83d703390f3637a80a083fb001c030806700c6326c0fe83cd196e052c07c81130b6a148c63d803701a204521e6c06100ce018c64d86511a1616fc68441fd80c2019c0fe8d0885ab1d4c2d941fd8bbe17943c089e8806b00d483c82d510c905ce3ab87510bb904ce26e84cf19d500ce3af877e800f0f3400384df0065021e2778e148067001c019813302e6021c30884ef00ce372427187ab0f1e148421e408789be13bc26580c30162163438f806700ca018c02b8019001e37247818e151d9e10f406c81cf05e214642918f491ae2021c29e8667005e3fec3ea82bf00da3abc0a48f9682e72684003c06700c2151c2a28133006618442af84cb03fa001c48c817309b6019c03180610c89001e033806500c6018402b8ce71a12327c6698541039e134434d8d030a32148c6878c81096a034c00341fd8066019c03081fd1a1218442a284e309a2193c68141fd806618442a284e303fa193e290881889c71e2c271865a8a8b019c030864e8267019c03081330a8a193e64484db191d151609984df00ce22ba099c03302660f34033864f13261e2c30884cb018602c413e84e30cb6163439884df00ce0194031843d0a3213bc7578e8d1c2a3b3c7a98f490a8a0bf4460464f8f1618442af84cb018602c4033806300c2193c271865b0b1a1cc434b8d090c8b326c65b85bf0c8a273a34bc06500ce1aac308855f00c6018426d8c9f19a61a7c2e189d28c9f019c030854799da136c6794133806618442af84cb018602c4033806300c204cc17789a119da326467984cf053233ac2c685211f0605fc4ca8cb485df019c17784eb89d6137426c8f2a89d73c7c2758f1c826704cc1e6440380ce018426f8fae826700cc09984cb018602c414c8402887b139c2778f4082671844265878f0266196c47583cd879a137c2a343cd80ce01847d741338f1e030405f80b102e6110c10a86570532038e37a833a806704cc26f813300ce26641e689490266193c3d5806700ca018c32888d31e3e38547678e8d01ae05440e084e71e8214843c780331e060bc48648f350f361ce43558f530d2e1c8c4fa403380ce10f413e8eaf0066019c0328ecf018202c403687d50fae407441089e506761cc47a9869701c5279610d82b7059608fc77686b711b70bd482548d389de04ca357c9fb062a26ca32ac7110145193e3d580671ea23c8427284eb1e863d3c32d84e313c9151e033899889e70734864413380ce01840998fae89c705cc00c800f06e204a2177c06700c233b467984d519e104ce4a489e700ce018c0308651026633b464c8cf3196a05fc31589948267019c030813305de0f5668484d11a050bbe09981fd80ce01840d4c4db09c633f2099c949079a279c32886af017e003c00d85190a4614847c0837103fa04cc15d849704b60b3c1f5845703510aee00c800f025106a603080c1017e019403181490766109427984db193e334c65d8c81195e33740d48cfa82671abc1e6894913ce1464291852103fa3e041b8857f0ca2030405f80b10032003c1ea813308ae0aec19d82cb0252030405f806500c2015c0a483b3084a13cc26d8cd31976343c6408cc7195e0bbc67d44f380ce019403180611936333c65b8c7b1952336467b81a983524282177c2fb05dd0aee0338061057504ce06080b10032003c1f581290676052409943d580ca018446942ef810e14ec82441fd8ca2193c41f82ef03fa0dcc00c800f077e04a2177c06700c2) (ReplayFast.packedGroup 6 0x1da43d04461853a0664065443f8072416a21ec4df0879100e35a857287af0c0c30f43a38dda43ba1cac77307290e0e1f6846c819b0764066431b876e0c6a02dc05b11790bf61f38fb484c71eb4131425f8696097a06bc1df01ad0bee3d4883680d7077c03542f5860e3dba177c75107b90af61a8839c8573209c3f44263882621b212fc3e907b908763b9821c82eb05d43bf423f8eaa1ab2111c66d0dca1a2a10bc0d9000507f63ab83a0839f0d2c1f483de800b155418586d50e39000e001800483831dcc2d086350ba5063631a845a82671eac3d0412f8d821aec3628c62822b3ebc26f8998821f1acc36086bf1821038e605856d180d035e087886a81a3166c30240ad83be115a04cc75908ce025e33b802a812b08ac7df409384c61092043c6e70cf2143c36c408588ca16b2040c22304e501b602780a080af083c7d2820c800f021c00384df00c6018426d8c9e80831f94411823e8063256c2538962800f001c26f8086800f021c00381130082170402b82e1139e17ac01884cb0102246202bc0870082133c26a806100ae3404003814f0b82044c7f382e1022602fc058806300c2006400788f7139605ec492819f0e8a32b44c8818d18fe147c0508d0d07d617ec7b686531a2d015e0038041029e021c2e080310226015c03680850ca2157c4928fe70c1a272a042c2e1139e17ac040c3c513ad01b6033806311ee176c328808080af053c2e0811300ce018c030817b11ee176c040862100ae148c049806c810323f43c085eb121501b6030893d11bd015e47b8113063d01060208061000e044c031805702f632ec043806d09a2340c2918c810366237a036c061000e044c031817b1976345406b88fd0f56197a02bc087080601040188087000e132c06180b100ae163403687b7087e23ba036c0b1000e021c020821700af03e405f80610032190c328855f1a32073c2a085c301c6201c44b89250c3a17d40cf8caf035a17ec640851b1a1d010600381130b6a001c089803100c2052c65d806519a602fc0318019001e006c0208443088e10cc21f8ce719f61e3c1c28fe70b5e067c3a787571eda149c7da83a522a20ae449f404180c2001c0a4814b197600de05f80b1041900c60038061006200dc0a6814f19e500de043806300c2326426e8e0280630bbc0308031010e00dc0998cf2806f001c03080630062326407c8065199a021c26580c30162148c63c80370a3233bc29d845d00da163402b87ff0082025467481c7194e12d44be4057810201940308ccd0182015c00d88850fc61efc04285070436335c3648cc1055e0adc164809701a6337a04ac03100c2015c0038065199a018c64c84cb0a4631e4043851919de14ec22e8095196a01b407c8041026233a42db85c319ea203c2cd86090f2a12d44774095806e020407c81c1012a03443f287e1205e1f0c43c825f025d01b600380610062148c63c803700c6326407c8099196a01b40e080950b6e1f948178130813300c404380070226018c030865119e605f42af8cf50b7a23da036c06100c600c464c8087000e044c0bc8cb5132a33ca018c031019e021c26984dd05de358c2918f188063001c018806d05de0264056808709ba018c701808709ba018404380070226018c0be88e70ca2157c79685c311ed02b63ea90270fae001c018808709ba044c032806300c2015c0bc88d9022a39f47018ec30a3222f40e080f91e4a14ec22e80ac822b0184003811300c605e446c87d5204e1f5c04384d90062019402b8e7b1c023b0445e81c101f204c424f84a3015b02b43df40e3839e170c09840ad84be21e204cc08709a6137478c4087815a001c0318067010e37f40a6809900c2044c2758f1f02fa239c328855f0a8a3c82043c099015a019c071808709de3c0a043c1fd0132001c056808700ce266428c84ef029a036405f806700ca015c76781151e920bc48ab84330faa03347a881cf0ccd021e0338063010d07f60fe8006843f183447c41f9862a10ba08ac0d900ce01940318e151d9e3cd417884f281c7045422180c101621bb407141158886045418981e700ce132c06080bf0162266410f8213041a15fc0a48f8707d60ecc27781f8843f030c0588f83053216320fcc06700ca018c70a8d710b2e3b3c0678294822b019c4cc852308790266056800700ce026473b81151cde07e403380311a92033c10f882d00ce3524067811312aa0e0a10fc0671a92033c0318ddd00ca39840898955006224ec10f8e7f052b07344ee421f803202fc0ce83c900ce18cc734821f057a09f472e421f80ca019c730821f05ea033c8358294822b001c03380630132377407c80651cc2044c0568955017e00648ab82f10faa41b481380411cfe045417d8d49127618cc0ce8e69079212da17dc0ad013207e603384ed09ce3a2c2918e84822b019c0318ddd01f2044c4aa806522ba398204cc1f90131035e32184e88133045404c80ad000e018c0338e1301f2055c06b9042822b0264056800702ae035c05f80b100ce01940318019001e06cc0d381f91d9a384c6b78e53038202840ce82b70792045484382cd1d5a3bac854821b05ea132208ac019017e06741e4806300ce384c0328ecd1e0204548ab90c90faa3ccc836863309623baa0fcc4ed01590456033801905e20bec17a8ef90c663b6a07dc75f0fa6171204cc0990382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15562aa873f0a2d2846508812d15f90876064830b0f5a087432087a296571dc43cf4b258b461cb2584c007138926a620689a895d71c342ba873694e71ddc5394adf84da1ab2568c3b31fe52b1e25e87d4953f1de45394a9d8dd61ffa53dc6eb0d2129ce25e86ac94e3094c3484a5d867e1d841c447ed8fd23dea05ec089011e02bc05e87ec9473001c4794a2993ca0f72512c6690df21b32510c44f04fa114250fc3df07c202344f24a19811602341f04a138ab63e3a4f5c5ef0bc217ac51449e98b321cb24f3c9e70bd217c45f349e7945a179451c49e586ae0d6401549dd8efe1d843af8b5893530f841ef808d0ea226a23f1c7e31341276e206844e8d5f1abc4a546458c8a14ba4e7c31508550bfe17f82ae93531eb42068fc907c20c2c3cf49a58f121e7a4d0c7ad081a1e824ccc6eb0df520ee3bc82710cd61aa23a4c58f0e9220ea2acc6ad0d52156426045078de2141a473c1131fdd20ee7f185b290570d4420d83de90170d4420d83dc8f0f41d427e40998ee20262177c7a7105500161f380050f5a0bba14cc83b118902163a985ac803b02143c3801d010a0a6430788e6853330e43068ad08323045c2734085838a0a6404241898dde0642042c59b0c0a007437682fb031202142cd8fe51016319460986b718d1202e405860f15be1ad456c480b98ba313c35a8c54810b1d343768ff6803b266400e86ed1016145c23880849333007414cc59b0c0a1da43768188803b0a643c38299003a264a4cac6770eb1264e4c98c3d0c1a2b524c9c60b12fb183c565496d812a0f724aac4990a61234e1f183df06120aba3f5c7eb14e6183459547eb8c16183c538401d803a0a643c387eb05f6234c30586b51589234e35a8ace8fd70a643c3801d0f52234c3f547878dda1e1a49fc11309cd236654e860b153d23561a88832916f1dfc2d988c5022623523f5cac30c162b3200ec2990dda00743c3c7b503221e1a00ec01d05320bec306860f0d6a30da00ec2990dda25b400e47878dda15fc26c878711b10076306860f0dda1ea44698c350afe007426c855511b11f0e37689da89533f1444d836309521a122c9cbd70c1e2a9a14cc2990ad7166c0c244618ce2091434541898f5206243d042998532164c23088b70fd614142cd8a6d047219943e186cb0ad6229a3e1c6ed0f851fae14c859308c222dc30781c5161208e437686650b3614142b588a70fd522de56e860f038a314a2b5cfc5113615aa230c1c508c1164e2c9859b1fca22dc35a86c305f62ac245bc59b1fca2abc35e82fb15ad164e30788b70e8a164c2cd8fe5127d25263bb8758927f1ad436182fb17fd22de3a285930b363f943078bfd0c1e22da49ec3b3101d22de35e82fb189915ae2b584a906c91fae36587c38dee22da0e2c7b503891e1e3da85490cad12a623b81130b65118659e860f14f50a662cd86050fca142428686ef07d606642cd808f08c2183c14c80071fca2482230c5090a1a1bbc3f583eb0332166c04787c3053311840f6878705320d5c25483dc8f873f943e1493b82263f9a48cc779013123f62cd88ef80aa01442d948078dd61252400c7b71001007637687a9100e0072475c35107c9234e37588d2803b145c23286ed0f5200740479107083a107c065858321861cf2473c60b158d236628b80d5002e205a407c271101d234e24a88070a2d230601282ae85df103417747658332107c302874f0f4114de33187650a6d22f619f87650f8d22de3d491070f3a1d3c0c48604915f2d0c35b8b48912f0cd422648858ef20e8243cc2390f7f1efc7b1486b867e3fb43bf4865866e032a430c57f0cb920de2bf8736905b0cdc86f482b8ed21e72413c2090cb5208e11c8821867e0d7a39fc4710e7d206e2aa80ca901f1de415e480b8f5e201e2a485550e6d12a6254873a8f970cb43e5447388e619f23ffc66b0d151fae3da81908fcb16a40cd86048fc71d4417e47e188361dd43d047d58eee1a9a3e9c4f900921402254c08f0aaa0c4425447cb849a0b92177c2ef0f411f0e00389b885330fac28d829905d11efe19f8fec8f0f07b4015809f05d112a60f684a901951d1628c85490b5a16742cd851685730ae42ed472d8ee61d6234fc5490b191a5e05b85168ccf41fc1b0833f16a9193e0f781e91495139e273877e8c971afc3618b248c8f1afc3618ab48c8b145c2a485308947128c55046338bd617bc517461f875a0e6a30ec101025100b6016865a8bf70fdc0e5446d8f4e11b22b9c007138d135600389a488c3066c15083eb0b361184015809d093214c42d980f509a9069601281a4803b00742b945c58b4600aa2cbd0970efd164e3da86568ae7030c28b456d88e6145a2a0c41b0a81151e2bf87b509d115160f6873c8a831dd43d2453d8ee21ac224ac47308ca1a220bac75d02ea125229bc33f0fd63f42293c7530e9a174a283c48d105513ce1cf84ef83b6041c0cf44ed8f963f42002c40d000913ae3c3851689d30cb439e44e793522312272c02b06b213762d2875889b73f44250842e89b31ed432e40058f5a001226ac05105d9123e2be848f0a61134e50c8f6289a315ec24684fc899f074c06544c98d7a313225bc00712b112d6126869089632adc35f8ab4894f093434544a383d6288a183c30b0e7108ae1158307056900163d187a10ee2001224fc0b501660ad4012819c88db) (ReplayFast.packedGroup 6 0x26e405f80b100c601842138afd042a2f9a037c9b9007a184c47288e911f222d4476805b0f02242a02dc5e10ebe24ec7f8403d800e26e405f80b100c601843c084471216239447485e10ebe00cc0b688b5118a230c10a88f111da212c7e580e11fe241ec30780f9007a046c3f987f9204e1f6c0378cbd00b63282223c031137202fc05880630bc622dc4888e2302a23a6410a844708661e82471c237051505de3398176916f019c0318e051e5a1704790489982a23a623b6c60f137100c63b489b9006219342f0877312b119364b889b880631d3c01887810b8f3f942b9459580ce018c78f85c31c0514763b489b2885f0fdc47141f5846e0a22018c775006103864678877119a22640fa864d01c210ba07cc0f90b2a171a018c9b90c1e244c4dc875b0c1e1474018806300c23e2c48b817b0d9f0cfc473451d8eea26e401880b1017e085428e854b8c1e237a28ec77d078e006400781290e5d05d64738fe6806334443b689b9018602fc3d68d1b0a9619040188d0d0ea20bf43ad87710efe2314452874f0c1214142888fa70c1e246c49889330d9e243a018c54b0f32344401887710eea1db468d80bf018619043c6875b0ea21d3c06080bf0032006c37686e70dea0abc1ee819d0c12141428e8175067e22da0bac983131205d44c2454b8eb634444dc80310ee21dd43b68d1b0efe231442e87ad0e9e345c49486030c0a343428286ed0306152c3d183f511c6266c4b7899f02ea267437486e5128621e44cb49298c16183c4944d1b937217844ac4d17817e00643f1819f0f5a1d3c301883f1a171bb40024959800e343c4da48e386820f42368c5ef19b9184630789168a97030c06086d10e3900c64dc8d110eda1d3c4ad85e10ee21eb44b180310c22184c4ae86030c0a343428286ed12d205d42888964806334444dc876d12b6178403380650a963b3c3b68771006225643b6895b1a2226e42f0877112c6152c06180bf00ca3b643208d0b04c1152e3b8896312b61a6c3ba894f0ee2258c033806500c6238c3cb87990a96019c096838511ca0efc78648e380ce018c70b88e3025a0efc4724d1580c60e147024d118ed23442689c061066a0194144800f00360cc467d86eb04b5344600389c71a1f1d3c7f24d0d817e006441f819c8edb34343b685630ae534363bb80071a1a158c4e04d0d8e9e16b42b18007092e1ad44de4d0b89221ad44b04d098b4218d42ee4d078af61402682c66d0dca12343444d0386821f1a680c06500c60ea41a48775074126e60338061000e24544dc4cff8ee21ab267ec7a910d90e261a383f7071133ee37787b7065e1ce2658c06700c2134263bc06700ca018c3bc868b0eaa0e920bbc6e902ed276e3d689da887f1ea463b429b8de20a6a069c0d3087d20be373882e848f1bcc12341c987d232c20dfc1bf039110e63dc843899af1eac66b4cf98cea1302022c04500fd11be1f8846e99ef1dc438d879e99eb1eac32d4cf3981e1eca677c3f11ed933a61f8878e99cb18c432e4ce381e641da670c20b082d337e1a08cdd822e3fba0e8c70d03a1336e1828616882f105c20a80ca99b3082c2284cd78c4a19724edc3e713b505366de8cf3029a380a358c6db05ea1ac266ac089011e14ba669c08b011e18221eac43d07a9334609d8a0c999f04ec2ec8cab0bad33363c58740999704ec1d04cc99e5a170c78f4cc7826e0e82385c3250e161cea2acc77904e21562662c66f2055257e4af860894e30a4c23d449b8dd6126c53845eb998a17ac2f788f4998b23fc2f889ba99871d543a6839e998309ac11a468b8ef21ab2123c671048e1a2a160c2930581241e310845a91f723ec65a8907190d1226244888889bb1ddc26e4cbf811602341f141a5834a0ab24afc08f12bd32ee0f283de99731e2c39c46cf8cd20a4c36745d38d56174c7ae4cb785260f3a0edc1db028132ce11282b299630d2c1bc4c8f83b6041c09f495f88ca00aa0abc14b1b4a257c647414b8296327c0ab8de08297052c0a68cba995f0c2415a4cad87420e740f081409957155c26149eb8ef2329c3ac49e793d6279a4bdc3a10217042c3ac44d789ae25ea654c34d069e00aa653c35306aa00aa652c82506fa0d340154ca38ef616941aa8758993b1dec7f94c9b82720e6a64ac75707390e1e09e83868207040c082875888170d541ce44098812102a06ac0d50a5932462c78fe0991b1eac3b48fd28ba71ddc35442218bb208842e94b478d6a1afc5a34c8b9f3614aa262c463098932265a786c1164d31ae35b8c6a990316142804c7f8af213ea63ec3130745219617d87b310ca10740b2486585f61c243d9862f0e7610744324c7b98c60dda63cc62b05f503562a980d498ef1074387879e98eb18bc3d145818b0215bc0654c73949617a46104c718bc217bc51d4c6f890a16b2636c7770eb2025e33a809696b31bb424590fe95bf19dc56f489b8b3a3192400c6ed0af6200244bc7b7112d1d1e44d8fc506ca0d7c089874716b216ca634cf6118cb12142d94c638486093c0154c5d8ef209c433a84b90d5930e61df826695a31dec5684c318b4612aa607c7a90e120bec39c86870e6d301e19b85890e752f9e0f98cbb029a37824b6c4770cc21a1215ec35112da0af248fc33f123d2e6e089815e96b311dc3424b578cca1b323a4c74911712d563058bc895fb3f6c250c4a106c1)) (q (ReplayFast.packedGroup 6 0x34be19b874101de0a3a695c7750f52106c1f4879f0e060af2694c0770a0505a6377832d15f901060208168810302041474cb59cfa32d40aa8dda82bb05540ad815d1afd34861f58d208c0b074c302436d994e0db2693c5a1050504f609e8d258ef6175a486c7a91219063e317818e9a4706640e74d219f5607741ee4d1f8402196a686c10d033901160778044953b318c1bd47bb92561eea4a4c5991291277e54e82730511247e33281818ec2247a02cc18100b205ea4ecc271051924be047808d007d24b6047808d01160f943ab860892571bc44ef47bb92561eea363c089011a1b1a495c733125e24ac30587f1125924de49b8733136d24de30587f1137524be307860d0fe227623ddcd0d126e1afc399892f0f75277e24b8cd4926f1ccc49b89de8f771eec6864d1d892202a268bc0110042345a497c60d125d24de30689369a37022404690509a2f0cb412d49478f5215ec4a34d138ea61b7a688c3e7197d2076200881c9107023c04688829a1b1e0439a4cff87de0f9c0ac4cf38ed21ec266dccdb18ed339e3358cfe98ef000463b4cdb881a0ca40ac4cbd817602e40ac8424847f1d4411f4cbb825a360216ec7b705b923ae046808b083623aa650c5790a01325e3bc8c9498ef02240468c7702b20fbc19481670f120ba263bc08d011631da0b3c3ef02cd325613886ad0eaa0e72000c08d01160eb40008c7787ce0f82200c08d01160fa420049318ee219cc4984c398052009c1ad42d5892e0b5414d49958ee226525cec0270b4e1f4630487d10c05255604e83eb0dea0bac17682a101ea25540154a9195222e74547c60f151d2a46306860b1521236646c860f0c1a2f1a5f3cc250ac6300a311c5090c46180a006c08d011e003257ec3f104920b9252cc50b0db11f7e3ef8158940f1ad452c49d3968e2cfc35c8b4091ff23fc52649a7865a0e8a4cfc2091871267631e818e9337162c4c149978e1e1ce24c8c32504de0a324c2c90f0e6d260e103865e92e71de41d2497186820a4c1e9496f8dd219cc36d47e383b2074c3f149698ce61c4436d45fd83ca1902238c4710bfa145a4acc7ad07de104c0b34957881a11324a9c41b101d250e2cd85af12771824056860291ff23fc527892914961e0435f8a508f0b1bdc3c249338ce61f5625e87110fa924c638886a691ff1bb44dc88ff19e524a633586f11fed24863888262923703ac107491182260b82487c55b19b524363b9863f0f4123e60ef8cba91e31dc438886a891db1afc56b48e98b321dec09c85d88503166414048b785c2034e02985ac808322dc02080d291cf1bc4348411987520462472c57f0a51238638080a2916f06cc06944478e9e3252067c77715be111c0154071819e01c2455c71d0ab61e8242dc30b05690afe7af83f710b506b632b80f30cb5034e6a281a71a7501060d68e2a807300e415f804101a50546486815d02a2380a435c86b02ba05446fb486b992e054c67347f9804a04a23f9c0fd02611f6e0ee83db001112ce34a8fb688bb117429d84b287a30d1c1e847d183be067234cc1e30289186675e83851e19171e5678a0703e62a8a0edc10703b511ae2a8846b224101be372806e8b871894302414381fe050a204c1e10289097e1f3840904be43342264319827205fa06cc0d9063201c22cac05504b5129e1f4837c888f19d425f86ac88630c4c14642bb9ec216b20ffc1ff0822112a10bc3ed042d0ac61d38fe8842f0e9c08c40838c6a020a0fac2f1042d05d60e9819d003203da0a5c2b1055a08cc36c40c38dd219b4253406f8cda1b6a02fc7030e71016e38186da807b016c4dc803d11ee1e044eb85ef00c6018415d814c80b702fc061805b0f5a00c401e87811372275c47b85ef00be1e8432082bb1fcd017e4eb895b00ca0184218841312ee1d840fa886a80b726e401e88f70f02275c2f7895b134e0f1c45a89910682017c0898ff115fa1d7402d405f916a26444d388f7137202c405f821513ae017c08b892480bf0d040f985ef00ce3fc457e8da10d32016e1fa8c7713a500f63c0803d00b60cfc3b380071372017c2b988f30da2248202fc9b900de00f402d833f0ece017c096890b02ea052a213cec3070a3c42037c5e10bc6242a02fc03d0702018c70183c70f5a01946f78061193e019c70a805b067e00c44dc806f0f42388c1fa84310c3237dc3e888dd00bd01be06180bf111a190202dc03d0ece0e0401889b9018602fc03184b711ca178c0968e030f0225ac1e38f671186214c037864104c2124402d8960829723844dc40e18dde3e9a037c7ad0f4226841fa8953068e0e2a02dc6bf0d6a25a44b187091a2500f64dc80c3017e02c401e86410f0201bc10a80e111d222d402d40e180c601842f1814b0b36038445a84271fca12da213c5c70bc6001c08d8fe5131903861e3897303e639f2037c03d017e030c320800700de22344ba405b91ca242c02d88ec80df0eb4455403d807a01bc4dc85e3017e02c421380e1129e05b44ab8433842a07cc07c44278062109c4d0816d12dd109e4dc85e3017e02c403180610032003c10a812902ad03e60338063084d03864dc85e30b2a00c405f80b100ce018c03080e101f208540a5811b136607cc213cde10b863a3208dc75f1fe103e603180610f5a05b43d0898b08661d7c0a58ff081c311b41fa80e107820ed44b940e18682) (ReplayFast.packedGroup 6 0x183454b40eb8276044202bc78d01d6015a545ca8b0c1a2e1a348caa70c1a2f3a12cc22904b21a421b6c0bb194e0db26c3c241049600aa1b6c77b203e0db20d6c1ad041a196a10cc42d10e221cc42588c7043136160d5842c9a1b044404b4c87990e297a341cde30d0637ea644c3eb1b051c9e1fb83d08c97192c64447218e4239cc3918e968e431c9c3908e74833b34347e3819c9b07168431a818d0ee601d42eb4d8183ba210a24fc49f05c51596018856491b7093453d46478c8e2b6a0e3c3d1079e071c80788da8a9b18f42a64d7f823a048c01543cd8a560f34294440381e6100a03cc3bf00f12e762868b9c90fb076443e4c0f981e1eca10ec0c50439163607a858c904f1ee441347ed8dea1fb26abc0611aad272e3d489ca84ab0fc412a4959875a2562478c67311e101c6017807080b71b8c02d41ff875e07fa6b2c7ab1ac920463728810933b1dcc4ce48e18dc6238245bc599116d25ee1aa897a981f2344607421d882a08724d4c3e713512bae3d48aea8ecb18ec3b247cb8de61f2a247c09b091d0206040828c9afb01447ee47f38252014c13041c7838e1fca6afc6011f3507f63a781fc9207240c78e4cfb8de215e42468528969b04941704b4587ee259a2ffcfe50e9e3f7a17ec7570e9e26842ff82fc96630eb41974a778b321772197c7ad1abd099e67d8267065d2616384826292cf0d1c3e24965828203fc8a1495f890216b248cc26f04e21c72279c77510560d4420d84f288db11b43128b310c1a29da472c66b053511b63d5846c8fdb123425a461f84e2187a238c65704c214640fb446d88e211b432b865b035a25944b384030fda0bbc5a647ed92ce25940d6865b0cae100c41a84711689100e2a7840288db11b46a48b45169908063f685ac809f15142bf86ed0f6a080410381d10f3a441c39e87750606013c212447188e20712027c5450afe1bb43da8189003a2394296804f102d22b61c488ad1ebd21862ce8cb518c915163da886088e315fc3da86ed0e6e156c37687b50cbe151429484710b591516376896512ce126431281d90f6a035407b88170e1e1512483c0e701a9225e04e80d48fd318c431783270f360744105844a8f231d5c1a88353033a257a2c6c54f0b191b8628887890dbe1b743a987910c05150631d86070c0607743a787a48013032c31c87150c0e180c004874f0ea626842a087a5094a1b8232cc7751959175617682e307d6216a133c54f07de225c13380f308050ae64c287408077166c39982e10c42241c01d88b70202157c23285190baa19643f4807505720d4448c84408fdb195c3f6865a9af7176407f822086c70d041b14d79825a382a6bbc30d04e535d61de87c8874f104c1d34d5f9abe1e826b9c40d1abe2682347c6e50d1d255e3d683e712ad22e61a388b89a4f18d46934d719a861d4c1614d6f8f2e1aa26b6c5e1006500fe0fd803e9ad70ccc22a4d69996a19f47e180150251359e2cd8511127616ca6a0c66d1a861bc4347882f044a01341688d409acb1dc431787190f39358624688e69abf1eb4227844d121e1e7a6a5c5531a95068e0ce81a303be180a6aec30d0fe908f605a823c9ab71ee441f4d598e06098a0b5c16b0735355e07585329a931dc43d0484390861e8269dc0af0172084a512c2931449171608285c4840b34ec30f4079840a01e254ec3bb024a16bc3ab859d0b3e2a72652c10103a6067a635c7b50889319e3b987a90f3d04be36f851f05d5038e071812f18ce1b0c35e8c6098cf04bc6358c66929b1b9c4a64c6b8cfe04bc6354c078a221bfa5b2c67b1a85273637482a507d60baa17cc6ed05f1272e381879e932f16642ce8558864b1ea41928996865f1edc377832f0e811586383856090770fc4652475b8d1a1a443aa878d06f90eae24c85b282430d241d5812106f51d0e3ad875d186e1d0c3b08b6b107630d43af8c171aaa1b0c5f8475b8e8621043af875d18361d845b2883b18321d6c3d5879f0f3a18c44e689cb0c5e108406586c317ca301c35f8d489aab12f46a9c2710d5535463e788cc9a9f15fc3a04d4d87e2092408c43a787da0d2410b83a720fa11326a5c4650a2d2dbe209882890ab1e3442a47438ebe1d743a18d490e12352a3a1c75f0eba1d843ad86bf0d8a1d0c5b78bf1182e2dac61a84bd04e21d8a5b7c6c50d7e1d7c1ca8c190a0e2f923a1c7bb16de30dc60d8bf50c561eac414831108461d0a6a5cc37072a306a6a4c4f118750e1e31f8386996b009c00b81289037023c032830f1035321e5748117169d056e3c4878d089905562458530829b05340aa8d8502b632620aac155029e321a5a5c74f0eae0e7a4cdc7ab031e266c0654b45968a1ae45a5415182a232d26a3c33f19b912e62cc818488eb143425c84749a8b049c47e84a69a871444431425584aa049c1be4d41814202d40748fbb055d31a6634802a9a7f1e2460ac529112714bc3ffc0e9014106960e981a5056207223cbc7550e9a0e7230dc6f3049a1ffa201c3110c350ac6080819e821f0fb415840e381c6100c0878c14894f0d2c253400389be000a347c66d0d1d1a963cb87588d471a8c3528758812b224c04a83e491131e743a686d88e63118c444458d8e62163269ec52508e134ee13d844a9a7319cc292410b8212042a69bc6e91f4d12be23384ae9a6b078c0a04d338f520622698c55308e1))) (q (q (ReplayFast.packedGroup 6 0x1c4ba854b0dd6117c0a9805f1385054e2a5806100ca0a2411b882110921efc003806700c616e450689510ede270433488bd0b1e1ea40a945b9800e26d42f089b90f6a15fc21a445f806e10c400389750942152c26880c1017e019c031801900360c4c13e822309c60abc3aa874d08be21c4462842b1ec60fd41fb898d0f5228346c587a1136a18942f089b888bf10c400389750942152c425845f1fa1152e00389bd000e1ad446889c089db0eec25b44a1800e10c44e284a109b71afc4de44a18862001c4e2806700ca1ae467389c088bf044c16a445780ce01842fc443180ce018448a43858d7227b219ec6bf0d6627da14ac6bf11662742109c06500c639941c28de082fb1eac59540db81b615e449340db8c2226e2066c251051500de01b806700c2036c63f87c902fa033448580370922240435a890511a21afc48440db82fa03342a589b8819b033405f80b100c60184109817e819b117c06680db00c2018c0bf8d9b02260cf206dc0371b3604944ad8d1d1346258435a8962819b0184031817f1b36117c05f806501b604944898431019a253c0fe88b508ae170c14a40cd83ce00dc268806700c214741fa81cb0b8216fc0668f208863244c2508625052b18344ae40db88be0184031803702fe079c6cd811300ce10c414a84a101b63322250c06700c637f470185bd1c090a560338061019b033428040db89a2079c250806502fa019c03085c10b7e33b475e8f21019a3c7406d82948943019c03182191b2a37e2218c4d100ca01841fa8618867b13440f3806500c610c41cd877507ea0e84216833d094110c6218891709b61eac32b86250c1a25e2218c4d103ce10c222fc17d006e132c3e4806700ca018c0308d9b02fe044c09281e712d63e2c32187b113ae238c4c5833f0ece3f4442484ed07ea14746fe8c991bd2380c2de85b90be634543e38891019a1a7422f887f11623802276c11309a21f24276898a91c724e405f806500c607f445a84570b8618344f047b180c2018c0bf83951f1510c603280610861136e2bc803682fb052405f80b1041a018c0308150806f1344032806302fa0e6c0fe83f509b600dc0f3806500c216bc0898125096e186621688711096238c1b24037806e136e031806109b505f6031806102fa136e0bf8151147105f605f80b1041a079c003897500c601840be811309a201940308125096e10c621884da8a3b147403380650c320e142e08ec28a3b018c28e8df90b823c4228ec06700ca018c30c8e0689a31ec426887c9136513462688da71361134626888d1135d13563778ce889a3135428e806700c21ad426889aa8f5f060c2e1451d93661ebc3d8851d0f051ec66d689b111a226bc3d88cb10d6a26aa658cdad136232c426a47b18f6226ca6d6c7b11b4e26ca6d5c57913711ec63b487a722621ec26d3c6b9135e1dc46d34da98c56157a3d8c3c5077a1ec401e453d80ce019433987110a79369e03380650d7e1d8c4d54da587d20be26b9c3e7081a28646b94da38ebe1d844bb4da1980a1b0462f4d9f882e0cba6cdc06100c605f21c1c12509ea0e0a42bc8570711054e3b981530bb12436211890c9b33106c4e54c4f989e0a4c5d244cf8116133a309cbcd17aa184c5e24d9787d60f726c9cd930c8116a63d58cf68b4f1d642d485a7005534363a98d0c9b2b17047864d938f561e7a6c8c65f03b2195a32dc7ab0266196c20186569b1f162c39e428584d60a126c6c6e90cf60a8c36d480387e2200a6c5c19f07c9362617a9001073933060cd85a90221243e33c867b1afd18de20683e707b9116e00e81f6832f065c31b845a8b6f1e7c48787a088ab16dc4f38c050bc628da0adc7b902b6338422a4c898f6a15fc241c7410a5a039c036405f8f52017a12cc6f304b2091c24140d793ce29045f785ed184d02b606b80ad0b5d01b6296806d0a51320e3c5878d065a1ce25bbc6251a912446151867b198121461518234900b16b42da827f0f83167c094454d830a1d4c14d44c3854619ec11a44b59fce264a1b0c48b01c503f63c5878d065a093411180fd0e710bc63068b32837f183459640fd8f161e3412684b5086a091c07e40dd81ba0e5464481bf132508be0ef81a0838f3f441178726837f1e2c89840dd872a32241f780dd11b104c62cc813082a71dcc231854d098504c62d688e905e20a0206ec78d122206fc098836102a6183c00382b70b6e03741ca87bb0d8a1af436187c10be220146268b77149a091c0e34805981e186c62847c1991224440df813102a6183c7f8860d0e85054e1b0839502a60d84644878d0d7a1eec362860b158a303c564436199120d8430785630c162aaa06ed07f10a2233c06e8f62863301f418c436186c20e543e0860d1a3a2ab23e0c361072a322468e8bf086c30e5464483610bab2b3429fc60d18690d861ca8c890d6a0d8456783d18c1a30da1b0c7bb06c22ab43068bf086c316643bb89b901520b842408493097a2b7c2ec80ff00550bc62318caa838f166417088e90a7e35fa0dfc39519120fc43f541538d861af4566861b159d04c664483eb072a2a4207ec5230ba903763b083f7068e1f041b088491096214c82f887114ba0f44216842b05e206fc07e815301ba04c40e388050d7240f2544ca890c1a2dca09ec62d02792e1e0a98c8284b309643444a49949218345054a979746) (ReplayFast.packedGroup 6 0x8e4557414d883624f2085c00303f5036e31287ab08e1035e00186250ffa196c06040cd8e2205da060c625095902fe0018c7a8163000c1218c630cf2169a042c513001101c6373883e80cf115406b405f8dc6017a032c9a10e9e0f9c3018d0b1031018e388883480c30efc22540318c4a33d2017c6730e221b6c3c48834803718945dd40198f6a3fd2007c0ff0281001e08581408007001c00183c10f92001e00d800f11be1db400d8007001e237c2af8621043d003e001800f076e018c0308151000e006c05f80b11b52083a007c00f0032006c09482e1000f00c400780190036001c0948065005e006c0f88003066a242406d8a388063003c00c801b000e04a40188405147100c60178003075a368c0f88443001e006400d80070252019c018897680cf018c0308031124a256c6a38117010900c62f48030805f003c00c801b000e04a40f880030652018c485893913ae25ac08b802f00ce0eb42b98d611316250465d40678036242c032c06300c20532017c1f1000609f446b81c30e5d001e0f88003066a019c03283b7000e0c6c16c823f005e27ec19e89f2805f07c400183b707da001c1bf806500ce0b6411f81f4800f340400d800f00060edc05881f106520284033806300c2001c060890b13ae262c2b9812d1bfa3264696802f00e21f5c43d848b1bf6116423c40c18036000c0f8833501820574066890901b7115c10940cd803605740f88003066a17a44ea84570d7e2742060cda3000e1dfc46687cf0182036c4ba40c18036003c00183b7016207c419480a10182237c47b800300c6380c6b1851d086e06dc73e40c18226000c1db81f100c601840a8800300ca079c21b842702bd00c6001806300c205342218156803700c400d84570ae5006e01881f100060ca41df806500c20a2c007801b04b6000c1df806300c2030409281788183000c104864c8063000c1c1803103e2000c0328061001e006c19483bf04b60a2a018c1f1019a000c0338065066a0efc060803108ae1d8c0038b090d722702066c00300ca01841dc80cc83eb09440018335042a07d41c282158d6a1afc4fa41f580060cd412889f083e307c4001806500c20efc14641f1842a07d403080650512019c27f88d7003612340f88594842b07d4001806500c20a241468237075a001c2b984b712ea1efc4a2815c83eb000c0328061076e0a320f8cfa7000505760ae85f10bca23da0aec8f30bd226d20a9c4f506f1053e37682dc81f313d41be40c18006018c030820902fd02160ae8b87029d00f61a58636806f1d5c2d940038182001c033806103ea1dc445980370006140426d89c4800700dc033806300ca07d406087710d5a28344598003007a0214003806700c21afc48a89bc810b054c00380bf0162271448489d503e217a482c80f8807b000c01b806700c601940fa803d01821dc43568a0d0cc214f445986ab0dee054c0038061042a02144e289d513f213fc7b385e90a3223147118ed91ea23d64452812d08ba1b3481f9094810b07d43b8806700c601943568a0d006e0a540a980c103ea00f43b888b300ce01943568037000608542ae86610a7a1aac37b800700c23d9c2f486bf118a232c68c8ed91ea227bc45287cd0d96021439442159212084e35f890083e3079c0a984d1121207cc67a89b88007157401b806700ca07d406087710d56054c00380b100c221f43cd81f1042a271427f8519000507c6032806300ce08fc4b986ad141a22cc0a981f104260bdc14a42139d061afc109897e83e3018c484898913aa17a40968de08007019c031806503ea00f406087710d5a283401b823f12e6054c2688061042a24244c489d503e217a4096891d1c16387464f8e1507f214ec001421580ce018c03286ad141a08fc4b98da311661aac37b829509a2054c03182f70efe232c3e687290d7e10a44808d7912fd00de033806300ca07d401e87710d5a28343c086ab047e054c01b800709a202c403089c7121623744eb84ff0a0214641e28433042a21f43cd8157123a25cc1e3898b06e604b46f38e0b1c3a38546f0821b07f60fe429d81f1119108563c08153121602fc058806300c2388c2188d19042a2262219c78102a6242c26880bf016210c421989b888631e040308067000e32844e343c58bc636aa17bc15300ce01842f48915147107d601e80c10f0201840338007138213fc4fa848d067a27b2060c03d000e019c03088d11a0e2702042c53b03e900f63c083c5010a054c00384d1018202c40318061138e242c4f9803d05ee07cc4dc845f06761abc435403d80c2001c4e3869302a601942188289049211dc4fd845f0aca00f223bc693067910c6196833d13f50bde4f9866300c2019c00389c70a020304058806508620bdc144443193e6252c0308067000e271c28084ff08ee134411b8685114221dc0fc857b13f5053e031806102ba324c0a78c84878b019c03085f9010a1e042b940858d6a021435c8430810b1ad400384a1078a26f4042876e89431ad40a984a11472124448044a182a6134405f80b100ce13b422f89b9042a17bc0f984a1123913b600384971379128634d8e8c88bf019c0308c808863001c0338061138a17e44f843c580ce018427f4153806e0ecc01b80070862054c1e289c682a700dc21884ed094210c406080610036152c0a9824d065a277a0a9c4a10862)) (q (ReplayFast.packedGroup 6 0x28bc15e815d20f61ad44248a3120be1ecc60783f50dc611ec1498a32810b06440428433057a052e30786ed0d6a052a219c191010a1b8219ec60f1459074e1a482db046e093c1218459000625b43ac4191955e062615e893708ad021604282bd0f5213540c481251fce0cf41c24189803618340168a2a810b0d743f48a030037219400d872f0036219415e89370c1e2ff437686b50109006e43282bd0c1a006c0c48bfb1b4a10ca0c4c2bd0f52006c0c488650c1a0e54321814903a610cc5f98af5163e1d0c2df8239032110ce219862508b5074e6d282bc803721943068149057a1ea400d8bfb0b361894376857f0c46170c2a2823d099e03c43a0401b90ca183432182bd03a62ef45dc801b05f61ad45df41d390ca18341ca82bd03a621ec5f2862505f61ad45f5487b83d21ea42f4875f0b2e0c4c436c6ed1a9d074e43281e90c1a0e540a482bd0c322fcc5c785fb0afe0cf42cd862519ae2d842e182fb03a61dd40ce486b8e061cda432c2bd126e2adc55784578dda115a41dc29316ad046e089811a8ec713d43b442bd8ec611f415e482d8c4a26da40bc183030e1ac45fd47d78caa1dc417b47cd8eea0ebc197406591561e7a01ec06500791d8e3b18a990c1e18345dd80db17711d8e3b18935057b0af43b7cab50c1e183460180db17f10af615e876f0c1e183435f8da101b62fea3e3c98301951dbe15e860f0c1a2ff406d8bf28ec71e043b787c70ec61dbc3e387290c1e1afc602476f8f9a20241ca87ab0ede12c43d887cd0f560e543b784b10fae20263d587650c4a06b23b7cc09155e302c30c876e8ffb16642ae47cd8f021f323f4c9230aca29ba3edc4590b5d1f363e685b10fb61f3425886bf0ec51f6e39487cd805a1f343d88ab48f9b00b43e684b10faf183435f8bfa8f9b00b434d47c9981618cc5fe47c789621ca23d8c60d17f100b63d5859b1fce170c312802c857b12c455740b181620af23c8c7ab035d1dbe5f48a2f0ebe07a42cb8315035e2be23b6c00707351da635a8ab08ec7183c601472f8c1e3012394caaf0dc3183c5fe46b18b36170a357ca8d0c1e2e32356c2930269044608883ab005516c62d88c0486570c7419580ca8d3b2adc3068bfa8d372abc343c60d17e5024e3d181d701251a163b887110f49196e05b80c70419105e2098cbd082d193638e87a28c6f1e84509879e8c432e5c2f190608c33302c51785e917d1185e242802a8b7f2fec51585e917c916a621085a885df1da42df82ee8c230fdc0f988a312cd0b7628882dc8c0f09b444f45e38bc62c9a301c28b0c060a1a024c28b050e0124301c0ed00fd087e10f8b968bf313a432f45f38ea6265a2f1c23915f50ce62df879c85fb1eb431882fd19b2074217ec3390f5a0c9c0e88c74800b0bf40028602807b10341db803d12ae276c6918333041d14ce19985328bbb082c32f41a58416032a032c03d0c4a019201ec40d039e00f41a583b712ae276c2378323034913d617d863109e911163d484448b63183c55b4003800616c2267c003099d17460018d9e8b4f000c2d345c5800634322e0c0031ae516fe001865a8b7b000c48745b9800635f22dbc0030b6d16560018d868b1f000c6bf4259800609621b6c00306d9160600187908807000c201457380061fa2197c003065d013e001804e8573000c15c42678006099a2b4c003105900fe001803e8acb000c54e4561800620ea2afc0030b89025e00180968abb000c636454b8006266a2a0c0030ac112be00184ae8a7b000c634453b800627aa114c003045114de001895489cb000c27245338006438215dc0030575033e00180ce8a3b000c51444178006105a289c00319c114060018ce284bf000c12f41d18006074227ac00310c913b60018ca889d3000c2c044db8006329a268c00318c512de00189e4895b000c50f409980060262252c0030a65128600190cc88f3000c30b4477800615a21ebc00307ad10e6001843883db000c0f640f7800603da0b2c00302c9029600180a488e3000c343445f8006439a193c003064d032e00180ca88bb000c7b4402b800600aa22cc0031ec1115e35a8c0f15611156608853716c5110e33c8b24886f0a9437042838c4a0a0a0a5c9bb010b303c5ff400980061bb43d487030dfa144460380850192150414f81ed10120022064c6ed0e061444603894d02961d3418489ca810b000c06480b7018e0212219c7030c4a03040bb91090e9e1dd402d84a50b85029e0f48117014d10c635085dc88530e4420444278dea3e9a14ac77505290fee00187f10afe1bb43d4863103da1cf4381889703a10fe63a88755069a272c7db805a878b2ffc4c28b5e87830ad442d83090f3d0ee63d484d4874f303c5fa43858afe1bb40e2865f01aa039440b806d002e3e6a19ec0030fe215fc37687a90e061cf419e86310c5e20b219ec7030f521974884879d0eea1742194c57f0dda1ea438184e886370fdc2b342f79eba1ac216ec6e70ca90a5600184131661087e5c786bf1729086e3ba83a6842b09c447841fb80be07ec39b421380061b8c38187a90e6e017c37e88890db21a1c3a689ca83f7000c3ba886d0d0e1e720adc0030f1a367c199815a83eb026c29641f183e20f6c16141f18dce14443cd86dc83cf0a0c3a981c38a22350c3ed860682ef18943a9874d0c061b4c060415d942e08e4517415194de) (q (ReplayFast.packedGroup 6 0x35942d481bf082605b431880cb057b082c1d68333089506fe08d8455037e135455d41bf8b62085408d86c5057a11543bc85a904e2178c6b28c5d0a2e0d743dd855108f606fc1a483a9073a0e8432c835f03b603fc4ec828b210e0f5c020447b8ebe11ea2f1c7ab06a2106c3f083a50c62076c0a083e5004a225223dc47b19be16fe3068b9e86bb09c43bc811b154228147b388cf10ee0d7453a8349075235341ce8a6907ea273a1aec35d091615e42da8805009614aa2d8c6c5057a046c2b9c5a90f5615ca2c3c7ab010a11743e345738ef21eec1388c5d076601f423689d90516165419d8f850b0e197a2a8c5e908f513ce2f48cde89ab183460c44a98902163a247caa10c1a2f2223dc60d14890c0e3bc8303060a35ba236c355198d0ce63d5833888af1dd406b44558ef2035a21fcfe7188110e638d8719019510ce20987cc880f23f48a043d38efa0f162b180e282c335b446687cf0ebe317413887bb03e6165c189828900d201dc0b084db025625ca1a0c27107361de41ce840b192a1eec62e84bd09b6050403b80c5016627641458595067508063058c3e8237046c100825e842f101c1d6880e8403085c566411b823604de3078ada81631dd420d80b109e5046e08d86b90c1e2b5c4a983a914ea1b1455786b915ae254c1d68aa1076628140f985ef0ef20d44305848b0ac62b0c55d859b0ebe35b43ac85b30b2e2314330867302260c5439188a515b2086453486cd07ea0a446cb411b84020d0456d8a93159a2b6436286b9155e2b5c62e877904e20f14550811b06920ea46a683a114d2362409b8293042228140f98e6682372b3453a860b09162b0c2b1859b11162aec08d85b2878b0d0456d86b915ae1b1419e8aae86830d04362801b074f183c10b435f86623174138877900ee01ec26d839d0742108423443418c1e314219ec3ad05650cc625d87191aa504de3dd807d024204da10bc60d111a30d2087c349021e085c07f83a08567317413887790f761eb4209816d04c60a5467b861f073a156c3c681e309b6123c06540ab8d1602ac2ac4137856604dc015432992f632b217bc271153d0ace135824305150486127812084031df4100821501c5097e5fe86c518a108061008acd0c1a122c6b38c34842f134410b42018c1e182c2458d67158506463738d5a8313166c31187b908020d2c1f38fb1076e3ee40cc825f041635aa0c0c50f1a7d05461df8438829f1bb4198414b8e020cc209ac33510d903862cc820105c101861048060815b166c3dc8827041202b432f86090a221d12060c1251fcd028e38988810aa2028a04ac6950565013e1a881e303be02541d2401b8f02006a016c6411085006e15e801b0f8600b455b872f005a2e5c60589c900360af41d380e116c62bec1a38ab7102e0be41f68b270bc6013c3d98c110cc618345fd859b0c4a12a4884885f12e2304a027cb2701c20fd4310402d803600b43e182bc805b062400d82bd005a013c1c080c10c1e1ad41e240c1857a006c20987b30ed1013e027802d0312006c15e814f0322052c357860f15ee2fc459081350472166c0c187470182063430488a705ee14143568c00829f0af400d87df08ae06220a5c01b029e0af2027c60d009d04d657b8b21047203043ee9060809f00b402740c18d6a2ffa027c60b155900b60c4801b057a052c0278151005a05b441683a6805b0af40c0802d068e0ca409a834704720d7c35a884920be0cf43b887090f6603041fa8a7117ed0cf66068bf512e2166c3d7413588da04d458f432981c20e5417b832904721ad419e8bf485ef1b8c38187710ce60bdc470433d8b3618942e1910903060fd4830432980122c7a016c02d16b90606070802d15e9054615e801b02a21fc41d341518312013c15e801b01c20e54194833d030218345378aa902a22acc2c8891e83030af40c48395009e006c0708329067a183415e86e30e0629bc55481510b22060435a86610fae2ac219ec60d14fd0ca63068a64809f0af4027801a826b0a4c2cd86250b8607dc0c1850507a61f6409a414b857a006c0c4814b06522e2c31282fb0d6a2e42194cb11072a2e244c782bd003603840c485f50b220ca43c68341067a0e9e0b68263075a15ca1a0caf104721c0c6ac8b5103021ad433087d717210ca64c780e118d60ca419ecb8915e22e2c5888b9316a2164411c891e8653104c0b682fd04c506260c487288323038415e418983122c8c5c789bf00360af43d48aaf01c2064410488270c6218bc32f83270b16105c0304191872a2fa43af8341145e186466e418980361ca40a5c3ed05f20af2027c3ed05f1006e0c4804f1816006c51b82bd06522c9c2d889c9072a036c0c88bef17f6052c08985910eea1dc422a43298312013c00d884d146d06462d7874f029506260c4804f0b610626027802d0d39052e3d480850321013e0278329057a052c0c443298e52013e02782bd0652036c19e86b5126e183437683a6867b248c3b1432981b61a6a0c8c43f0a9502163188d1e809f021415e804f0f520fcc2e5415d8dda303a027c191057a013c3d486ef02ba183c3c786b5067a2ffa0aec7a90dde1e3c35a8432809f0af40ae8085005a24dc194804f07f718bc1fd443395620cf63848c8283232abc370802d0d0d0576042801b057a286c0ae8a0f14060cf43d4832d0dde353a0aeca1711ea) (ReplayFast.packedGroup 6 0x16742d643978de63e9216fc253048a00aa159cfb309f10a363dd868d0eb6099e3378671066108ee32d865c842f156c32b413d8b3204f20ffc77b199d07ee291873a82f3125c229414f8f76331424b82df0d1219c42c740698b0615c406540338f7600cc03487b50eea063c10b811b8eea108c31887a081df1b0c264406980d200cc11d87a901de313435e801b023615ec3768b590916269c0a6c46b0f0e14c208dc069047603bc0a68c4c81df01a401980ef0476183c56b8ad90d7a19a400d81791576053c5028f67118a229408d8946829f183c034803304762b5c35e814e82f301a411d860f15ae053635e82b281df1ea43dd86e30e0607ea034c77501de08ec01986b50d86006c133817918aa2f4c56781ff149a08440f4806916720ea41a48d4d160a34ac6c4814d174d01a635a823b01de05e45e98acf0d86006c01981ff149a158c61185e91ece354403441ff847607fc1e8417980661b0c00d86b50f5203bc11d828d02f20e0c1cb860f0b8e2af43af8c7d0b2d0e5e2f785e11479099e371826687071b0c159c563003505e635a80ef047605e2146c0330d86053e0a7801a83ff01f41d987750f76166c0ff826b044e0a2a13fcfc31945099e3ba87a90f761c0c4e584b10e6d07fe7f384a904c1058e3078aba80d307a408b81630af62d64245806908d613f20bcc60f1545053e2bd848b04fd04d63078abc81e71ed415940ef80661edc09a8033029e03bc19a87b70aa21eec208840f0a9e160c06540ef81de00cc1d683350896149c079820f03b205b20b5c705064d03be0a780330f6e1eec1d7838302d6103c2088267066a15443dd872b0a9e100c06580ef1a5e0a341cb826b02f2048c12d416b829e00cc19a81ff075e112c2808991061e05aa2a8c6ed0e8114063dd85270a02112a0a7c14f0065149e3db847108990d7e1af83a089e711643ac44d58dc61c0439b44b188461084203447b8b361d620bdc58f02f511c63c68ccc88db08fc0154457892634a2203c5750b12032a1e9c78d19710e4602582ec870f0374175437983b6073a1afc3490722050407f837886831bb4644433d88e21cda198c12709a90c0e17b85af0b5a12142c742f78b3a11642c784990b690ae635586a90aae33e2159c6ed120e21b211fc0d30b5d07163dd87b50dda15fc0e282b9108908ee019815d8f76057210fc7b50dda20da10bc56910d90586234817e829b0a4c73341218c1a305a08dc6f70d9614145ac40778b36101a02acbd10c1e2a82019c05507a600ca02ac77d0066046c36180550d7e115c05484b100761ec202ac77d02361afc36180551806183c258405580660bdc3a98271097a08fc6aa87bb19a20cc438d83870aba032c03b87d309fe03d402a403382361ad435f80330efa038c570888d01571834622405988ba1774065403382361b0c00d805900660534138877902361afc055834907520e741d081e112c902ae44682f080b300cc02c811b0efa1eec05581610aca192a055c3b304e21de423687bb0ae6192c1a48121012e02aa019c14d02361afc361823b0066085c0a6811b0d7e016427886c30efa0acc1818a3509e6087a181c033042e053408d86bf00b213c418185e9111a045c35f8ff10c1a2e82181c2b302361afc06c814c856700cc02c811b0d86058400d4033829a046c01986bf0d8608ee5f6860d03a7223460e403382361b0c00d811b0d7e01640a681d3006617a406cc88d047500ce08d86bf00b205340e9888d006618345e64033829a046c35f805909e21b0c01988cd119e1f3c43b823b022e07a406c423b8c1a291a06cc4e70b2e10b40b1823b04720bcc06c41d384e21de43dd83b308da15cc2f985af0b5a048c04b855908c61a2a0a6c11b0d7e2afc0e9811b0d7e05342f48a08829b053410b83ad02361afc54a821504c625645728f7114d60a4c77141d3829a016408d86c30efa12c40b0c47b0f7635942c3414d82361afc55f805902361afc3dd81610c8e2a945048f67118a230c467884b10ee053453c83a906820fd4215831306be27620a6c6bf141217a43af82710ef2053454a85a9042a178a0a6cff1192205320b0c05902361afc2b98646829b41ec3408d0280b3046c35f86b500b2315c307811b0d6a1afc02c8ae0821f05b42ad826280b3046c361801b02361afc02c81bf029a1de43dd827118ba05846128a4f0ebe074c1d68217021e2ea466f8b3a83a71d7c35f8a4f0d862f547b381e9119a233c2cb87cf10ee10b41fa82f306820ea459d811709ce058c11d823901b10586307814c80b31de43dd827118ba0ecc03e846d13b20a2c181859502c23e1419d80b301ea016413f85ab0b7105861d982b2829b053408d833d0d7e2b4c5048abf037e09c43bc87bb154a3d9c462889d0c162b242cd816114f20d241d481d3074203fc32c41619ece233c43b875f1fb60fd424581610b6608dc49f41bf837e30942f48a4e837f17bc2f08a3e829b046c35f8ad3157e1d7c2f0877904e20ecc23687bb18ba01f4145859514d62b4c4ec8303062608540a682b315ca32cc54a8aa506760a4c2cb80f50c923b8208dc1bf072a046a22bc4bd105218ac29385db072e1a2a02ac055051106fe08d81bf15b6115c22a44d5823e00aa22ac60d188106fe35c81bf08aa2b5a23dc40f0646018222ac77d01c61ae41aec60d111a30fa0dfc11b0f76))))) (q (q (q (ReplayFast.packedGroup 6 0x113e531860d15e510be2df8a92879f0cc4268837e85cf009c25f82e6874f0d3419883ab09d904460d08110869f0d341a7836b07563194015435d883e107423b4347883e23e46a4428d973a13b209bc3b707da1d5c2cf859d017d04b64ca833081b3124c24083310fb500f6136855c80770364019803d0d7e04b401d86b916f60d7401e812d0d7e00cc29a412d826e04b401d8125080904b6096813682c731c4639412d8076158c14683a701b200f435f838b02c617a401e86bf01b2058c1c5803b09161d843dd8f63118a230c466885d10a61f3c0968771068d058e0b18c208717292c3078a04825b04b41e78acd1542182c0f9838b15850f3e307860d17a230d4327838b97360ffa1a3c3ed076e109c264832f07ea0f341a383cf0716284462782930a4d0f36549860f17490e9e146803b06bb15e47f2888d0916115c27885031f6601ec1e6428d8076036401e84bb0d721afc1ae8572807b04dc27a803c83ab0cec040403d807a036609b803b09220a3201ec4bb007600cc01e80d914122a1c55285730ec207542178abf1ece04b42f488c31f96155c56485910af2122c2e4849d09f1075625d857300662a1c504813700761eec56985ef03e6072c2fd860b07ea2a542458ac907d20d2c1ef8d450ee20ffc0808143812e11ea06cc4bb007600cc06c888d02b5036601d84bb007a036415981d303d2075416c8f67025a17a446687cf028507562b1803a83a72f6c35a8bde81b300ec25d803d006610bc06c860d03a63d9c09685e9119a1f3c4468bcd03d2050e5cd840481b300ec25d80d8807b04dc25d83ed076e00f40a186430f7213f20a1c4bb006600f45438a090ae62b6c09b83b700761eec569860b085e122c5648abf07fe166c09681270286047c23a8682807b12ec01d8033111a00f40adc60d16e100f63dd803b026e00f41d387b9076e0fb425d815b03a90e9e1db83ed05c222dc054811f0902161a0eac2b300660b6409685e91c06051420481d5089d0b6661486b51859056e3dd813702b600f625d803d0c1e0e9a159ca0714a900f609b83b7097600ec019803d037e16643bb84bd1af60acc16c403d897600cc01e860f16f100f62d48f631186214c09b83b707da00ec26584bb0f7600f43b8832f07ea183c5d4896717cd16a625d85a38c1e293a27ec7bb15a615cc3b88d6509f911d6268809708e916265bc860f150d161e27680be8ae7161c35c88ec826f00ec09b8457091620122aec2a10469155e3b880d68a7f1eb42068d48874f314435a8c56826f0e9c09b84bb007600cc2ab86bf02f214fa2abc5730ac6122c2ae855716762c1c11b82391ac231422c3cae10d6a2b6a2bdc03316fa1ad45c045578aae15743df8b3a8a7f14fc53a860f166d14fe29a8563080a223408984d30a7e222a2b9c5630ae5155e5bc855d16f217845b44137826e0e9e2bc803a826f00ec3f6803b0ac600cc09b86bf0aae0e9c445453f8c1e14fa2abc48b0aae2cdc5ba84d30ab7044c20245578c16183c5618a750ab62a1209bc4bb0076122c2b180330aae04dc2b9c88d0ae615d6569860d187515ce2f0860f157d04de25d80330efe231442581370aba2de462d8b3b067e19943a4455d8c16183c5648a8714f2156e1ff811309a504de09b8c508aaf1d7c3b08b6889e31eec3a78adf08b112ee25d86ef065a13c43d4874089e315ec01d44ad8b5e257c2c740cf897a033a14ec63f111d06561f5802700261474256829d032a032a264c9db12ae1f8c86543a38dd615ec6b0848d0746421c29842fd8f360bf20a8c75d02a112ee01d815d08ab1bb42bd8563091605345ac443f86b23302217c777097a16646bd82e085cf168c11042b38eae0d3c110425f84060b9a0d3c4bb0c8106262bd848b16b2223415941518ebe1d845b3403b807602b60bc801a807700ec35e86c5015a1b0c0bc8c6081df1ed4375857f092e21b4298908714f502b6056849b0dd611843dd84c8815b1af4361803b15ae183c0e280ee807724a400d86c30d8a057412f803b015a179430d8395185102b601d861b0076097c0ae86c50d8600cc86e8bdb15b62df47b188c510ba212c37a87ab19d206bc5a08baf0cce17ec0d3842e8077097c0ae86c50d8600ec49480ad00661b140ae825f09e21b0c3dd8b7d17b62b6c7b188cf10ee1834620815114aa07a421683f50f562dda0a8c5651fce1b3c5a0403b8bca24a461480a90c8e00ec22a40ad84be057436286c30f7606242f880ad07ce24a40a88a54815b057436281890be2097c36189290c8e295405684548313057436286c3006624a45be825f0f7610fc1f3815114aa1d843238d470c1a2d040c48c40887f24a421f825f0f76056e1f683b70ee235940ad8818887f057436286c300662df45d7864716821d847f8860d022610fa12fc92902ba1b14361813704bd038631680e089bf010c14444d789ae33c426f8f1c8aa31664637858f05c113d63dd8564861b1dc438487b305f631e431882b9061a13d4212454b8c1e2f4229aca850c1e2dd2293c60f15b11406378881889fb0cbc2e885131ad512c626884a6806700cc25882450f76094c264c459030912c62a6803288d719bc23544a988a61ea43ba811b0a95121e07e87ca88d7121c29a445388421c3c67e441184a21532146c251051905e637881788807125c40842df8b3e0b7a1e8c07d1062) (ReplayFast.packedGroup 6 0x19cc1d3847a80ab00ec02a81c3075200ec02a877d017e0ea437e86e30f521c0c09b85cb06e216d42d784990e9e167c22c84e113961e7415487f485671afc15985e905b101561d4803b07760e0c02a83cd07ba058e0b186bf037d0f762b1859905c217ac11f836b023e042c39643cd87520e0c3be803b0396113c1b8838b880a038a1c1c03b0efa0e2a02ac3dd07520eec09b838309460f3429a85fb00a90e0e1ee8137075200ec1dd8383089e0484217c511128504860a8877f1186214c46c8a910ae6183c306812114862d145b543dd826e0ea401d83bb072a05dc2278151050606ae247877f1186214c462885d085e11d42c081ab0bf50a0e14181511516171c4ee88c507ba1ad45e543dd8c1a164455183dd14f9113e3b887110a490a0e0a8877f119e21dc141844f0ae618345d081f903d22872141c2830962183435f8a4689631afc504428382a21dfc46788771186214c14185730c1a07a40fc85fb16e10a0e141860d03d217ec577428394c22d1453341c38e06087a0bbc62502ee0a0c0e185be87bb198c45c438b87d202fc0e5c6e7103102fe1f484450696072c1f480bf07ea07241ee82ab03030fa4200812703020cc20e5c34b07d202fc1fa83df07ba0aac20081cb094e093c13b845906c216ca0e5c3e902021b9c09384b083031b9c0c040bf826e0e2c05f8fc1039502fe1c58f9f049e07241f48401026e236477d8511023e02fc69f438b826e0eec34481cb8716072c35f855d085a21cc46385891ece3dcc3618be68397128c29a81cb0bda158c0b1438b87161afc2d18a088d130fa41a5868907ba0aac1ef86e70d16066c6a284b1830212c2345c13711b11a2609b83e90d12236213bc27711e11a260f387951df507ce0f981e915a91a0e52b8b7f1762184461541838522060c6b841eb83d61a0c0f98ad48bdb1f242f885ec8d0f234c34082b087c70f8c33782b08d07289c0f58aa68d030314157866e8cef014c0258618807b19dc01e45258ce6149417a86a88cdf0f740ee83e28ccf110443386d88ccb1ba457e46618662121432345f38be6282a32ec19b132512c620083310961193e536860d1605186e327861b0f79193e03d84f70419192e27885ae841b3644106865e8c93090c12780028c8f049c15d46339126037a232c4650a32352c11d851689131e2c0928fa30c6500de01b837a88ff1a7c2974045a0ea0114298433b88fe0cec07a8530816b0c0430180b5091118ce022865e8c5b1c0400c4153824a054a180c28f06020a2a310c6e710c60ab436c461b847a3e1414746198af21b9c29841eb83d607a45eb42b38d7e0aca06cc45901b117d601d89928be729440f78a268bcf03142f38080817f121405f45ef9416183c52840b5816a09ca2f6ca570c66292a0c0c48503021e3a2efc0270bbd179e06280b3067510f633c843c8bbf14543e845a98066264a21ec50f10c50f56629860f15b90ede574860d1895086e5ce8992826f086c1db813683530f5421e81a88a772b743068c4287f71b8c3a043ed8ce625221bcc3fb15cd04de40e813680cf0de4033420f841e112a1bcc9e707d90c2e2148378855b0c2c15644e18db61b74047810a89b3082c0e8420f816a031410744cd88020d2c2d3435f86921de41af4489808e01fc093837e8813240c244898719e10fb61f685ed0bbe29021f6ca510bce309a09bc3ed026d02fe20c80be8267102434c8132891313842668cea860b0c1438e43fb8c1a31221dec76b077a1e0a123c5690869013602682d481d315fc1fd84d8809b24ac24b86f1091219140268003048e028405b80e90a2e3ef20b8c5f10bca28ea01ac7ab091614ec01a84051eda05c229dc48b0b5112ae25580970a7513ee3ba84fa8bc741e443480a0861f0c3c3cf45dd950618345b5411d92560b5414d811d024608a20d5c1ab0e4d0bae046808905d513ee3d487a082e315e43d587bd0cae41e40b8862509f614aa2edc7b507090e3e1dd838e85e30bc453c42a187d632fc150858e8bab15a439e45d19256091c17b818489f73ecc27d45c987d60a861ab82a107c6348415840358f5610144468fe5091616a42bc878f0b3a195c6c8865f006a322a090c1211571171e5e0860d1535095e12b82668abb07a42ae45c39f3600722dfc74f02650b9630d824d0de60b9441c82868b633f0c39641c183821104041405d8e3a0172180c30104e516a62bc85ad0f16037c69886568b0f287430689fe836b06d40fc4267853624ac13382d48b03281455d8aa1168a2a4a2aecaa503e62b4a27ec24d0a99128e27e864f09462f4220cc757074d065600f8194809f106402740858f56021220bc40d082d0fee31283fa8aa71ed46c7413d8aa634f2070c13d01c1053e378814e84371eb410d411b8f56046a29bc0af0a6d155e1aa85808a4f1d846a34205875a081228eca190a3913f65508a0503e62b3227cc017013e014c322423584da08d218ec2ed05d60c7415a434f8eae0d3a276c77109d908863bb8220813316ac04c4221897a166411044f38fe21592278c7570b3e1674268837a81b303642d644ed812e13ca264c243049e0dcc3ed44bf96e2182c5bc43a186921de41d48271074204ec61884d0826f04dc2d6823f0b5e047c24285868977175430584938c1e2b0a23bc75718ca0e9a23aca850c1a2db222bc7ab0b3618942e18d810265)) (q (ReplayFast.packedGroup 6 0x1c243188d5d084a0ae42c2870a808b00b41d48771026e115c1d487ab005a1dc40858cef089e0d3c1dd813300aa1c9402285b50b5a191c3a98234808b00b424c8045023e0262022c5af0b8a08d422c40378aea183c3058ac8805b35d4016403189d214b2016c02d00620fa408c824f075235341a58775083620ac0588107073d00c601683e90f261044018836104c100c601683e9050a1044018836104c20f72018c411006200dc127802d0802090c06c80e2806f00b442681371012129c3d5884d06960fa4200813707c61a1c41c82a7051200dc20f85f8806f0d2c1f481cf0562031c47c864c8063104401683e906963bec1b0803700620a9421b83e2806f100432484a680630fa477d834b024e060469f82ab0a220f8a016c02d008a1ea4376803104920fc42378169065a1d443aa834d07820aec1764031808a00b401b804900620d2416d890d133a01743ba87a90b9620cc093837502a6099c33e80210351017637687a90e061bf403485d4806f011401887730f5200b45a685cb08aa16640248375006d01261708031806204947f38055132600c42798044806304dc02a802d008a00c422a8067042217bc0f985928063011409b8031026e15fc37687a9070a083438183370aa50116016804507e21bd440c880308de0d3402a86f50d8e086c1984045808a0494024804506920e3c1c5404980920304022404980aa01140168993024a1eac2b285af02a202ec65e874f00c901160248251048601143ba834900ba10bc0d5405d80aa264c0248251049e0174071404980aa0114016873502e10116022804780aa055a01bc037024e180c11680b50f1609ca01bc03706fe0dec024878b069a09ca022c13700aa011420881ca808b1eac0168137008a090c127805d0122011c5ce81770c4a166c19881f70c4616cc28c80d719ad017602e840481230114121802d026e0444023866109e211dc0484047815e02ec02381d4822302cc02385e68123226c0a28110808b10440168055079a049c02e8735008901763d5848b006a178c30c4045879a049c3d5801b008a0f141bb4045824e180c09b878d008a131424486610bce0a3c08a826908be06b2022c045050609a4180402d805a0ee412b877303860a7469380910b42063431a819d03ba031402e429d805a0fc4142c6f510320f7212bc02d07e21bd440c81c3026e01541dd83a903970a1414e41c384ae00b602a802d06e612d4016816386de1eac40c8373077604dc26485b5015e1484106402d80aa00b40abc3951b06264a016c13707760ea402a81cb0f5211542e583710b6a16bc7f384990e9e058c0e1821100ce00b42f7807f02ad070e0e185da839701541ef8405111a0dc44c981cb00690f7e13380e281af08f438e809280631eac06b862500621d3c30281ac87bb01544c943cd8f5604dc1bd80370ea20d3430d8273009100b605980b700590f161a4834d016907ce0f98e7c861f16942d8427384e635dc187428987c6196c65283df07ae355c1444383894e10fc2684285850a1acc5da8be118b230bc5c1861114b50df63188424869f3dc4800879e8677075c3d04285850a2f7215dc7030f521cf428d86d8853b2edc52f8be3170a30cc3088c5e850b1a0c629416388521a643d0410b834207740ef87a080ab015412483f100761ba4363810b0e220a140b18376850b015401d810b0e22363433987710dd21b1c1f88249010e23c413c82ed013e1584081802a821701541f8824902160ddc1a6880300761ba4363866084ab00ac2af80ff0bad042e02a803b0dd20fc43638249104a0d3c1be825502160a1413c88510cc10a1602a8d4d00761ba4363834f04aa0eec1f8824905da1994151883909be122c15d427f8c8a012c3ff80a10a5202dc2b64055882201520d4c77b0dda0d2422987a9133a24346c1827f0b9613ac065856900d214b406f90750136121401584d1050901560198054828f046c0e840c989fe06a400d40bf828e24ba01fc02b0a2a00fa02ac383007602fc38186e30f52015439b824f04861bf406484590b960cec1ba877318ce16cc25985190dfd015614e80bf00761b8c38180551f3e0fe41bd8127023e138417a89470c050a7605f803b0dc61ea43818055053a3f0409283f9078a0dea14ec0bf00761bf43d48703133a0a742b4805e878b1cdc12180c906771ea4381857f0ae20cec02d874d139617f43ce433b8bee3edc062864122110b6e3ba842104de0e72159c5110fa10a0e022833b051d02fe01980be8357166c23d81ab08e624ea0d5c73308f60ffc7e184ae82e30b6c092811f024e04643ba834902a60cc413586590ac6180a0a9c78d090a1cfc31940b19f3e0fa420083490161051e3a98cd2817f0e0c09b803b017e00bc3d58055028e0e540a882b302e2006c24584050c32049c2f1415182a61594092878d011a023c68985ae805f1dc43888673005e1aa20a3c137007602fc3be814702ee0e540a881ab017e04dc1ca803b0efa051c0bb828282b71afc0ad8a86828f15940928147103e038a017c6730e221dc417a802f0db635744d241d396fa1ae45bd41838e4e060c7af412183a61afc35c8bd8817f00ec3be80bf089e04820b1c0870831048601d86e700aa04840928405017a192a090c13700761df405f83cd078a058c09043cd8efa00ec05f842e874f166c2ef87330ee2) (q (ReplayFast.packedGroup 6 0x1dd4209816d02e2043c13183b1014a0cd41828033075a1dd42e080b6814b0eb43ba841302da046413781070f1a043c22581d9014a03dc0aa417b875a1dd40888263082605b4087801b023205c4263817b04f6163426b417b875a1dd42e08959082605b408c82f504de05c408784c7003604442258f8f03b2029448d840902f62d2c1cf855700a60eaa0bdc1db1ae20e640bd41f386221ce20f8c59505c5061e3bd818681d70d54075414d8a0e15e467d86f1091a05320f3c6eb08c2126c235802a83c319ac235855883ab05142a682df0309073e1f78106834b32d4398418786aa332a0bdc0071f8605020bbc10f0c8205b20a3c353028d038600780e105c222dc07f8128816f10bc4c9406d8dce02dc285856f00d904de202867701610386070811e81ff0d5407f813682b72d3c3598b48828f090448841118f722dbc1318413021e046c15e81470222032a09bc271110904ae209810f023614cc03040eb8b4a03aa090c08d01120ba207dc563026103e63bd81391ed6150a06cc43d090a143c168852e81633f943e0840481571ea443540a38a1e00aa043c6e700ba296200cc00f0d8619fc0ea801b0d7e006435a803b111a021c06680aa810f0364058803b00320754361867f0036223435f87bb0dce073c38889690ee219cc47887d5010e0aac051825d01f229ac57f816b142a0bdc25640f9867e1d8441188791092214c52e838d07ea04ac34281371f1e069403e817a81b30754361867f0036223435f82f081630754361867f003622340ad40ab815615ca024c1770035006605880d90ec21b0c33f801b0d7e006401d86e703aa04844b486550ce600bc47889310faa0a44288804904ba127407d80f91ebe1f9c1c440fb978a2f343098bd50b22178407d41218d6a1afc33f81210ae62ecc4468c45030e156c0e341d58d8619fc00d818382ee00ea06cc6c30cfe006c35f8019007605dc2bd87110ce600bc4a68049097d02c6361867f00361ad435f80190076060c058876102ee2d1c58e8b1701b223c442f825d10ad02c601d8b0f161a1c0433980b1129a1faa0c1c03b02ee29e206ccb1d162e060c06c8726813b1b9c1f582a5139a027c04e843d011212dc28e866f06ba017428586dc8287037422240098e0600244a687530e9a050c4e54019884e00620e9c7ad1ed9073e35f86b5039d006601d86e70d861afc33f87ad003600640bb848b107e359c01b41778e06251a00cc67f0d86006c01d86b50d7e05dc00c8191089e073e622860d15c1072e2bc848b0cae16b42da865f1a6241e429541c987ce0be20e1c5dd0c1e182c54041a9804e067a00cc6e30e060062099c7b5035204cc47087010ce609d42e941bf81ba0fca0d5c7751b3106a637187ee834f00cc0e941a5837e16641e1822102120fb20a5c6e302950676138818180fa0a2a088c4130eea05b40b88263075a1c5c13781110ed905c61d682710c3e102c69a40e18f721dec05480e1116e0b842408129004a007c07f825506da18a402c416b8bd2149a0b4c3330646336c065410b8f7231dc085845082c71ee41e9873b0b1615dc20b87a30ca211420a9c7ab19c905461d98318827b1d4c09e41458b3a31ba079c58301e5050e0f881e6826f1c440be41338b0a1352097c25f0b0a1ee43dd803b0dc60fec0b58018825b18f419541278262047a092c5af047e187208fc2e1116e166465a81ff025104662058d35073504461d6874d0eaa104c16d80648217080c0d2410788261dd419740f99742182c5d440ed81da0bb2073c20309b103660c38b3281af0fac152812e8183040c2d740b5844600ea058c6e30c590266151812e80c7119c03140978452169a04ac06908e102463ba80c50846019202ac7a90e12015203ac441110e1b72033c7530ee610c43d24063844e10ea02ec7170e2a032a02ac771106a2b1c3cf86a703ca069a026c7ad082a33da024c05d0075011e3aa85c4808b117432f403d87fa0132018c7a9074500b6408803a801f00b4007840107d20d2c01883a90ef209c44428fe9023203fc1d0884d195900c60168031008e13d401e818d09ea00f4007834b005a1dc42008c8f03360114024404789ea00f402a8395132500f60168771008e00f4007834b080200b46a2811f028500f602a802d001e10041f4834b008e049c08f84ed0052090c01e83e305560a9c4ca85ab132635943d58517068e13a42f1852a808f00b43b8800f03920c2c0238049801e129c1278243080200b426686750705011e007802d06960fa42538249039209dc7dc82430d023d942d7400f805a00c40074045824e1ff2007c047005a003c018c7a70779003e022800f0e6600c412483f108de20941a68b9d079d00c60078fe7001e166c016877100620254399811f024e0a340314031801e0e9c016400f87ba01140248349005a09c444280750d62015400787250ac9003e0248137005a1de41a4804504e20e7444281e11a9a0ca4656835f001e1d4c339801f0f1a1e2c2d984650ef209c41ce888503c20b6c6b284690062039c83a89d8809300b43d58cef089e1dc409b84570092015434883b70c9e0c541bc8a9705260afc5444063805a025c3b884ed0eb2090c303405d8f561c444b7806302fa0a7c1be4045808a0d9c1b4836b01f101160168045173a166c7f38733025901161ee8163008901263b882fb0f66) (ReplayFast.packedGroup 6 0x3445b86e900fe1b7c046802b0aa232d203fc08f014500362cc83ab01820d4c1aa80dd0dd20034175853c8087010c076807e801b03043aa800f0192003411040c981820d4c1aa80d90055030606082e080e71ba4094805100960e1c36b807281831dec00788330cf619e406480c10dd20374068802b05d609f413a8c9d025103462cc80d2818303742cc8d1b0b1e0302064c599004e16b2060c6e91a3632d42dc83910251009e2458026817307ac2f940278172003c08f877b004e03fc00f8013004a09541da8101031a18ac2d440b9804a007c013858e80ab19ac02a40af88260eb464b406b80d60492049c67305ce166417083ed047e038408184b706b5020608484dc80af0fbc3c5878d01ba33a432d80810f02015a040c1a50981015e040805707de1e3410887030a8d015e27e80810f1a015c32a80e280af13f405c80af07de020400d80570eea030441c821b059e0b2c143405781021e2c1f7823d0cb608441f580570daa024c3cf86511aae0452060c74d00b6038a02bc78b0f1a33a443083ef0422023c040823d0cb6034406480c103ae015c274811481831e2c3cf86d3018102e604780810f160fbc11e865b04221d3c2ce859f01720324068c3d70b6d032604781f101ee146c0a940b98e9e023c15186d508b21e7c24c8d57019102be498808181a21e2c1f78211010216bc2ce859f01720834057859481730fbc108878b0ca206b405c8594810303443c5878d07de08f41088ce900a2041406a865109ee06b40eb878b0f1a0fbc0d68ce900a204a400f82d70f160bbc08d8d490436020206ac78b0f1a33a406883ef0cb6035465a851721c614b206ac3ef01b60842068c78b0f1a0fbc11e865b04220fac67480f101aa1ccc068862708f203dc1718fe7056a00943f940d581aa1e2c3c68ce902e903560ec878b07de084406a8651035a075c115878b07de06b427b828b01720bbc0a2422b8f161e341f781ad017213dc1f58ce904560b8c13c849906721d3c2d78129004a046c6a4830081ab07643c5878d07de035410841d98f160fbc11e865b01ee0764108809f0462148c32b42318f161e34674810482eb16d427c8104828b046c10d40f1899e05d4078849e814317440a2803d092e1bc4091826101410896430827e842f003c1128217164e045c55b422582b61adc4578a57022e2b72100c2011899054e3d586310676054a10dc00f078d05ee10d817b0279086e06d8586820b04142da42179406183c3068a2d01b628aa0f0c50703c106761d9819c81b31bd406c40ab8dc602aa02cc7b900b107ee007880481331ba404c41b98a9e085a07ec6eb08c2093446d848701fa0cb418e885b03f500fe01f8222836f06dc3c08b3c836f06dc01d87eb092e35020dbc171166d06d60da8239062a0b1c0db81b906c906de4258871036e07e20dac239107a17347e28875036a0d920ffcc39088507d641d8785196d04f609e888d152104f63c08bab03fe07d45c6821b16a604f435e8ba6827b003c09e8b1484371e040198baa83ff07fc3c08baa83ff07d45c685e509722e620facb8d174a1e043618baa83e703747b641e78d721af43b741e5907631220cdcb3515960f2c5b941998012170a0bdc60f13fd02fe248802c812f1eb445d4095905e166c1ff8235058501de0ff801880df18bc3188326807f1b8c0bd806e80131ea40048097017e00fc69986ed117e025410d8d5f0332093c03b4199844a090a05fc0971a661ccc37682410ae209243c740978dda22fc22d4095812a1d2c3f281e6812b1bb4699803f048a090c2cd846b007e094c40686ed19a612dc0f3819b0c120f9428481e50ad207cc04a403f9a661bb400e800909c6239c24d87530eaa1d34338824319a6025c0cd87e50c120f94284851903ca091a00ec231003a1bb428880bf1ae22d9436e803f03321c1c2a0806903e9007669986ed003a0c943b282410e6601a2120c6ed090507560a2846c803b08c437688bf011e1424286801d0c02093c120801503aa1e6c0f285690e7a1074034424f803a1d443cc83e484830904376808f181d090623986ed117e0074698850d011e1d6412084b684931bb431d83250129090624c826084631bb469982410a22090c1538233046202341248d310dda18ec03486a50e6d092645f801c84870abc17f830684831bb43c783d904c9082e2a888608407082c101804d1aca032a06bc24d01ad08ee33b8404814319140508697182908d6025861c845b106c1a88d8a844300840468011011e096c37486de843700a400b825a8283274c0a041ed880e07b421a420987b632ba103c00f0251041609481050b5902c600780b0827b04f43df420585821fec41e40958ad2025206ac0d5047621520adcae302b62b8c30680db188d05fe1038868807f066c01f415b8c1e31620a0c15b1685038600a87f8816f104c3dc83ad02ce038405b87bb025502de1d681ff016e008400f808f01720504661862081c303841d68139041208140bf40e1875a03820ffc3e706a2344414a41f78dca20fa06bc6f30cda035c34741db846e088a0b7c3eb101504f611b88e481cb1eac2458fe50af2197c01a84051df618643ab86571b2219dc06f83f301ca05bc1698459027a206c26141d5896e0f920bdc6150e7105c60198018823315e40aa41078eea104c08c816c816f075408880a582f6)))) (q (q (ReplayFast.packedGroup 6 0x1e72033c07301b6019a039c1351845019e60d860d15790156087826308260ebc219813910b2073c64d878d198601e4156891910361b7a018c19f1182004a016c3eb1331006e00787ea8007000c016801b0f02312a00dc003005a006c01880488037000c01680310312006a029c7e3012d00c6077805300ce00c4077805508a9019e2ff89e280631bac0188aeb0f5209640f68067007e03f2033c0b3083e0652018c7a90e1e0c8439c402d806200b405f876e8063006c0c18171188100b601880ef00a5000e00184fd0059014e5f8860f155500b6001802d084e006c0298791001e1bd42bc90d301c9014e35f84ba805b000c213878117f6000c033802d13c6014c11b809d001e03944c9405380e641ec02982a5174501ce0618c430d922f3c15b884910a6417c359815b042a24cc0668b73183e2e8c3b388ac805b1e040168bfa80a741ec4108ba302de2dca016c0351325000e3c08003005a2fec5e780531a0a141c624815b0df2056c62480730cd201d445286cb0a0a33ea03ac07316060c54438842b07ea20a40a6407392fa30f2029c781179e019c6218b03036a2b2a016c003005a019c039805300ea02fc35f803b0e221ae461f407580661afc01d80bf17922db418a86b9187e24cc4788c191a720974148807f07ea05f403a8c35037a0a646b6407f908e297203acc190ec205f461a85e109a6165c0d98ac280a7019c38f89b700362ee418a80330076079c05a8b5d0dca19b45fa8237048a094c2b387710e22195449883f50f4a12540298f5c80e72bd435f80bf160100b63c08067005a01d40398b0318862e8c5e78239062a0c6c10286b316e6312410a815a80eb1e04033802d00e61afc019803b0d7200bc61f40739ac208dc05f8b0317462f3c18a82051a0a3122016c7810059000e0338781000600b65fd801b0047125c016400380e6000c6b083e7081a1eb4122825314421f8c03a8023055e140410e40758f5a07da001c07300ea2c0c5d18acb1ac208dc001884f1092173482f8d0518920a4c4b881b10589000e4f18237048a094c1b181130922000a03ac0bf00e701cc621803b0d7201d461f407380e600645b9833f16061eb441186b3109e21240ad88a920be1dc403a8c4903ea2e8c20683e7134226a43cf81df0dee2d5c148801280eb1dc43d6871111e21e7c69c840d05e901ce13186f7075a1dd42e086bf16062e8c11c907b0d66213c0ad88a912420792038c12b0221019e0078781166a2c7c00786bf0d722cb42838b2e80c70c2404684a502c1014e2e784e4802706840cf80130045011e06d8a488087036c3ba87e108a6046c0c780f3019500fe38187a9007d010652480db0bdd00a64038198804f1eb4038401f8dce072a00bc40f041d003600b8027001a037400f8d1b0e22363400785510ee6024a013c0dd002e007c68d800d008e014c3b98599004e02a417080430b1d009e06e8017003e003403181430052158c10d82e501c5007e0068047002e050c0148773001e158c06e859901520104021802713d2007c1ad40278cda038a00fc01f002e1ba42b189e90cce042401381728087089c33d809880830c4c0338063001a005c023805300521ba41ca87730ac60374388896911060fb43398d8d05220b24166802b0102043408185510436084402188fb008205ec50082bf13f9019e0238017001e00342cc80150022004c1ad872d075612642a8807280c734dc00b4053801e07fa023c017054a033437483950ee6158c00680dd0b323bec693809d087a111411388ef0a3a01d405e85510f2a29dc15284ef052e0f841ac841f027d005e00b80298f4e07ca00bc03b072a1fdc00b40278c7e04b200bc01702ae0c0c2b18599002a009401483570b5e0a843fe81c0802f03740e98016804714740d483e0802f003410d8023002e022c3b9800f0ac603742cc86f510c21e4c0138047025200ac0d1831f044e1a5428f8386808f003c4308c8f072a02e4108821b0ee616640128101021a36741c9831f0e5a321c33e8047032e342431a80830d42019c28c85390e41011e11781a103ba019a013c00f10c2022c1ca8211017212dc32e85990e5a003c09487fd0452085c6ce4017872a158c2cc80150026005c01386f5093201fc04f853111de14dc23f402781ba1bbc37d4023872a06344c9400d804e022402984fd004600343bd85991066018c0078d690b65009e029824b0046030400f8047004e02a2023c02310661dec0298599044e0374060827102760e9437a8187003e00342d9804701460324041851f04fa0ba2064c1dd01ba202c0d040c18112081c17040898046158c09888e90b321a8c568405380a604e42cc85630dea02a42d784990111028e3bd813b01d608241d240538b32014c2d7408981ba0bac011877b0b32176469284631956009e2cc80270955014e0548053001e009c0944023801a0d241a8835306aa008c37a8cd500fe1544094831e8047028c1a983550046022430b40238146008c1aa834901820b84094815101f2049a060c353001a0d441a4835501ba16642b186f503aa24ac18e80bd1a2e0482051c35306a2003403f4023801a0d441a9802300ff03742cc86f5013e0eac028831c804703747b683550692008c1708653050204a2011c78901ba008c26d8121089234ea011c3530692008c105400d801e03043aa835306aa) (ReplayFast.packedGroup 6 0x93458140258036002408b80050c861d0c2f886c3004a07a427382190b2e1dfc2938cdf19ba0bcc46288cd06860d1440a87cf02be00e40e681bb1026064a012c005002a2f2407786c51799002600286430f02003c59a87430be2005458c877f119e21dc00d81e9004a2c4c00a800f163200143d581af15da07e459980ef00110096007801b002a2c640f480050c861e0459a87430be21dfc4678877085a0fdc0198b0a8037006c3c08acb000a1b0c362803b15862b24099822280371e040128aca802733cc002c781000a30f401d8005187a004c05684030d8630d2002c993005600140178a90800b100c015800f003600c43758a8f005a00a424b803d182a0144002403180562a3c017c0150012006a015c01b13260f24019803b007e0082012c6bd1589008600a800d00322db200dc0370036183c017401b80361e040198c3c8037006c61a80190f0230f200dcc3b0006006c35d8c3680371a4c00a8bc7001e06dc560801b027a30ec0108b6b0cfe0092010c3f7014e290c00186c5126a30f200dc7810bea0054018802b00362dc462584030019006e00a801b179e2d6c010800c8037070c00180150036010400686c11885010600186c5008221c442581db1041010661e81ef01ae07e45814031959200be3c08acb0d8a000a015c033004f002c4c940258972009200ac47d00020052012cc3703c230d200ac0151326278c03840158006000423e802518861b0400a4025802a000423e8025001e053c020819b109e22a4494815b092e1bc458187ad107e2e8c51288111891009623e8001072e264a010c6c50041005623e8025002a312c00c8c40802b009400a8019004e124c61a4027802a009400c803b025e052c05686bd187d0056012801508fa310c013847d16e60cfc19a8395183e00ac020899f104e01843cd83d28057000c5b9800f0336212442986b70f8a1f740ad402788fa264a012c47d0002312c0778992802b003c23e8b33166a006400a8b2c804302fc0564015801e03bc3f54009802a1dd40d5841b09f6013c4758cfd03a21c343d9845306a21ea437680090f1e01a442a85550136037c242802100861902010c8eb06a20c3c46a822d046600aa00ac00d00320046013803a801b003c1c08019001a2a842a5800d0702006401d89ad154200445e18b1b02d6288c003c3030cf6009400a86e70f5602140bf808700ba001c0654011870200640068aa10ec200440078b1b067e00bc01081c517a1008601d80210cf60aac02d402f801a0e0400c800f16360cfc0088aa100761d840df82f917a20084012859905662d52010c9ad0da215445114011870200640068bdb0ac61b14056400d807600340078693070200643be86b90d7a02b4024848b0ac605042b982d902d60f4452a400d80761b9c1c0803b002223c433987bb04da008400689e90b3200bc1ac81d480431954478838104da24c400c8f5d099600840188acd0c1614440014031801e1d840188b2918420cfc3688303147500c6007860f036e05ac18188fe80231eec1c0801900620044371870300e6017c055874d062603d42a4805b09420a4415f8bad083e441c31d8631040100c61c08019001e2cfc56b877d01c6158c245806702d60f4452940278dce26040138c0f00921af45bd402796fa069c36282dd015a000c010860b16e900862458579047607ea00bc08d011e218a009c4cb00050046109803a800f0aa4270400182f20002002c6f10536047416a849704490006002806f0002001c49080b7075a00440b6841301f63f940bb81e316950046003806f000202dc37385630916335405240078002004c03787ad00d6001c38a8717084e05642bc8d9100b1001e3d6886f00d621040098159000201bc00287ad0af201b43de8d91062e144c6878d9280030014003801d0022001c0008013000a1eb43ba8413012201940bb80bb00aa0004008810f04c60c143d687750826019400383ad002d0046400806e800f00d4037400180de00d4002800108260072000c7ad1a9200040f186310c3e01aa000c00107de1eb4018816680031dc43d6879f000a01340378007000210e400880190976080c0224011857a01d2000c7710f5a1e7c38c87b3001e00840088cff0002096c48c819d0f2e29cc08340078ee21eb43cf87b3004e003c38c806f00621134197816900222464057861f04b606043cb84bd000d00c63b887ad0f3e1c64026800500020eb42998019021612ea013c7710f5a1e7c38c804d000a01bc00a8021004a0a540b4826d08a2042c0678636802700143d683e7081a01e40098771009a14fc3cf87111352077c018401380f2009c4d4840d0f5a004c06280c700a6077c19a864c802701e41f3840d000a009c4d4806f0026067c01282af006a0872013c19100ee009a037c7ad10de020c04081c90102020c0198159011218bc318806f00fe0bf4387816508e1022601981590102020c3d6808901ce058c2dd87a28113020c2a2808181021df40714083800a00cc00e408181021c4401d4081884e1dc43d6879f081a113c01d407f864e058a03ac16d0826187c7d480ae80d7001400e4027800a12ea00ec01909750016002842f007500162b587ad004e0074002402780f2009c4d4840d125a003c31c806b077e01d43f189da80f31eb41f38f6c80eb0efc299895680e71ea439c879f067a)) (q (ReplayFast.packedGroup 4 0x2e2028119009602c2003c035002e001a004c88d13250016019800b001e122c0028137012a009a002c48b0012335403e83b3080a16f409183030b5a00141358147088e07f48148c1502aa142c0c580630db5002e4468035004d002644680090dce002c37a87890396264a004c6f50dce1e240e581710de2223425d4005891601ec2be8502800305e400c801100020032001c60d0026006c00280030012278c0034003802a004c00d802316e6000c62589e3159600840048025188606d458183030056044c2e48fd11746212c1fb81c710e23612015c40500531b04056402581420022011c01b0026278c004800507661dd408d87ab02fe0c0c19c83530c5e0b6c0654015801e0024002801b191a2cd2001c01b000a002449a800313c612a2001c0050012006c00a8c8d0006278c265830d000a03bc00d8009191a310c00186b702b5008600a8009000a006c6468bce8013001400d80090f02011a00dc02300660082004c003004a1e040148c4300121b04625400980121bd400284cb0292206402b80e880131e0401280291886006c00a8bcf03d2002408b800f02920014581823906ca212c43886b703f2056c62588610afe1ed410f834109aa06e428b402980361e0400a8025179e07a40048117000a03bc625854d046e0d94425887103f2) (q (ReplayFast.packedGroup 2 0x14056800d0d82183c00440078f020574007800702f20002003c0050d6e02b2000c001000d003e000815a801b00046d0400b8002264a004cae9000300cc000400381b6000a003c3d501b614ea002c781000e22340028009017e0072004c009000f0034003800a801b1e2437a801e800f122c2d68753000d) (ReplayFast.packedGroup 1 0x3c080030002001c004400182f2000400280288007000c005859b001a0614000400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32970 : (runProg 6 (evenMask 217) (s32970,get4 s32970 0) p32970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h84 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32970 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,(R Z4738 u78 78),Z791,Z791⟩,⟨(R Z1577 u63 63),Z5689,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2336,(R Z7252 u28 28),Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3645,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4958 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 Z1740 106),(R Z6727 u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2564 52),Z7455,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4026,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6858,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2852,Z7713,Z2852,Z2852⟩⟩,⟨⟨(R Z598 u108 108),Z4348,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨(R u102 Z2071 102),Z7039,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z830 1),Z4822,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u127 Z1597 127),Z5796,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2428,Z7282,Z2428,Z2428⟩⟩,⟨⟨(R Z294 u78 78),Z3783,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1054,(R Z4985 u78 78),Z1054,Z1054⟩,⟨Z1768,Z6761,Z1768,Z1768⟩,⟨Z2651,Z7513,Z2651,Z2651⟩⟩,⟨⟨Z480,(R Z4074 u78 78),Z480,Z480⟩,⟨Z1212,Z5356,Z1212,Z1212⟩,⟨(R u102 Z1962 102),Z6887,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u52 Z2884 52),(R Z7751 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z649 u78 78),Z4412,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1391,Z5563,Z1391,Z1391⟩,⟨(R u121 Z2121 121),Z7075,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4874,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1646,Z5825,Z1646,Z1646⟩,⟨Z2449,(R Z7333 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5029 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1813,(R Z6796 u28 28),Z1813,Z1813⟩,⟨(R u52 Z2678 52),(R Z7592 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z541,Z4196,Z541,Z541⟩,⟨(R u57 Z1242 57),Z5405,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1995 7),Z6926,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2930 u116 116),(R Z7799 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4494,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1438 84),Z5617,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2198,Z7145,Z2198,Z2198⟩,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3594,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R Z4922 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1678 1),Z5854,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2507,Z7416,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z344 7),(R Z3976 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1121,(R Z5048 u78 78),Z1121,Z1121⟩,⟨Z1831,Z6830,Z1831,Z1831⟩,⟨(R Z2771 u125 125),(R Z7647 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z571 u28 28),Z4290,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5448,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2036,(R Z6995 u28 28),Z2036,Z2036⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z748 71),Z4642,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1497 u125 125),Z5645,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2248,(R Z7198 u108 108),Z2248,Z2248⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z803,(R Z4748 u78 78),Z803,Z803⟩,⟨Z1581,Z5695,Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),Z7259,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3689,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4964 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u106 Z1746 106),Z6741,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7468,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4038,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1899 102),(R Z6865 u108 108),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2856 127),Z7720,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z611,Z4358,Z611,Z611⟩,⟨(R Z1363 u28 28),Z5523,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2075,Z7047,Z2075,Z2075⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4840,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5804,Z1614,Z1614⟩,⟨Z2432,Z7296,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z306 7),Z3806,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1062,(R Z4993 u78 78),Z1062,Z1062⟩,⟨Z1776,Z6772,Z1776,Z1776⟩,⟨(R Z2661 u116 116),Z7540,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4090 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1219 84),Z5384,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6895,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7758 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z654,Z4440,Z654,Z654⟩,⟨(R u84 Z1422 84),Z5569,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2128 121),Z7089,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),Z4881,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1652,Z5833,Z1652,Z1652⟩,⟨(R u46 Z2469 46),(R Z7356 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R Z5033 u78 78),Z1103,Z1103⟩,⟨Z1817,Z6806,Z1817,Z1817⟩,⟨Z2719,Z7606,Z2719,Z2719⟩⟩,⟨⟨Z546,Z4224,Z546,Z546⟩,⟨(R u121 Z1265 121),Z5410,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2007 71),Z6939,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7819 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4508,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z5626,Z1447,Z1447⟩,⟨Z2213,(R Z7154 u108 108),Z2213,Z2213⟩,Z3326⟩⟩,⟨⟨⟨Z141,Z3610,Z141,Z141⟩,⟨(R u84 Z944 84),(R Z4931 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1695 65),Z5864,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z7427,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3990,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1126,(R Z5054 u78 78),Z1126,Z1126⟩,⟨(R u52 Z1835 52),(R Z6839 u28 28),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2807 126),Z7667,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z575,Z4302,Z575,Z575⟩,⟨Z1316,Z5478,Z1316,Z1316⟩,⟨(R Z2054 u38 38),Z7009,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z770,Z4666,Z770,Z770⟩,⟨(R u126 Z1533 126),Z5674,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2252,(R Z7217 u28 28),Z2252,Z2252⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z807 u78 78),Z4778,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1585,Z5700,Z1585,Z1585⟩,⟨Z2401,Z7272,Z2401,Z2401⟩⟩,⟨⟨Z247,Z3725,Z247,Z247⟩,⟨Z1023,(R Z4972 u78 78),Z1023,Z1023⟩,⟨(R u106 Z1752 106),Z6745,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7475 u108 108),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z436,(R Z4056 u78 78),Z436,Z436⟩,⟨(R u71 Z1175 71),Z5328,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z1905 102),Z6871,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2862 127),(R (R Z7737 u28 28) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z623,Z4386,Z623,Z623⟩,⟨Z1373,Z5527,Z1373,Z1373⟩,⟨(R u57 Z2095 57),Z7057,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4844,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5811,Z1637,Z1637⟩,⟨(R u127 Z2437 127),Z7301,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1073,(R Z4997 u78 78),Z1073,Z1073⟩,⟨Z1787,Z6779,Z1787,Z1787⟩,⟨Z2665,Z7552,Z2665,Z2665⟩⟩,⟨⟨Z515,(R Z4102 u78 78),Z515,Z515⟩,⟨Z1224,Z5393,Z1224,Z1224⟩,⟨(R (R u102 Z1976 102) u110 110),Z6911,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2914,Z7776,Z2914,Z2914⟩⟩,⟨⟨(R u46 Z661 46),Z4458,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1427,Z5575,Z1427,Z1427⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7109,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z4887,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1656,Z5840,Z1656,Z1656⟩,⟨Z2489,Z7377,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5038 u78 78),Z1108,Z1108⟩,⟨(R u52 Z1821 52),Z6812,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2748,Z7618,Z2748,Z2748⟩⟩,⟨⟨Z551,Z4256,Z551,Z551⟩,⟨(R u121 Z1274 121),Z5419,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2016 71),Z6959,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7827 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4598,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5632,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2233,Z7162,Z2233,Z2233⟩,Z3339⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3615,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R Z4944 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z7438,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3998,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z5223,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1845,(R Z6843 u28 28),Z1845,Z1845⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7674 u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z583,Z4316,Z583,Z583⟩,⟨Z1326,Z5485,Z1326,Z1326⟩,⟨(R u102 Z2059 102),(R Z7018 u108 108),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z775,Z4682,Z775,Z775⟩,⟨(R u126 Z1544 126),Z5680,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2262,Z7232,Z2262,Z2262⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,Z4813,Z811,Z811⟩,⟨Z1591,Z5790,Z1591,Z1591⟩,⟨Z2408,Z7277,Z2408,Z2408⟩⟩,⟨⟨(R Z271 u38 38),Z3762,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1047,(R Z4979 u78 78),Z1047,Z1047⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6754 u28 28),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u52 Z2621 52),(R Z7483 u108 108),(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨Z461,(R Z4064 u78 78),Z461,Z461⟩,⟨(R Z1205 u20 20),Z5344,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z1951 102),(R Z6878 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2868 127),(R (R Z7744 u28 28) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z641,Z4400,Z641,Z641⟩,⟨Z1387,Z5552,Z1387,Z1387⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7068,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,Z4869,Z882,Z882⟩,⟨Z1641,Z5819,Z1641,Z1641⟩,⟨(R u127 Z2441 127),Z7314,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3835,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R Z5022 u78 78),Z1077,Z1077⟩,⟨Z1794,Z6787,Z1794,Z1794⟩,⟨(R u52 Z2671 52),Z7572,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z529,(R Z4114 u78 78),Z529,Z529⟩,⟨Z1228,Z5398,Z1228,Z1228⟩,⟨(R u7 Z1987 7),Z6921,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2926 u116 116),(R Z7783 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u46 Z670 46),Z4486,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1432,Z5590,Z1432,Z1432⟩,⟨Z2191,Z7122,Z2191,Z2191⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z4895,Z909,Z909⟩,⟨(R u1 Z1663 1),Z5845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7385,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z340 7),Z3895,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,(R Z5043 u78 78),Z1114,Z1114⟩,⟨Z1825,Z6822,Z1825,Z1825⟩,⟨(R Z2766 u125 125),(R Z7627 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z559,Z4266,Z559,Z559⟩,⟨(R u121 Z1280 121),Z5434,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2022 71),Z6975,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7837 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z740 71),Z4624,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1481,Z5638,Z1481,Z1481⟩,⟨(R Z2239 u108 108),Z7190,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3620,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R Z4949 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6721 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2550 121),(R Z7447 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5252,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6850,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2826,Z7698,Z2826,Z2826⟩⟩,⟨⟨Z593,Z4338,Z593,Z593⟩,⟨(R Z1337 u122 122),Z5491,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u102 Z2067 102),(R Z7023 u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z3059 121)⟩,⟨⟨Z780,Z4710,Z780,Z780⟩,⟨Z1558,Z5684,Z1558,Z1558⟩,⟨(R u46 Z2304 46),(R Z7248 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z794,(R Z4739 u78 78),Z794,Z794⟩,⟨(R Z1578 u63 63),Z5690,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7253 u28 28) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3649,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4959 u78 78),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1741,Z6731,Z1741,Z1741⟩,⟨(R u52 Z2576 52),(R Z7457 u108 108),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4028,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5290,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6859 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u127 Z2853 127),(R Z7714 u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨Z1355,Z5501,Z1355,Z1355⟩,⟨(R u102 Z2072 102),Z7041,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4832,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1598 127),Z5797,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2429,(R Z7287 u108 108),Z2429,Z2429⟩⟩,⟨⟨(R u7 Z302 7),Z3799,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z4986 u78 78),Z1056,Z1056⟩,⟨Z1770,Z6764,Z1770,Z1770⟩,⟨Z2655,Z7516,Z2655,Z2655⟩⟩,⟨⟨(R u106 Z481 106),(R Z4076 u78 78),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1213 84),Z5357,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z1963 102),Z6889,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u52 Z2885 52),(R Z7754 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z650 u78 78),Z4416,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1392,Z5564,Z1392,Z1392⟩,⟨(R u121 Z2123 121),Z7076,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z4876,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1649,Z5826,Z1649,Z1649⟩,⟨Z2454,Z7334,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z329 71),Z3858,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5030 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1814,Z6799,Z1814,Z1814⟩,⟨(R u52 Z2680 52),(R (R Z7593 u28 28) u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z543,Z4198,Z543,Z543⟩,⟨(R u57 Z1244 57),Z5406,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1996 7),Z6934,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z7800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4498,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1439,Z5619,Z1439,Z1439⟩,⟨Z2207,Z7146,Z2207,Z2207⟩,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3606,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z4923 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z7417,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3984,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1123,(R Z5049 u78 78),Z1123,Z1123⟩,⟨(R u52 Z1832 52),Z6832,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 Z2800 126),(R (R Z7648 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4294,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5452,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2038,(R (R Z6997 u28 28) u108 108),Z2038,Z2038⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u125 125),Z5650,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2249,(R Z7205 u28 28),Z2249,Z2249⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,(R Z4749 u78 78),Z804,Z804⟩,⟨Z1582,Z5696,Z1582,Z1582⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7261 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4966 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6742,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7469,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z4042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5319,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1900 102),Z6866,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2858,Z7722,Z2858,Z2858⟩⟩,⟨⟨Z615,Z4362,Z615,Z615⟩,⟨(R Z1364 u28 28),Z5524,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2076,(R Z7049 u108 108),Z2076,Z2076⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4841,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5805,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2433 127),(R Z7297 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,(R Z4994 u78 78),Z1067,Z1067⟩,⟨Z1777,Z6773,Z1777,Z1777⟩,⟨(R Z2662 u116 116),Z7546,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z493,(R Z4092 u78 78),Z493,Z493⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6901,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2907,(R (R Z7759 u28 28) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u46 Z656 46),Z4446,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1423,Z5570,Z1423,Z1423⟩,⟨(R u106 Z2171 106),Z7095,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z4883,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1653,Z5835,Z1653,Z1653⟩,⟨Z2472,(R (R Z7358 u28 28) u108 108),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z333 71),Z3862,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1104,(R Z5034 u78 78),Z1104,Z1104⟩,⟨Z1818,Z6807,Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),Z7612,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z547,Z4246,Z547,Z547⟩,⟨(R u121 Z1268 121),Z5412,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2010 71),Z6940,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7820,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z720 7),Z4590,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,Z5627,Z1461,Z1461⟩,⟨Z2226,Z7158,Z2226,Z2226⟩,Z3333⟩⟩,⟨⟨⟨Z152,Z3611,Z152,Z152⟩,⟨(R u84 Z945 84),(R Z4934 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1698 65),Z5866,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z7428,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3992,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1127,Z5194,Z1127,Z1127⟩,⟨Z1836,(R Z6840 u28 28),Z1836,Z1836⟩,⟨(R u126 Z2809 126),Z7668,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z577,Z4306,Z577,Z577⟩,⟨Z1317,Z5481,Z1317,Z1317⟩,⟨Z2055,Z7010,Z2055,Z2055⟩,(R u121 Z3046 121)⟩,⟨⟨Z771,Z4668,Z771,Z771⟩,⟨(R u126 Z1535 126),Z5675,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2259,Z7220,Z2259,Z2259⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z808 u78 78),Z4780,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u127 Z1586 127),Z5703,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2402,Z7273,Z2402,Z2402⟩⟩,⟨⟨Z268,Z3754,Z268,Z268⟩,⟨Z1032,(R Z4973 u78 78),Z1032,Z1032⟩,⟨(R u106 Z1753 106),Z6749,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2613,Z7476,Z2613,Z2613⟩⟩,⟨⟨Z440,(R Z4058 u78 78),Z440,Z440⟩,⟨Z1182,Z5332,Z1182,Z1182⟩,⟨Z1911,Z6873,Z1911,Z1911⟩,⟨Z2863,(R Z7741 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z625,Z4388,Z625,Z625⟩,⟨Z1377,Z5528,Z1377,Z1377⟩,⟨(R u57 Z2097 57),(R Z7058 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z4845,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,Z5814,Z1638,Z1638⟩,⟨Z2438,Z7308,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1074,(R Z4998 u78 78),Z1074,Z1074⟩,⟨Z1788,Z6782,Z1788,Z1788⟩,⟨(R u52 Z2667 52),(R Z7553 u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z518,(R Z4106 u78 78),Z518,Z518⟩,⟨(R u84 Z1225 84),Z5394,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1977,Z6917,Z1977,Z1977⟩,⟨Z2920,Z7777,Z2920,Z2920⟩⟩,⟨⟨Z663,Z4462,Z663,Z663⟩,⟨(R u84 Z1428 84),Z5578,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7112,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),Z4889,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1657,Z5841,Z1657,Z1657⟩,⟨Z2490,Z7378,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1110,(R Z5039 u78 78),Z1110,Z1110⟩,⟨Z1822,(R Z6814 u108 108),Z1822,Z1822⟩,⟨Z2757,(R Z7619 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z553,Z4258,Z553,Z553⟩,⟨(R u121 Z1276 121),Z5424,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2018 71),Z6964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z7829 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4602,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5633,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2236 u108 108),Z7174,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3616,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z969,(R Z4945 u78 78),Z969,Z969⟩,⟨(R u65 Z1704 65),Z6717,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z7439,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4002,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),Z5227,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1848,(R (R Z6844 u28 28) u108 108),Z1848,Z1848⟩,⟨(R u126 Z2816 126),Z7675,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z584,Z4318,Z584,Z584⟩,⟨Z1328,Z5486,Z1328,Z1328⟩,⟨Z2061,Z7019,Z2061,Z2061⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z777,Z4686,Z777,Z777⟩,⟨(R Z1547 u78 78),Z5681,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2268 u42 42),(R Z7234 u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3471,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z4814,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1592 127),Z5791,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2412,Z7278,Z2412,Z2412⟩⟩,⟨⟨(R u102 Z286 102),Z3763,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1049,(R Z4982 u78 78),Z1049,Z1049⟩,⟨(R u106 Z1758 106),Z6757,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u52 Z2623 52),Z7495,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4066 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1207 u20 20),Z5346,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z1954 102),(R Z6880 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2869 127),(R Z7748 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z644,Z4402,Z644,Z644⟩,⟨Z1388,Z5556,Z1388,Z1388⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7070,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z884,Z4870,Z884,Z884⟩,⟨Z1642,Z5820,Z1642,Z1642⟩,⟨(R u127 Z2443 127),Z7320,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3837,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z5023 u78 78),Z1079,Z1079⟩,⟨Z1797,(R Z6789 u108 108),Z1797,Z1797⟩,⟨(R u52 Z2672 52),Z7582,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z535,(R Z4116 u78 78),Z535,Z535⟩,⟨Z1232,Z5400,Z1232,Z1232⟩,⟨(R u7 Z1990 7),(R Z6922 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2927 u116 116),Z7784,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z673 u30 30),Z4488,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1434 84),Z5591,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2193,(R Z7131 u28 28),Z2193,Z2193⟩,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,Z4896,Z915,Z915⟩,⟨(R u1 Z1668 1),Z5847,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7387,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z341 7),Z3907,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1116,(R Z5044 u78 78),Z1116,Z1116⟩,⟨(R u52 Z1826 52),Z6823,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2767 u125 125),Z7636,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z561,Z4278,Z561,Z561⟩,⟨Z1282,Z5435,Z1282,Z1282⟩,⟨(R u71 Z2023 71),Z6976,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7839 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),Z4628,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1487,Z5640,Z1487,Z1487⟩,⟨(R Z2240 u108 108),(R Z7192 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3633,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1002 84),(R Z4950 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1735 u38 38),Z6724,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2551 121),(R Z7448 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4020,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5256,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1866 u108 108),(R Z6852 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2831,Z7699,Z2831,Z2831⟩⟩,⟨⟨(R Z594 u108 108),Z4340,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1338 u122 122),Z5494,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u102 Z2068 102),Z7026,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z3060 121)⟩,⟨⟨Z782,Z4722,Z782,Z782⟩,⟨Z1559,Z5685,Z1559,Z1559⟩,⟨Z2310,(R Z7249 u28 28),Z2310,Z2310⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,(R Z4745 u78 78),Z801,Z801⟩,⟨(R Z1579 u63 63),Z5691,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7254 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4960 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6733,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7461,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),Z4030,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1871,Z6863,Z1871,Z1871⟩,⟨Z2854,Z7718,Z2854,Z2854⟩⟩,⟨⟨Z602,Z4354,Z602,Z602⟩,⟨Z1358,Z5506,Z1358,Z1358⟩,⟨Z2073,(R Z7043 u28 28),Z2073,Z2073⟩,(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4834,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,Z5799,Z1600,Z1600⟩,⟨(R u127 Z2430 127),Z7293,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3803,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R Z4988 u78 78),Z1058,Z1058⟩,⟨Z1771,Z6768,Z1771,Z1771⟩,⟨Z2659,(R Z7525 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u106 Z482 106),(R Z4086 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1215 84),Z5360,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z1966 102),(R Z6891 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2888,(R (R Z7755 u28 28) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z651,Z4422,Z651,Z651⟩,⟨Z1393,Z5566,Z1393,Z1393⟩,⟨(R u121 Z2125 121),(R Z7078 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z4877,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1650,Z5829,Z1650,Z1650⟩,⟨Z2461,Z7337,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5031 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1815,Z6800,Z1815,Z1815⟩,⟨(R u52 Z2683 52),Z7599,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z544,Z4200,Z544,Z544⟩,⟨(R u57 Z1245 57),Z5408,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1997 7),(R Z6936 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),Z7802,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4502,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1440 84),Z5622,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2210,Z7152,Z2210,Z2210⟩,Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3608,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),(R Z4925 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1692 65),Z5858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z7419 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3986,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1124,(R Z5051 u78 78),Z1124,Z1124⟩,⟨Z1833,Z6833,Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z7654,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z573,Z4298,Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5473,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2052 u38 38),Z7002,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z751 71),Z4650,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),Z5672,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2250,Z7209,Z2250,Z2250⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z805 u78 78),Z4770,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u127 Z1583 127),Z5698,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7265,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3716,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4967 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1750 102),Z6743,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7470 u108 108),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4044,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5322,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1902 102),Z6869,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2859 127),(R Z7734 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z620,Z4374,Z620,Z620⟩,⟨(R Z1365 u28 28),Z5525,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2081,Z7054,Z2081,Z2081⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R u65 Z851 65),Z4842,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5808,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2434,Z7298,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z317 7),Z3823,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1070,(R Z4995 u78 78),Z1070,Z1070⟩,⟨Z1779,Z6774,Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z7547,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z503,(R Z4096 u78 78),Z503,Z503⟩,⟨(R u84 Z1221 84),Z5391,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6907 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2912,(R (R Z7763 u28 28) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z657,Z4448,Z657,Z657⟩,⟨(R u84 Z1425 84),Z5572,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z7101,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),Z4884,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1654,Z5838,Z1654,Z1654⟩,⟨(R Z2479 u64 64),Z7364,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨Z1105,(R Z5036 u78 78),Z1105,Z1105⟩,⟨Z1819,(R Z6808 u28 28),Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),Z7613,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z548,Z4248,Z548,Z548⟩,⟨(R u121 Z1270 121),Z5413,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2012 71),Z6950,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R Z7823 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4592,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1464,Z5629,Z1464,Z1464⟩,⟨Z2230,(R Z7159 u108 108),Z2230,Z2230⟩,Z3335⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3613,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),(R Z4935 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1700 65),Z6714,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2538 121),(R Z7430 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3994,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,Z5200,Z1128,Z1128⟩,⟨(R u52 Z1837 52),(R Z6841 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7669 u108 108),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z578,Z4308,Z578,Z578⟩,⟨Z1322,Z5482,Z1322,Z1322⟩,⟨(R Z2056 u38 38),Z7016,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z3047 121)⟩,⟨⟨Z772,Z4674,Z772,Z772⟩,⟨(R u126 Z1539 126),Z5677,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2260,Z7221,Z2260,Z2260⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,Z4781,Z809,Z809⟩,⟨(R u127 Z1588 127),Z5705,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2403,(R Z7274 u108 108),Z2403,Z2403⟩⟩,⟨⟨(R Z269 u38 38),Z3756,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1044,(R Z4976 u78 78),Z1044,Z1044⟩,⟨Z1754,Z6750,Z1754,Z1754⟩,⟨(R u52 Z2617 52),Z7478,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨Z441,(R Z4060 u78 78),Z441,Z441⟩,⟨Z1197,Z5333,Z1197,Z1197⟩,⟨Z1914,(R Z6874 u108 108),Z1914,Z1914⟩,⟨(R u127 Z2865 127),(R Z7742 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z637,Z4392,Z637,Z637⟩,⟨Z1379,Z5529,Z1379,Z1379⟩,⟨(R u57 Z2099 57),Z7059,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z4846,Z859,Z859⟩,⟨Z1639,Z5817,Z1639,Z1639⟩,⟨(R u127 Z2439 127),Z7309,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1075,(R Z4999 u78 78),Z1075,Z1075⟩,⟨Z1791,(R Z6783 u28 28),Z1791,Z1791⟩,⟨(R u52 Z2668 52),Z7554,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z519,(R Z4108 u78 78),Z519,Z519⟩,⟨(R u84 Z1226 84),Z5395,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1984 7),Z6918,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2924,(R Z7778 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R u46 Z665 46),Z4478,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1429 84),Z5579,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7114 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4891,Z907,Z907⟩,⟨Z1658,Z5843,Z1658,Z1658⟩,⟨Z2500,Z7383,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1112,(R Z5040 u78 78),Z1112,Z1112⟩,⟨Z1823,Z6818,Z1823,Z1823⟩,⟨Z2761,Z7620,Z2761,Z2761⟩⟩,⟨⟨Z555,Z4260,Z555,Z555⟩,⟨(R u121 Z1277 121),Z5425,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2019 71),Z6965,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z7833 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4610,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1475,Z5635,Z1475,Z1475⟩,⟨(R Z2237 u108 108),Z7176,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3617,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R Z4946 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1706,Z6719,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z7443,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4004,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),Z5250,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1851,(R Z6845 u28 28),Z1851,Z1851⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7677,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z586,Z4322,Z586,Z586⟩,⟨Z1331,Z5488,Z1331,Z1331⟩,⟨Z2062,Z7021,Z2062,Z2062⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z778,Z4698,Z778,Z778⟩,⟨Z1553,Z5682,Z1553,Z1553⟩,⟨Z2295,Z7242,Z2295,Z2295⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z4818,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1594 127),Z5793,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2423,(R Z7279 u108 108),Z2423,Z2423⟩⟩,⟨⟨(R u102 Z289 102),Z3776,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1051,(R Z4983 u78 78),Z1051,Z1051⟩,⟨Z1765,Z6758,Z1765,Z1765⟩,⟨Z2629,Z7503,Z2629,Z2629⟩⟩,⟨⟨(R u106 Z470 106),(R Z4068 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1209 84),Z5349,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z1956 102),Z6884,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2874,(R Z7749 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R Z646 u78 78),Z4406,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1389,Z5559,Z1389,Z1389⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7072 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4871,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1643,Z5821,Z1643,Z1643⟩,⟨(R u127 Z2444 127),Z7326,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3840,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R Z5024 u78 78),Z1082,Z1082⟩,⟨Z1799,Z6790,Z1799,Z1799⟩,⟨(R u52 Z2674 52),(R Z7590 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z538,Z4192,Z538,Z538⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨(R u7 Z1992 7),Z6923,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2928,Z7786,Z2928,Z2928⟩⟩,⟨⟨Z705,Z4490,Z705,Z705⟩,⟨(R u84 Z1435 84),Z5592,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2194,(R (R Z7133 u28 28) u108 108),Z2194,Z2194⟩,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z4898,Z917,Z917⟩,⟨(R u1 Z1672 1),Z5848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u110 110),Z7404,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R Z5045 u78 78),Z1118,Z1118⟩,⟨Z1827,(R Z6825 u108 108),Z1827,Z1827⟩,⟨(R Z2769 u125 125),Z7637,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z564,Z4282,Z564,Z564⟩,⟨Z1288,Z5446,Z1288,Z1288⟩,⟨Z2030,Z6985,Z2030,Z2030⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z745 71),Z4636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1495 u125 125),Z5641,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2241,Z7195,Z2241,Z2241⟩,Z3357⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3641,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),(R Z4953 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1736 u42 42),Z6725,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2556,(R (R Z7449 u28 28) u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5279,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1867 u116 116),Z6856,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2848,Z7706,Z2848,Z2848⟩⟩,⟨⟨(R Z596 u108 108),Z4344,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1339 u122 122),Z5496,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u102 Z2069 102),Z7037,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3071⟩,⟨⟨Z783,(R Z4736 u78 78),Z783,Z783⟩,⟨Z1565,Z5687,Z1565,Z1565⟩,⟨Z2332,(R Z7250 u28 28),Z2332,Z2332⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,(R Z4746 u78 78),Z802,Z802⟩,⟨Z1580,Z5693,Z1580,Z1580⟩,⟨(R (R Z2345 u110 110) u125 125),Z7258,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3683,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4963 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1744 102),(R Z6738 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2596,Z7462,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5295,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1894 u38 38),Z6864,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z7719 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z609,Z4356,Z609,Z609⟩,⟨Z1361,Z5513,Z1361,Z1361⟩,⟨Z2074,Z7044,Z2074,Z2074⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4836,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,Z5800,Z1606,Z1606⟩,⟨Z2431,Z7295,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z305 7),Z3805,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1060,(R Z4989 u78 78),Z1060,Z1060⟩,⟨Z1773,(R Z6769 u28 28),Z1773,Z1773⟩,⟨(R Z2660 u116 116),Z7533,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4088 u78 78),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1217,Z5361,Z1217,Z1217⟩,⟨(R u102 Z1969 102),Z6892,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u52 Z2897 52),(R Z7756 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z653,Z4434,Z653,Z653⟩,⟨Z1421,Z5567,Z1421,Z1421⟩,⟨(R u121 Z2126 121),Z7083,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z4880,Z897,Z897⟩,⟨Z1651,Z5830,Z1651,Z1651⟩,⟨Z2463,Z7347,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5032 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1816,(R Z6802 u108 108),Z1816,Z1816⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7605,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z545,Z4220,Z545,Z545⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1998,Z6937,Z1998,Z1998⟩,⟨(R u57 Z2946 57),Z7818,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1443,Z5625,Z1443,Z1443⟩,⟨Z2212,Z7153,Z2212,Z2212⟩,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z4928 u78 78),Z943,Z943⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R Z7424 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3988,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1125,(R Z5052 u78 78),Z1125,Z1125⟩,⟨(R u52 Z1834 52),(R Z6835 u108 108),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7661,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z574,Z4300,Z574,Z574⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨(R Z2053 u38 38),Z7003,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3034 57)⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R u126 Z1530 126),Z5673,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2251,(R Z7211 u108 108),Z2251,Z2251⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u78 78),Z4772,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1584,Z5699,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7266,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3722,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4971 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1751 102),(R Z6744 u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2611 u122 122),Z7474,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4054 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5324,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1903 102),(R Z6870 u108 108),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2860 127),(R Z7735 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z621,Z4376,Z621,Z621⟩,⟨Z1370,Z5526,Z1370,Z1370⟩,⟨Z2083,Z7056,Z2083,Z2083⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4843,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5809,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),Z7300,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3824,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1072,(R Z4996 u78 78),Z1072,Z1072⟩,⟨Z1782,(R Z6775 u108 108),Z1782,Z1782⟩,⟨(R Z2664 u116 116),(R Z7548 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z514,(R Z4100 u78 78),Z514,Z514⟩,⟨Z1223,Z5392,Z1223,Z1223⟩,⟨(R (R u102 Z1975 102) u110 110),Z6910,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2913,Z7770,Z2913,Z2913⟩⟩,⟨⟨(R u46 Z659 46),Z4450,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1426,Z5574,Z1426,Z1426⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z7107,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z4886,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1655,Z5839,Z1655,Z1655⟩,⟨Z2488,Z7371,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1107,(R Z5037 u78 78),Z1107,Z1107⟩,⟨Z1820,Z6811,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7614 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z550,Z4254,Z550,Z550⟩,⟨(R u121 Z1271 121),Z5415,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2013 71),Z6953,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7824,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4594,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5630,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2232,Z7160,Z2232,Z2232⟩,Z3337⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,⟨(R u84 Z948 84),(R Z4940 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1701 65),Z6715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z7437,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3996,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u52 Z1838 52),(R Z6842 u28 28),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2813 126),Z7673,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z580,Z4314,Z580,Z580⟩,⟨Z1325,Z5483,Z1325,Z1325⟩,⟨(R u102 Z2058 102),Z7017,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z3048 121)⟩,⟨⟨Z774,Z4678,Z774,Z774⟩,⟨(R u126 Z1541 126),Z5678,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2261,(R Z7223 u108 108),Z2261,Z2261⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z810 u78 78),Z4787,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u127 Z1589 127),Z5789,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2406,Z7275,Z2406,Z2406⟩⟩,⟨⟨(R Z270 u38 38),Z3757,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1046,(R Z4977 u78 78),Z1046,Z1046⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6753,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u52 Z2620 52),Z7482,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z452,(R Z4062 u78 78),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5337,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1923,Z6875,Z1923,Z1923⟩,⟨(R u127 Z2866 127),(R Z7743 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z638,Z4398,Z638,Z638⟩,⟨Z1384,Z5530,Z1384,Z1384⟩,⟨(R u57 Z2100 57),Z7062,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z4847,Z864,Z864⟩,⟨Z1640,Z5818,Z1640,Z1640⟩,⟨Z2440,(R Z7310 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z322 71),Z3833,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z5000 u78 78),Z1076,Z1076⟩,⟨Z1793,Z6786,Z1793,Z1793⟩,⟨(R u52 Z2669 52),Z7556,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z522,(R Z4112 u78 78),Z522,Z522⟩,⟨(R u84 Z1227 84),Z5397,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2925 u116 116),Z7782,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u46 Z667 46),Z4484,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1431 84),Z5584,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2189,Z7119,Z2189,Z2189⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨Z908,Z4892,Z908,Z908⟩,⟨Z1659,Z5844,Z1659,Z1659⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7384 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1113,(R Z5042 u78 78),Z1113,Z1113⟩,⟨(R u52 Z1824 52),(R Z6819 u28 28),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2764,Z7622,Z2764,Z2764⟩⟩,⟨⟨Z557,Z4262,Z557,Z557⟩,⟨(R u121 Z1279 121),Z5427,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2021 71),Z6971,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7834,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4614,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1476,Z5636,Z1476,Z1476⟩,⟨(R Z2238 u108 108),Z7182,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3619,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),(R Z4948 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z7446 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,⟨(R u7 Z1143 7),Z5251,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1857,Z6849,Z1857,Z1857⟩,⟨Z2825,(R Z7691 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z589,Z4334,Z589,Z589⟩,⟨(R Z1336 u122 122),Z5489,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2064,Z7022,Z2064,Z2064⟩,(R u121 Z3058 121)⟩,⟨⟨Z779,Z4702,Z779,Z779⟩,⟨Z1554,Z5683,Z1554,Z1554⟩,⟨(R u46 Z2299 46),(R Z7244 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3473,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4819,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1595 127),Z5794,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2426 u63 63),Z7280,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3778,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1053,(R Z4984 u78 78),Z1053,Z1053⟩,⟨Z1767,(R Z6760 u108 108),Z1767,Z1767⟩,⟨Z2632,Z7506,Z2632,Z2632⟩⟩,⟨⟨(R u106 Z476 106),(R Z4072 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1210,Z5355,Z1210,Z1210⟩,⟨(R u102 Z1957 102),Z6885,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2878,(R (R Z7750 u28 28) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R Z647 u78 78),Z4410,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1390,Z5560,Z1390,Z1390⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7073,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),Z4873,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1644,Z5823,Z1644,Z1644⟩,⟨(R u127 Z2446 127),Z7332,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3841,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R Z5026 u78 78),Z1088,Z1088⟩,⟨Z1805,Z6794,Z1805,Z1805⟩,⟨(R u52 Z2677 52),(R Z7591 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z540,Z4194,Z540,Z540⟩,⟨(R u57 Z1239 57),Z5403,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1993 7),Z6925,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2929 u116 116),Z7797,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4492,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1437 84),Z5593,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2196,Z7139,Z2196,Z2196⟩,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4901,Z928,Z928⟩,⟨(R u1 Z1675 1),Z5850,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7405,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z343 7),(R Z3974 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1119,(R Z5047 u78 78),Z1119,Z1119⟩,⟨(R u52 Z1828 52),(R Z6829 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2770 u125 125),(R Z7646 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z569 u28 28),Z4284,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5447,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2035,Z6986,Z2035,Z2035⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z746 71),Z4640,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1496 u125 125),Z5644,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2247,Z7196,Z2247,Z2247⟩,Z3359⟩⟩,⟨⟨⟨Z189,Z3642,Z189,Z189⟩,⟨(R u84 Z1008 84),(R Z4954 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1738 u38 38) u42 42),Z6726,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2560,Z7454,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z4024,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z5282,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6857,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2849 u63 63),Z7712,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z597 u108 108),Z4346,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1340 u122 122),Z5497,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u102 Z2070 102),Z7038,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z790,(R Z4737 u78 78),Z790,Z790⟩,⟨Z1574,Z5688,Z1574,Z1574⟩,⟨Z2334,(R Z7251 u28 28),Z2334,Z2334⟩,Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32970 ok32970)
