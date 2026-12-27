import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s23688 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12483280954) (lf 155653) (lf 155653)) (node (lf 1351106279510458404) (lf 1130517866014703642) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 8560199068592405823526) (lf 16040730831) (lf 16040730831)) (lf 1908921)) (node (node (lf 1207006484530044932) (lf 7379562415175108132908) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 846776247694688404) (lf 7674512142180183867400) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101255881) (lf 3195173)) (node (node (lf 152837887811602) (lf 8265105217603160948794) (lf 152837887811602) (lf 152837887811602)) (node (lf 35738356244535) (lf 6272586616372495335436) (lf 35738356244535) (lf 35738356244535)) (lf 15772459235) (lf 3408231)) (node (node (lf 12013887651) (lf 117656200806486) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 936831191234428950) (lf 57729259987013) (lf 57729259987013)) (lf 131407411962059) (lf 981902375839809622))) (node (node (node (lf 1204363) (lf 125358016593996) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 1130500274633703462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573325) (lf 8781559999676346351658) (lf 123709085573325) (lf 123709085573325)) (lf 1040449)) (node (node (lf 1695883) (lf 1035922479812231212) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 7674593206973476683784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956933029675162) (lf 3227961)) (node (node (lf 837755303000948874) (lf 900825486107148352) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691421873) (lf 7231952416195958210572) (lf 106115691421873) (lf 106115691421873)) (lf 128108474179749) (lf 3449251)) (node (node (lf 15369412773) (lf 1053965466563592288) (lf 15369412773) (lf 15369412773)) (node (lf 14027399305) (lf 8191291202118238208026) (lf 14027399305) (lf 14027399305)) (lf 1957999) (lf 109961632350236))) (node (node (node (lf 4630683653) (lf 125358956118106) (lf 4630683653) (lf 4630683653)) (node (lf 7583834161) (lf 1130504673351368752) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 8781695115361749106744) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 1812111379) (lf 918833288486420532) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 8560145008904202862600) (lf 12953526455) (lf 12953526455)) (lf 69825498701911) (lf 3408201)) (node (node (lf 121506840682637) (lf 8265105225299742343240) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 6789167512429386874900) (lf 13624713411) (lf 13624713411)) (lf 135805726957799) (lf 1106032)) (node (node (lf 12416508041) (lf 1130534357481406472) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 8560226086891635212320) (lf 129206509461699) (lf 129206509461699)) (lf 131407344877774) (lf 11543756844))) (node (node (node (lf 17716813828) (lf 8043555121041219354652) (lf 17716813828) (lf 17716813828)) (node (lf 12550856883) (lf 1130534361105285182) (lf 12550856883) (lf 12550856883)) (lf 14832803989) (lf 3162391)) (node (node (lf 10182981046450943836164) (lf 7527172404258653405242) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 6124985642184786214924) (lf 102816351084699) (lf 102816351084699)) (lf 6510223393) (lf 3539285)) (node (node (lf 123705863938193) (lf 981901274516242516) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 1044916484390305812) (lf 117111747289283) (lf 117111747289283)) (lf 1621353597059760200) (lf 981884783653765174)) (node (node (lf 3959791659) (lf 1130496975025029142) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 7231952430489609371686) (lf 114912724082829) (lf 114912724082829)) (lf 2056403) (lf 117659958689846)))) (node (node (node (node (lf 548883) (lf 125357211287616) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1130494776672829472) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065200842) (lf 7231952432688632627242) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2056379)) (node (node (lf 112711552868493) (lf 900814491930394668) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 675614715594063880) (lf 31339772698647) (lf 31339772698647)) (lf 1843413) (lf 3211559)) (node (node (lf 117657878806662) (lf 8265123232001670463546) (lf 117657878806662) (lf 117657878806662)) (node (lf 69823216705591) (lf 6789122472035066576908) (lf 69823216705591) (lf 69823216705591)) (lf 15772442819) (lf 3391851)) (node (node (lf 55528894275619) (lf 1008926171754922074) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 6789122479731647971354) (lf 57729259986953) (lf 57729259986953)) (lf 9224444023324234498250) (lf 1008926172627337306))) (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (node (lf 401451) (lf 1130514568285077542) (lf 401451) (lf 401451)) (node (lf 1008921229322191048) (lf 8191183127821809025072) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162371)) (node (node (lf 10805715085) (lf 94566456623148) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 7674611221371986198536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305051) (lf 3473723)) (node (node (lf 981886983751221386) (lf 963875880890449984) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691323553) (lf 1044912086343794700) (lf 106115691323553) (lf 106115691323553)) (lf 1062975421309026468) (lf 3383707)) (node (node (lf 1368103) (lf 1053967665586847844) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 7231889376796291186720) (lf 58829979623499) (lf 58829979623499)) (lf 69826572574823) (lf 10469900316))) (node (node (node (lf 11074084997) (lf 15033303136) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766673) (lf 1130517867491098672) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 936853181466984510) (lf 14698569923) (lf 14698569923)) (lf 3326217)) (node (node (lf 10403094675) (lf 963869283820683316) (lf 10403094675) (lf 10403094675)) (node (lf 1515701) (lf 8560172030501967134728) (lf 1515701) (lf 1515701)) (lf 123710025195727) (lf 3244363)) (node (node (lf 8117288054694580748428) (lf 981894678385999944) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 7231916391796985692180) (lf 15235375299) (lf 15235375299)) (lf 1108016365787996386) (lf 954848892238331932)) (node (node (lf 11879620745) (lf 1130494775330652172) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 7453232293481722200100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584161873) (lf 116560312827956))) (node (node (node (lf 17717329929) (lf 8486484144393913319452) (lf 17717329929) (lf 17717329929)) (node (lf 12550824083) (lf 138004682096710) (lf 12550824083) (lf 12550824083)) (lf 1761367) (lf 3293463)) (node (node (lf 117110136283283) (lf 900822188511789114) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224218816401005428890) (lf 7010429357724455305228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123710025113761) (lf 3244383)) (node (node (lf 123156108116112) (lf 1035944470984310868) (lf 123156108116112) (lf 123156108116112)) (node (lf 7822338331541218279556) (lf 7010456384819777716246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865) (lf 109960491827272)) (node (node (lf 10994736881380184383522) (lf 1130514567211335702) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323589) (lf 8191183122324250886182) (lf 130306155323589) (lf 130306155323589)) (lf 1728691) (lf 128655075131446)))) (node (node (node (node (lf 1138821) (lf 112163608428616) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 1130525562998865952) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 7453340383171314171946) (lf 62128917192781) (lf 62128917192781)) (lf 1941725)) (node (node (lf 6346382602072256233604) (lf 954857686519414828) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 6125039683181291503624) (lf 105015777091751) (lf 105015777091751)) (lf 1794139) (lf 3375405)) (node (node (lf 50031738724379) (lf 8634103149472806371386) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583414) (lf 8560009903114404757516) (lf 105565935583414) (lf 105565935583414)) (lf 57731139018789) (lf 3244399)) (node (node (lf 10773348923200854310916) (lf 1053962167089184858) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 7453232287984164061210) (lf 57729796874249) (lf 57729796874249)) (lf 9224444022773874507946) (lf 1026943869671735392))) (node (node (node (lf 872488965) (lf 14228111444) (lf 872488965) (lf 872488965)) (node (lf 352295) (lf 1130500274902138922) (lf 352295) (lf 352295)) (node (lf 1008921229322158224) (lf 882806686732550200) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227907)) (node (node (lf 11879456905) (lf 8633913994989921583156) (lf 11879456905) (lf 11879456905)) (node (lf 1405158271937331252) (lf 828737102924939272) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 15101305037) (lf 3227973)) (node (node (lf 15944730714125) (lf 1053947873438023744) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194305118368) (lf 6789095454835348815892) (lf 869299194305118368) (lf 869299194305118368)) (lf 61029942616103) (lf 12214951990)) (node (node (lf 1035927981061849222) (lf 128651317084266) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1486246157188948034) (lf 7674638256163890004000) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 7449960551) (lf 109962706092076))) (node (node (node (lf 13221601413) (lf 15301738596) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 1130507972423172152) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 999906875724578884) (lf 46734814781461) (lf 46734814781461)) (lf 3260685)) (node (node (lf 12013723795) (lf 1053941276368257076) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 7674755336560062316552) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123160269373654) (lf 3211601)) (node (node (lf 8117414157133615890572) (lf 1035937872975020104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 7674674278363839266836) (lf 46734412161093) (lf 46734412161093)) (lf 1108016365787996326) (lf 85771236016156)) (node (node (lf 15637881009) (lf 1130534357749841932) (lf 15637881009) (lf 15637881009)) (node (lf 1679437) (lf 7674728330355460833316) (lf 1679437) (lf 1679437)) (lf 811059) (lf 126455917625396))) (node (node (node (lf 1155211) (lf 1053928082228723740) (lf 1155211) (lf 1155211)) (node (lf 31339638579221) (lf 1130525566220091472) (lf 31339638579221) (lf 31339638579221)) (lf 14430134423) (lf 3244315)) (node (node (lf 117110136283269) (lf 8633995063081749282874) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107357) (lf 7674512144379207122956) (lf 12685107357) (lf 12685107357)) (lf 15101206689) (lf 3514795)) (node (node (lf 2617548835) (lf 8265123247394833252438) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 7453250300183650320406) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227) (lf 981896878281670732)) (node (node (lf 8633913990596238000266) (lf 1130491477735243802) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 7453340380972290916390) (lf 130305886822541) (lf 130305886822541)) (lf 7986798679) (lf 112162668904506)))) (node (node (node (node (lf 1138823) (lf 128656283091016) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 1130500274499485732) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271053890756684) (lf 909820588183830570) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 8523604031)) (node (node (lf 7527046286980775231620) (lf 981879285223211052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 6789149491433807593480) (lf 105015642742935) (lf 105015642742935)) (lf 1558295504352788506) (lf 3473717)) (node (node (lf 1270064576834265106) (lf 1053944574903140410) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1581121) (lf 6789167508031340363788) (lf 1581121) (lf 1581121)) (lf 1603338648727093284) (lf 3473779)) (node (node (lf 125906229436579) (lf 1026943868799320160) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 7231952423892539605018) (lf 15638012101) (lf 15638012101)) (lf 15906676941) (lf 128651921178730))) (node (node (node (lf 1409392645) (lf 126458199326806) (lf 1409392645) (lf 1409392645)) (node (lf 909351) (lf 1130514568553513002) (lf 909351) (lf 909351)) (node (lf 6107619411) (lf 936849882932101176) (lf 6107619411) (lf 6107619411)) (lf 3318163)) (node (node (lf 14027202705) (lf 8412616116499787612212) (lf 14027202705) (lf 14027202705)) (node (lf 106115288719541) (lf 8781478916191355863048) (lf 106115288719541) (lf 106115288719541)) (lf 14832738461) (lf 3227975)) (node (node (lf 86322065875085) (lf 918844283602698312) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 7010483405318030360596) (lf 1597507) (lf 1597507)) (lf 65427854647335) (lf 14362435670)) (node (node (lf 15637733541) (lf 1130500272620437512) (lf 15637733541) (lf 15637733541)) (node (lf 120410282221763) (lf 828750297064472608) (lf 120410282221763) (lf 120410282221763)) (lf 16040935654) (lf 125355869110316))) (node (node (node (lf 1122439) (lf 15704391786) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 1130514569895690302) (lf 12282405043) (lf 12282405043)) (node (lf 186922681532436) (lf 1044949469739221062) (lf 186922681532436) (lf 186922681532436)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 8633941017687197483062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 5534689831825006821388) (lf 105016045559979) (lf 105016045559979)) (lf 1843297) (lf 3375445)) (node (node (lf 1297089473536073756) (lf 109959619412040) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 46734412128261) (lf 882786895523250196) (lf 46734412128261) (lf 46734412128261)) (lf 57731273498697) (lf 981879286095626284)) (node (node (lf 1044936279761125512) (lf 1130534358286712852) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 7674611237864660615206) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 102266795671606))) (node (node (node (lf 1155085) (lf 8633886968994110799916) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 7010393326728413020168) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1108007568553951382) (lf 3211553)) (node (node (lf 954862087049461892) (lf 8486457139288823463994) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 5682272791614206427148) (lf 12685058221) (lf 12685058221)) (lf 7181475939) (lf 3457381)) (node (node (lf 12013838499) (lf 8486511197877514797142) (lf 12013838499) (lf 12013838499)) (node (lf 1468229559387750471) (lf 8781478923887937257494) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1630361895557480490) (lf 1008922874092453972)) (node (node (lf 26941055131661) (lf 1130500273828397082) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 7674728331454972461094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023607) (lf 123157785346106))))) (node (node (node (node (node (lf 286725) (lf 109964048269376) (lf 286725) (lf 286725)) (node (lf 1351106279510409228) (lf 1130525562596212762) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 8781559997477323096102) (lf 14966972619) (lf 14966972619)) (lf 16510681272)) (node (node (lf 1207006484530167821) (lf 8043645201829859950636) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 846777897163456660) (lf 5903633718300100444168) (lf 846777897163456660) (lf 846777897163456660)) (lf 1843415) (lf 3227941)) (node (node (lf 152837888065559) (lf 8634040099078023069754) (lf 152837888065559) (lf 152837888065559)) (node (lf 69823350956091) (lf 6789095450437302304780) (lf 69823350956091) (lf 69823350956091)) (lf 15369789635) (lf 3228009)) (node (node (lf 15235113123) (lf 8486511200076538052698) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 7674755344256643710998) (lf 40136939708425) (lf 40136939708425)) (lf 131407411962027) (lf 1008923973604081750))) (node (node (node (lf 1335435) (lf 13691125836) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486540) (lf 1130504672680280102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573321) (lf 7231952435987167510576) (lf 123709085573321) (lf 123709085573321)) (lf 925793)) (node (node (lf 1695879) (lf 1035922480751755308) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 6789167505832317108232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956933029609626) (lf 3277113)) (node (node (lf 981870491076804746) (lf 900825487046672448) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691421857) (lf 8191183108030599725068) (lf 106115691421857) (lf 106115691421857)) (lf 130307497435301) (lf 3187075)) (node (node (lf 15369281669) (lf 123153758945376) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035209) (lf 7231862355198526914592) (lf 128107132035209) (lf 128107132035209)) (lf 62129856929895) (lf 119857237147676))) (node (node (node (lf 4630814725) (lf 126458467762266) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667154988) (lf 1130507971886301232) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14698602707) (lf 882809985267433534) (lf 14698602707) (lf 14698602707)) (lf 3227913)) (node (node (lf 1812127763) (lf 954862084565925940) (lf 1812127763) (lf 1812127763)) (node (lf 1515703) (lf 882780298453483528) (lf 1515703) (lf 1515703)) (lf 69825364451415) (lf 3490121)) (node (node (lf 103914386137229) (lf 963880279876485192) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 7231889370199221420052) (lf 14161584323) (lf 14161584323)) (lf 131407277777063) (lf 1138800)) (node (node (lf 15637880999) (lf 1130484879725854732) (lf 15637880999) (lf 15637880999)) (node (lf 129207314800843) (lf 8781587015776552484896) (lf 129207314800843) (lf 129207314800843)) (lf 62129856913489) (lf 105565196386356))) (node (node (node (lf 145140366778372) (lf 774704906270769180) (lf 145140366778372) (lf 145140366778372)) (node (lf 12282388643) (lf 138002265882694) (lf 12282388643) (lf 12282388643)) (lf 14295802005) (lf 3211543)) (node (node (lf 10182981059645083369476) (lf 7822320309438543102010) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 6272559594774731063308) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1585320401457250336) (lf 3359067)) (node (node (lf 123708011454621) (lf 981901275455766612) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 8191291198819703324692) (lf 125908377182403) (lf 125908377182403)) (lf 1621357445551800392) (lf 954873081494143048)) (node (node (lf 7181017131) (lf 1130500273559961622) (lf 7181017131) (lf 7181017131)) (node (lf 130305886871749) (lf 828753595599355942) (lf 130305886871749) (lf 130305886871749)) (lf 2056371) (lf 119858981978166)))) (node (node (node (node (lf 548899) (lf 126456722931776) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 1130496975696117792) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 7453313361573549899818) (lf 1712209) (lf 1712209)) (lf 2056429)) (node (node (lf 95118293049477) (lf 8265060173910305767468) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 7674521149379438624776) (lf 30239992635415) (lf 30239992635415)) (lf 1745097) (lf 3227943)) (node (node (lf 963870385950048390) (lf 981886981804605498) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341883) (lf 7010483400919983849484) (lf 8523341883) (lf 8523341883)) (lf 15772442787) (lf 3441003)) (node (node (lf 55528894341157) (lf 8634112174264247173210) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 7010483408616565243930) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234498218) (lf 1053962168901124186))) (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (node (lf 401447) (lf 1130517866820010022) (lf 401447) (lf 401447)) (node (lf 8265082710607389065360) (lf 8560145030894435418160) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3187075)) (node (node (lf 11879456909) (lf 8043600170231632674868) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 8781415865796572561416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832853205) (lf 3350935)) (node (node (lf 1286173) (lf 8634103152771341254720) (lf 1286173) (lf 1286173)) (node (lf 106115557105825) (lf 5682272796012252938260) (lf 106115557105825) (lf 106115557105825)) (lf 1062977070777794724) (lf 10470121500)) (node (node (lf 1324114369164140578) (lf 125352782200932) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 58829979607107) (lf 7453250305681208459296) (lf 58829979607107) (lf 58829979607107)) (lf 7584211047) (lf 10470015004))) (node (node (node (lf 13221568645) (lf 15033417824) (lf 13221568645) (lf 13221568645)) (node (lf 12953460881) (lf 1130525564072607792) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1044939574134489150) (lf 14698569875) (lf 14698569875)) (lf 3178765)) (node (node (lf 12013707411) (lf 981883682330198068) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 936823494653034504) (lf 1581241) (lf 1581241)) (lf 123710025162959) (lf 3342667)) (node (node (lf 8117414157133615939732) (lf 1008916275210747976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1017928978064244931) (lf 8781442893991406600212) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 9076870068535266394278) (lf 963856091493089308)) (node (node (lf 15637815461) (lf 1130496974353940492) (lf 15637815461) (lf 15637815461)) (node (lf 8634058124478226456714) (lf 6789167521225479897124) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 62129454063665) (lf 117659824472116))) (node (node (node (lf 9731907717) (lf 1008892085954936860) (lf 9731907717) (lf 9731907717)) (node (lf 6863008549520194945170) (lf 1130517869235929162) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 52232641470535) (lf 3326231)) (node (node (lf 99516339626117) (lf 7896125300132025040954) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559227) (lf 7231790286609372577804) (lf 12953559227) (lf 12953559227)) (lf 15101305041) (lf 3277151)) (node (node (lf 1008911880453062800) (lf 1053958868554301524) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412634141899923931268) (lf 8191048005539336503318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908965) (lf 109960223506504)) (node (node (lf 837764100167843978) (lf 1130517865746268182) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724033677) (lf 8560118003799113007142) (lf 114912724033677) (lf 114912724033677)) (lf 1126035161941164210) (lf 12214730806)))) (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 1130534359092019232) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 8560145027595900534826) (lf 62128917192777) (lf 62128917192777)) (lf 1941693)) (node (node (lf 7526974222789667537028) (lf 954857687458938924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 7231862342004387381256) (lf 105015777091735) (lf 105015777091735)) (lf 52232909840411) (lf 3309873)) (node (node (lf 50031738707987) (lf 8634112156672061128762) (lf 50031738707987) (lf 50031738707987)) (node (lf 12886466746) (lf 6789149493632830849036) (lf 12886466746) (lf 12886466746)) (lf 1603338648727339076) (lf 3285391)) (node (node (lf 10773348927598900822020) (lf 1053962168028708954) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 8191102050933888303130) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15906726117) (lf 1053965467436007520))) (node (node (node (lf 1409359877) (lf 119861129461846) (lf 1409359877) (lf 1409359877)) (node (lf 516139) (lf 1130504672948715562) (lf 516139) (lf 516139)) (node (lf 1008921229187940496) (lf 7674728341350577111096) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260675)) (node (node (lf 14026940553) (lf 7379562419573154644020) (lf 14026940553) (lf 14026940553)) (node (lf 1405158271937331252) (lf 7674674271766769500168) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 15101304989) (lf 3342661)) (node (node (lf 18143888187405) (lf 1053947874377547840) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305052832) (lf 7010456383720266088468) (lf 869299194305052832) (lf 869299194305052832)) (lf 57731273252903) (lf 12483387450)) (node (node (lf 11879637157) (lf 1130493675550572552) (lf 11879637157) (lf 11879637157)) (node (lf 113813212455107) (lf 8560081971703559094304) (lf 113813212455107) (lf 113813212455107)) (lf 8523735147) (lf 112161729380396))) (node (node (node (lf 11074183301) (lf 15301853284) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 1130514569493037112) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 1044942872669372484) (lf 186922681647172) (lf 186922681647172)) (lf 3326221)) (node (node (lf 14161207443) (lf 1053941277307781172) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 8191291192222633558024) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123160269373646) (lf 3244369)) (node (node (lf 1318945) (lf 1035937873914544200) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8191183112428646236180) (lf 55530505183301) (lf 55530505183301)) (lf 1108016365720846502) (lf 85771236130844)) (node (node (lf 15637815433) (lf 1130496974890811412) (lf 15637815433) (lf 15637815433)) (node (lf 44535388921925) (lf 936838887815823396) (lf 44535388921925) (lf 44535388921925)) (lf 679987) (lf 128654940913716))) (node (node (node (lf 1269899) (lf 1053928083168247836) (lf 1269899) (lf 1269899)) (node (lf 31339638464533) (lf 1130534363252768862) (lf 31339638464533) (lf 31339638464533)) (lf 16577716439) (lf 3277083)) (node (node (lf 810733704834072708) (lf 918836586081779770) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559221) (lf 8191020978444014092300) (lf 12953559221) (lf 12953559221)) (lf 1013431976714698912) (lf 3375461)) (node (node (lf 2885984291) (lf 8486484176279750525014) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7674611229068567592982) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 1008918476045942860)) (node (node (lf 1053944578863022218) (lf 1130493676758532122) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132676) (lf 8191210143922015158310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986667575) (lf 116560715481146)))) (node (node (node (node (lf 1204359) (lf 13422690376) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 1130514568150859812) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756680) (lf 7674755355251759988778) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 69826438225983)) (node (node (lf 1187979) (lf 1008900882987483180) (lf 1187979) (lf 1187979)) (node (lf 135802505322663) (lf 7231871349203642138632) (lf 135802505322663) (lf 135802505322663)) (lf 122610245066955) (lf 3506485)) (node (node (lf 102814874558611) (lf 1053944575842664506) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356228129) (lf 7231889365801174908940) (lf 35738356228129) (lf 35738356228129)) (lf 128108474425541) (lf 3506547)) (node (node (lf 12148121765) (lf 1035951067114553440) (lf 12148121765) (lf 12148121765)) (node (lf 13490495625) (lf 8191183115727181119514) (lf 13490495625) (lf 13490495625)) (lf 15906676909) (lf 128652189614186))) (node (node (node (lf 2483134469) (lf 14362214486) (lf 2483134469) (lf 2483134469)) (node (lf 909375) (lf 1130517867088445482) (lf 909375) (lf 909375)) (node (lf 5839151171) (lf 1071957873766481976) (lf 5839151171) (lf 5839151171)) (lf 3326211)) (node (node (lf 7674638256168252833928) (lf 900818889037381684) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 7231979435594699227144) (lf 12416639157) (lf 12416639157)) (lf 1826911) (lf 3260743)) (node (node (lf 103914386186389) (lf 8412670170690432434248) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 7231862348601457147924) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 14630871130)) (node (node (lf 12416589991) (lf 1130504670667014152) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 8191183119025716002848) (lf 129206375243971) (lf 129206375243971)) (lf 131407344877774) (lf 126455380754476))) (node (node (node (lf 1237127) (lf 15704506474) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 1130517868430622782) (lf 12550840499) (lf 12550840499)) (node (lf 14295916741) (lf 1071971067906097222) (lf 14295916741) (lf 14295916741)) (lf 3227925)) (node (node (lf 1220629) (lf 900819989488533558) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 5682263784414951669772) (lf 105015911276715) (lf 105015911276715)) (lf 6510338129) (lf 3391829)) (node (node (lf 158336117375009) (lf 954875278705459276) (lf 158336117375009) (lf 158336117375009)) (node (lf 97926090784102505085681668) (lf 7674728321559367811092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243913) (lf 1008900883859898412)) (node (node (lf 1044936280432230536) (lf 1130488178931875862) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1495237412451287052) (lf 6789194543922755797030) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2023635) (lf 105565330604086))) (node (node (node (lf 42334217805837) (lf 810742499382820908) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 6789068426640514777096) (lf 99517816152213) (lf 99517816152213)) (lf 15101255893) (lf 3244321)) (node (node (lf 7822230220957683957892) (lf 954865383100809274) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 7231799293808627335180) (lf 12685058205) (lf 12685058205)) (lf 6778806339) (lf 3506533)) (node (node (lf 15235063971) (lf 1008923971792142422) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387742274) (lf 8191210135125922136086) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 131407546245347) (lf 1026937272601968724)) (node (node (lf 24741897609229) (lf 1130507970409906202) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 936839987327451174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577781943) (lf 125356808634426))))) (node (node (node (node (node (lf 548869) (lf 116561118134336) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1130531060154433562) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 6789194546121779052586) (lf 16040714443) (lf 16040714443)) (lf 2056427)) (node (node (lf 95118293082253) (lf 8633941012189639344172) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 6272568599774962565128) (lf 1499191) (lf 1499191)) (lf 1761481) (lf 3309861)) (node (node (lf 1252047979033059346) (lf 963872582355566650) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 69823350956087) (lf 7010456379322219577356) (lf 69823350956087) (lf 69823350956087)) (lf 15369789603) (lf 3309929)) (node (node (lf 8338730055520019054755) (lf 8634085152666482901082) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 6125039693076896153626) (lf 57729796874311) (lf 57729796874311)) (lf 131407411765419) (lf 117657073221718))) (node (node (node (lf 1597579) (lf 13691240524) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 1130507971215212582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556881) (lf 828759093157494832) (lf 123709085556881) (lf 123709085556881)) (lf 925761)) (node (node (lf 113259362467974) (lf 1053936878321745964) (lf 113259362467974) (lf 113259362467974)) (node (lf 9076653869361651925142) (lf 7231889363602151653384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9224362949183415074970) (lf 3309881)) (node (node (lf 981886983818403978) (lf 954868681635692608) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115691389105) (lf 8560145011103226118156) (lf 106115691389105) (lf 106115691389105)) (lf 1062977070778040484) (lf 3219847)) (node (node (lf 125906229436549) (lf 8634112179761805312100) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012041) (lf 6789149504627947126816) (lf 15638012041) (lf 15638012041)) (lf 69826572574827) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 14630649946) (lf 9463472261) (lf 9463472261)) (node (lf 12953460909) (lf 138000521019440) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 7674728344649111994430) (lf 14430134467) (lf 14430134467)) (lf 3260681)) (node (node (lf 82814444134824463330082835) (lf 954862085505450036) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 7674728314962298044424) (lf 12953526453) (lf 12953526453)) (lf 1576312652513886294) (lf 3162443)) (node (node (lf 121506572181645) (lf 8265123239698251857992) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 7453250299084138692628) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 1106046)) (node (node (lf 15637733513) (lf 1130488178260787212) (lf 15637733513) (lf 15637733513)) (node (lf 129207314768067) (lf 8781695102167609573408) (lf 129207314768067) (lf 129207314768067)) (lf 62129856913457) (lf 109963242962996))) (node (node (node (lf 145140366778372) (lf 900805695837372444) (lf 145140366778372) (lf 145140366778372)) (node (lf 12282388627) (lf 138002668585030) (lf 12282388627) (lf 12282388627)) (lf 121510330671253) (lf 3227927)) (node (node (lf 99516339626131) (lf 8412616119798322495546) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150620029082) (lf 6493920523659648335884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101321425) (lf 3473755)) (node (node (lf 123708011454609) (lf 8634112170965712289876) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289221) (lf 8781587009179482718228) (lf 117111747289221) (lf 117111747289221)) (lf 15638257893) (lf 963880280748900424)) (node (node (lf 58827831877675) (lf 1130507970141470742) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 7453313359374526644262) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 125356540198966)))) (node (node (node (node (lf 1161964990027153412) (lf 12885819456) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 137999447277600) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 7674674290458467172394) (lf 53331750395977) (lf 53331750395977)) (lf 2056413)) (node (node (lf 112710479093893) (lf 918828889500385324) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307581975) (lf 5903651732698609958920) (lf 34638307581975) (lf 34638307581975)) (lf 1843401) (lf 3309863)) (node (node (lf 117659959222406) (lf 1008908578629353530) (lf 117659959222406) (lf 117659959222406)) (node (lf 106115691405495) (lf 7231844329804901122060) (lf 106115691405495) (lf 106115691405495)) (lf 8634112179769926238370) (lf 3457387)) (node (node (lf 55528357404677) (lf 1035947768579670106) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120437257) (lf 6789149501329412243482) (lf 44535120437257) (lf 44535120437257)) (lf 9224444023324234301610) (lf 119856096477274))) (node (node (node (lf 7158066364012550996100) (lf 128657088397396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 516145) (lf 1130525563401519142) (lf 516145) (lf 516145)) (node (lf 941365585509941392) (lf 855785088968278072) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195139)) (node (node (lf 14026940557) (lf 8633895980591412068404) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 6789194527430081380360) (lf 1515577) (lf 1515577)) (lf 14832853197) (lf 3547567)) (node (node (lf 18143888236565) (lf 8634112159970596012096) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 6125012668180596998164) (lf 106115288670369) (lf 106115288670369)) (lf 1892455) (lf 11543863340)) (node (node (lf 12282290339) (lf 1053968765098475622) (lf 12282290339) (lf 12282290339)) (node (lf 1486237360156401730) (lf 7674611234566125731872) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8523751535) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (node (lf 105564995944592) (lf 1130531061630828592) (lf 105564995944592) (lf 105564995944592)) (node (lf 8043744303020015894674) (lf 8560226103384309628990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195149)) (node (node (lf 14161191059) (lf 1008905280094470196) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 999873890375745544) (lf 1531963) (lf 1531963)) (lf 122610245099727) (lf 3375437)) (node (node (lf 8117414157133615939724) (lf 1008916276150272072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 7231952420594004721684) (lf 1613893) (lf 1613893)) (lf 1071984270166999206) (lf 1008892087766876188)) (node (node (lf 15637717129) (lf 1130500272888872972) (lf 15637717129) (lf 15637717129)) (node (lf 8634058123378647646346) (lf 7453250307880231714852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7583965233) (lf 123157382692916))) (node (node (node (lf 13490069641) (lf 1008892086894460956) (lf 13490069641) (lf 13490069641)) (node (lf 1482805) (lf 1130525565817438282) (lf 1482805) (lf 1482805)) (lf 52232641372183) (lf 3162395)) (node (node (lf 117108525670533) (lf 8265060181606887161914) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107381) (lf 666609715362562060) (lf 12685107381) (lf 12685107381)) (lf 15101304993) (lf 3318163)) (node (node (lf 123158188531856) (lf 1053958869493825620) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412670170696942895236) (lf 6789149499130388987926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 954875280517398604)) (node (node (lf 1053936882281627786) (lf 1130525562327777302) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 8781478932684030279718) (lf 130306155323533) (lf 130306155323533)) (lf 2023543) (lf 12214845494)))) (node (node (node (node (lf 1335429) (lf 123158724870216) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 1130494776941264932) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791060552) (lf 7453367404769078444074) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1810621)) (node (node (lf 7527046280383705464964) (lf 963864886713696300) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 738665110377365512) (lf 105015642841255) (lf 105015642841255)) (lf 1558297154224275530) (lf 3375413)) (node (node (lf 1270046982634954770) (lf 1035930176393625658) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 12886466742) (lf 7231871351402665394188) (lf 12886466742) (lf 12886466742)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 12148056227) (lf 119855224062042) (lf 12148056227) (lf 12148056227)) (node (lf 14027399365) (lf 7453250302382673575962) (lf 14027399365) (lf 14027399365)) (lf 15906726093) (lf 123154631475296))) (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (node (lf 909355) (lf 1130507971483648042) (lf 909355) (lf 909355)) (node (lf 5839167571) (lf 8191237175415384080440) (lf 5839167571) (lf 5839167571)) (lf 3285391)) (node (node (lf 11879587985) (lf 8633941016587685855284) (lf 11879587985) (lf 11879587985)) (node (lf 171528109367350) (lf 8191183105831576469512) (lf 171528109367350) (lf 171528109367350)) (lf 14832804045) (lf 3162439)) (node (node (lf 88521223397525) (lf 105561572900928) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 6272613642368306118676) (lf 869299194036617376) (lf 869299194036617376)) (lf 56631493189671) (lf 12886040640)) (node (node (lf 12416508069) (lf 1130494775062216712) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 8781442900588476366880) (lf 120410416455883) (lf 120410416455883)) (lf 13503584177088541573222) (lf 116559775957036))) (node (node (node (lf 13221666949) (lf 15435956326) (lf 13221666949) (lf 13221666949)) (node (lf 3557187619) (lf 1130534360702631992) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 8560226106682844512324) (lf 186922681647124) (lf 186922681647124)) (lf 3522835)) (node (node (lf 12013756563) (lf 98964503134260) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 8560226073697495678984) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123160269340878) (lf 3260753)) (node (node (lf 158333969637404) (lf 1053952271484534856) (lf 158333969637404) (lf 158333969637404)) (node (lf 55531042054213) (lf 8560117993903508357140) (lf 55531042054213) (lf 55531042054213)) (lf 1908841) (lf 918828891312324652)) (node (node (lf 828759099600830600) (lf 1130500273425743892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 6789167522324991524902) (lf 44535388921869) (lf 44535388921869)) (lf 1666396739890462770) (lf 12080513076))) (node (node (node (lf 1400971) (lf 85770363600924) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869924) (lf 5460866824533992112136) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14967038103) (lf 3326235)) (node (node (lf 954848892909928580) (lf 918836587021303866) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 8559955859918876213260) (lf 12953559213) (lf 12953559213)) (lf 1859683) (lf 3391845)) (node (node (lf 11208532131) (lf 8634058128869695373398) (lf 11208532131) (lf 11208532131)) (node (lf 1468220762355195970) (lf 6789194535126662774806) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1630363545429098570) (lf 112159515082828)) (node (node (lf 1417261) (lf 1130494776270176282) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 882796791127900198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023655) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 13422805064) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 1130534359360454692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716473473078755400) (lf 8191264189316566958122) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1040497)) (node (node (lf 1187975) (lf 8634103141776224976940) (lf 1187975) (lf 1187975)) (node (lf 135802505322647) (lf 747672309632122888) (lf 135802505322647) (lf 135802505322647)) (lf 122610245001371) (lf 3522869)) (node (node (lf 120407060603027) (lf 102263038017594) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 7453250294686092181516) (lf 35738356162593) (lf 35738356162593)) (lf 125909316706469) (lf 3539315)) (node (node (lf 15369347237) (lf 1035951068054077536) (lf 15369347237) (lf 15369347237)) (node (lf 128106595131529) (lf 8781478926086960513050) (lf 128106595131529) (lf 128106595131529)) (lf 15906480301) (lf 94568469331996))) (node (node (node (lf 4630618117) (lf 14362329174) (lf 4630618117) (lf 4630618117)) (node (lf 1450033) (lf 1130525563669954602) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 7674755362948341383224) (lf 14698586323) (lf 14698586323)) (lf 3514795)) (node (node (lf 1204243) (lf 900818889976905780) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 855758700689211400) (lf 12416639157) (lf 12416639157)) (lf 53332690034775) (lf 3293511)) (node (node (lf 88521223348365) (lf 954873079682203720) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 6789149498030877360148) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798886) (lf 15033524320)) (node (node (lf 11879637129) (lf 1130507969201946632) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 1044923081460072480) (lf 129207314784459) (lf 129207314784459)) (lf 16040935630) (lf 128654404042796))) (node (node (node (lf 1368199) (lf 1032304) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 1130525565012131902) (lf 12148170915) (lf 12148170915)) (node (lf 14295916693) (lf 1071978764487606342) (lf 14295916693) (lf 14295916693)) (lf 3277077)) (node (node (lf 46732801187861) (lf 1053942376819408950) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 5903624713299868942348) (lf 105015911276699) (lf 105015911276699)) (lf 53332689952801) (lf 3473749)) (node (node (lf 1297089473536073756) (lf 1008918475173527628) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 97926681079912863791333380) (lf 8781532965983954173972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454227529) (lf 1053936880133685292)) (node (node (lf 1044936280432214152) (lf 1130493676490096662) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724082885) (lf 7453277330577507614758) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 109963377180726))) (node (node (node (lf 1206988891270258692) (lf 8633895976193365557292) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 846777897163571364) (lf 7231790284410349322248) (lf 846777897163571364) (lf 846777897163571364)) (lf 14430150857) (lf 3277089)) (node (node (lf 954862087519248516) (lf 954865384040333370) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12684992669) (lf 7674521151578461880332) (lf 12684992669) (lf 12684992669)) (lf 7181492323) (lf 3539301)) (node (node (lf 11476983971) (lf 1053959968065929302) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 882787995034877974) (lf 1646665) (lf 1646665)) (lf 131407546245323) (lf 1053958870366240852)) (node (node (lf 26941055082509) (lf 137999044624410) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 7674755353052736733222) (lf 14027448523) (lf 14027448523)) (lf 16577650871) (lf 128655343566906))))) (node (node (node (node (node (lf 286739) (lf 119859653066816) (lf 286739) (lf 286739)) (node (lf 103915728511147) (lf 1130534358689366042) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 7453277332776530870314) (lf 16040845519) (lf 16040845519)) (lf 2056411)) (node (node (lf 112710479126669) (lf 864785693971841068) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638441930775) (lf 7231799291609604079624) (lf 34638441930775) (lf 34638441930775)) (lf 15101239497) (lf 3162407)) (node (node (lf 100065692762246) (lf 963872583295090746) (lf 100065692762246) (lf 100065692762246)) (node (lf 4228341815) (lf 6272613637970259607564) (lf 4228341815) (lf 4228341815)) (lf 15772475619) (lf 3359083)) (node (node (lf 1351717) (lf 1008926170815397978) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 6272613645666841002010) (lf 44535120453641) (lf 44535120453641)) (lf 129207851638955) (lf 117657073336406))) (node (node (node (lf 1335443) (lf 119860995244116) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 137999849930790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085524113) (lf 7674674293757002055728) (lf 123709085524113) (lf 123709085524113)) (lf 794689)) (node (node (lf 9731940489) (lf 1053936879261270060) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 7453250292487068925960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9224371956382669815962) (lf 3359035)) (node (node (lf 8043618171440365453450) (lf 954868682575216704) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389089) (lf 7674728317161321299980) (lf 106115691389089) (lf 106115691389089)) (lf 1044961022799544484) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 1053967664647323748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 7453232291282698944544) (lf 1663051) (lf 1663051)) (lf 7584211051) (lf 126454307012636))) (node (node (node (lf 10000343173) (lf 14630764634) (lf 10000343173) (lf 10000343173)) (node (lf 11879686289) (lf 1130514568956166192) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 8560172060188781084734) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 10134659219) (lf 8043744285419708792884) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 8191237149027105013768) (lf 12953526453) (lf 12953526453)) (lf 1576329145255452762) (lf 3195211)) (node (node (lf 6936696433977169445004) (lf 8412697192288196706376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 6789194534027151147028) (lf 14161633475) (lf 14161633475)) (lf 135805726941351) (lf 1138814)) (node (node (lf 12416589989) (lf 1130493675819008012) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 6789149506826970382372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856716849) (lf 112162266251316))) (node (node (node (lf 145140366778372) (lf 8486421093999130017820) (lf 145140366778372) (lf 145140366778372)) (node (lf 12550824099) (lf 138003608223814) (lf 12550824099) (lf 12550824099)) (lf 990909030104334484) (lf 3277079)) (node (node (lf 117108525670547) (lf 900822187572265018) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 6789068428839538032652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15101321377) (lf 3162463)) (node (node (lf 105563922071696) (lf 1035944470044786772) (lf 105563922071696) (lf 105563922071696)) (node (lf 8412670172896167502018) (lf 5903651740395191353366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1908967) (lf 1008916277022687304)) (node (node (lf 7181131819) (lf 137998776188950) (lf 7181131819) (lf 7181131819)) (node (lf 130305886871693) (lf 7674674288259443916838) (lf 130305886871693) (lf 130305886871693)) (lf 1859763) (lf 126456051843126)))) (node (node (node (node (lf 1106053) (lf 12885934144) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 1130514567882424352) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 8191183124523274141738) (lf 62127843418185) (lf 62127843418185)) (lf 2056381)) (node (node (lf 112711552966797) (lf 918828890439909420) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 6272586614173472079880) (lf 65424633159703) (lf 65424633159703)) (lf 123159665344712) (lf 3162411)) (node (node (lf 1269787) (lf 1008908579568877626) (lf 1269787) (lf 1269787)) (node (lf 105565935583414) (lf 720652910891106316) (lf 105565935583414) (lf 105565935583414)) (lf 1876069) (lf 3162479)) (node (node (lf 10773132750418740527108) (lf 1035947769519194202) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 7010510430214329516058) (lf 57729259970569) (lf 57729259970569)) (lf 9224435015574619766954) (lf 119856096591962))) (node (node (node (lf 1089541) (lf 14227996756) (lf 1089541) (lf 1089541)) (node (lf 909361) (lf 1130534359494672422) (lf 909361) (lf 909361)) (node (lf 1008921229322190992) (lf 8191210153817619808312) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3219847)) (node (node (lf 10805715081) (lf 819754095744565300) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558581) (lf 7231952413996934955016) (lf 35737953558581) (lf 35737953558581)) (lf 14832853149) (lf 3195205)) (node (node (lf 18143888236557) (lf 1035933474928508992) (lf 18143888236557) (lf 18143888236557)) (node (lf 869299194305118384) (lf 6272586620770541846548) (lf 869299194305118384) (lf 869299194305118384)) (lf 61029942616135) (lf 12214919222)) (node (node (lf 15503646887) (lf 126452293828710) (lf 15503646887) (lf 15503646887)) (node (lf 1486246156249423938) (lf 6789194540624220913696) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 69826438324327) (lf 102266124582956))) (node (node (node (lf 11074117765) (lf 128658162139236) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1130534360165761072) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 936856480001867844) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 10403111059) (lf 1008905281033994292) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 1044909887320539144) (lf 34638576050203) (lf 34638576050203)) (lf 1008928926708973774) (lf 3178833)) (node (node (lf 8117414155484147122316) (lf 8634112164368642523208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042021443) (lf 828743699994705940) (lf 55531042021443) (lf 55531042021443)) (lf 1108013067185963174) (lf 1035913685531148316)) (node (node (lf 12416589961) (lf 1130507969470382092) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 882795691616272420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091) (lf 125356405981236))) (node (node (node (lf 900799099506311300) (lf 8634112140179386712092) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579237) (lf 1130534361910591562) (lf 31339638579237) (lf 31339638579237)) (lf 14967038163) (lf 3195163)) (node (node (lf 117110136348821) (lf 8486421110491804434490) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107373) (lf 7453151215494289850380) (lf 12685107373) (lf 12685107373)) (lf 123709890896033) (lf 3408225)) (node (node (lf 1335331) (lf 116556689178708) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 7453232285785140805654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908937) (lf 963882479772155980)) (node (node (lf 1053944578930204810) (lf 1130534358420930582) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793800333) (lf 855775193363628070) (lf 121509793800333) (lf 121509793800333)) (lf 8523800679) (lf 105565599039546)))) (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 1130496975964553252) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271052884082760) (lf 7674728333653995716650) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 137454792966332)) (node (node (lf 7527046286980976582794) (lf 8265123224305089069100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841239) (lf 7674584199774221926408) (lf 105015642841239) (lf 105015642841239)) (lf 1558297154224275482) (lf 3391797)) (node (node (lf 1270064574820999186) (lf 1035930177333149754) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 12819316918) (lf 7453232280287582666764) (lf 12819316918) (lf 12819316918)) (lf 1603336999258325028) (lf 3359091)) (node (node (lf 125905692565667) (lf 1026943867859796064) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455598217) (lf 7010591495007622332442) (lf 114912455598217) (lf 114912455598217)) (lf 15906726061) (lf 128652189499498))) (node (node (node (lf 4630585349) (lf 125358687682646) (lf 4630585349) (lf 4630585349)) (node (lf 516135) (lf 138000118366250) (lf 516135) (lf 516135)) (node (lf 6107603027) (lf 8781532985775163473976) (lf 6107603027) (lf 6107603027)) (lf 3293443)) (node (node (lf 14027071633) (lf 8043681235024925491252) (lf 14027071633) (lf 14027071633)) (node (lf 171528109367348) (lf 8560117987306438590472) (lf 171528109367348) (lf 171528109367348)) (lf 14832803997) (lf 3211591)) (node (node (lf 88521223397517) (lf 918844282663174216) (lf 88521223397517) (lf 88521223397517)) (node (lf 869298094524989600) (lf 6789122476433113088020) (lf 869298094524989600) (lf 869298094524989600)) (lf 61029808136231) (lf 13691347020)) (node (node (lf 11208532105) (lf 1130496974085505032) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 7231952427191074488352) (lf 129206509478091) (lf 129206509478091)) (lf 131407411994831) (lf 117659287601196))) (node (node (node (lf 13221798021) (lf 15436071014) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 138001460543550) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 8560289157077627813956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178773)) (node (node (lf 14161240211) (lf 8633913996089433210934) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8781587002582412951560) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 122610177982670) (lf 3342673)) (node (node (lf 158336117121052) (lf 1053952272424058952) (lf 158336117121052) (lf 158336117121052)) (node (lf 55531042086981) (lf 8560145015501272629268) (lf 55531042086981) (lf 55531042086981)) (lf 62129454243941) (lf 963864887586111532)) (node (node (lf 1044936280432230564) (lf 1130507970007253012) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 42336231399437) (lf 7453250308979743342630) (lf 42336231399437) (lf 42336231399437)) (lf 2056439) (lf 12080627764))) (node (node (node (lf 1663115) (lf 8486313016404165951532) (lf 1663115) (lf 1663115)) (node (lf 1387139475112869908) (lf 6124949611188743929864) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 135804653068439) (lf 3178785)) (node (node (lf 954862087519248530) (lf 7896161328929044070458) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559197) (lf 8781316788803793485836) (lf 12953559197) (lf 12953559197)) (lf 6913040483) (lf 3424613)) (node (node (lf 11476967587) (lf 981902374967394390) (lf 11476967587) (lf 11476967587)) (node (lf 1468229558448218178) (lf 7674674279463350894614) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1630363545429098538) (lf 963886877818667092)) (node (node (lf 26941055131685) (lf 1130496975293464602) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 7453367402570055188518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023639) (lf 119859250413626)))) (node (node (node (node (lf 1597575) (lf 116561923440716) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 1130496976098770982) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858317001) (lf 8560199070791429079082) (lf 114912858317001) (lf 114912858317001)) (lf 1040481)) (node (node (lf 1695889) (lf 8634112148975479734316) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 7453232278088559411208) (lf 135801968320663) (lf 135801968320663)) (lf 9224371956933029675210) (lf 3178809)) (node (node (lf 120409073885339) (lf 8043681241621995257920) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953509409) (lf 7674611223571009454092) (lf 35737953509409) (lf 35737953509409)) (lf 130307766132933) (lf 3252619)) (node (node (lf 12148056197) (lf 1053965465624068192) (lf 12148056197) (lf 12148056197)) (node (lf 15638077641) (lf 1044919782925189146) (lf 15638077641) (lf 15638077641)) (lf 1067481769849749676) (lf 105563585773596))) (node (node (node (lf 2483200005) (lf 123159932829786) (lf 2483200005) (lf 2483200005)) (node (lf 4362477613) (lf 1130534359763107882) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 8781650079365475319864) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 1543675923) (lf 918833287546896436) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 7674701293364533772296) (lf 12953526455) (lf 12953526455)) (lf 69825498701915) (lf 3342663)) (node (node (lf 103914654638221) (lf 8043744296414825070664) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 7453232284685629177876) (lf 5033746499) (lf 5033746499)) (lf 131407277777123) (lf 15436144742)) (node (node (lf 15637815463) (lf 1130514566271811592) (lf 15637815463) (lf 15637815463)) (node (lf 120410416439491) (lf 8191291205416773091360) (lf 120410416439491) (lf 120410416439491)) (lf 16040902862) (lf 11543642156))) (node (node (node (lf 1122313) (lf 7895981168451274506268) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 1130531062570352702) (lf 12148170899) (lf 12148170899)) (lf 14832804037) (lf 3293461)) (node (node (lf 10182836931262867980292) (lf 8633941019886220738618) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911211163) (lf 6051198665889813790732) (lf 105015911211163) (lf 105015911211163)) (lf 6510338081) (lf 3490133)) (node (node (lf 106113677893777) (lf 1035940072937799756) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115941660810297348) (lf 936830091722801172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282160193960349040712) (lf 94567329038380)) (node (node (lf 1400875) (lf 1130494776001740822) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 7010591501604692099110) (lf 130306155323595) (lf 130306155323595)) (lf 2056419) (lf 116560447045686))) (node (node (node (lf 1207006483456303108) (lf 8633913990591875072044) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 846777897163571348) (lf 666607516339306504) (lf 846777897163571348) (lf 846777897163571348)) (lf 1761493) (lf 3326241)) (node (node (lf 152835740327954) (lf 8043744288718243676218) (lf 152835740327954) (lf 152835740327954)) (node (lf 1564735) (lf 6125012663782550487052) (lf 1564735) (lf 1564735)) (lf 15504023779) (lf 3359079)) (node (node (lf 12013854883) (lf 1053959969005453398) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 7674728322658879438870) (lf 44535120453701) (lf 44535120453701)) (lf 130307900334283) (lf 116557561593940)) (node (node (lf 11068262641749675245580) (lf 1130514567479771162) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966989007) (lf 8191264187117543702566) (lf 14966989007) (lf 14966989007)) (lf 2023657) (lf 12483166266))))))
set_option maxRecDepth 524288 in
private def p23688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c18182d51a9224d415287e885af078417f89d7126a352216ac2c30c0a350215dc5e30bae181416a82ff03c20b5c12b82531a9224d44eb8303057622b40da8d3f05562362456c93500e6183c30385e30bae181430482a5115a09fc06481288577178c2eb8605057634fc65082a511590aee30785e30c0a22d446c82bb04f935260fa86050c12336c4fb4d47854635160df86029a87183c2eb82cb065e072c3014d41859623624ebc5e30bae181446e82c305490b560f082d4824f01cc3038609006200cc4e789d7019204e40934d3f857e0b1445647d38c1e178c3028d191a2209fc3e94d3d8b52270268fc9350bc6175c3028609047a293468883171a3e0a9a50dc0a9143534ee3028d39880216f269bc9f70ae627fa535c411075229aa69ac6051a67101c2de4d3199ba34846954d2f8c0a16f2696c401014934ae1148d298456287a693c273031d349629685b89a47101c2694d21847a29343028609062e347e0d785b890f728f451b887b198d34763048293062d346e0538cd49a3303246604d118c12344268bc05b0526041a65cc25319711a3e391868e8d171c7c3454d158cf6190e38f8642949b27041178a4c997309d465c82d29a271ca43534d1186260afc18b46398c0a24b431c85a91265343e0238c969a1b00cc0304d0b8c12178c2eb8ced054e0c5a684ca290a6e298a683c7250c99340e28a8cdf8baa337c3794cf7809e0242673c163066d338e2d2898e99ab01c40228090922f182430289170b4a244a667c05b00de183c3068ccd808a011c0a74a1d87fa2872529c71f0d711a3634686ed0d79293631589c1148308e45104a1d80e2181c3028cd493bb0cfc236837a9367009c0f9493580e6333a315c9c1046a18ac67a8cdd138208bc518487b817a030c66089f690f3018400080fe90ef15cc529469380ee18be1fe80a48c5718bc0da862a8ccb1c7c33246398c0a24d449885af125d18ae31789c10c1e18241898317066e0a6467e862a8c6b18e4349462b850a08bc4fc89e3018629140db81b913722934297838901fe1984333862b0c6a18fc35d8067000a0dda317c07113a201744e0860f0c1618242f1821f143a0c4c18b828505220a6413e89ef066e029467e8a1b136618bc43b887904e608d45194879845e275243bc60510f621e40d785af10ed26ce307860b043e0cdc50d85e304fa0c644ee89b30c5d27764fc8a1913c629044ea80c313b9286e038813d1999277613982b101fe332434f49b380e207dc4fb89e11466030c4d98091005e011467389b69367181409e89d304e61f4c3ea85a50fad18be307860b043e01c42f185e113ba27cc50b80c31366025404883d1027a03646478339076603fc50d86630ae618bc36383ae936700bc0228ce7136533263918660998f11b408246738e2619ca50ec609035a0c5a4f7c60f0c1202a466449d18c1218144f749c18c1e182c304860513a233dc0388ce319d2270410f89ef82fa07ca4e0c9d10c12340c6748ce3143a0a1414c89ef198e03fc330862b0c7e06f44e08d05806a0182674c9d119d234045274d03848a0c42680c60919ff09141894ce9845628ba671ccf713a20844527820d19d11a1e671868699fb04dc6794cfb8e461a1a67cc7250cdd33de304831313a2091467ac60f0c1618243028223044e33ae03a817703e5274666e8a3f13a2335c6754cd98e461ad266bc60914270ca418949d98cee055a4e8ccdd147e332c66c8cd719960a14509860f0c1227bc1898319066e331c07f86610c5619dc0aa812b19e6281c4ec812f01562742679c6090c0e33c6039812493b32764097807113a133be2f185d700b601741538cca99d708a45274cd799ba28fc3048ceb149e0c94188829119ad33b63048327062533ae66e8ce9845228fa673c0ff00c233963308ce38e4618fa32cc7250cb133860228c8c99bf1ca438b4cdd8c12181466dc07503dd336614c8cd7846228ba66ac3e10795331e05e80c3198d334e31c868c8e131c9c3844ccf8c12181c6674cd180e6333e067812893b304ac096812f13b22744666c04d0121332e304831699930cdc1894cc79982281a662c7c10c3a1efa661c1a1194133063048607197f01cc0944cbd8c120c4a65cccb90d4d1a5e39386969977096413f46ef8db61c9c3774cb98e521a5265bc43708a9316e2d4837318b532d636c86e38e521b8a34dc2cb066118f634d863d0dbe1152659c5eb1963009c014850c810f12e40438161029932be17b86168867165425683bd07e510a6214809f086532b621a84529957004c014836899530ba4653c07502ee07b2652c4b102d1328e13d80cb01e532861628c9f85e609f264ec0c701e50ba630482e899370bd430b4c99813e05a264bc059015e01ba64ac6bb19271c4c3334c9185da096c13e4c8f8142028c016417b82f205ec2f54c8d80b202dc645c3a100dd32260578166990f101c0524c8589620fe2641c3ff099d3206057816898ff02bc63ec059073601ba373c7230dcd31ee06380f498f312c41fd4c7789d231d61ff843098e71814304891a98e30cac05a824c98df1054636c6b50e461b3a277c4ef0c2d31ae02c80b3072e01ba0ccc1a5033200b2634c4b90c2d319e0be81ea8deb1c9c37a442787521262211c423084e0292632c43f088200b2631c17d0361318625e84390929317e20683730725) (ReplayFast.packedGroup 6 0x283c69d8605022616f2488c33f12030e1c1bb4113822629c40508a67122229744d48a3d0c120c5c1c3811314da0cfc3028901050a1aec3898667046228b414c872713d126a6304831313a2269668e8a2c9223044c0508ceb046628f2480cd2506ed044e3028d390c0a16f40898911134a124c30685d70c1217842028a6314b2330423c89e9135211b425f8901045213cc66b8a46934b124c30285bd0c0a1824050840514b2297c51c49118466124c3038605142e286403b8405003e0f3a089c111022627bc4d289ed0c1233dc52e831706260a1418c86391422244466b887f149608a451e4a2f803e02924d2c9a5141f101469749a5934a124c4f78113022218244f48a59062e0c4c14283190c72283c6858cd710fe291c1148a38934b124c30386050c120b3c517801d0032007c05181f3134927be30489ef19ee297418b8299145a34f630483131a3b3474690c23114793476302860900ea07bc1158245149533de1678a3d00ea33ae4e88237145927be249805b145e27bc3028493198210142de4cc18c12296418b8299046228a24f7c6051a72016c30686070c1618146398077080a0f2c52883cf146a0d0468e83fb014a02ac4f74c738c0a182451c8a5900ea297e4e881ef062628a41158245148d294630480750c0a07cc0158607080a0f3a517c2cf1433181469c84930c1a181c3058605142e01dc20283cb079e00ac1a083fb0c0a182411680a503e602ac5184a17947201d44e8823714512816278843093d327b424989e893af22d44eb49e5863209324ebca35046a29824d8ca0b025a274a4d4c5e10976175c23c86070c12242c483849308da27a24d3c1251a6e281a45ac233116926961e78a389267190c369492d91ba24ae1168a349227244c11c823b1449244e517823714c1244652e8d0b1421237e23484d909a1237611982291485236626e846d1201235e3138156916b08ec51f48b189ba106a43cc6470cd221e2456c6050c1228646758a3090fb05dc43e48a580b611d408446b18e3e1ac244fc0c71a2d227635586be910b01c43028609041207ba43fc07513a121f6302860900ea08140f847fd9a2a05523f4c67d00c61c4c322479980fa018c3aec6430c9d1c9e06180fe8db710e425e84968d4f330406481508c73055407f83338cca19ea16bc6d705ab1aac32942d38c3a24ca155c0710156084467b420393f624d44f241ff8e4e1b6a0dac25304ed06be12982d2824b04940d781ff040618e40da8a430c0e18143048129004e08a40f98a34836b24d431c860f0c0e182c302860905aa06d4353875d066604a467e802703e6088a0dac6390c1e178c2eb860b05560a944e881b5057e087c3cc42d58c72183c2f185d70c160c643cc82d505560a944e882d685ab0c6430286090ffa0b5463947bd845a27e23aec6050c121d723ccc6050c1221fc453830311091d763fe88de8d4f181430488ad10fd18e6307860b0c0a01d403882230eb9080e0d789f9040607fe0d7812503fe27e4690822b13e90b5e0da821e83ff183c30586050c1201cc6608d110626009c19b81f319fa088c3de41af824a178c2eb86050c1207fc31c82d7126a332c6888313054e09140d788a50b7234f444f42d7824a07fc2eb86a7048a0c9466e89f71a8a0b5a353c125197a07fa31cc1ff0c0a182467f88a683ff07fc2f185df0bae182c30286a713f61fa412287fd0c720c0c4d882c3054606cc0df81af140a14944d68557135118e60ff86a713f61fa412287fd0bc6175c31c81af054607443cc8a048c7318142dc8639140d1fa635389fb03fe178c2ef85d70c16181445383030612221443e82bf114a0a8c0d981bf035e2814292889f0aae2272353c1ff0bc6175c30289350d4e06ec15587e90ffa0914456c8a7061221f23fec6050ffa0c0418489328ffb181446e830311b11fa635381d114be1e6430287d38c4218944d847998c0a177c0e3860b03a2149416581bb0bae24ac49885570a9e24b2353c9350c0a1a9c12287bc8d4f178c2eb82a503fe18143cc88d912660c244f286a714a11e662f185d7054a07fc302879906060c0446e47998bc6175c15289e50f3218143f4479994a2175c353c2891a8a28920ffc60f0bc6175c302860918e621fc12288df197a07fc49a86a7054a235c18289e514a20a241578a25116206cc13e46a78c12181448c8c730bc6177c2eb860b0376071c0e882ab0a4a235c488830514be155c2a7891283ff31cc302860913f60c1446b82c303fe27ea16bc23113e90b5618288d6857706cc15141ff98e6178c2eb86050c120c146a388d6824b04940ff4203845a27ea0ffc6050c121ff2092c60f0bc6175c30282bb0d4e1ca434882d505ae22b449a8ccb1a320a9c13f81af0f3201cc3038609024a332c0d78d1f1a32183c30685df0c16181466b81b3037e054429285b900f2270410187d303fe062c4d285a9134d07fe0f081fe8407181446989a90316080a456c1f519ba07844fb47998b72293216bcd1105ab0b544fd81f505ae078451a42d780e6181430488ac85ab07d4302860903c20b54142830906021e6c3cc893305ae27dc0f8802702fa27d4146810713b50b5e302879b05fe07d42f18609126a350c65088d305ae22b60f8802719810b5e2ef860b0c0a278450b828d050e062c50f8a331352070c29242d583c20bfc2f185d70c0a)) (q (ReplayFast.packedGroup 6 0xa1443f82d513c11b1e52f8a3c8cc30e1c33781ef0c120c5c14c8285080e1b1c4f682d58e4e0b5433046c78bc219bc0f78609062e0a642eb840708f2102c66b860d09e621fc00f86070c0a1b1c48481e71326261426089749213181c304890b1212130447f489788da0402363c5e10bae11e4205860d09e6181c50589e109ba11b44b8466f83de21fc4eb81ef10fe007c3038609080e19bc52b8a370c32299a337c4050c0a225c1198a590b720cfc1c3801f0a5a244435a86b70e461c9431f866f0d8e01941d8800103ce046244bc1ef10fe10143028a35142e16e41c3852d12221e2e35a82d58e4618fc03441ef85aa1824189832519de007c303860503de271c44b8a2b017227a469780a51452270403a878b0ae6287a44bc1ef112e0b524e3c1ef05aa335c00f860d0c0e181420589ef09e6225c5048a2d09ba26244c285bd130e16944e0489785fe181411c85bd14c107be16a88971382028430483130c0a271c11a81ef143d271e44b82d50472270244bc0a105aa182418986050802225c5158231147607be12281ee912f0b5466b84070802183427980a10c120c4c00f86070c0a271c5338a0d09ba24244c2824503de225c0f28a36938f100416a8cd70c1a101c279801f0c0e271c5168a0909ba20fa4e3c40705aa34f416a840505fe08c45368c73067e244430483130632335c00f86b50d6e1c8c392863f0cee1b1c1d683d514e621f44428d05138d29ce505864d89ba056a16ac64d003e0b546978a5714c2289430385df0bae181453942d585aa193452d8a25003e181c2ef85d70c0a100452b855319ee2982539c55319ed1936539864c9a1302e44e74cf78a6e262c4c785a5131929ce53989128c330b3c30c890a94e70b542008237145529b63028d2494331adc4efc7250d8d0b5616a864c939f01d405249c980ee0f2a16ac2d5080e244a478c0b50149237e05a816885ab0b5452b82d5046e289a16ac2d50c9b34bc48942d585aa2894489801f0c0a101452c833f0c9a1afe69289108c9b1adc39286c7075a0f5411889cf110a28d216ac91301460284302860905aa11a41198237145a287c23681f313be009c08442d5880a02841c386050c1208cc11b8a17143e0cfc44281ef06ea27240fa86bf07aa0b54508411382221caa00fca190c9a007c0898d2f14da2982089c1130c9a237c4788a4d13df181c26b85e30bae18241898317064a11d415348f1803e286452b48df8c9a34ba00fc01f0c9a286446f887f1a5e298431582351469237e00f864d143234bc478401f8226193450c88df003e34bc530879b846a1e6a4d4c299062d1e6e43f860714e6134a00fc8df0c0e044c32684d3003e21fc50c8d2f14c227bc50c864d0226181c26b846909a6136446f83871a5e298419f83750d6a1c8c367841b082a0f541d4887f0c0a08d42d689cb0f3602ac67548df8c9a28646978a6111be26a2537c077079d26a630482350472244c1898a1f14560c9403a80b9122f33bc05248df943219346978a6111be245c11a8a6e922f1934089860709ae11a426984d9143234bc53083870bae177c2a98379122e1ad408887230cee26a2537c6070c0a1824684853700ee0f3c50f802b03e5245e48b837918da106a46fc387143219346978a610bae177c2a986070226134c26c84d708d20cfc1ba86b50e4619dc367841b082a0ea446f8111135308e453748df8c0a182448d85a911bd193650c81130c9a101c53089a914db21fc520c235146d26a6089864d1432101c5308239144d193650c811307fe19342038a61135221fc4d8c235147526a6326811307fe28642038a61047228aa326ca190226101c53082350c99240e46f8903123519360898407143219344d4887f0c5628d24d4c113080e193450c88f18d72298246fc60911e11ae61178a408c9b044c201809f01422864304864d10fe28e451a833f062e0c4c66b828505320c6450589e1018618e407f812b025e26c4330866713960134391871301261b3c35d83d111bd193650c8113080e298420183ff0bbe175c2a9864d14da26a4306860b00f20f541fc86b894db182468488f1922e245235cc6050c1223c447a85af11dd193650c8113080e298408886b90c9a26a64d4888514d926a650c8113080e298411c89c88d732864089840714c2100c4d4464d80620cfc1ea807f0c9e193438f87250d721b4446f4ceb80ba029263cc38d0829007e03b86070c0a0f3c1a0801f0796182c4f480a5015631e250cc2331431237e303838706ea237c20a4a3f8eba020250cc23b022634d451f807513a22862660c22d046e2882539c4e51475297e11a8a72920716a448c41138226240c5398a5f046a28f252fc07513a208e451649039206044c52f823514c129be3048a250626335c18c8155141127a603b86070c0a27a252fc233120528be1a080ab07f527a61fe80b9120f28bc1e749038c0a044c2eb86090bc2297c53089e910fe28dc51a8317062618ac14282990632335c4f084791416030c23686390222240c2d9890693d329bc0898a5f14c227a403b86050c1207bc489822f04720c4c1228a2090df18142d285a9122e04444374a6193822982537c113147e29b611c8a1e94bf044c52f8a6390fe22d252fc11314330bfc4894a11806202024f4c493022629bc4f489ef846a28e24f4c07513a226a611c8a288227) (q (ReplayFast.packedGroup 6 0xf3e240806e8757011405380710c1a182c66a8095199e0e6c1f941e781720ffc0524129803e08dc4da41278bbe175c30281d30147153c2dc408f8e26197200fc0a3011e049c00f8a0f0c55007e051808f024e182418b8299050a0c4c18c887f00ee181c66b801f19e604a4330812b017a10144c283aa803f023c051812713d2335c3048317053221fc302801f024a27dc11a81e70cce281a093c08f00ee181c3028609024e16cc0948029079e101435c45b3811e049c00f89f5045627e2093c0a3003e178c2eb860906260c5c19282a7126a27d4118823913ee2944503408f8146049c304831705320a44189887f0c1e18e40398cf31a3204ac047862b066e33f40af85b31a3e007c09289d5146227345228a490066078c1c38798811f181c304863900e604a405e8cf30256028c68c8317050a0c4c18c801f024a183c3068cd70cc20eac0a8823503ce078c4e087f70f5e34ec203808f09e61fc43ff8a6b0ff118e6051801f024a181431c89f70452079c4fc8cd71a76199e2de8a0113e2276c30685d70c1217842038a0308f213cc46c89fc861732f46658325054d049e05186070bc6175c302860906260c5c18c8285024e01cc49a8cf30252342c153812b004e02f419281f30d7e0eaa093c01f13fe27d41158231047227e44fb8a0710fa221466e8d3b13e627140fa8a01006a34141ea8a3e8147049c051830b0797080c512430b8146049c363420390fe080a16ac5c7082d049e0938a6301463302093cd2f0146181c30286090142049c094802703e6080e46e82d4824f007c3de40a38146049c53082350cde049e051860d0c0e182c3028127040621fc330830b0c72102c03b83cb079e28bc67546618c1e1834303860912e118e600f89a68757278431c8a0a8617007c0928a01140e27a469b42038146244a093c0a3024e182430280a10c0e04a401381f31169049e00f823b140d028e00f860f0c1a181c3048d3b014627ec52d807319e604a400d80c9125a007c10189fb024e10142038a5914ba295c19f892a814718142de83ab1a76007c30385d70c121784203866701462804330893513d611e42368977061623fa333c0a1046622b2051c4050142028c11986b4814721ec43f840701460284303860912ea24d40948027017a263429689110d7608cc3898a3d13c2199c44b498d8bc6175c0d881bb054925d643d887f003e08cc4fb487b8142181c302860910f604a401381f3046608dc50f487b803e08dc4fa43ab9a76007c307860d0c0e182443d89fb14b601cc679812900360324496801f040627ec0938125080a101c52c8a5d0756295a4b8c07319e604a400d80c9125b25c4052487b846634ec00f860f0c1a181c304887b10fe28ec4fb807319e604a4064892d19d625c605580b502a124b600f89f7126a2784303860900e604a406489d30066049420284070d6a28f445683ab875624ae1c3846d122f018c485c3751213336431f466f803e181c302860913f628d4039866e90f734bc050823710f522b600f86070c0a18244fe866f146d21ee00f86070c0a18244fa866f143d1ad600f86070c0a18244ff8a390cdf26cc09445b3880233b448b41ef99f21ada00fc1ef0cde29342d982290b66007c69d8a3b00ea27441158a2a8cdf16cc0f7866f10fe24b22d9c1ef0d6a16cc52646b583de290c2d9823b149d16ce0f7801f1a76292200fc01f03de29142d9887f045228da2d9c1ef148a08ac513401f83de007c30385df0bae18142d9887b0c5633a42a986b50f36288429b8ce3131521ee2d9887b10fe275a43dc5b312251ad62e3879a8b6734bc0f786b510fe16cc31589d68b67101420386b510fe0e1c0f7801f0c0e175c30286090bc216cc18b8285053211e443d8229115a25d40f388fe915b292c23689e290f728f451c89e1067e21ec236866b113a0dd22d9c1ef11ba1ad443f85b28d6b07bc35a86b88f37181c3028995132216bc4c646b992261ae467446b5880e07bc35a8a2d0456292a35ac1ef0d6a077c35fcd2b0462288235ac609080a02841c381ef0c0a1e6c0f9802702ee22b41158a29142a00d4032863f0e461ad435f48ad814607bc52388ad067e00d4032863f0e461ad41ba846908da04244f1479b9a5228c2337c1ef0cde2894363c22b148519be0f78cc08c33136c20d45b383de0b564958a3083df0b540f7887f00ba18242d9861919ae0c4c18b8319050a0a643378d2f138208d451d8a0b13c202e406180a50c7201c409789ca8cdf28dc11a8a69080229922d9c2d503de21fc00f86090c320c5c14c866f1a5e270448485b30f361b1a337c61903de182418b829919ae0b5443f801f0cde270448485b30d8e0ffc4d845b38bae178425d84790b65242630c81ef0c120c5c14c887f046a27822d9c6070c0a11b44ba85b312ed19be30686070bae18142f08407080219842798479147627ac484846d03ce25d230cc1ef10fe242c16a81ef10fe18644eb8661880e1004538461985aa07bc43f801f13ae181c304840114b6186451d42d58cc207bc43f866f05aa34bc4b842d58cde19841c382d51a5e261611a89c0921734bc4eb466f83de21fc4eb8d2f0cc307bc43f86090cde335c189831706320a1414c8661121625c652089c09217101c53389e7141a137439383338666056a330c66f070e19844e0823505ab07bc30483170532) (ReplayFast.packedGroup 6 0x8cc0f48bf1059a33fa196c873015600fc54f8bd7172224b41968be504662fc419488ed179200d438f48ed865202ac108824c8e3f0184320865902ce04f459f80c111d90cb6496803f153e21cc4c5813d167e00cc196863f00c10cb65c880c1065a2f5c66483cb131a2fc438f89b18ffe0c3a4c6c2cf022924b643980ab17ae04ac496498b90e602ac5eb892d84662fc4434c32902cd1a0e13082e8807f21cc5eb892d17ca21a44c68ba7162e2e4409780b103922f240e98173007607ec600807d007e193c59f8683008e06444c5806e931b21cc5c8892d10d226345d349a78642093201fc173018200fc13988ff0cae197c1e586850cde07840c7498d81622f94022806f03922f245eb817303a630044c68b3f145208d460189a7025605140a1807101620114037837d00b228a40528c8708022ffc5fe84dd02ae19fc355841507a2025410b8616934f011405881c91a36024c10a82170ffa269607a80fd019609f24c7c5bf0b7a141c2c7498d818204b401f827311fe197c3428193131714441cd8bf692eb0cec1ba4869925a2f944398bd70e0e25d458b8329016207240b38bc9025607ec01d817300fa192c347886903d12616234810892eb0ca45c880b10392059c5e4812b027a05cc59f8971818209cc01f88ff0cbe1a140c7893583ea0932496c1cf10e524ae063810a9227016c696490382ae01fc683867891ff00fc476c27301bd237638c836c91b300c409786b891af0a2439348b5880e16fa316c29d052e17aa1a7c5010b1d038e017804d009e01440308b45179a305432080c102e209cc32c86810c5a038c1a781928d1b1a341bc48ad8a0e153a445cd1502ad21fe43f8644910b0f6403f487f8cfa21ea313c62702a921f61b68599190921ee46b81548e2704046498632864f0c9c0548167027e1c4a094c045014e04a2439c87317ba08c46034873845208ac5eb487181ca0654016486f88ea0432434c2cd0625219e14282cd061d1ffe16681148ffb12d430b417b82f6069a3fcc64300c91fde29081da8d2b18ec34a471385261c4a110c33b06ed0876110861304391fc60a181450c2d1ca666487268e4b190c03447238c860182390c0ad07d6025238fc28505261c9c5b7471d816e05a238dc21b0c2d1c661a283430bd5086e027821b07e2025210cc21b04311c560308ce50e4d1c4e68b80d105d20c42387c1090bfa0a8a386c6a10cf50aa62a58c1e85430a842ee82a88e0f2fc41198bd68e0712e465246f78e421bda318c71f0c611bc638f87028d431c7c35046838e3e1a0a32dc71f0cb518a639186288d8b1c8c38746ad8e461b12062c6ad01891a76356869c8dbf1bc436f46c38de21b0a382c7150e191be638a86f88c771ca431d46ff8e521c1a36bc7290dfd1aae35586d68d671aac35946ed8dda1c12352c6ed0d491a1637686848dd71c4c37546a38e261a8a33ec7130cf918b6392862c8d5f1c9435746818e4a1a022eac71d0ba91c5e38d85d48cab1c642ea463b8e2e1752062c6550189003631d800c8c6f18dc00646338c660032318c631001918b6316800c8c5318a400647bd80a6328a3d7c0b718ed0f1e03b83c6813301c404c409580e202521e4c07707910f3603b83cc8b1718142c541b180ba06c20f9c07503e507ae03a81ea83db01d40f6479b80ea319a0f8c07503e10b9630482e48943181c250458f8c0a163a251c6070945129630384a4893f181c24f410d80b60432037c05900dd024e0388092812301c4048409780e2025a085c05b0215042602d81088b1b18142c645918c0a16422c4c6050b110b9e30482e685c71824171412380e6048a090c0730241129e30384a681470e9c051474f809631fa365c05d18c5007e00f89be8d8f007c4dd46bf803e26e210cc2190c2d1ae63fe80608cdf030409681148cdb1424016462b818e041a306c12d0ffa34322efc5950c2d05262cc8616828f052430a81468aa70be42ce821e8a9714cc60c410780b6041a20fc4dd17fd0eae2ce83f2861713a4641420389ce05a20f3c615065d028e09385e30bae028c49a830a8147049c3048317024e1824189866f0cda049c2eb820319ae183c30685df075605340f38125014634d42a989c10c0e1814315841f0c0a0444439886f10e1107e30286091205028e09286070bbe175c30281d30146152c4e0841f092618ae4c9879b0b52262a20fcd2114590eae05881270bae178c1538cef00e202941d58d01024d0eae0228071012a33541d5841f199d079e09385d7040633bc66b860f0c1a181c2ef860b029a18ac69a85531382269c2b98a1f1416272c51b812f0a6e1d3c43481e707520fe4433462b8c1a049c66b86090626182c31589f1140627dc4d389c51a760fe450084f309ba0f5447681e5048a222a35ac6ab0d9518ae093866d0bae181c2ef86b503a6028c2a589c10f36169431546b58c120c4c24989a48cdb182409383130cda19be1228cdc8cdb007c4da8231136d0f2e391866c8407049c30483250625049e0938203148608ac1e54203824e080c0938cc08cbb07f401d807c824f007c09381bd137a1974093466780520dba32ec87f0cb9049e00f8127137a074c05189128cc318940ad4127824e244a094c0591915049e09381288cbb007c11989b68c73012c635462b8b46263a051c5df0bae181405143cf80b20f3a2d9c4f102d1)))) (q (q (ReplayFast.packedGroup 6 0x1cc5158a0e946f04cc5b34a3589f214523c7c0750f1e28d40978131166928d63c7807100ea2b8c0968b0694630c5c0934a2f8966058c0a64a2d80ee01cc2558a2c8dc31a743704a2d887a1292515ca27051a2cac5b3813315f128a629f85ea944f01c40398b85165a04cc57f46a98e0a1aa250ac6f90a251e3e038807500e62c045c38133165d1d863c783090ec1283e0388073142a283c59c81311615285650a8b8a944b01c40398b89160604cc5984a2182b61c8e391867a943f10c41fc4a1780ee01cc22184a4942b2ccc0998b04941f04b40978ae8941b014404a4a0b8302060c2f54a0989ce1352503c1710c51063e0b8818e940702ac104809494030b7c09049ff840a05dc0f549fd809201ba4fdc4f90a2d27e64e780a500e60ba24fbc5910b2a0f1a4fac0b701522bc24f9c3870cde0de24f8c03107aa01fa4f7c493075927b602980f893d719cc328807e93d3030c08a49e78e46193a03ec75d00f9279605f80c315b5278e04f85bc93c314bc1bb49db84b20bec13f49d785be07aa240c47b09020da24eac21713a702ac04a49d1861a098417149cd89ee145222ac43508a914f629e86d78dae1bca385c4f71a0503f6064812081ef03f400980f68def144c37b870a86e316741b3c367002e0dc24e5c0ad0129271e02883e506820da24e2c5d90a4926fe12d82e8937b10f423349bb85e6185a4dcc2f304fd26de0b18330936712b41de849e936312bc08f84a0931b1abc368497181da119a47fc43d093d23b6177861682c30584052489f848a0cba2bcc4f90af121ce1658602893310dc24c484f85be0c5a3f8c0710152029238dc4ad09491c1e02880928d2b341c35b4691867e0e24344468f88da277464a81048d1b12cc0a8468b806e0e0c344c3770cdf2424031466d808a024a32fc4010b75195e0678106899b1334221849e8c6f033c0904507813e16fc28385bc8a970a1c07f450b81aa096c09044fb819204d4090443b807a0f64040441f987a0a245c1434f8b260d3a196c12119e2035c24f432b8c7e0192193c32902d90aa6285866c851f185c10b824c851712dc30b427785f609f2138c6850c6d0856278842884030cac30b419387fe0e8421840e385fa31c201fc41f10e600fc0c9898d04022d145ca82771816038c58e803100c218fc66488d716e2031c10a86411a0e01f40fa86450cfa09c45d588d902ae0c6412680b9183613744528c1c84e302d4194824c81c708541008b4504ee302c5ca8a3900e202ac071813d028605145d582711a0a01845e680370e363052138c63f0c8a332433e88d702ae2dc402d82391842244c6438c1b09ba307210acb950256038c58e812f065a2eaa071c201168a09dc6058b95147202ac07182ab0122024c5e681f5042e08540b880351a0a18fc3208cc90d02235c0c78b7104da031c3fe80fa840309dc60582ff172a08f4060803300c218fc32083cb1a0e196414588ff01be09c41478b1d00fa08043488d1305a20452147cb9504ee302c01980610c82196414588ff179a02ac10888ed17562794306428b806601843208681025604c458e80ab01c60aac0488bcd03ea05c46934277864a2e541548b45113e2dc40618277163a00c403087150c7e0a141e589b1064a04ac0978bab016a059a13bcb45113e2dc40618325055a02ac0e3804d179a05c401a8d050e2a18fc3208285051e0a2c66483cb0c521a04080843b136204ac04881f5031e064413b84fb0d290aa61928b9505522c7409883270a962dc2193c32505260c52154c03300c218fc1e58b95064a0aa42a58b71064e1c1c5d582cd0cdd152e01980610c7e0f2c060868f0e290aa60558325025604b40b38baa8327107c01f8873131a2a9c5ca81cf0d1a2c7460580b10392074c5e68c1f02e200ec2a58b710d16064c5a280c7020e0a1415481ab0d12341c3f8812b025e32245d54193807605c40608273026223fc32b865f011e18a434286510672064c03f850f0a220f4460a804b07360daa345cc0b0a962dc40e48bcd02e2074c18c8329175604bc0aa867b0cb61a2c47f8b45018e041c14282a90355152e0e48bcd02e2074c2a58c1e8d1b2a9c0e78b95109e2a9c0e981c9179a05c40228c0b016226cc4db8971168a031c0378109020e0df423482850552306434681aa92e305c44b849b7808a04ac68d8c89042a2eac0968b45018e03cc08389b584b209f24d9caa703a6307c0e48bcd02e2302c5b8854b8512235c3348cd30a9606aa427caa703a6307c51c81c9179a01140588321048a346c04a84b90c2e16542cc83f1182a1444427498d883e304411b803e91ff030447f498b8042041a49ac031071a0f64496c06310ff1d7403f48698b2a163a433ccc913b11c1e1928293061d1a0e189831505e21a0a20fc231007d07a602d80a4807f21cc5c8803f153e07a458b8707083e219c5d3887f0e3d219e439803f03d22c5c3838b91153e0ca405a841f00621c7c3208d070fe324d403e471f8062018220fc12b025e2e9c196c0b510d107a643980ab00e200fc54f8b9114522f5c1968ba703d208cc5f8841f006a00dc0198bc917ee2cfc155821b0fe1107e35c8061063218fc3228cc9079619f40ab841f16de030c393868f90ce045220fc05b046a300c4898c87083e2ff20f4c0ab025604b41558b3f179201340b98035012201840fa863f0d1e) (q (ReplayFast.packedGroup 6 0x2a8a515ca2b071a0e3c62c4a2b989e0e446294a27895a0fe2512c13300fd287e01c813101c1240e0998902814702740514a1787da10b24fbc37f15151dbe1c2876e93a3222c03049a783fa02024c7c22b15c9262e2d4853a90fb177423c47cf85fa0932051c207134d007e051801e8f4b222c682479787022aba3cac60116a11dbe1c08ac489ff13fc29245518ede03d22a6c5510bb215323c9c59d19351e461c18c328f1f332407f477185e20c4a344c33f07590b0e3c38ab080170b0c3b840038016000c344478d86ba1abc320478989ee144a3c3c387071a30c23c2c387071a2d623c1ca7f06fe29f23c0c33b12151dfe34a807e8ef71aac3bcc4150c46105a3bbc5f90582180a3bac59b0c2d1db615e876c8d170cec345477382da0bdc0b447718bf2180a3b7c2fb18d11b862578616836b1b840da476d80ba016c12c82a68ed31af437685608ecf191435d838706ea001403145498b0a161c2a441858bca17a40c242ef83e607b413082ef05c91d9620a87f90da51d8e02280a700dd1d8604f85c08ebf0f943adc341078d1d660608131022d1d5e1788c688233124c08c4755869217aa3a8c05508c60dba3a6c13901f9133625683b509991d2e09d80fc8e93059421284f28e7b0bf40a6868d019232fa39dc4050b020d241e4416182c21bba372c7050dc91ce617589d08e6f1f3c3d280dd10511cce02d810900420292398c60905d6185a396c5fd0bd51cae1aa86f789f2144a377c4b309e5199e3098611029a052c026809489c713e437b857489b713e437986ff0ae912560098666890b30dc55c838318750d3e54c8be107062f8a167c07100ea0914089c19b043900fe3998731007e1cb4517872b05960d3c517898b0226044403980710f2201ec01080110912123407a873909da13c439b807700e20094008887d07e9044e165834f145e122408984a90e750786050807700ea17642fa8a2a8227008400880f50e76262c03b807309460c5c27382ce807f1cc4165898b0142026c038802500220d3c089803f0e7a136c3a485f7142e1214301876108560da427187790ece1e243b9843706a2114c0f086d90dc612541ea876317f20a2461944e38226136c311877f05961d242428113007e1cf426d85f70c061d8450b874b0c461da40a986230f1a1dd421b840d06a2114c37784e28e970b2c39e82f7062e0cc23a4c1130f091cf601f811305960d3c398898b0e7a28b423f87490e951cf639e874d0c461d4239ec11305960d3c398898b01360084008873d02d203d439c81110e751d2605080730f02133c3b6473d85960d3c4c58071004a004450b8a3b0eae1ddc3018a3d0eca107c3b7807b06a20da40f0441f895a287a0f0cafb16420a2458a403f82260b2c050809b00ee01c4012801100e612ec01f8a2d142e28ec251877b0eae1e0c3a58777095a28f41b4842b0ede1d9403d8351081a2c9a01fc1130e620b2c4c581e1083e1cec1a7807700e601d401f809b0042004424984db02d203d4395873980e601c43c88a27144a0a2451b8b2a883f1e1c20f84db88fe1ce220fc72d147a079404d8021002201d40b480f50f1e1d3439e84db09be2eb20f0c2cb069e1cc44c580a1013601d40f084b90e9210bc3c9841f0eb21e243c6877103ca10445b98bd90512303220fc0a1013610bc03b87950eb61d7c3aa84110752107c5fe479580ee01d40f2879516e2302c1448bd68f2b0ea43b986230ee91e4e3c986230f2d1d260f0861100ee01d42c680a100ee01d44c741e185ee0b2c08987870c0628c40388073029e185c3a481e08f0b1e0c31187848e9312ec3c382cb0c06262c050802500ea159c2df89f70bca11e43a447878bee1d263c08783097e1e1a0f0ca310c2e028404d807700e215bc2b5859f0862287c23183f48227044c0f084bb0e921dee03b8073095e128a3b1c76315fa0f4c57d476387aa0f5c5bf41e183c21cc23b0c4b9143d078623482cb069e262c050831709aa07821a7c02303620d3c3a9c5f50c0507863bd83090e8d044e23487310596262c050802300e6078426781130bea06c418b87490ec61dec184876102221d4a3bdcc2f16f60a245f9411388d202840f084cf0e620b2c4c58603069e1d24039876302261cea3b6c1110ec72e6c5b5828917251d263a4878909861e523a4c4bd0c461e3239ec0a1013610c21a7c0230ace06c20f0c469059628b451d834f03c21d6c311875e83c3180c50f80a1013601dc0388025002201d451e842b06d207843a487790eda1d8c03d840d163e2c9c0f283530ef5078650f873d0c46078250fc07700e2287c1cf839907e9287e050809b00ee01c40128011147e028404d807700e2166450f4a3f88620db41fa434f859611a451d8a2d0e6217cc12b8071004a004403a8611095a28f41b48a3f0ece1d6c3a687790ee60d4403d8435069e2c6c0f28792947f12b451682cb08d228ec51e86230ebe1dfc0f0c1e10ee928f62b7860283c3028404d8025002201d421583690ed20d4420681e1182d28ee050807700e6176c26a84a6942f0b2c04d8a170c2a12bc18b816906611e465818af905122bfa1a7c07700ea0d3c2c7879109ea0d5c38bc7170efb1b7c229477b8efa0d3c3bd4a3989720fe2515c5bf0b21283e59b8b31025e2b9a167c78f141e0b3c51546998df21a62517c2f700e201cc5174a2b80e2) (ReplayFast.packedGroup 6 0x20c431dc61d105d17ce4aa861d12ad145e28b86250c42217228bc80d0c3a203a27cc81b0933187440e443796fe2a1c1c38b7c87cf0f4c3b242d383b627f40eb401d803a12245f84087982e09f200ec01d18222fc42418bf105e209a41f382d317e20bc4134808707cf058c28b82dd0d35021e5f8826104b6093c49283e7010e10dc24684f90be612644918621115117ce21b818b0db20d5449189590c422482043c5f3091a18ec04384988c77062c31d835513f61bf434e87e3162a201a31dc9490c42247a2f9c48d0c750f9e17884b30c12185c2f4811f136212941f384e7029913e621b84f90ed6232445d88af0be61c5a3b5c625165a22ca31dc4f9118e232c45588b7086a17cc66f8a728a77168c29d401d8c76007237cc59f13751b665628a3e8c77120c5f844999106221c5c18880892f224c448401d803a3042229c1b9054d008e1638330803b2fc4545801d0df2123428b810f0046216c416843710320d5422986d90dc6125c261861d12f9008e5f8801d0df21234011861d105e10dc24c85f510360d543be85ed8ab2215228bcbf102c60bc42598bc917ed1266417843710360d54583877c804713e45f884b3091a2c741788023106210dc28b85ed0bea235459688db0ed622244a98a5d0aae1df431d834d117a0b1c5e4827f021e04e424c84251819145e28b8b2d103918ee27c818b04a218ea37cc2d3003a2fc449284370df217d4246892311aa188449086e5125d23564ac86e5135d1be6492843709222fc41788bff021e123449185170c4224a449084c306aa253c24b451789f222a44ac83550efa114c2aa86dd0c061be4164851703162352491c6250c3a2cb4491401d803a2fc44b089930c3a26424b1c09f09ad25864b088450c3a25dc21a8b2d091a25224b0c9610c3a258a043c6210c4a265200ec2f100462fc408f8b35010e007405283b50992299a608cbf105e212cc304859f0c2d1b961aa85590ef9109621284210149109e372842684eb304413a4c1b86c2119a60cc6ab0cfd305e0ca819f0059305616b841493571ab43254997932e187c31189aa926f0d5c1aa893698231a644fd4ac5958a27ea4c0c2bd13012e0e21b8b2d8aba2cb2545c2f1004e2e0a31dc63b0de628d2483c077120d1c5e1aa8716933b2a2c4ce89a296cf0b2c5b34c0d874e0fd24c0c0ef04fd1b6e4ca86db1301302e25f84c11065301e27c8576980710143aa8a6e89331264372857498031c641b54bff8c122cd41748027005611345054bfd958a14625f8cbf1109218744254987931218744c34bc984b60b1c5e44bf7829605345f9c04d01f12fc6311861f10b92f7604f84d497b311140cc4bd7880e133a5e6c4450bd52f26654827c975f180c2fb848e912718744494bad8b4a23125d5c5dd0c0526762d1899c974f100c1e44b958296053c05480949727005401583689723100c26a401980e600645c2402380e6008c59a4b8b82120a825c3c4fd0b4615da5c2c2e505ce01d41334b8382362cd25bdc09f099d099e133826900592dce0398071029d2dc61a083c896df187c42447578b321d5a5b5c40f18b52d9e2b3875296b30dcc4c543cd86820f325a2c04d01212cfe2e88278967304e42334b3583da0ba2599c4ab087a015c598c05308cd1df63be86f6965f10d4596c3550e561df63be86fa965706c40ea47578c121d5a593c6ed0d792c761308739061a17e41608a4b0545116622c86fa962f17e416082a28b5f13f42d7853a962b0944157818b04e92c2e02780988eab0d1c3aa4b078aaa21ca2e9c2eb04c20c3417244578df61bf434e86df04f2174c22b44598dbe1162582c3490a192bf61fe83c891db18244764a6985ea2bf24d0c077005a03cc5344971896a0d944b848cf8c3a2682466cb05119a18744674b058c3e188c46a4b018052005c07c4afd848a089a57cc44500592b1636f86fa954f033c091445598c232d422a4aa3816e10c2295c19d0a5525ae2618aa292cb25944b54aa386e631724b2c5a912c92a7e6138baf09ba30a24a8c5a50b5e2542545c5a50b5e266a53fc5a50b5e259a53ec0dd0f552666016826912f3111c2f5494f996a114a493c4c312f11e7e06e879e924b253c493861d1249253e310862512dd23162d189689187231430e88c28a770dcc29d47d386aa32b2169c7d305a524c64a7895485a70b4c4984997933218744cb4a738aba1caa538c17d03e528b606480fa8e7b12cc39e4871833e21c229ec5570a79262e2f7898a883f28b420f4a6d87fe135252fc40b14bd29660388a58864f02d41934a1f8182287a4d3c03b134d1dbe1c4876e831f00d40c7479980621e62533c4af14cd289601c8a2494d7013c0d34a698682119a26fc4df02ad299e08f84a294cb058c3774003800606aa2a7c5e70a9d298e20285850b75298602980fa94bf0e1c5154a5d929e254c2d18956929f16a42d2894e94b70ba41028ca892bf254c1a9895e80fb00c403e4a5980b2029c643466d814e19b252bc43d0941294619e83d30759293e18b831505d60ba21d1c0b3074601ba525c17d03d901f603e8060939b010c1c5851106b905d60ba81b08a7b13dc4e685a90a7929260288090873b012c1ce806e948f326c0b34a45896a119a521c37f15a5290609b8092947f10dc22949038072240a51ec49d024528ee2758616946f13ac2184a318462))) (q (ReplayFast.packedGroup 6 0x34760838ad8994711a42368ca2820733646648d1d050a0a640818ad89a3b1b2c576852d0a860de468bc38915e931d62c28c7509ad34561c380030a5a16fa685c05901620292684c3890f171e2c1bb4d03845608c45728d0915c533fe20084e509a9064e02c80af09ce064c5768af119fe0e9457a82e7190e33b267fc74f15d6139c57680af03262bc44fe8adf131a33fa680c38519ff2bd459ac1d315ca08ac59a4cf786ee14cc57a484b95ca212c672c22b15c1212e6728ae5006a019431f8cd919ee14b466a8af7080e10145798aef163a11b456c884b19fb0a641168ae899ef2444577840517dd33be01a86909947042c56c4b35838a2b824c6c33b19ca0b9c676876915ca172c651840515de32d44c68b34994702bc02c80a48ed31d3c575833b19ca07246518769037a2b82676c74f15d60cec57b822f0b862b940e48cdc99d3172c20d4ce5870e0dfc53a8ce38e9e2baa66fc1b707fa10045768aef15ee06f45728cdf038a2bd266fc33f0b8a18e466ec52f15d6328c1c089e1164e157a1a3c403068d335e23a84d496e32bac1ee8b7099ab08bc5724b0384221c82514c5411451021617e808502a1283e13e8cbb00a603d2407cb03141d07de59d8b4303ee2d22180c3030602203a3ebc17503b90c0e18187ec8f5b1f5c418479d8f6a1e7406e87ac999f0cec4f04cc1809a03ea65ec05501f532d61e9841685af0b5c20b4a7d86820db23edc00906e90c0e18187da8faf29f43eb4ca581aa04825b9c0b3135d2d064dd82f701ed2b2640e861f1029293e1c3837f15911cd607787348c7b18f413c473585f612dc5b94621968e08a45a042cf85da0b3c01f42e78aaa0b9c39a86210e8d28ae2aa838914550b9e03a80730eee21cc17385dd149d0b9e16582e68a9f17742a74ca395be14445754c7589aa12a425249dd825e055a173c2e7179600fa173c07500e60bac17349bf89ca31d2176c07500e60bb44df41ef93ba07bc08c4c8b80521124090871a99130ed4264849e99070894055809298ff082468d4c7d815e27f23bfc12b0efd133e24e84ce98ef05c40d54909823e174a033c06712122c72616c3e1015a30b2436c7d50c3a1f5a435c86b10d931ce6378b1c98e30fac383477f963a0f543bf4c6b87aa1d92425c107004e06c240cc82d1032212a634c4b51791227e165889e85170bf41454347868e126c5374099809a02620cec19d0b361492633c40711e114ee2ad853a98c70dbc243836a82b313740ac4b898c22184c0a64955808a2552584c04f13952c0e5848b0302622e22630c0c9019a128262ec4b708cd2c260998b0295ff04cc0968afe8f1b00dc19e83d70f1a0192456c5bd115a16fa581cb09025a2c0a62dc03500c5313e0618100987b18743d44c338186045a618c2f702991c8e201849d0eb50cb616f832c82bb1c8c0ae4c2f8922100c3ad4c2d87fa10b2613c61707d202e42164c21867e0dda60fc03100c52dc61fe8b70983b0484606c013181930461148ae2981b00a41b54bef845e2bda199c33301fd0a365f78be3051a30b25f7c289050e2fba605c04b18f93016359865297ff15bc3b14bf7819e04225ecc04719392f3602380f8974f02bc0b647698a661da41bb459386822e9a280c5930a012f2e17a889e97570ef438d49c580ae069a164c2c903422eac13e861313890f1e20183c6979318142ef498184b226024e2c9c50c052e0e1798b8297230f1424f486b8c3a21aa5c2c2b919752e0e15c89b48c5f01cc05b862e8c670cf4021863296ff00cc060812d16fb045c4a78062966b0f4c4e64b1d867e0dd22c4c0c1022d060e66d81eb0306162258cc3230c2d2c561d080b309ca20fa52bc5850b791406280858a8d8312ac52b41ff83fe1b02583c11f05e20b92562c58507911fa63f4815495170e0c62a4a87896e32ba3b6c5fd0ed929ce5f18a0788da2fa22f7c5e70bb20a9a195c035140e0caa177ca0b05dd14f62f7853c8dfb12bc37e41978b36065a465c2ed11950fde063810887eb0fdc30883f494cf0e344fdc03700c5245e3b38387192604040048001122d26c602a8cab01e926be023806e93270be40cd827c93230be430b498980aa0da24bec0b71a5925e60f9822492ef124c34449618bb6177406c401985e201cc03a868300312556053809480fb07ec03e49538bce1764152494f99f21902497c5470bd51f6617b81630d190c0e18187d89253132427941978a0a065c292492582a2053406489ec9247015407c492184ca32fa48fc02d02362e1246dc445069522ae2fe8bcc834b069445546bf9a621afa269c4d308f10ba6039807505d123566028bcb03fa2c62464c07711911bf608e86fc8d4f1a9c30b4885807a2212465c25b04fd1a9e353814c91930d0401648c7817e040245bc347078d22ce08482a691271cb44498bd891570bec45548af97221292387c2590e1d1cb612c872c8e1f1c3c15048ab8332221c072827e915300cc031489b854e226606985ea912717f44bc489181ca00b2443c25d04be00b2440c26311011c8602887208887110c38b48839136226425e889491030994016483f87fe10aa41ac95d07522622400c0ef05050c061808800905b302c41f84c31069206642384bd1079201e2fc876a8fc7032c06685ea8efb165c30286168ed709941514717895e127a37ec44b09411b6625986168d3b) (q (ReplayFast.packedGroup 6 0x40653783c9095a128206bc53715d9006e01389c30492081457b80d70362006c56c80d101a60b6200dc021003604641028af7004e092406b81b10b6e02942a18af515da02f40db806d112e0404579846909aa139c27280bb0376092c2a5406d837a02cc0368ae515e2172c1c2881a836f008400d8119040a2bdc013824901ae06c42db80a50a862bd42968aed0052004c3358c93113a1914133838506ee18641bc8005067e0cec579846900ca2bbc57584d709aa29d42be849b093a2eac63181b709fd099e57880b314ea0e2403440d784ca0a141028af715da046412480bd1386099c5728229045a2b8c574858305320a6c14885eb15b22b9c06b8adb053e19a453a429f81fe1c5464980350c8a2b7c03481b91a2d099e0d981bb037a06fc56f8a7515ea0c6c1ed8af0840b2bb4124822f15ca0814577833f037a06fc53a8af50a5e3422102c22f15ca08d4571823b15d216845768119049200840138205036206cc4c781bf15be29d457a854907b60c54427896115e2092c0e181e8840b046411a8ae30b0e08bc572823b15d209244e1828504ca0a6414d85eb15b2035c56d81b3037a2b7c53a80350e290466124801b0042046457b8235045e2b8c5728a4b040a2b7c0df8247037a2bd40528a7507b6337457841ef85de041208cc249017a009c0f78401080e10145788aed15e62bbc08c81b1050a099c14f8ad908da331c177cc9516390a7e0138249023206c44e180cf01a60a7c14c8ae905de1e2a133c3871a0229d208cc1ef15da1014577833f080e2bcc2008af1049202f40148013003600844e1852d0a862bd41c283770d6e33e419282cd04ce046416c80d715b50c960f7852d080a2bbc2038af315da092405e802703e62b8c1198ae9062e26a4142868f15b107be124801b0042009c05281ef03e62b8c1148ae50b7634a40e741ef8042006c12480290026270c13381ef0b760b662a2892e83df00a416680bd01a6112c06b844715b229bc56d8aef0b8214b457681ef09ae2bca124cae104722bdc16c85bd15c208c4571823715d2092416f80290042006c009826705b208e457b80271386160c1928af30666111c4cc847701b10cce63a844b09ad0c96570823115c608e457b858515de15c411b8ae904920b7c56d82cd017a124c08c86750d6a0ec419f8aec84932b841158ae500420b6411b8ae9003602941188ae3004e07ac124831285b3006c5708b2715e208c4571822b15ca08dc574823915ee02f401389c3080e2bcc16c831714260c4c0f9828504ca2b7418c83250b06137444d829d06662b6216cc23915ee10145778aed067e101c579801b164e2bc41188ae304562b9411b8ae9017a00a40098021059a099c16f82d915b6124c08c86710cea294c35a83b10ae2296c56f81710c6200d453a81d31a0233da593c23915ee1004681431b806a06fc57a82e7072233740328ceb0c7e191405a824b19b2332433e831b15b2152c0048b270b7d0c6e5738add19da2ba418d864d02b62bcc26c8cd699db0a6418a454b95ce152c07f8ae9050a0c52671c23315c601d431f8cd9001208dc1168ae115ca06f453a8b2703661b2c0df81bb15be2bd45738cdd050a33ac15a80b515b933760e18aec856b1914351831b05692c9e296890115d9282e0df8af4940b00d40e7498f83a606f42a6497d92fa26360df8ae092fb14b429b8d20909708dc574478b84662b8a3b4c62511611bfe35584148ddb05dc10281ec8d9b0dfc4ba46c5941607ca352c3dd085919a60038add063e1c9c33486a50569186623683788b930e7c502457983762b9a2afc23515ee08a45728d291a4d05d61c4805d05ce0cfc2af852d0d9606c40ba8ae3004e2b7c114803515ca019431f8cd906ea11a40858ad908da349c6438af28abf0e2419f878a87b70b9c05c8ceb08020ff45768af715de14bc0de8a75036633bc56f4003871214cc00141cf83662b7a0e1c0350722019432486ab0c8e1bb431f86c519b2070c57b85c30a5e278420d84170abe27cc488833b15de0f6c20186cd15e61bfc26085b5046a15e20e1c0350722019432486ab080e2bcc2e48618832707140e181bf0372150c53a8ae715ca2b7c01a8aed070e0194322867d0b7e212c2038add15e60c7c3264049867a0eba003c74f000e2bb40248af5036e2b7c4c68af1037a2b94173805915d60cec66e400795da1d3c5758b2715c2012457a82e7015e0164299838106760ddc52986d3000e2b640f4897d080a2bc4577876915ca172c65a400795c2012457a85330e9e2bac1c0833b03262bcc1bb86bd19a61aec649800705122b9c0e7898e800f06ac0038cc6964f2bdc11c8ae08093012457081d3131d012602480af00b206dc0e28adf15ea0b9c0528aed164e1004578898d931a338a593cced191a2bc22b1cb270ac5012602c80110092012c56f8aeb037a07145728af515da0cec4c68af119bb25f457b85c519b934ae2998aec9a53027c04d8d2914ea342c6954d2995da150c57a80350712019431f8d291a5708a45724d29816a2b7405c8af1013e332466c80350a5a270c576838713e6240403284690012191433e8233046a2ba457b85450a8e34a456c846d01fe2bcc142831509aa0c6426c815a9a530a64085889981a22262343c68700c9349e57680b114ea02e4578891708da2bcc11a8d21916a2bda68fc3250629) (ReplayFast.packedGroup 6 0x10b205dc6051a662702051c607095a264204ec3bd10d101762f385d90545016e1818301060a0c243f7405985e62e1200dc0511191001e2dc85bf080a163a001c05b15b2000c570809d000e2ba411682870af22b92003c00315c2016c56c800714ea017402c801b014606cc56f80350abe0184571863f02fa332404281bb049627942a540a3813a0a140018ae1000e29d402e805915ca02ec117822915ee2b8c57680a30d9605d42aa852d0a8e2bbc345854916e102760018ae100b62b640038a7500ba016400d809d15ca02ec1178229045a2bdc5718ae915da028c0be838900d2021431f872915b502760018ae100b62b6402c809d15c6157c0e7409d813a2ba40018ae100b62b640038a7500ba016400d817d010a2b6c5028714813b016405c8af100062b8402d8ad9000e29d450280610c7e338c3c7408585be28044eb8cbf095e0212001c05b15b2001c53a805d15ba016404e801b04562c9c11c823704622b945788af715d22b8c0018ae7051221e466980d715b60b7c50089ff02562b7c3d28c7709ba14b414840d780b62b640018ae70512016404e8b2715e208ac572800714ea235c38a8c93006a191456f806903960e4457a4003846e2ba41158ae51a3e08ac57281d115ea001c53a80d715be341431f8cfb050a000c57640d78456071c572405d80b202d4572822d15d208a4571822f15ee08ac570805b15b2001c53a8aed00ba18fc081846908da0bbc579405d80b201744fa406d89ce0b6202dc06d19f6016402d80b915e2027c0038a7506660a1406b8ae104722bdc68a8aec81af016c0038a7503662b7c01a8059000e29d402d82470a5a02e4578831b08d227cc576406d8c7e016402d80b915e201760038a7501ae2bb202dcae519ca11dc572405980b2339402d8af100ba016403680a317dd01b602c82e7014a10045f7405b80ba01640038a7500b62bd41738391014a01b4576822f15ee0ad4203840503622bcc577828502da33f456c416d88da07bc58e8001113a1924062406d95ea2bb4296800714ea0e4402c85cb045e2bdc20384050b6e2bcc57789110d7a294c31a86d319d222c426c8add02da0c64114824315c607d4525405b80b208f466a819315ed0166572806d15ea26340368059014606aa02ccaed00b22bc402d8aef000e29d4488889d0c92035e1c3806880b7016c03b8ceb15c208e457b823114ae2b8a02dcaed00b201b457a81cb037e2b7c570805b035503161c3806480b7001c53a80350036028c2038af115e627cc1c38ca3050a070a02cc06d15ea001c53a81bd15c207440e58ae715be00d402d8aed0a6e14e429a805915ee028c1268af103ea0e1c4be817100ca2bcc31f864119b21ab4340818f04de035c2028aef067e2c74195846b08da19542ea8705018a08c40e040d78a6e2bdc29689c30b76165c1188617040e2b8a02dc05b15da016603681bd15c2035c5788319000e29d457a81cb15be00d41c3897d00ca2bcc322867d046e193402c8ae880b71854308800714ea01b457a81cb15be00d40e88ae7037a2b8402d80d715e209340fa822503be2bb429b85390a6a0e1c4be8af700ca05c457984050c7e19045778cd90d5a1a0419f8b1d031e0cac235846d04de19542ea8705018a070660384930761016e57681c115e21854308800714ea01b457a81cb15be00d40de8ae10a5a14dc1c3897d15ee0194579824d0c7e089466c89cf14c6016c5778ad908da2c720e0c1bd15c201b406b417182e200d403281910d0a191a06bc0a301ae2bda0deca0b00db001c53a82e700da14b40de8ae100ba0a640d98adf15da14bc57b8325038106f6695806d80da1cfc0038a7500da2bb41c4805d15c2016c2aa854f037a0a142fd82a7038e2b7c0e1cc77006a1a1a0dec06d00ba2b8402d8ad9037a2b9c144872e837b01b468f805d10962b82036c06d0aaa06f42a682e7038633aa0dec2e7000e29d40de8ae10532070e0d98adf15da001c53a80350d222bbc1fe81c183862bc20dec06d035708e457b406d85ce001c53a832515e202941c8840515da2bbc488889d0c92001c0348a7480b30ca456e400780da2b940e48adf037a2b840b88b3515ea0b9c0038add00b2006c6858b27047208dc1188af115ee2ba45718447080e34ac5768aef15e60e1419f84dd06ee1aec35e86eb19a606ac1428ca3098a124c124406d80da2bc402c81c1164e2b820e0c05901662cd457a82e719be0292036caed04562b840e0800715ba2b9c18f8b3515ea0b9c02c822f15ee133c26e8af300da321a267c38502b630646744477803633f40834447880a342a18dc01b021108861bf8220856b05f4608429999d6091e00d82470d962b8c6938d1c848f282c05c8af1037606cc56f824715b20a64574823b06362bda123c0b915e20e44034863f199202d456e81bb15ce0a14693872715c62b6c15a817d15d2091c4eb43db816e10042e443338036041a051c0a315ca2bd42008ce50a8616fa051caf50802270c05c83330a5a074c2a18a7515c22bb42b48a370d162bac0518c2686672bd420080b9037e2b8432f89c3073e10b421885951476028e11b8d0304622ba40518ae2864b02e469642ef880e282216cc403099d0a7e26c8414853716140f94291916a2bca133c49112c509264278ada840b191403441b78836136426a41018b02040208cc61d098d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5e12684be8d67032407c459b8b360d7e10889d2801b0034359835e804b124c01244bf8fae076a0d5c1ab097e249a39fc277033e065439f427785f609dc14180eb10951cfe17d873f109609fa140c25d0501247612b81e4888f111c48e436386c609741e1476f94561dbc561838b159524be3b181dc84a7094c469477585fa1dd2490c34b0fe1247e3f180f48b37013c02981508a0f166c283490b896632ba293c449093d140e12286dc866327b4491852683330664281833091ff004c04a42bb85760254618458d83061632478c6bf183a1b02149c293054d23b602881508adb181c21e85ea8993011c233429384b20a4c08480c704fd0f0e07883c282f710f40bd43c381d200b20c9c30d03250efe264849f0ada29941df83c315f905ee3038b3302f5151e2a388b291a710d406e863c91a3059418248c984b60bac65082c5033e32a446588b7819203d244fc25b058a264a44dc4c1097e130c4a045d5858a175214cc4b105311f763ee87c487e712d42f58c0308b60fca0b3c09f02cd22661148bd4829f32fc0a74893997e30c2077c0ef11951f7615787dc912307640eb8887816201ba440c74f0ec61a3243ccc010d051dc63b887a085030bbc14046b58496029204bc0ab012d1a0e35a86828d0f1ad4343444b8d6a112a224c6b5089106f635a81bc85471ad415141618d6a0582349c6b50d25006e35a801a864b1ad4192462f8d6a18ba43ac6b518cd152635a854890e31ad446441a58d6a0692198c6b50661212e35a8886884b1ad421247f18d6a22023f7c6b5182d1f0635a89a08f771ad44e747b38d6a27e23d4c6b511e11e9e35a87f08f4b1ad4438478f8d6a321a0ccc6b50331029635a80a488471ad4211402d8d6a00b23c5c6b518c91c2638487008ee303743e2476d86ae204214cc59d132107960f282988e93188c4a0446b85ee12e45e44433858a0bcc122819b0baa07746878336865b11ac219409d895a0ef404e832d09451d1635a8449172200b2134c26904b603ca154c6b50551021e35a80868bbf12b42ef47418c262d0239fc6b501d62242397c89902111c161c18bf88a7713f429d435b86760d6a37ac32905411bae2ca84b113751b7617b8ce68d8b324c3b3447786aa13dc23b46bf895626f235ec0c30922045a145c59b05151ad63a0861d0e891aa617e859b0db11a9607782fb18ba17a413f469989ee0dcc28986d713151a5e22c85188b0f161c56a8a8b18b11a465cb8b8f05122da22c3ca5f0b0e2b3a347c3d514210eae3368d1b09620eaa343c0730149126e24d8403116d1a165dd8b23025e2e6a341cc6508cd1a0635b86af06bd112e30385eb0893112c224802c8ceb171c20d40bb8176049a294ca61197a14a2005c56b001519c61f78706804b00944a78d0c8cdf13942144669933a267a32fc405158910ee36686950875195616e8ca48c9b12fc25e89428c8f1efc3e087bb0f6e2dac3d946358a120f142c846318f5203743ea461984fe097c0834439870610e22fdc64500c1175617c819b050510e64ba80370cdd0fe63448a191639077e1ab845903bd0cce1fc8a4907e5044621c8111066507fe65681ff07251726202875a8387185430981c2836b06d465b45c58b922ec42e28bc28b93172c2e18bb48b7732946598120833b15ac0ce45b7837e29c410e45a1846e08cc5ea45898bba16222c7c0d1021516262f185e90d89161e1c28a4e8b070ee4645458185ea227a00ec50f003901261e98048886302e421842918c0a0a42051c59d014515e605c824c8aef12d460d457599ea1afa2b6c4a91911009609685888033009400c456989621d222afc4ab11fd153e1d08b72859315ac164454b815a31c22a4c2f1123d151e132889a8033004400c44c1927e252426089448a8b02a438345438152290229cc05106820f941b5453787fa1a9229ac3210c2d14ae2c28ca68a2b0e0466742c3858630e20afc2f70496057c19b447788ee1f4a283c56d0a5513fe468861d11a5133e2ce88ec88ef285436e446b86ce0db40288c8484f3145434c8278888f2654088887488631004218430188c60c02213c05508c632ac07c427984a609e21d4c56b0eed0d9617d898086670ea4213857486630964449432b807a0d6c602807e863f062c37a8697167e145218dc937127a0d4c4ad430584960cda007c00f16ce22d2007c31b063e101c18a831305e2047c08d815109ae348c182800f08f61db407c4305860a0c54203831b063e0c4c08f84d70bfa182413085070bd60c6c18f8313023e101c23784d6863f05346188770863712bc2598d22860b101c64389cf00e61a0c6188a2f095e348a181c1c10a1a32c400a80f280470bcc011430180aa2c041b642ef802a009c07a42d18f4e20ac06e87d0857b242c06242bb829a01340a542b980a6013c0a742b583ca2e1a151c0cd15f10a662bb86a905a10a462cb8c9a84df03240914249809a024a123c2bd1975090e202875e847b165c1264225881e18744ae4207805607aa0f7c03d025e27ac08b41df86ae144a0e8c3651489073e1798b8300a62e120e3c2f304b22e0c15c82bb065d070e1fd83f9068229ba0e0c029002e03ca0dec077080602920ddc613065d06ae4b984c11305064e1758330831f0984490417d993213520bac5db0bd20a920b8c2f7136d05b63bb8b17020706fc19740d78b3a) (q (ReplayFast.packedGroup 6 0x15c247819504fa17fc27381c7059e234430282f90afe0aaa11bc2b70d46191415882370e3e1b9217cc605014a10242bd82ab923e097e465831683c7033416282f3091e13c419b41b38b2e29a2066c2c50b0e0bcc18c826d048a06cc5c1828105f2327c648828304be07ac4d2802f16ce06c424783b3062e048427c82c30a7608dc06685d48367072c0d082c500ae2ebc2bb8367036613c40f14239987e08e45f441e583ca14c42998c3a83cb2f8c2978bec83c7021c27c41b383960b145d782f30c06177413f819f01ea032402b857703420d9c26c81b30556161c18c826d09f2078c0f28ab70f2e2ac20f2c2b70e1a07920f1c38f03c616621c7c38f0e391e1e0e587768edf2d9c59547298782029213ec77716ce09f238ec383177a2e7c46c8b288e132f8c1c38be68b17001c2c54705958e290c56646e5806e0a2457d46a185e60b1c19b464d858e180c2ee8c9e8bf701541b644ef89de1c72158c23105621a8c322871f16360e3458f4573984a308c1c18aac8a7714ec2b9405780ae1baa2eac2b104621a7c5428729151d169e51d84250b3d161e179810b04b21f4a2baca95152e0dfc54945738ae62a82260c89b098219344a644db89b628d22b9ca9b06fe2a720b2c48f02ca13b40488575163114ee29d838d070e2fd229dc70517f510d60198031000510ce52e892a84fb06c40ed425783961d2202bc4f90592095c15682f3091e234402b87770c0610cc2ee88c904fa09fc0cf89fd01ea00a41b68087076713c4146c3170045078e15b86a10d4619ec322871f02b62c441c48b0e810f1dbc2c34057891e095c15685d511920bcc02b84f100460cdc0e589b5062d015e1798257055a123c4688057135e0c6412b826d086a021a066c2ad0a7603341bf828d1511033621b82871575021e179831904ae0ab45b3848f00ae0bbc16488d10bfe03340e78053165606fc00b80130022021c2f1804d005e175446481f109b209b41d980230b7213b44dd859f07a2078c11bc2b70d4617ea0f1c6d30c9e14ec0f18a77046e29e229dcaa1046e2afa1d9c2f304ae0ab45b3848f00ae0b2446885ff019a073c2ea88c9062d091e1c683831701078e040841903c6169c55541e5856e1a7c664815b0e1103362ea82f3012203d44d2825f019a32c40e585eb0aea0cba02bc057091e095c15685d511920bcc46882c904fe091c14185e90bc6097c16781cb033e1fbc19b832f012213b42738121163212842cf83f50766241a02bc48f0592095c15682f300ae0db401480f50506072c19b84f10632095c13681e5086b1a8415b41e5891e0c6412b82ad0baa0bcc4688057012209b40f286450d460ada02bc05500ae0a0a0f2c2ad0baa23241798cdb0da60b241b383d111a20e745b384d906da00a41a0853b01ea1b942dc85730592106421a81e48e930c5c197457395ae2b442b98aa88e132a0c54888d715191b9638f8d0d000516964fe806f01e20a0a2cccb21176e23645cc430594360c1404842c385861e1c3c88ab289fb118c1b08598890b1224242848916ce16e40e382cf01d213f452e8749058e042c5bc8317004605f461f846d187513f6467894a890b16945b385b9038e0b3c07482c7038e2d9c179831700460cbc24286030bba09f413f8c7d08c613f2242cb67058e0bcc24240e9926e044c16482c705e6182412d8c91119632a40cf819501d21184231826f127e185c2cf889f0772127c1fa8bdd012112160e581d30506118c242862313391b8646f832e8b4b2dbc42e44998bce0d2a1e1c3c304fd095e12b84990dc9095e12b86e489fb12142d185a510ad10d615a8435165a0c2630e8852856b187441e42778c3a20c212bc2c70dc22d9c16482570866232413b85b9105215745d68c4084af2d9c16482c70dc21754464825704ef09dc41e82b50fc20c243fa42578dc2079616385d5119220c43ef87f30612095c0f242b590721edc3f087f509fa168c48e4277886a2cb413b87b9109a1fec38482b483cb0b1c5b385d510561ed427e85a303c91b9640d86e5107511661aa84590e551b96417843516ce0b2442a86e510a124be2ce8a46925725444ac47878f0e0dfc55748cf8c3e25623e9c27d04fe014c63d429386aa2ff43e941c78eee17e412c8b83058e0bcc0e381b90525227e1ef885b94da157a40fc45d0bd50be617c82828bab0bcc12285d5113e066c40f89a4900b188c467479f9262255a375c6eb10b11d065bc8b770b8e2dd20ffc55b081e0d440ff46eb8c3a216a370c2c705e62e0c02c82590bf214ec3bb80c708a509de4288277109918c608e802c84e3181c370419184e206422ccc59904fd183e3cf8804857b0cec15e45df8c6220ba2ccc5e91279163e30385de8203179408045898c1e1d022bbc6050dd5154e16d8588887f0a5c2c742c1887e15da0b6c2c102d914ee12c8a0e8693101c63a42bd870e0af2080c349020109de2f8853a834b069413b42f980aa2692085c92b0216097c4dc4113858a227c122855302260be4538892e8a4b1664292481f809a011c2db81d485f309142ea82c503360be440080f1022616dc04980a9066d154e0cd855314e2044e4c9819b03aa1d8c2c4811286a70d541a9881e925f066c497811290030bec400493f87861fbc141493d84ba0f0c0e8884a926f0b1417985e9088210fc043492782c612cc3ec80c91861) (ReplayFast.packedGroup 6 0x119e2558465887a0162149c1eb0c69094e14988e904a62192230c7ad08a718742ef4263827a04d42e983c0835b009c13181ad11650cb61de85950659112e3ae8c1e871f12bc37e838e889312e41f88b38888f175c30b4445843224921afc35f0575087e10f8978886f13dc5ac4433904220a41a8881685130d4c1444101880a040220fc6150b110fce2b683f2882733cc2dd43df873622021e1c55d08ed0e3e1c78744878306e42db43bf8dee1e244d643bb8d821d2c47843b3945e12cc1df80a4871f01cc03b84a2871721c4293421f809a087a1b6c43d0d7e13ec02c427d888e09f21b2c3cd08110b9621e84ab05ca15b21b1c4b7002603b40a7435f997e23fc17c42bb82c612cc17b82ba86970c340f940e984c20bac1868739149603a2182c76b17150be60b184b3124e224a138c2f704e10bce1228a4c85db03dc2ef800285cb329402c42e388020cca167c8f3121a241448a8c5f11cd087e0f9821e859312a425042c783d6140215cc2b91729013e027835e858b11241dc871b0e2e04e45368a388567026c037426d835a084a078c26d005903362f2850906d6119a062c0cd01e100d601a80c48557101c27940e981d20b92136c44904d90a8e18a82e2851b29f4642428990261db440b4283809601ba140c55d0bd909f636d89a2848f09f453f8964846f17a424c4207840e08dc621838b1891081e625824718990396284820701c909fe04f85be8057005c01580770eaa112c30289c884fb25bc462896c82270b0c089853a84db0f141a5425f958231341c38c4a843f320c10f42598362076212bcc13185607e4592424786fe311a11bc385070231120ccc1990a2d084e0f5858a839f1d1c30e8742833f1874411419997e2123400e4165862e05c2082c56f0eed03961dd886881470e6c1cc81da80b322bc25040238fda18743f5401d858a00740b2801d05e60a0c6878337003a0bcc1418047110d007600e82f3058a008c0518b83039e2fc40b18a2f09661b7402c860b0d4e02ac1af80a5084a132c53240598dba28bc02c80e504b22e0c179890b0332084c39f88d11156029428484cb0b4e2992051c023058a2fc400e8a2f05e61cfc46880a3005211140528cc3020e132c43e40a380460b145f8801d08f628bc179873f11a200a422280a5020e132c5328479084a1a4c2ec836711b5008e01184830039008e162801d05e617dc23f860300462e0c12c810480470b1400e85f70c0611fc01182f3033e107c2c780a3099a232414687a90e91067e16282cf003a17dc301847f05e608dc12d88cb19221f4c177819f03960a8c3508c9909a508de179828d062e1b820f0c623121d008e162801d05e6008c5c182590bfa11fc3bb81058fa6114a011c023058a00742fb860308fe10a423482f3063209b416481cb033e06e41b3832f03c20c5c46580f5017a13e4161853b02160a24159869f19920412011c2c5003a11fc1798283134a00441408c910ede092c01180a4844b0e0c5e94023862e326401141e18c5618620e3c85106aa20ba0cac4631361015e0ca805707060e346244195988a2aec1c38c4281df1e145ad838316bd03ae3c18a80807f00a41b6401d807e0bcc16380eb01de123c0b8801d00b2097a00ec2c9007e03ac17982c701de123c0ca86dd0f0e00fc07582f3058e03bc247819504f605c436e84b91792007409c8a5b062d007601f80eb05e60b1c077848f09722f240b88163029a346414c8317003a066e1848850832b0b1c0b88b83032903be39a84fd0d4903ae01f82c701de066c16480ea83371b74259816305e60a0c2cd87d881d700fc16380ef0dba03ac3c38b8281d700fc07580e501de12241b382c702e21b742598a2f02c60bcc0cd827b06be1a9c109859f0552071c30185db062e23443d287b307820d2a0e3c1cb0db9066e1638171032b324418b40ef807e0b1c179848f06ca1a9411b880101de095a01fc2c5007d03c640d88110822205202bcabd06fe2afa01fc05705e600fc2d2824b015e0cda074cbf7054100fe01f80e900ae0bcc3268603046e067c0ca85db0bb2078413e819b055500fe02b803f05e6118c14180591196095a066c0cd044a212201fc0e900ae0bcc01f8b83193e0a0c16785e90bce097407882ab0ede066e1258729069500fe02b82f301d218140cd819f032a072c0e3803f0f160cbc15585090bfe17ac12d8316846f0bcc30185dd08c609fa0d0c7091531044e144810b886e091c1c7403f85da00fa074c0e90912015a074c2f300ae03a464f825d050603c40898b83192200fc15585e302160d8c23283610df1042e179805701d2327c12e828301e2044c5c18c91007e0aac0f885e70bc617a4085831904da118432682f90c2e08dc16483050ede06fc2cf858309a22b240d088190e090e3e4fb8a88846f0e3c21441a1846e14ea074c11300ae0bcc0d0819f032a03a40e586030eee176c2eb85dd0bb20b3c13f82ab08c2185c2cf8ac908c6021c1c7c3df069503a617986a1065e071c02b8169013603a418b41138226015a17cc057090a1baa15bc4330f3d0aae42583c2819b1034209882280af0bcc02b8605058a03341558c9f050617742f38047123d0ac6122833685570334162816585e6072463e8336819b033416282f302ca2e0c140876e83c722645ed416583c60334350819b033e0bcc162832f02ca))) (q (ReplayFast.packedGroup 6 0x130411c409d81fa0afc24785f9035e33c426881ad16ce1ddc18c800b03d6027406683210652074c63481e108520b0c2608be90462303a066c0fd057e123c2fc81af19e213445b38777001607545ff8c8104da162c2f385ef11662f64009880f074621ac54f8271045223540ee409d8bf206b410981a70c22004c2c585e71165022e073848f0eee0afc2fc81ad16ce03f414a81c5037206fc04e82f7150e12dc19b80cd0b7207cc0788089043a098c045887881e307cc54382f7066e12dc005802d0b3e13441b085eb0a1a0b0438c8a1b04e213044168573110608a446a40cd857e0bdc0af848f0bf206b407e800b08d6165c21481eb019a15b407884f5069a265c24784b708ca043c23582ff0eee15545b380fd031d033624784b709a2053c0b6409d8bf22d9c07382950eee06fc0e280fd091e0afc0d683190016027464c829303d603340888cf102fa0c0c40f417d89a2206455a8bbb173618345a940cd857e326419b861504da0a4c24780fd0bf20c640058261019a10a42688cf103c205b616184c104e102762fc8b6701ce1ddc0df81b901fa123c15f81ad0016135404e81f304f2044621e8226813b0afc04e81b30f4e0a4a04ec4d5091e0afc2fc81ad01fa002c0f5827102220cdc40c809d07750446247832318d2033440c40e78eee0afc073808d838a0232073c2a1057e039c0464103932e07ec13e834d12be0b0c27b82b71286252449c88e910ca04444ab40e781fa0afc0818581091e1ddc2aa8b6700161e6c0df80e7066a05b464c817d1546157c13884c105860a961a6827d932e07ec1df86f30dc609f44028623106a267427142a1857e023415f8103091e17e40d68b6701fa1ddc0df83351932039c582816d05ca2722073cb67057e040c3bb81bf066a05f40dd80fd0b021e6c247800b01ce09e640c8271985208a460742538b8a2f045e285c71765091e268836482eb178458c817483ff191c3d841dd90c2217c261886281d30dcc0ff40979a36025c58581dc8017002c074819a844700dc35c42138bf211fc0d682a9034e2714598417b8bf211fc0bd81ad034e29ac1b14149897205220fdc5b90c3e18744a58987133619a44b5897a83ef115c28c402d896e09c4016859e8387070c3fe41cf88e218b2074c1cf01d1064e14984ed052103a65f885170a1e0ab4074801f8966064c1d9801e8327058c149860508d6064a074c2ad17e2145c244810516ce066407482f5048a0a4c27684f10efa16e404480f708c2143c1b385b903bf077c12382b706aa08bc5a441df8a1e0d9c5a58b6516ba173418d40e997e2145c24482ad03320396230805d89121ddc2aa8483020a2d9c0cc805d01d2084c07284ff08b207dc45e40e58426077c0fd80e504a6250c22c897e83f7062c27f845908f207de30e88ba83bf039444488a7165e2252072c61d0589017607e8489033203dc2fc8483035a1ddc2aa810516ce143c10980e5039607ac02e83670446025c00181f703be2cec1ab82a083ef062c0fd82a106ae2d0a02ec4b10b2a01745e440e583322d9c08284830eee155424480fd042603dc28780e506ce088c0fb81df05420d5c34b41df863e1c040ef85cf0ba218f20efc27903be238447788f511d610dc47941f796ce1ddc2aa822301fa17e40d68199030e062c150835703d607da150c8bf0c3a2302111c22303be13dc450861d1145088e446861d111d039625880e51791084e24b88c303160c7c380821304f213dc4b3861d12d1084e47188f911f623dc21b88fc81cb120c5b380fd0c260dac30a8489020a0394199832d042503be422861d108d022617a82450b020bcc2ce8c9b0526088c044870281d703bc075429385ea0ac2130c09f076e0b8c2c6409d877a12b44d984a30bb617942f48bf7013a0a92113c41308cd07060848cb10e5d05b623f810301d217e40d68b670332070428682e502061ddc082816d066a06fc046416d99322a8c35a87a703860cba07ec261061a0bac0b640cd89560b9423380fd0242004c06641e189a210a421380c510322efc5d08b630c1a2b4a0d7c4ab071e0b920a7cc0d141a109c0a7418f8a261bcc37d8d130d8623340d782cf0c3a0782076c4b705ee18140d6832905f206fc5fb82a7031e0a4c07880ed11d9040e17b8777020602320e0c1c10581088e111822702ee0d2a136c613066d039e073826d05410be6122824b0652199c29a426d92a609b2046c8071715007e24180e90bf21ddc5b386dd02e2057c12281bf03a61ad417c835f084202345328403003e242c15483f1088217bc49082a688830424658862c8767181c36e817105ee09142d3832912521ad21c7c5e50bde2fdc02c41d18582074464740e9861a2f2c07443618882116c22e838e805b10f44b8802d00b20d84318438f8d0602340a743338b2a027c1db84210665084e26b8569014901761758321037e0174109432d89320cb20c9c4830eee058c36e815f032606fc1af82a907650dae30285e504da0aa2149c909071e135420380f105260daa1fac6f503a90ee641e881d10ba20c41e18856858b206c41d882f10b2121442a42a98bf217942f4854681cf2fdc233402d8d7e10f4255897101ce00b41dc82c50abe12942248a6d07e903c635f80ed01ce0aa4078449989ca26ca242c5f10ab21cac36b85ae88f322240c588bc88ef2f3c5e883870ae9) (q (ReplayFast.packedGroup 6 0x192c52986ad163a12f41d64223816e2f9c1ea81e103ea07f40fc8bc717aa329c2b883af006b0864364402b97d22f8c01a8b1300562e9405780fd03e62f9207ec0af153200c407e80b717ce07843b2821d816a2f6c05b8be7042707ec44c402b81fa02dc5f381e102322a640588bdb045a08a45ef8bd500561b4c3688a5313be341c1098be5067e0f5458e89ef075a11b45c6849116da0b7c6684213816e2f9c2c281fb134e2f1c0bb8ca7053607d416f8213010507ee1e883d90cbe0d045f0402b83c202dc5f3809f082a33a41e883d517d600ac5f24119816e2f9c0f0809f02061b4c374841508360f441ea83d917ca2f843ad8491023103f605b8be703c22fb41178bdb01622a6407e8be507aa07ec20a40fd97da08bc5ed80b1153202d45d281e1016e2f9c07e88b103f7040c36940fd845e2f6c0588a99016e2f9c0f0809f0b5616b407e8be102061b4c3748415098e0f44248875a8207078410c403597c602ac5ed81fb03a22f940538a99016e2f9c0f08103006a2f82081c03707cd00d60558bdb113201445f280ab014e2a6405b8be7043a00d410687f7020500d654c8035178d087605b8be70c7e336410e891083f702ac5ed80b717ce07840fd863f0c92336435582290446105433a8bd506720f4432f8bec83f702ac5ed80b717ce078404f81fb082a33a433a83d117d62fb444c802b8e76197c53185410055088e0f080b717ce02ac5ed867517da029c54c8901043b14b413f41fb8da6294c0558bdb014e2a6405b8be7013e08bc1148bed17aa16140fd83c90672240429685c083f7029c54c80b717ce0f940fd42198c86307a109c12f171907ee5338be083e72a6401880b717ce078463541f1967a07745f241e78266219c46341e186fa02dc5f381a117c602c41bf838517b62f845f581b503a308bc5f641c18b0a154c1a38a290ec106d60da8be5009602c45ed8341016e288c1168bdf04522f5432f858514c60f8c2a985410a7e15941f988dc836b029c58980b117b602dc5f3809f07aa0cfc0e68bc7134e192c35683af0ae216f205bc0ad01662c4c54c871f016602dc5d280ad162602e45ed86411a0e07040e88b3d06fa2a640188be3069e0e242318055045a08a45f58bdf17aa06d45e389a70cba0f44095812f195628045c641b5836a14841e8810303ea02020eec12b025e2e340648a3c838302dc5d280ad162607440e08b3c83a3191433e813310f507065f181c117da02e45ed863f19b208a45ea81d108d233fc5f4809d07ee2db20e8c37512ea2c7419c8be117ca0f7432f41c385be2f520e0c0b9037708bc5ed416796ce16042dc82f281b3059c34381e901b106e6180836707e21f620dac52106cd06ce3ea82af101906be19e83d713de26ac03f41ad88c6248a0bfc17f054506a64e586b302a1069e2e189e10a5e158a0c7ca59001d063624884d082fb0c94155417b8ad621ca0bac387029d05b63ee880280230044159414f886a018a07fc05b16d21a4407f41118aae0d72082c151029a03245e6410382ee06640d340fd87b231bc11040f187121582076c3d318f1039e16e826a81cb0dfc20b409d9992336423687db112d023610c82b8811720f430e883a81130e441c28abc807f004c01f405d903a215c1b9883c80b310042df401f8752041400f402d895e016200fc2bf0bf21ddc07e8b67035a00b400f848900ba16e4046834b013a0bd412280890526234427684e709e202940458bff039a0872045c3670bf207042aa800b01ca0aa40ea8413030e12842dc82c308120adc2f9808b074e136a072c5b900160a141e080930586004c01782b702422de455c8715173903365a3822b1679027615f802d003e03340cd408d8eee0afc04680fd057e17e402e8581005a2d9c00f84890eee0c1415f81ad03e216e407b800b050a06a40df83350376079c27881c102ea104c31087370bbe1e743d682d1013a14f43a08ab9173a063438a40cd857e1224072405d80ba00b204ec5df0f5a16a4168405d857e064c0cd82bf003e12245b3805d08a60ee2045c93b0e6e251c45c81b511c900b615f85f916ce03f43bb800b091e039c17f808b0552027454384b702be029408880cd0b720704153824f005a0914044829303aa061c076846506da043c1a680f1030e265c0058275119903c627f8cb91232187448d40ed885216e412382c309a216e415b84c1187d00b615f85f9054e09943bb848f096e057c08882f7025606b407e8319001605ec016859f07ea13440e8830110322ad461a82231775033617b848f057e17e407e877708d6165c0bd80ed03a9027604580e7091e1ddc2aa82bf0bf22d9c07e800b035e134404e85b9019a022414984291902040a066c2bf011617e40738b67013a0704153826501fa123c0d78cf109a21ddc18c800b019a092c19481d302fa2d14079802f10322ad45dd86850d710336073808b013a0afc154848f0eee033464083370c2a044404f80f0822301bc1ce84c881e30afc0738c81066e1854136877717fe022c2fc8b67013a07041538265035a03f424781af09a20aa42aa80a500d602cc3f887c103860a9411b40cd81fa0afc2fc8b6703820a9c24781af19e213443bb85550632002c0ea82130f7a184430a84b502fa13bc081409d857e123c2fc80fd035e13445b3800b013a0a4c1488c991546320422f85bf0586) (ReplayFast.packedGroup 6 0x1c0ac807f007600c45e38a9903922f6c11f8082800f021459e8001174a00ac095812f000d020605b8be707b202045f04085816e2f9c0078be900022e9426e81e1007204cc0818be10102305403f4081805602dc5f3809f07a20f543ad8be4800300040408179013e1e9c58980af153202d45ed80b717ce078460f8641045a08bc1148d0717be2fb45ea855305b607ac2c281f50d1e2f92040c09f0f4e2c4c0578a99006202d45ed80b717ce07845e38c1f03fa190411782291a0e2fb45ea868f010207ec5f2402b892200ac0428b8d01322c4c0978131174a2cf405780b50136014c0ea409b800212440158085171a02645898131167a032c00786c101f5026600780010bd2124404284a1095a185430886c1094e2e34015812b013602a45d2812d167a032c0268099198209ec12d884b04ba0f1410f4085800200ac09580d502420b8432a85a117bd00ae00781f9010a2e94057802b1626003c5f481f317c603f45f2408580562c4c05b8be7001e2fa400081e109ba028c5ef808516da040c5f08181098a1ba433288c703b906060078a72823311b45f1410387b2305444240a3801e2fa405b8be709ba00ac58980a302b20c745ed80b102322a62051c00f17d202dc5f384dd03c219dc33f86e70d56131c20a861b07aa2fb44f18be50b0a1682042c0d1052e041a015c0b717ce003c5f480a9174a137405381570cf6190c0f8400f8002078405b8be70056084c5d2800f17c2060454c89fb006e18fc32086450796341c33e8085171a028c44287e902ae2c4c26c80ab16f62f6c248831d022e2f7c06181028147028c589800f03822f82042c00f17c2078405b8181153227ec31f86ad010a00045f380d5024628f40da40a3801e2f840f080b70426060454c89fb0c7e1ab40428ba500022f9c09780a3171a2f9406a8123092229420c0c08504262e9400080a7162606040978133171a2cf4652804704d106060078be1016e2f9c0538b13010a000401588850c960f2c0c0843f0caa258c5b686bd1719060605b8be7014e2c4c0078be1110a194433e80b117b6084c5d28bdf063a0552042c12b001e2f8405b8be7010a2a6449a81c116250216095800f17c2084c0f080b717ce02c40538bdb16260f6444286530d560b545f6818f045a2f7a007c213010a2a6405880a717b606041168bdf045e003c5f6418184262e940428a990096029c5898181073607843d04181800204ac0978133171a2cf428584631459040e21f8b6c814704cc05140858002017c1098ba5020602ac5ed822917aa060401585e904462f7c1178bed0aa60b6c1a480d50e9a0212111c05f04262e9408180ab03dd084e015809f141106d62488a5117c900ae1098be3036a2f840538b13007a02dc5f383d908d21b3435b89df1a0e00aa109c469036a2f8405b8be715322f8c01b82bc83e32a640f08068836b02dc5f381b5036e2a620dacbe30002177404f80b107362f6c1178bed036a22b207dc12b033203ea0f7c22d17b5077659e8199019606b20dbc22317c5028e0ee8b3c8057029c58980af174a289459e807f03e204ac0978491000f09bc5c64001805602dc5f38be3036e2c4c00380b1015e2f6c5d280a317c20f6401e8001074a2fac2e580e50da61b4452989df1a0e1b340f8846904cd000605b8be701622f6c0f0800117da171c40d4001816e2f9c1ec81e10002348c4b184d908d2105463686cc800302dc5f383d90676078424881ef171a12745f283f908d200020f7c0b717ce0f640578ba501622f6c0f0812f03de0cac11680bd0182113c5ef8b3d031e011c07a40a3800e02c45ed81b7162602dc5f380a307aa2f94117821317d9028e003839b01622f6c0db8b13016e2f9c5f181e101462f1c4d386530d560b5420b8bed0b9606d45f540a3800e06dc5898be30056288c0518001815e2e9405b8be703c22f744b184d9092210543688cf913be341c0f88689144a00045f28b3d093a077408b8b8c81470e6c025847308de17ac28e847f11b9001e0db8b131532001c05b8be703c2028c60f421988d21b32051c77b0c91001e0db8a991626078410c802b036e2c4c05b8be707b22f8404d809f02062e943d48bdb03c21b4c00384110146206a003c3d1036e2c4c05b8be707b22f8401583d517ca164c24d81e1144633a433a8beb17da1cec0fd8a290afa001a081cb13153202dc5f381e1020619ec36981db17c2089c20a89dd07a20f545c6872317c9089e05b84e117cd07c6512807f0d1207c20edc3d90ef106de0f080a7153201a405b8be700562f8c0538a990446078404f863f0c921aac0ed81b6844711a423a891716d9076e66c802b014e07045f080ab17b62a6405b8be717c6288c2e385cb17da2fac1cc88b50a5a28a4488845b138e2f920e0c0ab17b6029c54c80b717ce2f8c0f0803703b61a2c031852d0c921aac0e085c7043b22d45f641c1816e2f9c0558bdb03c2288c65a8be5045a08bc1148bdf17da07045ea41db814e02ac0ed402b805607e65f1809f016e2f9c5f484dd174a1e9c58980b517b6088c5f281f9043a07420fcc22317ca027c05b8be709ba2e943d38b13016a2f6c11381f503fa07e45e38bd50a560742113c09f016e2f9c26e8ba50f4e2c4c0578a9903c2112c5084223816e2f9c26e8ba5016a2f6c04f87a7162602bc54c81e1067e0f54111868f0c9e)))) (q (q (ReplayFast.packedGroup 6 0x13640298a9901362e9401881a10077222c60f403180622e3409d809b174a014c54c803b17c2001409584d90002288c231839514760fa41b3815717c6143c28f867b085a2fac378840103ca03c2018c09b174a014c54c803100762f8403c8005096604ac26c810f13ba053433d867905f6190c6838c1f00fe0df41e884268137014c54c803100762f8402a812b000a04d40b18b8d018e2db431583f709e22f9c04d81a1125a0f4424040c789e202dc54c863f0342307a05bccc907961c9c4f48307050a0b341878bde80a700ec5f0803d800200aa01dc12b000a1364000803b0a9e26bc5f3837d020500ee1a6812b09b22a6449a8be709e22e940ab867b0c860d3c60f4007935e121c0034005800a0df401d811117c2014c083812b016e0f441f08b13007a24b42a78a98816f00ec07e805382222f8401d800506fa02dc5f28153018e001c54c839f17d6056407a804d00a60554589415982222f8405b8153000e2a6401b8be5000a0df409581591626307c1eb887e82b3054c06380b703322fca0a9c03b000a0e7c5b6815317c905565e385110f19054e0888be10076153c54c8be308722f8c234846d17d200ec0028be302222f842a78a99006e2fac1be81530c7e33646108cff03c9054e0318a98822300ec1ca8004808f1c943694007818e011c0034101800208bc04cc78f17d902163928a9880772f9c002837d016e00040428ba501322f840808a99074a2f8c5f5819906760b9c07b8bcd0256031c5b6811100762fa20a2c157020619fc58986ab001a1052088c4dd013a2762080c099174a0404088412180020f441ec8249162504465f08a670c921aac322867d000a0df400081111626092427083d102b6189420e411194ce1924355837d03b5040604c8be114ce192435586450cfa18fc1e58cc900be2e94002837d016e036c09589351626050c09c8145171a055c26e8be9036e0fdc5b68c4f186604044178cb508a902665d28107022202645b64111800a2f8c1cd8a9906fa245c234846d17d208142688491025602dc339867d186605545c683190192047c18989230e1e016c5ef4107816e003a042cbe7000a0df405b8001020e2f8402a839b07322a645f18085040603d463d8be9017a2db423686c5112d02165f582e717ce2a645f1812b027a04d45898b8d0062307c31f86410796341c03f89f107a22f941a08751034a06b404280bd16da027408b8c2f17d1041e002837d016e041c54c83a517c62fac0cc833b01ee04ac09e8b13007a0f6444280830196193c11086b10221041e0008169025604f4083403f99b21b345f14005807e02dc2478469000a2f8400089af153200dc5f1878100c500fe00089af007d041e49a8b12820300045118a99006e1fa418c8241051e2f6a01fc34f000b02dc24780010056001421480c4800b00fc05b8a23153200145f383e900aa1544491400597c60e1c0028ba5036e2fa426e8814800b2f8c234876719260e1c01f8055016e001407a889d027a192460f8b12800b0f4401f8be300aa02dc0008b1d06ea2f9419c8005138e0f8c43885fb00c62c4c28286410202341c5c6807f189e04ac63d8b6c807f041c05b803f0002288c2fb89af0fc6146c28e81d8820f02dc2474101819204d40b5801d0a5102de24580b681970cec35b8a530d5e1b4c4e68bc703922f6c2e580e4816f02dc1e88100816f032c5f3846317c2010c2278001135e2a6401b80b714cd040606580c5818a2f9a065c0cb0852040423e885b01f5040606580fd80020ff421740fb89a220645f440cb87a2113c2318be10a9e2a641a7803700c602de5f186410d5e0d6a05ac199003e0432057c4f117e102a65d280010b65029e336892f1a350236511808d163208040f78bde811b014400083f113aa02545ed820f113102065f58ba5026e04fc0a0813d0aaa075c59e8b8d018204ac511808d07a20202051cbe3163a0de45f2824303c90196193862d08f6146c03283d106cd026e54c803100aa11a42058a2306860d141a0872d17ca2f8c0d0877f193902660cc8085818e06b2041c2d700fd019601880650c82341c03f8765025613640b4404386fe2f8a006cbeb00020f4404a81f500860724501800d178e2f541ab835902e60642021cbdb03ae083444c400d8392280c5e38bd5008614440b9800c81032fac5ed81d70b96105c11486d117aa33e40bb820d0ffe07aa034c3d90655012e000839d17c22fdc23483a5039a074c5f18763178e2f6c58981fd087500ee3c78be317da07944f085c30ac500a6000803b002601bc1d08be706fa00a4010802700562f845c68b3d025a2fa426e81031626012c5ef810d053a0004009806f074a180a025c2ff045a08cc5ed8bd5041231fc2a481ea807700040158be1171a2cf44528be900760e845f38be302120df409684690d9a1aec529867d0da61da40ac403b914a2fa459e800100562f840208b8d025a054c51189fd0ec606645898147035e2f9401d8beb03a62f6c1168bdf020e04240e7810103a100ee5e38be10a220424020846917c60cec1c089750ee21a02015c39d0736012c44881c905a5003e0cc80f6800f066407c4001800e2c4c0538a9901562f6c0078be900022e9405b8be709ba078403486450c9219f4355815b048222c2003c00f17d200045d280b717ce13740f08081082a1b4436a8d070cfa) (q (ReplayFast.packedGroup 6 0x2fa40068ba5000a1b3401b809d005300a45b6403b8012010c5f0400d800200ec589800d07fa0f84081400d97ce2f8c0048be1001a2a6453386490d5618fc66c806500762c4c110806d16da0424009800917c201dc00080a5080a2fb411a85ab045e2f540728bdb00f30f44501406d80ca006c0048be1001a2a64533863f199204ba00dc00500362cf2006c03b162600245f0807700020114037837d074a2f8c5f5833b001a032c1bb813b03c90036000803b162601140378be300122f8419d83a506fa00140068b3c80d30004022806f000a2cf45f080410d9a032c1e880930a8602540958b8d0a0e030441b835701c101960048be1007e18fc5338065153100fe2348009007e2f82032c46900762c4c0048be1000a2cf4022876306fa0e945f18beb06761b34065800d87a2150c5c680c10019018623a8be8807700245f0803b08d201845f1806517ce001c1ec86cd06fe04ac52986d3053e3202032c3fd09e20e845514061807601e454c846900122f840028be3069e1e040a7403b800a2cf401d8b8d026200f60578006807718bc5fb8b6d00da2fa40028b3d017e00245f08be717c60dfc01cc89708da19ac44e89748013001459e8009162601945f180c7000e04cc0988ba5171a1d3c54c81a1029e18fc5fb8b6d013a01b45f440098682001459e800100fe0f940288093025600f454c803300720df403186410cb200241b7844f01c2006e05f80c116da2fdc5c6400980720e64028800107ca024c5068197003600ec3af84af001100ee01d803907320df41ca8be7007a01fc042871117d6014400083e50126100c2028be90dfa2fb40f2854d079a170c0d585710b69002600083e5141a0144049834100120f2201dc05100020f940498a0d0682288c259877518c500e6028800107ca024c506834114460da4145853880130bf43be400781062a640028b3d000e02fc5b68009017a01a45f3803900c218fc3208cd91a0e27c45f2808f17c626141ba400797ce001459e803901062a640038be513ce27c2003c083153201a45f38005167a00e403c806517c606840ba892d0f3218fc320864907a207d466483cb0cb21aac070844f00762e94051800717d2225c5b6810917ee009c24a80d3171a03f408a82c9059a050c1e64007800a01e40328be302ea1924355834109ce001c16c80c481472e940328be30822028c5f48403141100ee5f384e10075020e01e806997ce2f840218be717c22214327865b14a6001459e803900d2114407a80df17c6221432786b114a6192c1ec808306761b34110835d0c5217c40c4855704aa1c2a07ac005167a02fc0608b6d171a2fdc10c8be280d32214327865b007201a400480e0818b12440838b8c81070f641bf80828147106c458809d174a2db408480cf01e9023e1be80010a6e068203fc3e500a20d04240807f185a031203fcbe300a20f940008707141a0d042348005167a0df41cd8395073211f454c8be717d60dbc019819700c6006c31f80bd19b204d40518b6d08ea1bf2032c46900ee0004032837d07360e541cc8be315322f9c5f58c1f0c7e33641ba83790012079409a840503d22db2032c065018e2f9a032c06502422a62032c11117c6001459e803908d21d9c031808f0ce618fc3208cd91a0e0dd4004813516da11d45f4813d174a01945c68131143e1d6403f8799022a113c24883d103ea0b341e68b9306ce050e2e482c6827b001459e813309ba00ea032c46917c604440028b3d0072018c31f8cd906ea002409a8b6d08e201dc000865700ca04ee20280a480cb2f8c2348005167a00e4031863f19b20de45f681e517d6019411d8bde80cb00045118065037504d63b38c93025f000444b81bd17d1048600082828223102c000802b0341041e0028b3d0262030431f83cb022d040e278842e81eb0f545f2807707a2001459e8b8d0262288c26c840d01ea2a643cc81f501fb001400081090ee605a40098b95095e03ea07ac0b5174d03c60028b3d026603c41e88a251206194433e862681e32db40768b6d17c62c5450340ed800a2cf40998001118e079c331866509b2341c33d8a2507a20f5c5f08397107e137c5f440c780021a4a061c4d902ad026e0028d0d167901565128b12806f11a42368bf716d900c600084010f75003e533893301d9001e02983c6800b0004002800700622a6426c800f006e2f9c0d0809b17c2118c02a83d1082a0214369405581362f84003800509b20004383898916260d0460f8be50c920f5437f4037801e00dc5f080070a962c4c2318055000a13945f484f1174a13ac0ca88b701ea0f745c68c6117ca04bc24987a2806f00142728be90002001c0188a9917c60e0c01b80630c7e336404e897516da11a41fb400f800a121c003800e8137001c00284d90242299c4998c78806326bc243800e800f001426c8001025600c4589804d027a04e45d28b8d01362f840638be702ae19ec3218a671532010c4d7800717c60e945b6833b01860512063c09b17c200c4589813d174a001409584d90a9e2a6401b81570cf6190c1a78062813700c4589813d174a04ac00280010136031c26c81570cf6190c0788d05178d03c63908b03041a078a04dc0010136031e0158a98813700c4589813d174a001426c812b02ae19ec32181430002288c3848c5b178e086c36c405387a21052018c0050256) (ReplayFast.packedGroup 6 0x225c331866b13be22741d785b106f500a60188a99004a2db45f1800d174a11a42368be900520df43d781a0805300345d284e7000a2cf4019800917ca2f8c19f802917ce018c31f864919b21ab43558c210d120ebc015841680532f8c0068ba500122f94185802909220fac3448035162500c60028b3d153200cc0128b6d017e00245f28be3001a2e945f0834f007200c45f4846909ce00dc5f3830b09221a243fc86c8806f00245f28a670c7e192434586ad0d5601245288cb50057168c2488bd717d900a60068ba509ce00041ff842e804b001459e8b6d017e00245f28be3001a2e9400083d1004a2f9c0148be107ae2c4c015834f00722fa41ff84e9085d00c60218974805700346708ba480532db40128be707a200345d28395042900961e8800917ca00345d283d507a62c4c5f080510a8a150c0958141171a102c0028b3d001a2e943a78a99034200cc031808d016e18fa006c001001a00945f3803f09ba2c4c0188be100560f44383812b02ae00a433d402b806e2db402080298056009401f8b1317c600a43b181a0805300245f2833f0c86294c0028b3d06ea00a4023c8a915310106012803f162600c45f0805100e200345f384dd097600240028b3d000219ec369815702b61064095812d048202443388b8d17b6082410880cf154e0e2c0c2849e806f00940068be709ba00dc02086650cf61982020c005167a02fc020800c806f001459e80bf004a00345f384dd083200dc3694041912e2f8a01bcbe30cca225a018c02b004a00fc589800d17ce13740048be5001e00c2015cbe306fa00dc0158be0806f00245f2833f001a00945f384dd07a6003c20a8a990da600a4529837480570df4012803f162600345f384dd00020e6c042867b0da600ac0ab40318ec62a62012c025153200c45f1802988d2003425d8005006e11b40144025800a2cf40128be100820034029837d00c618fc5f1868b013a2db41cf804717d62f6c173832503c9014e02f8025069e00945f08be30d1614b402c8bed0b56206a018c005167a00945f0804100122f940188a9917c60d3c0334031874200c45b6800d097600240028b3d00a602f40608b8d00ca334431b84430211014e0188b6d008e2f6c0e48bc7004a2f840048be5000a2cf4000805317aa08d40b98bed0c66244c218867d00e601c426c8aff02ad014e0188b6d008e2f6c0128be100122f940028b3d00ea0c945f68be302522c4c0e983d717d6289434a8514808f0004114822f17aa2fb403a8912806300245f2802517c20cf40028b3d008202fc46387130cc6277c0238a9901da2c4c029803117b5014e022816f00122f940e48bc702e62f541048a0303da0f442b883ae806308a41178bd500622fb2023cc930c8a026a012c00d000a2cf40128b6d0232231c6498645008e343454c4047804a2db40028b3d001a046446386650cf6011c0ab84d900a60df40048be501da2c4c1f58428804b18e40128b8d00aa1244668806580e60004052840117da08ec11a81c317bd01565f180530c722a640028b3d06fa011c0048be51a1a18fc32286ad0cfa1a2406183d10851009654c8005167a00245f280250019014e0238055171a01cc029800917ca00340028b3d000200cc031863f0c8a3364356867d02ae02942008bed17c60cfc58e8c21097a16c41d84055801a00245f28005167a124c5bf80538c722a62023c005167a04ac099854b162500ae09580530e0d00365f48be3005600345f3803f03420e145898beb03a62f6c52c81d0801b2fa4006803b800226fa015cbe9001a001459e8001007600ac54c803300c61904683804707fe139421583d107d60152023cbe9007600fc589805117ce2f8c0028b3d00562a6401980630c7e1924355807100122f9419f8cd906ee000408080a517b6101c5f682350b562f5403c8416807f001459e8133000d00ae000802b0077011c1ff8001007601c4052403b800200fc02383ff000a2cf45f0804100122f945f1833f001a019401d864100c62a6439980f11625011e0048be517c60cfc006803f17c2019401d86d1008e0ddc5f38cb50a5a16ac10e406597c200340048be5000a2cf426c84e517ce0f4c007841515321b446838a250ec62c4a023c03f001a00245f28be3067e1adc52986d3007613642728be707a6105201dc9df00122f94000803b17ce0ffc21583d1031a0eb201dc9df007500fe5f1800917ca00140238b3c801b2f8c0048be5000a2cf41be803f091a0034023c46908ea2c740218b6c807f0df40048be517c60cfc0028b3d00020e6c1cc8a9917d600cc03182e70c7e33641bb878f03c90036000800d07fe0e7c5f582e7014900365f0800917ca2f9c00683a51532299c31f86ad00770634528400d97c200245f28be707a62f8c5f5800d01ca1b4c3688a5313be088452881e509222f5a006c2e70002170c04c400980122c4c0068ba5000a2cf409980c7000d00265f1803f008e0f845f3800917c20dfc0068ba507a2001459e8403076a2fa401d84dd02ae1054095812d0d9e2e3404e8aa716d9011e0068ba500122f840028b3d0002031c5f3803f080610145f18be900762fb41bf84dd02ae04ac096866d01262e3454c801314ce1a2c02381230c7e22c424886e70b52131a021cc95118d00fe03b8001014900ee5f18677007e00ec0048be10cf6190c5338a9914a6))) (q (ReplayFast.packedGroup 6 0x15d41c68224801b0d5400640118332007a007c60502cd002606a80e6800b1f543e380090fa20014244848d09061f243e280e90f9500362ae869880131f545b380108007002c0118009000630f43d54003800600340cf8824801b0ab430185d70bea12242468009001612c400d87930532133c007800d01ee0c4402d886d055e183c40188090ab22d5a00dc2ad0c0617642448483033221b4128801b0f7e20bc41d88d3030e062c292885080370664004886d055a122407b86030bea123424182b50036187442b401b84ee13e41b9855b01ba2d82008c6250f85003600687d08007000c00782ad0c06176c2fa8489091a120c1e8808b003613ac33780110772214a008c3d109f20d9c00e842d07fa127c00884c300420dcc30e81c718a10086415884d06a20a0462b401d80160ab400e401b87a213e404583670036215442881c706e60a04629401b87a2103c184835305023152008c8331086209c42283c31081003e15686030bb20672001ccc5055a00241e880970012066424480f700f6000c3d6861d0012066424482ec801b002c00d4009801e0ab4301800d001217d4246801105fa15e400582ad004202cc037801503620b4a008c00b001a0ab400486030bea004400ec0b9016612fa008c00b09660034156800f091a00242788603088e17d406b8a1702a2153c3eb400f855a1b7451786b5001b0ab430182ad002205c404f80a1001a109428182bb0016100418b82df084600740b182f7001e0ff425985d9088e16442cf84890ea606a400a81a304b1004600683ff09660ff415686030bb6127c2fa800b062a049c2788489001e027c0cc84bf049a0bf4222861704b20764105821702fe1cf2007c00d07fe028421183fd013e12cc156876300de26bc0cc8013091202bc3018105028e176c178849f197d003604f84b300160ab424680110c0605c42eb85dd0bea003417882a30c2e1b2c007806f002a0b4c105823d03d9003e00582ad0c0617d400881710bba003417882a30d9612cc2eb8617013e003c11e86ed03b1003e00582ad0c0617d400881710bba003417882a30d96123404f82d2801b003c15686030bea0044246809f09f20084605800c8043002c15684be801f0ab430185d70966003c279802101c6185a010c2ad0c06175c00881710912123427c8021001b0ab40b8800b0019008604f824d0d520dc2007c2ad0c06175c00881710016122424684b309ce066401086130032016c007816c8043027c3e78616802312cc00582ad091a122418a83170c0617d4175873102c6007400880198ec60412008c4f9003a0ab4005808703721d5c2918b9304b100260058009062e002425982ad0c0617742eb848305e2185c17480110dba29940b180a509ae02ac08f8b888023002c18a4009855a180c2ee848302e2002400c8b0709ae0582004c2ad02e20024246800b00b6003c40181990fb9003e12f808918920e2455f4009855a180c24684890bea120c09585dd09b2002c086800f1a1e26bc37780b112c6057c0cc85bf062a12445838bcd004e02f408e81b100160ab4004825302ae19ec33c866519f2045c07f400f8906002c156848d0ec6180c2fa87d9001e0c4400883df0e9e184c17d82fd0dde302c0a380b112c616fc24e8a2709f2060c004805b03fe095c2ad87d100371f9c157880a802312343b187d90016003427c400f8ec6004400582ad05e21a3464b8c7d002a06c43d481d6801b0c4402d8206801306cc3f54007809a032409c80f2800b188c3e64001801a2e94057801b17c600245f28005167a009458e889d0c92011c007812b000e2c4c0068ba5004a00843b18137028204fc666800917ca006c5f18b1d0d6e19645f38001079e1d3c1d2806917d50096007800d174a04ac0038b13027e050409b837d0342333464b402180122f9400d8be3163a2274324800f001a2e940958007162604fc0a0813700e22f9c0128005167a000451188a9153233345d380b500420f441e9809517c209141ce8080804300345d2802500122f9400d8be3163a003c095800716261adc4ef8137171a25dc030400f80362f8c0068ba500122f940028b3d0042003c6408a99034200cc033400f80422f9c00d800d174a00945f1800917ca001459e80011446136400780291626001c1ea8c7302620e145c6804b17d500a633680a707de0eaa007c02117ce2a640d0800e80430034054400f801a2e940048be5000a2cf4019800f00c62f8432486ab082a0f441ea85451625006e00d8469001a2e9401280050002288c084802101a6034405a80d8803711a40068ba5004a00245f28005167a04ac0148a990066042400d8bf701a62e3401584e709e22fa40d0849316f900ae01680fa805311a40068ba5004a00140008a23021a04244ed8021002601bc00f848d174d00960048be517c60cfc0068ba500022db4014802508da2fa4101812b005601c40228763191a0df41d28be717d602040d3887517d900ae0068ba5007a2c4a012cbe300122f9419f8b6d004a00ac1bd80310cc6277c1d785711a4a2f8c0048be5067e2db4012802b06f600c433189df075e16c45f6403196da00144638b3c805700140218b3c80532db45f1800917ca001459e80290056010c58e402b8052001459e8a99004a2db405f800917ca2f8c19f800d174a0df40d0838917d60f6c5f6803b17d2) (q (ReplayFast.packedGroup 5 0x664000886d0912000c2b58555091a0014003800b83361a7401181f6800f001c0cc800110da1224001856b091a2d9c16580050012064c0078293003e16e4278836703be066a004c19b03163312003c001000615ac0cc800b091a1224165831909b203dc58085fb083e04ac259816300321b740b8815f004e072c0df800d0062213c064800701f200bc004801d086500260048aa504622a6a004c15d17522e8c03e8b0c8003123424482cb03320014000817b0ad6176400480f70662057c01280c9006100260048b548003120c246848916ce0b2c0cc800509b2004c09584b302c60bdc51780190dba05c40af86c70a6a0044006831700620d9c35a811b109e00b40008c37046a3022000c199002e03e400a802f03620004518803d13a22ee200bca7b007a2d3a009c48d09120b2c0cc800501ee00245aa8013169a2d3c01e8a7b03a6071406640138912066407b82cb000a12340048b5506ce12c45a780130f2a00ec53d81d305061d3c136801a802712241658005033203dc18c84d909e218e42a58b3714f610d4510400980122d345a78039007e29ec5a880b30505002601b8b4e800b12240cc846101b61f6401584b302c6001427982f70296004c24180088027043c3028125143a049c6658d11001600a469c887714a90026517801101b61f642598163000a13cc056802b12160fb404a80170026005458489550332102c17b814b0912008400482cb16ce123418b8259006615542b585ff006a17ac27a819b003a144c37d86c30dbe010451f863b00b900861658170800b036c0b184b305ee052c0878043000a0082021c02b145e002c15f86dd0d6a100c2658011024a02ec43b8028800b036c665890b033200ac3ec82cb091a1b740af800d09ca1d8c0278a0d000901061c984f8807f0e1427c403d870613e201dc38709f100e61c484f8806f0e0427c403589221132019c11f01dd00a63048028806300ac15d402d814205f200ec50f0511003627c86130c22182c2448163145e007400c8425001900ae1658502805318140058cdb1465007e2ce84b119350036244800d0dde066407b802a801b007c0068086803f21bc005801e801b120c2448029003e0034177819900571184075400d8c02002c2b58567001a06c408940298c02120c244801f0216002c2b58567001a044c14381bf0d96015c36e831103620bc40bf400d8fda1f843f387e50fbe00343f5401b8ec601ac14683fa800b123427c801f003603ac1398004804f1cc40b2401d9216058c00e402585ee05242eb817a80470d5427c401f803e021a010c2f70d35007e30082c2803b184c1f88b8902a203240d6401b88ee) (ReplayFast.packedGroup 0 0x145c5f88199000a12242468001000615542b5886d000e0914004800a800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23688 : (runProg 6 (evenMask 217) (s23688,get4 s23688 0) p23688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h23 h64 h76 h79 h84 h99 h108 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s23688 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6276,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z7621,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u124 (R u108 Z3117 108) 124)⟩,⟨⟨(R (R Z270 u5 5) u8 8),Z5235,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R Z1339 u122 122),Z6743,(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u108 Z2273 108),Z3489⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5552,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1554,Z6920,Z1554,Z1554⟩,(R u121 Z2538 121),Z3786⟩,⟨⟨(R u65 Z854 65),(R (R Z5815 u120 120) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z7273 u99 99),Z1821,Z1821⟩,Z2757,Z4592⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4853 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,Z6408,Z1125,Z1125⟩,⟨Z2058,Z7677,Z2058,Z2058⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u71 Z326 71),(R Z5304 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,Z6813,Z1388,Z1388⟩,Z2344,Z3583⟩,⟨⟨(R Z646 u79 79),(R Z5595 u120 120),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1634,Z6993,Z1634,Z1634⟩,Z2602,Z3861⟩,⟨⟨(R u84 Z905 84),(R Z5849 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1862 108),Z7389,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2825,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4877 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1191 23),Z6496,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u121 Z2119 121),Z7768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R Z5372 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1427 124),Z6854,(R u124 Z1427 124),(R u124 Z1427 124)⟩,Z2407,Z3653⟩,⟨⟨Z693,Z5673,Z693,Z693⟩,⟨(R u65 Z1692 65),Z7108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2644,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1004 84),Z6028,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,Z7481,Z1909,Z1909⟩,(R (R Z2877 u87 87) u127 127),(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z4929,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u121 Z1274 121),Z6600,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2175 108),Z3422⟩,⟨⟨(R Z462 u12 12),Z5521,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1490,Z6888,Z1490,Z1490⟩,(R u64 Z2474 64),Z3715⟩,⟨⟨Z799,(R Z5765 u120 120),Z799,Z799⟩,⟨Z1743,(R Z7156 u99 99),Z1743,Z1743⟩,(R (R Z2690 u20 20) u60 60),Z4340⟩,⟨⟨(R u23 Z1025 23),Z6188,(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨Z1954,Z7589,Z1954,Z1954⟩,(R u121 Z2959 121),(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4832 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z6300,Z1105,Z1105⟩,⟨(R Z2024 u99 99),Z7644,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z289,(R Z5257 u127 127),Z289,Z289⟩,⟨Z1349,(R Z6757 u99 99),Z1349,Z1349⟩,(R u124 (R u108 Z2280 108) 124),Z3500⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5559,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1566,Z6936,Z1566,Z1566⟩,(R u121 Z2550 121),Z3803⟩,⟨⟨Z873,(R Z5822 u127 127),Z873,Z873⟩,⟨Z1828,Z7297,Z1828,Z1828⟩,Z2766,Z4624⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4862 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z6428,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R Z2077 u120 120),Z7694,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3317⟩,⟨⟨(R u71 Z362 71),(R (R Z5311 u120 120) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,Z6824,Z1392,Z1392⟩,(R u126 Z2377 126),Z3594⟩,⟨⟨(R Z651 u79 79),(R Z5622 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1640,(R Z7020 u99 99),Z1640,Z1640⟩,(R Z2611 u122 122),Z3881⟩,⟨⟨Z917,(R Z5859 u127 127),Z917,Z917⟩,⟨Z1879,Z7426,Z1879,Z1879⟩,Z2830,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4886 u12 12) u76 76) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1222,Z6516,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R Z7777 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3359⟩,⟨⟨(R u65 Z418 65),(R Z5387 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6861,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,Z2429,Z3665⟩,⟨⟨Z700,(R Z5686 u127 127),Z700,Z700⟩,⟨(R u65 Z1704 65),Z7120,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2660 u99 99),Z4084⟩,⟨⟨(R u84 Z1008 84),Z6052,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,Z7495,Z1920,Z1920⟩,(R u64 Z2895 64),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z5031,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u121 Z1280 121),(R Z6652 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2189,Z3428⟩,⟨⟨Z476,(R Z5531 u127 127),Z476,Z476⟩,⟨Z1498,Z6892,Z1498,Z1498⟩,Z2489,Z3753⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5782 u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1760,Z7179,Z1760,Z1760⟩,(R u84 Z2702 84),(R Z4504 u120 120)⟩,⟨⟨(R Z1048 u5 5),Z6212,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z1962,Z7594,Z1962,Z1962⟩,(R u121 Z2963 121),(R (R Z4809 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4838 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z6340,Z1114,Z1114⟩,⟨Z2044,Z7654,Z2044,Z2044⟩,(R u126 Z3207 126)⟩,⟨⟨Z294,(R Z5274 u120 120),Z294,Z294⟩,⟨Z1372,Z6780,Z1372,Z1372⟩,Z2295,Z3527⟩,⟨⟨Z609,Z5573,Z609,Z609⟩,⟨(R (R Z1602 u79 79) u127 127),Z6944,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z2576,Z3821⟩,⟨⟨(R Z887 u20 20),(R Z5832 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,Z7326,Z1837,Z1837⟩,Z2771,Z4652⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z6452,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R Z2081 u120 120),(R Z7741 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3321⟩,⟨⟨(R u71 Z366 71),Z5336,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1415 u12 12) u20 20),(R Z6841 u99 99),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,(R u126 Z2388 126),Z3635⟩,⟨⟨Z657,(R Z5647 u120 120),Z657,Z657⟩,⟨(R Z1655 u128 128),Z7058,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2620,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R Z969 u87 87),(R (R Z5870 u120 120) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1897 u5 5) u39 39),Z7439,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u23 Z2838 23),(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4891 u12 12) u76 76) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1239 57),Z6536,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z7800 u99 99),Z2145,Z2145⟩,Z3376⟩,⟨⟨(R u65 Z427 65),(R Z5412 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6869,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2450 u79 79) u127 127),Z3690⟩,⟨⟨Z704,(R Z5699 u120 120),Z704,Z704⟩,⟨Z1723,Z7132,Z1723,Z1723⟩,(R Z2664 u99 99),(R Z4112 u120 120)⟩,⟨⟨(R u84 Z1014 84),Z6100,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1924,Z7541,Z1924,Z1924⟩,(R u57 Z2946 57),(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5051 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1291,Z6680,Z1291,Z1291⟩,(R u108 Z2219 108),Z3445⟩,⟨⟨Z486,Z5538,Z486,Z486⟩,⟨(R u126 Z1536 126),Z6896,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u108 Z2498 108),Z3763⟩,⟨⟨(R u1 Z814 1),Z5789,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,Z7232,Z1764,Z1764⟩,Z2719,Z4524⟩,⟨⟨Z1074,Z6236,Z1074,Z1074⟩,⟨Z1969,Z7599,Z1969,Z1969⟩,(R u57 Z3032 57),(R (R Z4815 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4845 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,Z6360,Z1119,Z1119⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z7667 u99 99),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R u64 Z3221 64)⟩,⟨⟨Z298,(R Z5291 u127 127),Z298,Z298⟩,⟨Z1384,Z6808,Z1384,Z1384⟩,(R (R Z2320 u46 46) u61 61),Z3568⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5581 u120 120),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1606,Z6972,Z1606,Z1606⟩,(R (R Z2586 u54 54) u58 58),Z3839⟩,⟨⟨Z899,(R Z5842 u127 127),Z899,Z899⟩,⟨(R u108 Z1858 108),Z7354,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u126 Z2815 126),(R Z4718 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4871 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z6472,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u57 Z2095 57),(R Z7749 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩,⟨⟨(R u71 Z370 71),Z5357,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1421,Z6847,Z1421,Z1421⟩,(R u126 Z2394 126),Z3645⟩,⟨⟨Z683,(R Z5662 u127 127),Z683,Z683⟩,⟨Z1659,Z7073,Z1659,Z1659⟩,Z2633,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R u84 Z1000 84),Z5988,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1902,(R Z7446 u99 99),Z1902,Z1902⟩,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4898 u12 12) u76 76) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1265 121),Z6580,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7825 u99 99),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z436,Z5439,Z436,Z436⟩,⟨Z1475,Z6884,Z1475,Z1475⟩,Z2454,Z3707⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R Z5706 u120 120) u127 127),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1730,(R Z7145 u99 99),Z1730,Z1730⟩,Z2669,Z4224⟩,⟨⟨(R u84 Z1020 84),Z6168,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1937,Z7573,Z1937,Z1937⟩,(R u121 Z2955 121),(R (R Z4799 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z5204,Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z6722,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2241 u99 99),Z3470⟩,⟨⟨(R Z490 u76 76),Z5546,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1544 126),Z6901,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨(R u65 Z845 65),Z5797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7256,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R (R Z2744 u54 54) u61 61),Z4564⟩,⟨⟨Z1079,Z6252,Z1079,Z1079⟩,⟨Z1974,Z7607,Z1974,Z1974⟩,(R u124 (R u121 Z3048 121) 124),(R (R Z4819 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4826 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6284,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z7622,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩,⟨⟨(R (R Z271 u5 5) u8 8),Z5239,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R Z1340 u122 122),Z6749,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u124 (R u108 Z2274 108) 124),Z3491⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5555,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1557,Z6922,Z1557,Z1557⟩,(R u121 Z2541 121),Z3795⟩,⟨⟨(R u65 Z856 65),Z5818,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z7278,Z1822,Z1822⟩,Z2758,Z4596⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4856 u12 12) u76 76) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,Z6412,Z1126,Z1126⟩,⟨Z2061,Z7689,Z2061,Z2061⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z329 71),(R Z5306 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,Z6819,Z1389,Z1389⟩,Z2345,Z3585⟩,⟨⟨(R Z647 u79 79),(R Z5597 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1635,Z6998,Z1635,Z1635⟩,Z2605,Z3866⟩,⟨⟨(R u84 Z906 84),(R (R Z5851 u120 120) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1863,Z7403,Z1863,Z1863⟩,Z2826,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4878 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1208 u8 8) u20 20),Z6500,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u121 Z2121 121),(R Z7769 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R Z5379 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 (R u84 Z1429 84) 124),(R Z6856 u99 99),(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,Z2413,Z3658⟩,⟨⟨Z695,(R Z5679 u127 127),Z695,Z695⟩,⟨(R u65 Z1694 65),Z7110,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2646,(R (R (R Z4040 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1005 84),Z6032,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1911,Z7482,Z1911,Z1911⟩,Z2884,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4936 u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u121 Z1276 121),(R Z6632 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2177 108),Z3424⟩,⟨⟨(R Z464 u12 12),Z5522,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1495,Z6889,Z1495,Z1495⟩,(R (R Z2476 u44 44) u46 46),Z3733⟩,⟨⟨Z800,(R Z5767 u127 127),Z800,Z800⟩,⟨Z1746,Z7164,Z1746,Z1746⟩,(R (R Z2691 u20 20) u60 60),Z4476⟩,⟨⟨(R u23 Z1027 23),Z6192,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z1956,(R Z7590 u99 99),Z1956,Z1956⟩,(R u121 Z2960 121),(R (R Z4805 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4833 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,Z6304,Z1106,Z1106⟩,⟨Z2030,Z7646,Z2030,Z2030⟩,(R u126 Z3197 126)⟩,⟨⟨Z290,Z5261,Z290,Z290⟩,⟨Z1355,Z6759,Z1355,Z1355⟩,(R u124 (R u108 Z2282 108) 124),Z3501⟩,⟨⟨(R Z543 u76 76),(R Z5565 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u23 Z1568 23),Z6937,(R u23 Z1568 23),(R u23 Z1568 23)⟩,(R u121 Z2551 121),Z3805⟩,⟨⟨Z882,Z5828,Z882,Z882⟩,⟨Z1830,Z7298,Z1830,Z1830⟩,Z2767,Z4636⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4863 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z6432,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2078,Z7703,Z2078,Z2078⟩,Z3318⟩,⟨⟨(R u71 Z363 71),Z5319,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,Z6828,Z1393,Z1393⟩,(R u126 Z2380 126),Z3613⟩,⟨⟨Z652,Z5639,Z652,Z652⟩,⟨Z1646,Z7037,Z1646,Z1646⟩,(R Z2612 u122 122),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R (R Z5861 u120 120) u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1888,Z7428,Z1888,Z1888⟩,(R u23 Z2832 23),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1225 84),Z6524,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),(R Z7780 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3372⟩,⟨⟨(R u65 Z421 65),(R Z5394 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R Z6864 u99 99),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,Z2432,Z3670⟩,⟨⟨Z701,(R Z5690 u120 120),Z701,Z701⟩,⟨(R Z1706 u99 99),Z7127,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2661,Z4088⟩,⟨⟨(R u84 Z1009 84),Z6056,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1921,Z7502,Z1921,Z1921⟩,Z2897,(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5039 u120 120),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1282,Z6656,Z1282,Z1282⟩,Z2200,Z3430⟩,⟨⟨Z483,Z5533,Z483,Z483⟩,⟨(R u126 Z1530 126),Z6893,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u108 Z2491 108),Z3754⟩,⟨⟨(R Z808 u79 79),(R Z5783 u120 120),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1761,Z7185,Z1761,Z1761⟩,(R u124 (R u84 Z2707 84) 124),(R Z4510 u127 127)⟩,⟨⟨(R Z1070 u87 87),Z6216,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1963,Z7595,Z1963,Z1963⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z4810 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4839 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z6348,Z1115,Z1115⟩,⟨Z2047,Z7658,Z2047,Z2047⟩,(R u126 Z3208 126)⟩,⟨⟨Z295,(R Z5276 u127 127),Z295,Z295⟩,⟨Z1373,Z6798,Z1373,Z1373⟩,Z2310,Z3550⟩,⟨⟨Z618,Z5577,Z618,Z618⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6961,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R (R Z2581 u54 54) u58 58),Z3823⟩,⟨⟨(R Z888 u20 20),(R Z5834 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1839 u44 44),Z7329,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 Z2803 126),Z4660⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4868 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z6456,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z2082 u120 120),Z7743,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3323⟩,⟨⟨(R u71 Z367 71),Z5340,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1416 u20 20) u60 60),Z6843,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,(R u126 Z2390 126),Z3641⟩,⟨⟨Z663,(R Z5649 u127 127),Z663,Z663⟩,⟨(R Z1656 u128 128),Z7059,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2623,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u84 Z997 84),Z5976,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1898,Z7442,Z1898,Z1898⟩,(R u23 Z2840 23),(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),Z6548,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7801 u99 99),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R u65 Z428 65),(R Z5414 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6875,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2451 u79 79) u127 127),Z3691⟩,⟨⟨Z758,(R Z5701 u127 127),Z758,Z758⟩,⟨Z1724,Z7134,Z1724,Z1724⟩,(R Z2665 u99 99),(R Z4120 u127 127)⟩,⟨⟨(R u84 Z1015 84),Z6124,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1925,(R Z7547 u99 99),Z1925,Z1925⟩,(R u57 Z2947 57),(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5053 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1302,Z6708,Z1302,Z1302⟩,(R u108 Z2221 108),Z3446⟩,⟨⟨(R Z487 u76 76),(R Z5539 u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1539 126),Z6898,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2504 u128 128),Z3775⟩,⟨⟨(R u1 Z817 1),Z5791,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z7233,Z1773,Z1773⟩,Z2735,Z4528⟩,⟨⟨(R Z1075 u87 87),Z6240,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1971,Z7602,Z1971,Z1971⟩,(R u57 Z3034 57),(R (R Z4816 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4846 u12 12) u76 76) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,Z6380,Z1121,Z1121⟩,⟨(R (R Z2055 u8 8) u39 39),Z7673,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3231⟩,⟨⟨(R u71 Z318 71),(R Z5297 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1385,Z6810,Z1385,Z1385⟩,Z2332,Z3569⟩,⟨⟨Z631,(R Z5583 u127 127),Z631,Z631⟩,⟨Z1612,Z6974,Z1612,Z1612⟩,Z2589,Z3840⟩,⟨⟨(R u84 Z901 84),(R Z5844 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 Z1859 108),Z7359,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 Z2816 126),(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4873 u12 12) u76 76) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z6476,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u57 Z2097 57),(R Z7753 u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3327⟩,⟨⟨Z386,(R Z5360 u120 120),Z386,Z386⟩,⟨(R u84 Z1422 84),Z6848,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2401,Z3647⟩,⟨⟨Z684,Z5666,Z684,Z684⟩,⟨(R u1 Z1663 1),Z7087,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5992,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,Z7450,Z1903,Z1903⟩,(R (R Z2874 u87 87) u120 120),(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1268 121),Z6584,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2164 108),(R Z7826 u99 99),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3415⟩,⟨⟨Z440,(R Z5453 u127 127),Z440,Z440⟩,⟨Z1484,Z6885,Z1484,Z1484⟩,(R u64 Z2462 64),Z3708⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5714 u120 120),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1734,Z7147,Z1734,Z1734⟩,Z2672,Z4228⟩,⟨⟨(R u84 Z1021 84),Z6172,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7578,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2956 121),(R (R Z4800 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R Z5207 u127 127),Z267,Z267⟩,⟨Z1322,Z6738,Z1322,Z1322⟩,(R u108 Z2269 108),Z3471⟩,⟨⟨Z491,(R Z5548 u120 120),Z491,Z491⟩,⟨(R u126 Z1545 126),Z6909,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2515 57),Z3782⟩,⟨⟨(R u65 Z847 65),(R Z5799 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1791 u3 3) u39 39),Z7262,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,Z2746,Z4568⟩,⟨⟨Z1082,Z6260,Z1082,Z1082⟩,⟨Z1976,(R Z7613 u99 99),Z1976,Z1976⟩,(R u121 Z3059 121),(R (R Z4820 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4828 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z6288,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z7633,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z287,Z5243,Z287,Z287⟩,⟨Z1341,Z6752,Z1341,Z1341⟩,(R u124 (R u108 Z2276 108) 124),Z3495⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5556 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1560,Z6923,Z1560,Z1560⟩,(R u121 Z2542 121),Z3799⟩,⟨⟨Z859,Z5819,Z859,Z859⟩,⟨Z1824,Z7294,Z1824,Z1824⟩,Z2761,(R Z4612 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,Z6416,Z1127,Z1127⟩,⟨Z2071,(R Z7690 u99 99),Z2071,Z2071⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5307 u120 120),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1390,Z6821,Z1390,Z1390⟩,Z2346,Z3586⟩,⟨⟨(R Z649 u79 79),(R Z5614 u120 120),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1637,Z7007,Z1637,Z1637⟩,(R Z2608 u122 122),Z3868⟩,⟨⟨Z910,Z5853,Z910,Z910⟩,⟨(R u108 Z1864 108),Z7413,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2827,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4880 u12 12) u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1219 84),(R Z6508 u99 99),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),Z7771,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355⟩,⟨⟨Z410,(R Z5381 u127 127),Z410,Z410⟩,⟨(R u84 Z1431 84),Z6858,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2423 u15 15) u39 39),Z3661⟩,⟨⟨Z696,Z5680,Z696,Z696⟩,⟨(R u65 Z1695 65),Z7112,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨(R u84 Z1006 84),Z6040,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1914,Z7488,Z1914,Z1914⟩,Z2885,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5001 u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1277 121),(R Z6636 u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2180,Z3425⟩,⟨⟨Z472,Z5526,Z472,Z472⟩,⟨Z1496,Z6890,Z1496,Z1496⟩,(R u108 Z2485 108),Z3738⟩,⟨⟨Z804,Z5779,Z804,Z804⟩,⟨Z1756,Z7166,Z1756,Z1756⟩,(R u84 Z2696 84),Z4480⟩,⟨⟨Z1032,Z6200,Z1032,Z1032⟩,⟨Z1957,Z7591,Z1957,Z1957⟩,(R u121 Z2961 121),(R (R Z4807 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4835 u12 12) u76 76) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,(R Z6324 u99 99),Z1108,Z1108⟩,⟨Z2041,Z7647,Z2041,Z2041⟩,(R u126 Z3198 126)⟩,⟨⟨Z291,(R Z5265 u120 120),Z291,Z291⟩,⟨Z1358,Z6764,Z1358,Z1358⟩,(R u124 (R u108 Z2285 108) 124),Z3505⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5569 u120 120),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1580,Z6938,Z1580,Z1580⟩,Z2556,Z3806⟩,⟨⟨Z883,(R Z5829 u120 120),Z883,Z883⟩,⟨Z1831,Z7322,Z1831,Z1831⟩,Z2769,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4864 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z6440,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R Z2079 u120 120),(R Z7734 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3319⟩,⟨⟨(R u71 Z364 71),Z5323,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1394,Z6829,Z1394,Z1394⟩,(R u126 Z2382 126),Z3620⟩,⟨⟨Z653,Z5643,Z653,Z653⟩,⟨Z1649,Z7055,Z1649,Z1649⟩,Z2613,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z5865 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z7429,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u23 Z2834 23),(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4889 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1232 u87 87) u120 120),Z6528,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2131,Z7789,Z2131,Z2131⟩,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z5400 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z6866 u99 99),Z1447,Z1447⟩,Z2438,Z3671⟩,⟨⟨Z702,(R Z5692 u127 127),Z702,Z702⟩,⟨Z1712,Z7129,Z1712,Z1712⟩,(R Z2662 u99 99),Z4096⟩,⟨⟨(R u84 Z1012 84),Z6060,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1922,Z7506,Z1922,Z1922⟩,(R u64 Z2898 64),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5041 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1288,Z6664,Z1288,Z1288⟩,Z2207,Z3441⟩,⟨⟨Z484,Z5535,Z484,Z484⟩,⟨(R u126 Z1533 126),(R Z6894 u99 99),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u108 Z2493 108),Z3756⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5785 u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1762,Z7217,Z1762,Z1762⟩,(R u84 Z2708 84),Z4516⟩,⟨⟨(R Z1072 u87 87),Z6224,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1966,Z7596,Z1966,Z1966⟩,Z3018,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4842 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z6352,Z1116,Z1116⟩,⟨(R (R Z2052 u8 8) u39 39),Z7661,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u126 Z3209 126)⟩,⟨⟨Z296,(R Z5284 u127 127),Z296,Z296⟩,⟨Z1378,(R Z6799 u99 99),Z1378,Z1378⟩,(R (R Z2316 u46 46) u61 61),Z3563⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5578 u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6963,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R (R Z2582 u54 54) u58 58),Z3830⟩,⟨⟨(R u84 Z892 84),(R (R Z5836 u120 120) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 Z1855 108),Z7337,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u126 Z2806 126),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4869 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z6460,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u57 Z2086 57),Z7745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324⟩,⟨⟨(R u71 Z368 71),Z5348,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u60 60),Z6845,(R (R (R Z1419 u12 12) u20 20) u60 60),(R (R (R Z1419 u12 12) u20 20) u60 60)⟩,(R u126 Z2391 126),Z3642⟩,⟨⟨Z679,(R (R Z5651 u120 120) u127 127),Z679,Z679⟩,⟨(R Z1657 u128 128),Z7070,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2629,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u84 Z998 84),Z5980,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z7443,Z1899,Z1899⟩,(R Z2846 u39 39),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4895 u12 12) u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1244 57),Z6568,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7810,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3410⟩,⟨⟨(R u65 Z430 65),(R (R Z5416 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6876,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2452 u79 79) u127 127),Z3692⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5702 u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1726,Z7135,Z1726,Z1726⟩,Z2666,Z4212⟩,⟨⟨(R u84 Z1017 84),Z6128,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,Z7568,Z1928,Z1928⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4796 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5055 u120 120) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6713,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R u108 Z2222 108),Z3449⟩,⟨⟨(R Z488 u76 76),(R Z5541 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1541 126),Z6899,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2507,Z3776⟩,⟨⟨(R u65 Z840 65),Z5792,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z7238,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R (R Z2740 u54 54) u61 61),(R Z4544 u120 120)⟩,⟨⟨Z1076,Z6244,Z1076,Z1076⟩,⟨Z1972,(R Z7605 u99 99),Z1972,Z1972⟩,(R u124 (R u121 Z3046 121) 124),(R (R Z4817 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1123,Z6400,Z1123,Z1123⟩,⟨(R Z2056 u8 8),Z7675,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u71 Z319 71),Z5299,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1386,(R Z6811 u99 99),Z1386,Z1386⟩,Z2336,Z3570⟩,⟨⟨Z632,(R (R Z5585 u120 120) u127 127),Z632,Z632⟩,⟨Z1614,Z6976,Z1614,Z1614⟩,Z2596,Z3841⟩,⟨⟨(R u84 Z903 84),(R Z5846 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1860,Z7361,Z1860,Z1860⟩,(R u126 Z2818 126),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,Z6484,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z7754,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337⟩,⟨⟨Z387,(R Z5362 u127 127),Z387,Z387⟩,⟨(R u124 Z1424 124),(R Z6849 u99 99),(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2402,Z3649⟩,⟨⟨Z689,(R Z5669 u120 120),Z689,Z689⟩,⟨(R u1 Z1666 1),Z7097,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2635,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u84 Z1002 84),Z5996,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,(R Z7472 u99 99),Z1905,Z1905⟩,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),Z6592,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2166 108),(R Z7831 u99 99),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3417⟩,⟨⟨Z459,(R Z5505 u127 127),Z459,Z459⟩,⟨Z1485,Z6886,Z1485,Z1485⟩,Z2463,Z3712⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5737 u127 127),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1735,Z7151,Z1735,Z1735⟩,Z2678,Z4240⟩,⟨⟨(R u84 Z1022 84),Z6180,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1951,Z7582,Z1951,Z1951⟩,(R u121 Z2957 121),(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5218,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1336 u122 122),Z6740,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u108 Z2270 108),Z3472⟩,⟨⟨(R Z492 u76 76),(R Z5550 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1546 126),Z6912,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5811 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z7265 u99 99),Z1818,Z1818⟩,Z2748,Z4576⟩,⟨⟨Z1088,(R Z6268 u99 99),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z7618,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3060 121),(R (R Z4822 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4830 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1104,Z6292,Z1104,Z1104⟩,⟨(R u71 Z2023 71),Z7637,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z288,(R Z5244 u120 120),Z288,Z288⟩,⟨Z1347,Z6756,Z1347,Z1347⟩,(R u108 Z2279 108),Z3498⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5558 u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u23 Z1564 23),Z6934,(R u23 Z1564 23),(R u23 Z1564 23)⟩,(R u121 Z2544 121),Z3801⟩,⟨⟨Z864,(R Z5820 u120 120),Z864,Z864⟩,⟨Z1825,Z7295,Z1825,Z1825⟩,Z2764,(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4860 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R Z6424 u99 99),Z1128,Z1128⟩,⟨Z2074,Z7692,Z2074,Z2074⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z361 71),(R Z5309 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z6823,Z1391,Z1391⟩,Z2347,Z3589⟩,⟨⟨Z650,(R Z5616 u127 127),Z650,Z650⟩,⟨Z1638,Z7011,Z1638,Z1638⟩,(R Z2610 u122 122),Z3875⟩,⟨⟨Z915,(R Z5857 u120 120),Z915,Z915⟩,⟨Z1871,Z7417,Z1871,Z1871⟩,(R u23 Z2829 23),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1220 84),Z6512,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),Z7774,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357⟩,⟨⟨(R u65 Z415 65),Z5382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1433 124),Z6860,(R u124 Z1433 124),(R u124 Z1433 124)⟩,(R (R Z2425 u15 15) u39 39),Z3663⟩,⟨⟨Z699,Z5681,Z699,Z699⟩,⟨(R u65 Z1703 65),Z7118,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2657,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R u84 Z1007 84),Z6048,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z7491,Z1919,Z1919⟩,Z2888,(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5007,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u121 Z1279 121),(R Z6644 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2187 u122 122),Z3427⟩,⟨⟨Z473,(R Z5529 u120 120),Z473,Z473⟩,⟨Z1497,Z6891,Z1497,Z1497⟩,(R u108 Z2487 108),Z3750⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5780 u120 120),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1759,Z7173,Z1759,Z1759⟩,(R u124 (R u84 Z2701 84) 124),Z4488⟩,⟨⟨(R u23 Z1038 23),(R Z6208 u99 99),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z1960,Z7592,Z1960,Z1960⟩,(R u121 Z2962 121),(R (R Z4808 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1112,Z6328,Z1112,Z1112⟩,⟨Z2042,Z7649,Z2042,Z2042⟩,(R u126 Z3199 126)⟩,⟨⟨Z293,(R Z5267 u127 127),Z293,Z293⟩,⟨Z1361,Z6767,Z1361,Z1361⟩,(R u108 (R Z2290 u76 76) 108),Z3517⟩,⟨⟨Z599,(R Z5571 u127 127),Z599,Z599⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z6939 u99 99),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,Z2560,Z3818⟩,⟨⟨(R Z885 u20 20),(R Z5831 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1834,Z7323,Z1834,Z1834⟩,Z2770,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4865 u12 12) u76 76) u120 120),Z35,Z35⟩,⟨(R u23 (R u7 Z1139 7) 23),Z6448,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R Z2080 u120 120),Z7738,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3320⟩,⟨⟨(R u71 Z365 71),(R Z5324 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1395,Z6840,Z1395,Z1395⟩,(R u126 Z2384 126),Z3633⟩,⟨⟨Z654,(R Z5644 u120 120),Z654,Z654⟩,⟨(R Z1654 u128 128),Z7056,(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2619,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u84 Z952 84),(R (R Z5867 u120 120) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z7434,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,Z2836,(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4890 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1235,Z6532,Z1235,Z1235⟩,⟨Z2136,(R Z7798 u99 99),Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u65 Z424 65),(R Z5402 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z6867 u99 99),Z1461,Z1461⟩,(R Z2449 u79 79),Z3689⟩,⟨⟨Z703,Z5698,Z703,Z703⟩,⟨Z1720,(R Z7130 u99 99),Z1720,Z1720⟩,(R Z2663 u99 99),Z4104⟩,⟨⟨(R u84 Z1013 84),Z6068,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,(R Z7539 u99 99),Z1923,Z1923⟩,(R u57 Z2945 57),(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5047,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1290,Z6672,Z1290,Z1290⟩,(R u108 Z2216 108),Z3443⟩,⟨⟨Z485,Z5537,Z485,Z485⟩,⟨(R u126 Z1535 126),Z6895,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2495,Z3759⟩,⟨⟨Z811,(R (R Z5787 u120 120) u127 127),Z811,Z811⟩,⟨Z1763,Z7221,Z1763,Z1763⟩,(R u124 (R u84 Z2712 84) 124),Z4520⟩,⟨⟨(R Z1073 u87 87),Z6232,(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z1968,(R Z7598 u99 99),Z1968,Z1968⟩,(R u57 Z3029 57),(R (R Z4813 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4843 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,Z6356,Z1118,Z1118⟩,⟨(R (R Z2053 u8 8) u39 39),Z7662,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z297,Z5285,Z297,Z297⟩,⟨Z1379,Z6801,Z1379,Z1379⟩,(R (R Z2318 u46 46) u61 61),Z3564⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5580 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z6965,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R (R Z2585 u54 54) u58 58),Z3833⟩,⟨⟨Z897,(R Z5840 u120 120),Z897,Z897⟩,⟨Z1857,Z7353,Z1857,Z1857⟩,(R u126 Z2807 126),(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4870 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z6468 u99 99),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u57 Z2089 57),Z7747,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325⟩,⟨⟨(R u71 Z369 71),Z5355,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u60 60),Z6846,(R (R (R Z1420 u12 12) u20 20) u60 60),(R (R (R Z1420 u12 12) u20 20) u60 60)⟩,(R u126 Z2393 126),Z3644⟩,⟨⟨Z680,(R Z5660 u120 120),Z680,Z680⟩,⟨(R Z1658 u128 128),Z7072,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2632,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u84 Z999 84),Z5984,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,Z7445,Z1900,Z1900⟩,Z2863,(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),(R Z6576 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7815,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3412⟩,⟨⟨(R u65 Z431 65),Z5427,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6877,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2453 u79 79) u127 127),Z3696⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R Z5704 u127 127),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1729,Z7143,Z1729,Z1729⟩,Z2667,Z4220⟩,⟨⟨(R u84 Z1018 84),Z6136,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1931,Z7572,Z1931,Z1931⟩,(R u121 Z2954 121),(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5203,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6718,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2234,Z3469⟩,⟨⟨(R Z489 u76 76),Z5542,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1542 126),Z6900,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨(R u65 Z843 65),(R Z5795 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z7252,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R (R Z2741 u54 54) u61 61),Z4556⟩,⟨⟨Z1077,Z6248,Z1077,Z1077⟩,⟨Z1973,Z7606,Z1973,Z1973⟩,(R u124 (R u121 Z3047 121) 124),(R (R Z4818 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4849 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,Z6404,Z1124,Z1124⟩,⟨Z2057,Z7676,Z2057,Z2057⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u71 Z322 71),Z5303,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,Z6812,Z1387,Z1387⟩,Z2342,Z3581⟩,⟨⟨Z635,Z5590,Z635,Z635⟩,⟨Z1623,Z6977,Z1623,Z1623⟩,Z2598,Z3854⟩,⟨⟨(R u84 Z904 84),(R Z5847 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1861 108),(R Z7381 u99 99),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2821 u120 120),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4876 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1184 23),Z6492,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u121 Z2117 121),Z7767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R u1 Z389 1),(R Z5370 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1425 84),Z6851,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2404,Z3651⟩,⟨⟨Z692,Z5672,Z692,Z692⟩,⟨(R u1 Z1672 1),Z7101,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2640,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u84 Z1003 84),Z6008,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1908,Z7480,Z1908,Z1908⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z4781 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z141,Z4928,Z141,Z141⟩,⟨(R u121 Z1271 121),Z6596,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u108 Z2173 108),Z3418⟩,⟨⟨(R Z461 u12 12),Z5517,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1487,Z6887,Z1487,Z1487⟩,(R u64 Z2464 64),Z3713⟩,⟨⟨Z798,(R Z5746 u127 127),Z798,Z798⟩,⟨Z1736,(R Z7153 u99 99),Z1736,Z1736⟩,(R Z2689 u20 20),(R Z4244 u120 120)⟩,⟨⟨Z1023,Z6184,Z1023,Z1023⟩,⟨Z1953,Z7588,Z1953,Z1953⟩,(R u121 Z2958 121),(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5231,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R Z1337 u122 122),(R Z6741 u99 99),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u124 (R u108 Z2271 108) 124),Z3475⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5551,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1553,Z6919,Z1553,Z1553⟩,(R u121 Z2535 121),Z3784⟩,⟨⟨(R u65 Z851 65),(R Z5813 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z7267,Z1819,Z1819⟩,Z2751,(R Z4580 u120 120)⟩,⟨⟨(R Z1097 u30 30),Z6272,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2012 71),Z7620,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u124 (R u108 Z3105 108) 124),(R (R (R Z4823 u12 12) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23688 ok23688)
