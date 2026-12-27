import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s29922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 57349) (lf 57349)) (node (lf 24741763391493) (lf 1117018059967332392) (lf 24741763391493) (lf 24741763391493)) (node (lf 14564253893) (lf 1103483073842315286) (lf 14564253893) (lf 14564253893)) (node (lf 58830516477995) (lf 1071965570347876384) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187977) (lf 1080958476085461003) (lf 1187977) (lf 1187977)) (node (lf 1062952877965025420) (lf 9150539922645040398388) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1728595) (lf 1103503967650562116) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 8781505964177399201848) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1080987063388209163) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796951) (lf 1116994970625966138) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384981) (lf 738667307118886924) (lf 14564384981) (lf 14564384981)) (lf 3211529)) (node (node (lf 118759605043336) (lf 9150539909450900865052) (lf 118759605043336) (lf 118759605043336)) (node (lf 1548445) (lf 1026943868799320160) (lf 1548445) (lf 1548445)) (node (lf 6510288977) (lf 7969741119849947774998) (lf 6510288977) (lf 6510288977)) (lf 3522871))) (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 8264961094718503436332) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 134704670638112) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177957) (lf 6789194542823244169252) (lf 16175177957) (lf 16175177957))) (node (node (lf 112709673787525) (lf 963870384875814966) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 8855473082258443518004) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 693629112224530440) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147447) (lf 8781560015069509140550) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 1117019159478976523) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 1026932873683042380) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 828739301008556044) (lf 16711950553) (lf 16711950553)) (lf 3195157)) (node (node (lf 18143888187405) (lf 1080949680932519964) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341497) (lf 1117018060370149476) (lf 12819341497) (lf 12819341497)) (node (lf 15504007363) (lf 882790193923620890) (lf 15504007363) (lf 15504007363)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 85771236130844) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 8634085127377715462188) (lf 31339370061863) (lf 31339370061863)) (node (lf 121509793800333) (lf 1103486373450989606) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 7010591501604692099110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253963) (lf 1116994971498381370) (lf 253963) (lf 253963)) (node (lf 1080961229026328720) (lf 9150539923744552026166) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 666609712812425228) (lf 47834326425623) (lf 47834326425623)) (lf 16712130777)) (node (node (lf 14295670933) (lf 136348502573176) (lf 14295670933) (lf 14295670933)) (node (lf 31339772813353) (lf 8634085149367948017748) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843421) (lf 8781623033578455236620) (lf 1843421) (lf 1843421)) (lf 3244321)) (node (node (lf 4228128799) (lf 1053941275965161512) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1103483072902791176) (lf 13624729795) (lf 13624729795)) (node (lf 65427854647335) (lf 84667764391962) (lf 65427854647335) (lf 65427854647335)) (lf 3260753))) (node (node (node (lf 7231862348606289805445) (lf 126453166161960) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 134701986218032) (lf 7449731143) (lf 7449731143)) (node (lf 7584210993) (lf 891820483057057834) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433735) (lf 1080980466318344203) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 1053942376819408950) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 675616912738271244) (lf 135804653068439) (lf 135804653068439)) (lf 1040481)) (node (node (lf 7896026205551422750854) (lf 8264952078723155656732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414164371814629418) (lf 9150593984532266614870) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357932668928030) (lf 6789140490831622602772) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3440941)) (node (node (lf 10625756950164884652048) (lf 1117004865827602472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674949) (lf 1103500665357533196) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 999883785980477466) (lf 135805726941351) (lf 135805726941351)) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 1117024657037197352) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564253833) (lf 1103500666028621846) (lf 14564253833) (lf 14564253833)) (node (lf 1630361895557480490) (lf 130849266335776) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 352267) (lf 94567329153068) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8855401024664405458996) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 1103503967784779846) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 909828285167910968) (lf 1859795) (lf 1859795))) (node (node (lf 96766755176584) (lf 123154363039840) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638307581975) (lf 8265105227498765598796) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 882782497342226444) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 10404224882845061103626) (lf 8412724189696705167388) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564735) (lf 8855491120846208843872) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 8781505945485701529622) (lf 123709958095064) (lf 123709958095064)) (lf 3162431))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 837764097147093036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246211) (lf 1103478676735262756) (lf 15772246211) (lf 15772246211)) (node (lf 15906676909) (lf 7231952429390097743908) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 1116992771199516683) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1053941277307781172) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 6789140484234552836104) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 8191327255104513048646) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 1080992560946429963) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 9150639015030982262860) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832787659) (lf 972854491231895564) (lf 14832787659) (lf 14832787659)) (lf 3227927)) (node (node (lf 1279039888305586188) (lf 1008900880973791272) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12752224440) (lf 9150666053121420951658) (lf 12752224440) (lf 12752224440)) (node (lf 8634112179769926238370) (lf 1071941381091754010) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 100064886702120) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 8634103141776224976940) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062962225558880396) (lf 134701315129382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090831) (lf 828753596270444582) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 647199) (lf 1053954470104891403) (lf 647199) (lf 647199)) (node (lf 3557187619) (lf 9150548930943806783542) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007261)) (node (node (lf 1237015) (lf 810733698323644444) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 9150611997831264501844) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 6125012668180596998164) (lf 15101305045) (lf 15101305045)) (lf 3211559)) (node (node (lf 6375596059) (lf 918834384642424872) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1103492968507588616) (lf 15235375299) (lf 15235375299)) (node (lf 16040911075) (lf 7305703371390492999706) (lf 16040911075) (lf 16040911075)) (lf 3424597))) (node (node (node (lf 581639) (lf 131950724382760) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 8855256909476329340980) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1103489673193881656) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 111056043720746) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695919) (lf 116557561708628) (lf 1695919) (lf 1695919)) (node (lf 11363446580124630417428) (lf 8486421110491804434490) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061571222) (lf 675616915288408076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 12416376969) (lf 9150395794262824747036) (lf 12416376969) (lf 12416376969)) (node (lf 105015911276699) (lf 8855473100950141190230) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321375) (lf 693636808134836246) (lf 15101321375) (lf 15101321375)) (lf 3178801)) (node (node (lf 2617548835) (lf 1026937269984591912) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1103473178103300116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128805) (lf 90162772344864) (lf 16175128805) (lf 16175128805)) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 810742502000967812) (lf 7527082324569524437036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613961) (lf 134701180551200) (lf 1613961) (lf 1613961)) (node (lf 130857723322594) (lf 6494001601647080685604) (lf 130857723322594) (lf 130857723322594))) (node (node (lf 1663115) (lf 1053941275965161483) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 8486511179185817124916) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 134704670638160) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 8781541999571487998020) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1080989262411497483) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 8412724216084984234060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885015) (lf 972854491231813644) (lf 16711885015) (lf 16711885015)) (lf 3260685)) (node (node (lf 12550643867) (lf 9150593952646429409308) (lf 12550643867) (lf 12550643867)) (node (lf 11732696719070832476190) (lf 1080987064327864416) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101296856) (lf 999881586957221910) (lf 15101296856) (lf 15101296856)) (lf 3350935))) (node (node (node (lf 1335443) (lf 85771235426332) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 8265096202707324796972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1103490771363348516) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 8191327236412815376420) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 1008908580441292858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 8412553067204515938358) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 6789149491433807593480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 999910174259544138) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 128651317035019) (lf 10537312403) (lf 10537312403)) (node (lf 135801968320663) (lf 1117004866230616140) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967005339) (lf 7453313345080875483148) (lf 14967005339) (lf 14967005339)) (lf 3162395)) (node (node (lf 990878240020267148) (lf 94566456066088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 1103463281693196296) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 6789140494130157486106) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 116557292929064) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218129416) (lf 8855473077860397006892) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465227) (lf 134701985955882) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796814) (lf 7305766428382346068006) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1187975) (lf 1117004865827602443) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 9150593966940080570422) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 7305577262904345001996) (lf 122610110881943) (lf 122610110881943)) (lf 1810621)) (node (node (lf 10256777044239291965446) (lf 1116978477548240924) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 9150639019429028773972) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 7231817312605183361044) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 10671579287) (lf 1026920777309929512) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 1103512759717183496) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911047) (lf 882790194729222170) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 1630343) (lf 9329164328) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8265060178308352278580) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 1103503966845255736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974899) (lf 1071975465952673834) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1053959969877868630) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 9150548933142830039098) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 6789095450437302304780) (lf 53332287348821) (lf 53332287348821)) (lf 3227907)) (node (node (lf 14563844233) (lf 819740902544556060) (lf 14563844233) (lf 14563844233)) (node (lf 103366643826842) (lf 1053959969005453398) (lf 103366643826842) (lf 103366643826842)) (node (lf 14967038111) (lf 8781343815899115896854) (lf 14967038111) (lf 14967038111)) (lf 3375413)) (node (node (lf 12013838499) (lf 1026938369496236072) (lf 12013838499) (lf 12013838499)) (node (lf 12027736550504384708614) (lf 1103490770289606676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040039) (lf 91264834125856) (lf 2040039) (lf 2040039)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8486313016404165951532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175202411205714526218) (lf 134702522892320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177963) (lf 855774093314965540) (lf 16175177963) (lf 16175177963))) (node (node (lf 80999653353768227677749252) (lf 1116991672963498036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1008905281033994292) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 1103512765085892696) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1071964470836330564) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 125352782102539) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 9150593979034708475980) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 7231862344203410636812) (lf 16711885013) (lf 16711885013)) (lf 3244303)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9150639028225121796196) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 84665214173210) (lf 7181492323) (lf 7181492323)) (lf 3227973))) (node (node (node (lf 1089541) (lf 1080949679992307723) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8412679162496524402732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 1103512761596231716) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574799) (lf 909818389160345638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980775231620) (lf 1053944576715079738) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 9150503894947532996662) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 6789194527430081380360) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 1071975465952673872) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147990677) (lf 1117024658312331376) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 9150548947436481200212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060556353690) (lf 8781541968785162420236) (lf 122060556353690) (lf 122060556353690)) (lf 3490077)) (node (node (lf 990895282651824268) (lf 963869282075574312) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13356277955) (lf 1103472077786349576) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 828746997589950490) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539277))) (node (node (node (lf 13221601413) (lf 125353386082344) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 1080958477025542188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1103486374122078256) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 891809487940616234) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 963886874261880843) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 1026920779055136822) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 8191020978444014092300) (lf 122609976631447) (lf 122609976631447)) (lf 69826438225983)) (node (node (lf 14429708439) (lf 8412490002516081475612) (lf 14429708439) (lf 14429708439)) (node (lf 2039993) (lf 1117009264277127252) (lf 2039993) (lf 2039993)) (node (lf 53332690001951) (lf 81366679289876) (lf 53332690001951) (lf 53332690001951)) (lf 3195179)) (node (node (lf 14966579351) (lf 963872580610506792) (lf 14966579351) (lf 14966579351)) (node (lf 13758931139) (lf 1103478675124649996) (lf 13758931139) (lf 13758931139)) (node (lf 15503777959) (lf 7969885237237047148570) (lf 15503777959) (lf 15503777959)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 918828887084204043) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 918833288486420532) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 1103490773510832196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1666396739890462770) (lf 8781541988576371720240) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 1026943867054456843) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759956) (lf 1008908579568877626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054346977364) (lf 7453178237092054122508) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3326211)) (node (node (lf 118757323341960) (lf 918820094346887196) (lf 118757323341960) (lf 118757323341960)) (node (lf 12685107373) (lf 8486529217773582450784) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018337) (lf 738672805079711766) (lf 53332690018337) (lf 53332690018337)) (lf 3506485)) (node (node (lf 1017911383462019235) (lf 1080987063388209192) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15503909063) (lf 134700240994326) (lf 15503909063) (lf 15503909063)) (node (lf 2040049) (lf 909834881834975264) (lf 2040049) (lf 2040049)) (lf 3424615))))) (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 125352782102568) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630405) (lf 1103489670912180246) (lf 1630405) (lf 1630405)) (node (lf 1630363545429098570) (lf 111056043720736) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1138699) (lf 1116987273641295883) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 954862085505450036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 1103512763743715396) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7453367412465659838520) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 1117015861950873696) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930791) (lf 8265096220299510841420) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762043093) (lf 747674506507845644) (lf 136903762043093) (lf 136903762043093)) (lf 3227913)) (node (node (lf 1269787) (lf 954848891365916700) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 8855473106447699329120) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 8781397859094644441110) (lf 53332287299617) (lf 53332287299617)) (lf 3359035))) (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 8412535047308448284716) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 134705073340448) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177933) (lf 7010555471708161441828) (lf 16175177933) (lf 16175177933))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1035926878798266420) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522515988) (lf 74769609523208) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800679) (lf 972886377069412422) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 8855473095452583051340) (lf 135802102669463) (lf 135802102669463)) (node (lf 2040025) (lf 855760899175432204) (lf 2040025) (lf 2040025)) (lf 3227925)) (node (node (lf 1279039888305635348) (lf 1116978477951549468) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819308721) (lf 1053968765098475622) (lf 12819308721) (lf 12819308721)) (node (lf 15504007331) (lf 891797393312579610) (lf 15504007331) (lf 15504007331)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 94560953106443) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8855446056262632734764) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 1103489671985922086) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 7231952430489609371686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385035) (lf 102263037575179) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 954863185017077814) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 6051198665889813790732) (lf 65427317907527) (lf 65427317907527)) (lf 16711884985)) (node (node (lf 117108525670533) (lf 136347898544139) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136309) (lf 8855446078252865290324) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810645) (lf 5682272796012252938260) (lf 1810645) (lf 1810645)) (lf 3277089)) (node (node (lf 6375612447) (lf 1080962874132037672) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1103486371437723656) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 972862187813290010) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293521))) (node (node (node (lf 73735) (lf 128652189450280) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 8264961099116549947444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 1103500667773452336) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 108857020432426) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 1080980468130512980) (lf 1695879) (lf 1695879)) (node (lf 31339638464533) (lf 9150666024534118629430) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 6789077436038792790028) (lf 135804116066455) (lf 135804116066455)) (lf 991345)) (node (node (lf 10134659209) (lf 8412526031313100505116) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 1008923972731666518) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 6789149498030877360148) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457325)) (node (node (lf 1297089471455674384) (lf 112158642372648) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14295801989) (lf 1103512759985618956) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 1071941381092147226) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 131949851967528) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630345) (lf 1103503964563554326) (lf 1630345) (lf 1630345)) (node (lf 131407546245347) (lf 1071975465952673824) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 614411) (lf 837768496066019380) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 9150548929844295155764) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 1103512763877933126) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 8191327247407931654200) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 123153758814219) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 8412679180088710447180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272279) (lf 891789696731185164) (lf 15101272279) (lf 15101272279)) (lf 3178765)) (node (node (lf 102815008792731) (lf 8486511165991677591580) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 9150639026026098540640) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709958095064) (lf 7453367393773962166294) (lf 123709958095064) (lf 123709958095064)) (lf 3244351))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 8265060173910305767468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 1103483074781839396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906480301) (lf 828752496758816804) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672361) (lf 9150666023434607001652) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330671253) (lf 7010501413119470108680) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 8781623065464292442182) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801122309) (lf 1080992562758418538) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 1053954471447314508) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832787611) (lf 999876089398771724) (lf 14832787611) (lf 14832787611)) (lf 3277079)) (node (node (lf 86322065875085) (lf 1053936877918584872) (lf 86322065875085) (lf 86322065875085)) (node (lf 12752224432) (lf 1080992561886003306) (lf 12752224432) (lf 12752224432)) (node (lf 1876069) (lf 6125057707475405668378) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 102263909990440) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 8855464070661142249516) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097464460) (lf 1103500667102363686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 7969822193439333613606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647215) (lf 1053954472319729740) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 6789068428839538032652) (lf 122610110882003) (lf 122610110882003)) (lf 2007229)) (node (node (lf 47830836371475) (lf 819740897712603164) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 1026937271729553492) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 693635709294297108) (lf 15101305037) (lf 15101305037)) (lf 3227943)) (node (node (lf 4228112407) (lf 954863182198259752) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 134699301863432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007367) (lf 792718202181648410) (lf 15504007367) (lf 15504007367)) (lf 3473749))) (node (node (node (lf 1122439) (lf 136347495235595) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 9150404814656219037748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 1103490772705525816) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 972888576092618794) (lf 16175177905) (lf 16175177905))) (node (node (lf 7600842271574581133446) (lf 1008923973335646294) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 918836587021303866) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 6051225687487578062860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 14563860617) (lf 810733703289798684) (lf 14563860617) (lf 14563860617)) (node (lf 104466222637234) (lf 9150621006130030886998) (lf 104466222637234) (lf 104466222637234)) (node (lf 123710025162959) (lf 6051225692985136201750) (lf 123710025162959) (lf 123710025162959)) (lf 3244337)) (node (node (lf 2885984291) (lf 1117009263874179112) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 134700106858516) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 828752495148040224) (lf 1892581) (lf 1892581)) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 1026919682631049378) (lf 7896017206044386557996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1777801) (lf 134701314785312) (lf 1777801) (lf 1777801)) (node (lf 130857723322570) (lf 6789149506826970382372) (lf 130857723322570) (lf 130857723322570))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8634085131775761973300) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 134705073340496) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 7969903274725300846660) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1080989264223535204) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8486511192379956658252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 1071933684510359564) (lf 15101272277) (lf 15101272277)) (lf 3326221)) (node (node (lf 12550660251) (lf 1008892086894460956) (lf 12550660251) (lf 12550660251)) (node (lf 12819325111) (lf 1117015861346893920) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 8191327228716233981974) (lf 1859683) (lf 1859683)) (lf 3547567))) (node (node (node (lf 1597587) (lf 810733704162213916) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 8412670155297269645356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 134701180911652) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 792724797103882278) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7526974222789667537028) (lf 1026922976333217803) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124826914795126800) (lf 8855274924974350483510) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 792708304429465608) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1071967769371213898) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925139) (lf 128652189614186) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 8265105231896812109908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966939803) (lf 828739302619283468) (lf 14966939803) (lf 14966939803)) (lf 3195163)) (node (node (lf 990895282651873428) (lf 819754091852234792) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4765294659) (lf 1103464381204840456) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 6789149501329412243482) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440973))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 1035922480751755308) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465223) (lf 134703328297002) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796782) (lf 7969849215037097885734) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 1008906380545622070) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 7453151215494289850380) (lf 135804250415303) (lf 135804250415303)) (lf 134156258083004)) (node (node (lf 84023517546408279781031942) (lf 85770363011100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515701) (lf 1053958869493825620) (lf 1515701) (lf 1515701)) (node (lf 14832738461) (lf 7969687075554907602964) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 12819095707) (lf 1080963973643681832) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 1103463281961631756) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 8781532969282489057306) (lf 16040911015) (lf 16040911015)) (lf 3178841))) (node (node (node (lf 1122313) (lf 810742494416699403) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 8486421107193269551156) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 1103512762938409016) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 891809488611885104) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 1080981567642140758) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 8412724206189379584058) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 7010456379322219577356) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 14564139157) (lf 837755301054070812) (lf 14564139157) (lf 14564139157)) (node (lf 104466155454618) (lf 9150666042126304673878) (lf 104466155454618) (lf 104466155454618)) (node (lf 1008928926440472734) (lf 855766396733489174) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391797)) (node (node (lf 15235063971) (lf 1117010363385823272) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511622) (lf 134700107169812) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712081637) (lf 111055640805408) (lf 16712081637) (lf 16712081637)) (lf 3539301)))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049348) (lf 8855247897879028072492) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291179273090748661770) (lf 134703328296992) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 909817289648717860) (lf 15906726117) (lf 15906726117))) (node (node (lf 81000833945388945089052676) (lf 98964502642699) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 8855464075059188760628) (lf 7449600047) (lf 7449600047)) (node (lf 48933972369477) (lf 5460866824533992112136) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 8781623064364780814404) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 125353654730852) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1008918475173527628) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777877) (lf 747674506776330252) (lf 1777877) (lf 1777877)) (lf 3260687)) (node (node (lf 18143888236565) (lf 1035913684658733084) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292319) (lf 1053967665586847844) (lf 12819292319) (lf 12819292319)) (node (lf 6913024035) (lf 792718200034033690) (lf 6913024035) (lf 6913024035)) (lf 3342661))) (node (node (node (lf 872488965) (lf 1080949681804935196) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 9150548925446248644652) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 134701314818086) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574767) (lf 91264834158630) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 139275) (lf 1080966172666970123) (lf 139275) (lf 139275)) (node (lf 11879686289) (lf 918834387998048310) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 8191327221019652587528) (lf 52232775720983) (lf 52232775720983)) (node (lf 1117028512710705334) (lf 1071978764487606352) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14295474325) (lf 131950456062064) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 963886876946251860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060556288154) (lf 972854491232206860) (lf 122060556288154) (lf 122060556288154)) (lf 3522845)) (node (node (lf 1302559) (lf 1008905279020367912) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 882790193923702810) (lf 1892455) (lf 1892455)) (lf 3178833))) (node (node (node (lf 11074183301) (lf 125351036780555) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1116987274044571692) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1103489672657010736) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 909823886718533674) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433739) (lf 1008922871206674443) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 8855473083357955145782) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 8781316788803793485836) (lf 118211661586583) (lf 118211661586583)) (lf 14093884494345342271550)) (node (node (lf 14429905047) (lf 8486276978811053899804) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 8412724221582542372950) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 855765297221861396) (lf 69825364418591) (lf 69825364418591)) (lf 3244331)) (node (node (lf 14966841503) (lf 1008908577555300392) (lf 14966841503) (lf 14966841503)) (node (lf 14295802051) (lf 1103483073171226636) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 8781541976481743814682) (lf 131407143526599) (lf 131407143526599)) (lf 3342681))) (node (node (node (lf 1188972292462395396) (lf 1008900880973791243) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846773498580074636) (lf 7896161325630509187124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396716465226540220432) (lf 1103492972534120516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023669) (lf 1071953475720052784) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 1053965465221333003) (lf 5435957257) (lf 5435957257)) (node (lf 9002857884217955877012) (lf 9150620990736868098106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248956297302) (lf 693631313797922828) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3350935)) (node (node (lf 118759605059732) (lf 7896161312436369653788) (lf 118759605059732) (lf 118759605059732)) (node (lf 12685107357) (lf 8634103170363527299168) (lf 12685107357) (lf 12685107357)) (node (lf 6510338129) (lf 747680004334469142) (lf 6510338129) (lf 6510338129)) (lf 3522869)) (node (node (lf 1351717) (lf 1117015860944044072) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 1103472078725873686) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549855972) (lf 107757508788256) (lf 136355549855972) (lf 136355549855972)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 1080990361923141672) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277897) (lf 1103490770423824406) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545429098538) (lf 1071967769371164704) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 106507) (lf 1116987274916986924) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 8265105214304626065460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 134703462613062) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 882806687403638840) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 1117015860944044043) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 9150539935839179931724) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384981) (lf 76968632778764) (lf 14564384981) (lf 14564384981)) (lf 3260681)) (node (node (lf 32437673631771) (lf 8265105201110486532124) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058205) (lf 9150621011627589025888) (lf 12685058205) (lf 12685058205)) (node (lf 6510288929) (lf 8191183113528157863958) (lf 6510288929) (lf 6510288929)) (lf 3473723))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 9150404810258172526636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 1103473179177041956) (lf 15772262603) (lf 15772262603)) (node (lf 16175177901) (lf 792723699739787300) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479126669) (lf 1053942377691824182) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 8855491096656953032756) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 6125057697579801018376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 999907975236288582) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 126452293746699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 9150621000632472748108) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967087307) (lf 891789696731267084) (lf 14967087307) (lf 14967087307)) (lf 3162391)) (node (node (lf 1279039888305635340) (lf 819749693805658152) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685090993) (lf 1080990362862747750) (lf 12685090993) (lf 12685090993)) (node (lf 15772442819) (lf 972862187813208090) (lf 15772442819) (lf 15772442819)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 98959536488459) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 9150593961442522431532) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472097464516) (lf 1103490771497566246) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110621361574202983892762670) (lf 7305739406784581795878) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647179) (lf 102263910547514) (lf 647179) (lf 647179)) (node (lf 3691421747) (lf 8412679167994082541622) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521802424)) (node (node (lf 117110136348821) (lf 136348771008632) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279136297) (lf 9150593983432754987092) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810637) (lf 675621310113693716) (lf 1810637) (lf 1810637)) (lf 3326241)) (node (node (lf 2080595991) (lf 1116991671687872552) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 1103489669972656136) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 999883785980166170) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673))) (node (node (node (lf 188423) (lf 131950455947304) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 8412535051706494795828) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 1103503966308384816) (lf 13893198023) (lf 13893198023)) (node (lf 7583965233) (lf 972886377069330474) (lf 7583965233) (lf 7583965233))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869924) (lf 1080963974583681078) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9076798002144061571270) (lf 7231799293808627335180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 991329)) (node (node (lf 12416376981) (lf 8486313007608072929308) (lf 12416376981) (lf 12416376981)) (node (lf 1414162721943142426) (lf 9150611998930776129622) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321431) (lf 972858889278406676) (lf 15101321431) (lf 15101321431)) (lf 3506477)) (node (node (lf 1297089471455658000) (lf 963886874261880872) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 15369543813) (lf 134700106776596) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 8191327230915257237530) (lf 135805189808295) (lf 135805189808295)) (lf 3342687)))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 136347898544168) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777861) (lf 1103472078994309146) (lf 1777861) (lf 1777861)) (node (lf 131407411962059) (lf 1071978764487606304) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155211) (lf 1026919677798285323) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 963869284760207412) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 134703731048522) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 8781623061066245931070) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 123154631475296) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 9150548943038434689100) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 909804095509102604) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 10671595675) (lf 8634085118581622439964) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672799) (lf 1053965466563592288) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101313244) (lf 882787995705966614) (lf 15101313244) (lf 15101313244)) (lf 3277119))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 9150503889449974857772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1103486373316771876) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 7969822192339821985828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 100064887291958) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695639569) (lf 1080962875072053300) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 747672307753074696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 8781650087062056714310) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 1117021358502264843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 9150666036628746534988) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832722075) (lf 7010591487311040937996) (lf 14832722075) (lf 14832722075)) (lf 3293463)) (node (node (lf 103914386137229) (lf 1080958476085461032) (lf 103914386137229) (lf 103914386137229)) (node (lf 12752191664) (lf 1117021358905032810) (lf 12752191664) (lf 12752191664)) (node (lf 195719848542276) (lf 738675004102967322) (lf 195719848542276) (lf 195719848542276)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 112159246352424) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 9150611975841031946284) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970472097415308) (lf 1103503965637296166) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 131407411994831) (lf 8191183122324250886182) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 1080976068271767563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 8634085132875273601078) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748167) (lf 7010429357724455305228) (lf 119311441748167) (lf 119311441748167)) (lf 1941725)) (node (node (lf 10256632915856606773254) (lf 1008892084880736284) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515703) (lf 8855473099850629562452) (lf 1515703) (lf 1515703)) (node (lf 15101304989) (lf 6789095454835348815892) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 6375596055) (lf 963870381587218472) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1103500665089097736) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 7969786158045244817434) (lf 15504007335) (lf 15504007335)) (lf 3490133))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 819754096684089396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 134702523088952) (lf 16040714439) (lf 16040714439)) (node (lf 132507124990128) (lf 999910174259494954) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187857) (lf 1008923973604081750) (lf 1187857) (lf 1187857)) (node (lf 1387139475112755220) (lf 9150539925943575281722) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061472918) (lf 6125012663782550487052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 14564139159) (lf 8855256896282189807644) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221082) (lf 1035945570495938646) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025162911) (lf 6125012669280108625942) (lf 123710025162911) (lf 123710025162911)) (lf 3309873)) (node (node (lf 2886000675) (lf 116556688949288) (lf 2886000675) (lf 2886000675)) (node (lf 12027664488512300269574) (lf 1103478675661520916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081639) (lf 91262283989024) (lf 16712081639) (lf 16712081639)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 8264952087519248678956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760544960648) (lf 16442015776) (lf 118760544960648) (lf 118760544960648)) (node (lf 129758144512202) (lf 7010510435711887654948) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 42333143965709) (lf 1080962875944468532) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 134706147213392) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 972885277557784644) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 1117018059967332363) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 8634085144969901506636) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930389) (lf 738667307521572876) (lf 136904298930389) (lf 136904298930389)) (lf 3162383)) (node (node (lf 12550627475) (lf 9150611967044938924060) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 8855473108646722584676) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 738675003700281370) (lf 6913040483) (lf 6913040483)) (lf 3178821))) (node (node (node (lf 1597603) (lf 819740903416971292) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 9150539918246993887276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1103500666968145956) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574823) (lf 828753594659717158) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046280383705464964) (lf 1026922978950807610) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 8265060179407863906358) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834291348) (lf 855758700152176648) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 8781623067663315697738) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1117024658043895920) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8412679184486756958292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161633435) (lf 7231979437793722482700) (lf 14161633435) (lf 14161633435)) (lf 3277083)) (node (node (lf 990895282651873420) (lf 918833285130780712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033730115) (lf 1103466580228128776) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 7305658335394219212826) (lf 195719848296484) (lf 195719848296484)) (lf 3457357))) (node (node (node (lf 10000375941) (lf 123154362794024) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 9150638997438796218412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 134704670638122) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 8781505954281794551846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433745) (lf 112158642372619) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 8486529194683838267446) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 666609716033650700) (lf 119311441649815) (lf 119311441649815)) (lf 8523735135)) (node (node (lf 12282159251) (lf 6641602571436743295004) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 9150666041026793046100) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 738671705165398036) (lf 1826911) (lf 1826911)) (lf 3522857)) (node (node (lf 14966579355) (lf 1116992771199516712) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 1103472078054785036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 7453376403172240179226) (lf 16577781959) (lf 16577781959)) (lf 3211609))) (node (node (node (lf 9740061023700435124228) (lf 837764092583575563) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 8855355988668131672116) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1103489673596534846) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7969885249331675054128) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 117656804900950) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 8855446063959214129210) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769431) (lf 7231817308207136849932) (lf 66526963769431) (lf 66526963769431)) (lf 3285391)) (node (node (lf 14564139145) (lf 8265060165114212745244) (lf 14564139145) (lf 14564139145)) (node (lf 1548475) (lf 1080981566769725526) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 999881586956828694) (lf 1843297) (lf 1843297)) (lf 3424565)) (node (node (lf 12013854883) (lf 117656200593448) (lf 12013854883) (lf 12013854883)) (node (lf 14430036163) (lf 1103500665894404116) (lf 14430036163) (lf 14430036163)) (node (lf 1974501) (lf 891809487940616224) (lf 1974501) (lf 1974501)) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 134703462531104) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726093) (lf 90165322530852) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9150611980239078457396) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 630578717441228808) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 909835981749305414) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1080990361923141643) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 8486529206778466173004) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 6789149493632830849036) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 18143888236557) (lf 9150638988642703196188) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 9150666049822886068324) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 828746997589868570) (lf 15772459235) (lf 15772459235)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 1116978477548142603) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 8412724198492798189612) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 1103478676869480486) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 1071947978161602598) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 1080966174479351866) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 8265096208204882935862) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 8781650096957661364312) (lf 2039929) (lf 2039929))) (node (node (lf 12147925125) (lf 131949851967499) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 8412724220483030745172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960373571738) (lf 999876089399083020) (lf 120960373571738) (lf 120960373571738)) (lf 3178785)) (node (node (lf 2214846491) (lf 1026919677798285352) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 134699301552136) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 891797393312661530) (lf 56631493189671) (lf 56631493189671)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 125353654517800) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 7527091336166825705524) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103490772168654896) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 101160438923306) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 1008922874092453972) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 9150620988537844842550) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 5682272791614206427148) (lf 135804653068487) (lf 135804653068487)) (lf 1040505)) (node (node (lf 100615985488019) (lf 9150359765465805717532) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576115755) (lf 8486511197877514797142) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913288357932668993614) (lf 882786895388737556) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3309867)) (node (node (lf 1297054836638056464) (lf 1116994970222805032) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15369543875) (lf 1103489670241091596) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 909811792493494298) (lf 127008828350631) (lf 127008828350631)) (lf 3162463))) (node (node (node (lf 1188972292932182022) (lf 1026915279751708683) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1062952877965025444) (lf 8265096207105371308084) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 101553901350691461298487312) (lf 134703328395332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007267) (lf 8191327243009885143088) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1053965467436007520) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424645268) (lf 9150639005135377612858) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549304248956297300) (lf 7969687071156861091852) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3547567)) (node (node (lf 972878684649324680) (lf 8265096193911231774748) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1548469) (lf 8855464099248444571744) (lf 1548469) (lf 1548469)) (node (lf 53332689952801) (lf 6789149499130388987926) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 55528894275619) (lf 123153758814248) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023109831) (lf 1103473178237517846) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1071964470836232224) (lf 1925227) (lf 1925227)) (lf 3539303))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 126452293746728) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777863) (lf 134700241387542) (lf 1777863) (lf 1777863)) (node (lf 1630363545428901930) (lf 122052099571744) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 221195) (lf 94566456066059) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8412679166894570913844) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1103500669249847366) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8191246182614638837816) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1117015862219309152) (lf 11879456905) (lf 11879456905)) (node (lf 31339772698647) (lf 954875279644983372) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 855760899175350284) (lf 15101272279) (lf 15101272279)) (lf 3293449)) (node (node (lf 10404098780955983101962) (lf 9150548916650155622428) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12684992669) (lf 1035951068054077536) (lf 12684992669) (lf 12684992669)) (node (lf 6510223393) (lf 8781478923887937257494) (lf 6510223393) (lf 6510223393)) (lf 3506491))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 819749698637578284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 134701180600356) (lf 15772278987) (lf 15772278987)) (node (lf 15906676941) (lf 7010591500505180471332) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 1080963975456096310) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 9150639001836842729524) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522401300) (lf 6493992579054663139336) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523800631) (lf 1071965570347958342) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 126453166358630) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1035940072937799756) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967087259) (lf 909804095509184524) (lf 14967087259) (lf 14967087259)) (lf 3211543)) (node (node (lf 1279038238836817932) (lf 954857684640038952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466222612656) (lf 1117019159881777254) (lf 104466222612656) (lf 104466222612656)) (node (lf 15772442787) (lf 999883785980084250) (lf 15772442787) (lf 15772442787)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 98965375057960) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 1008900882987483180) (lf 31339370061861) (lf 31339370061861)) (node (lf 990904631520952460) (lf 1103492970520854566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090855) (lf 7453313359374526644262) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 385055) (lf 1026932871938015243) (lf 385055) (lf 385055)) (node (lf 3959857203) (lf 8486466144289054965814) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 666609713483513868) (lf 65426780905495) (lf 65426780905495)) (lf 2007277)) (node (node (lf 7822230220957683957892) (lf 774704900767809564) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279119913) (lf 1008922873220038740) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810589) (lf 6051225691885624573972) (lf 1810589) (lf 1810589)) (lf 3162407)) (node (node (lf 4228112411) (lf 98964502642728) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1103490769484300296) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 1071941381091835930) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391829))) (node (node (node (lf 319495) (lf 131948911853579) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 8633895980591412068404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 1103512762401538096) (lf 14966972619) (lf 14966972619)) (node (lf 16175194349) (lf 1071965570347876394) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695903) (lf 1117009265149542484) (lf 1695903) (lf 1695903)) (node (lf 1387139475112869908) (lf 1116992771602710582) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8191327264458147414166) (lf 7453160222693544607756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 925793)) (node (node (lf 14563860629) (lf 8855247889082935050268) (lf 14563860629) (lf 14563860629)) (node (lf 11584834533905444192282) (lf 1026938371241181270) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101321423) (lf 909808493958610964) (lf 15101321423) (lf 15101321423)) (lf 3522861)) (node (node (lf 1335331) (lf 1008922871206674472) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1103472078591655956) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 8781623041275036631066) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 6715425585324827770924) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564237449) (lf 1103489671180615706) (lf 14564237449) (lf 14564237449)) (node (lf 1071986469458690250) (lf 747687700915863588) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269899) (lf 1026919680415924276) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8412724202890844700724) (lf 7449485359) (lf 7449485359)) (node (lf 1761491) (lf 1103500669518282826) (lf 1761491) (lf 1761491)) (node (lf 1108019663920054450) (lf 891820483728162884) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812111379) (lf 1053967664244621323) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 963882478899740748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777879) (lf 76971182915596) (lf 1777879) (lf 1777879)) (lf 3244301)) (node (node (lf 10537361555) (lf 8855446047466539712540) (lf 10537361555) (lf 10537361555)) (node (lf 11732412989545260630046) (lf 9150666047623862812768) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101313240) (lf 909809593470238742) (lf 15101313240) (lf 15101313240)) (lf 3309887))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 127005875298467) (lf 918828890439909420) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1103489671851704356) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 8191183121224739258404) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 918836587893719098) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 1116991672091082804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 6494001586253917896712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 972888576092667978) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 1117021359777448042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322647) (lf 1080976069211586636) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005387) (lf 7231952416195958210572) (lf 14967005387) (lf 14967005387)) (lf 3326231)) (node (node (lf 846763051944411276) (lf 1116987273641295912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12617973936) (lf 1117024657439916144) (lf 12617973936) (lf 12617973936)) (node (lf 195719848542244) (lf 6493992588950267789338) (lf 195719848542244) (lf 195719848542244)) (lf 3342667))) (node (node (node (lf 10000343173) (lf 112155286634507) (lf 10000343173) (lf 10000343173)) (node (lf 10920724719606218145828) (lf 1026915281496997932) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 1103512761730449446) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 8781478932684030279718) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 1080976070084001868) (lf 1187979) (lf 1187979)) (node (lf 12282405043) (lf 8855446061760190873654) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 7231790286609372577804) (lf 122610110881991) (lf 122610110881991)) (lf 1941693)) (node (node (lf 10256777031044682629126) (lf 1026906483658653724) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 1035944470984310868) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 7010456383720266088468) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 6375858207) (lf 1008906378532012072) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1103503963624030216) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 7305793443383040573466) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 1368199) (lf 8456044555) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 837768495193604148) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1103500668310323256) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 118753162035242) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 954865384040333370) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 693631311247785996) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 12416360585) (lf 9150404801462079504412) (lf 12416360585) (lf 12416360585)) (node (lf 104466222637210) (lf 9150639020528540401750) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038159) (lf 7010456384819777716246) (lf 14967038159) (lf 14967038159)) (lf 3326257)) (node (node (lf 11208532131) (lf 1008923970718318632) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 1103489670777962516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974503) (lf 828753594659684384) (lf 1974503) (lf 1974503)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 1026919682161262724) (lf 8412526040109193527340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 134701985955872) (lf 1663051) (lf 1663051)) (node (lf 130857656139978) (lf 792723697592254500) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 42334217805837) (lf 1116991671687872523) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 9150593965840568942644) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 1103503968992739416) (lf 1728659) (lf 1728659)) (node (lf 2007221) (lf 999906875724660804) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 8855446073854818779212) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 6789140486433576091660) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 6862900449933387776138) (lf 1026906485403975708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 1035953267077333092) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 747682203089240090) (lf 7181475939) (lf 7181475939)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 837755301926486044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 954857687458938924) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104516) (lf 1103503965503078436) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856897103) (lf 855775192826593318) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7527046286980976582794) (lf 1035930178205564986) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 8412634131997808754742) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 909801896485928968) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 999917870841004112) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 1117024657037197323) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 8855401042256591503444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122060556353738) (lf 891789697402585100) (lf 122060556353738) (lf 122060556353738)) (lf 3473693)) (node (node (lf 8117414155484147122316) (lf 954862082686615592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 134699301470216) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 792718200034115610) (lf 15369543845) (lf 15369543845)) (lf 3490125))) (node (node (node (lf 11074117765) (lf 123154631229480) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1053936879261270060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1103483075587145776) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913600174) (lf 8191327237512327004198) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695889) (lf 963886874261880839) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 9150611981338590085174) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 7969660049559096819724) (lf 122609976631495) (lf 122609976631495)) (lf 8523604031)) (node (node (lf 12282224791) (lf 8264916049926136627228) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 1080980467258097748) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 747678904554356756) (lf 69825498701911) (lf 69825498701911)) (lf 3162411)) (node (node (lf 12819095703) (lf 100064014286888) (lf 12819095703) (lf 12819095703)) (node (lf 11953940565911115702276) (lf 134699569987596) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16577781927) (lf 891797393983979546) (lf 16577781927) (lf 16577781927)) (lf 3227993))) (node (node (node (lf 1188959098322862084) (lf 837764098019508268) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 9150503893848021368884) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418129) (lf 1103500668712976446) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 8191246178216592326704) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 117657073336406) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759972) (lf 9150593969139103825978) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769429) (lf 7305604284502109274124) (lf 66526963769429) (lf 66526963769429)) (lf 3318163)) (node (node (lf 101165137297544) (lf 9150503880653881835548) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685107381) (lf 1117010363788755030) (lf 12685107381) (lf 12685107381)) (node (lf 53332690018385) (lf 1071939182068498454) (lf 53332690018385) (lf 53332690018385)) (lf 3473717)) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 14430101703) (lf 1103503964429336596) (lf 14430101703) (lf 14430101703)) (node (lf 2040037) (lf 1071953475719790624) (lf 2040037) (lf 2040037)) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 810742499382820908) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893214411) (lf 16442327072) (lf 13893214411) (lf 13893214411)) (node (lf 15906726061) (lf 999889283538305060) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 954863185889493046) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243183) (lf 1026919679543509044) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 675614713715015688) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 8191264204709729747014) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 1080990363735162982) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 9150611993433217990732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 7231871351402665394188) (lf 1843417) (lf 1843417)) (lf 3326223)) (node (node (lf 15944730714125) (lf 1053928083168247836) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 1080989263351119972) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772475619) (lf 855768595756744730) (lf 15772475619) (lf 15772475619)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8486511174787770613804) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 1103483074916057126) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324271) (lf 6789194543922755797030) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647185) (lf 1116994970222805003) (lf 647185) (lf 647185)) (node (lf 16174686353) (lf 8855392018564662329398) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (lf 1693419988264353848)) (node (node (lf 14295408773) (lf 131950724497520) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 8486511196778003169364) (lf 1515577) (lf 1515577)) (node (lf 122059885199514) (lf 1071933684510752780) (lf 122059885199514) (lf 122059885199514)) (lf 3211553)) (node (node (lf 2214846487) (lf 1035926877187244072) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1103478674856214536) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 909811792090578970) (lf 61029808136231) (lf 61029808136231)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 126452897726504) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 7822239241346715402292) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1103492971191943216) (lf 6375989319) (lf 6375989319)) (node (lf 7584211025) (lf 1071961172301299754) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302663) (lf 1053958868151468043) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1035927978309894198) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 675616912067182604) (lf 122609976533143) (lf 122609976533143)) (lf 1040497)) (node (node (lf 118209782145171) (lf 774704906270769180) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 8855446079352376918102) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 972858889278324756) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375405)) (node (node (lf 10625756950164884652048) (lf 1008918473160097832) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295867589) (lf 134699570298892) (lf 14295867589) (lf 14295867589)) (node (lf 135805726941383) (lf 972862187813601306) (lf 135805726941383) (lf 135805726941383)) (lf 3244383))) (node (node (node (lf 1122437) (lf 1053936877918584843) (lf 1122437) (lf 1122437)) (node (lf 1062946280693858444) (lf 8855392017465150701620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 1103500669115629636) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007251) (lf 8781623053369664536624) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 1080987064931844192) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 1080966173606936634) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 8781343810401557757964) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 118759605059720) (lf 8412670146501176623132) (lf 118759605059720) (lf 118759605059720)) (node (lf 1548461) (lf 9150612004428334268512) (lf 1548461) (lf 1548461)) (node (lf 6510338081) (lf 7010510428015306260502) (lf 6510338081) (lf 6510338081)) (lf 3408183)) (node (node (lf 29140078370853) (lf 1053967664244621352) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489704943750) (lf 1103478675795738646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 108857020432416) (lf 61030076604459) (lf 61030076604459)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p29922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62374c6e900313f8607b80631fc13f8e1af81c705260e3a78ac0671e293cce08880651e653df60378f7c9e031ac47804eeb86ee3baa05cc08d017102d604680b485f71a5c17d423180de08c2215c091085508e60378238846b01bc11a423380de08ca11bc06f046d12be34a84ae82c301b40b040b3811a02ca058c08d016102de04680b68b731a4c2dc44b58d2a12d2258c695096112b634a84ac89671a5425942f98d2e0be217ec69705f90bde34b82f68d8b1a443624197811e065a766c6971d9909de13b86d29fc33e2c03a407d8b0601f27efc5a5006d3f7630e86d29fb71ddc3b1c8150ec50e4615a86df072106c61bf827c835f06c436881ae9fb305a41d64fd7851a03f41574fd58c5611127e9c6e703c50ffe03883fe8f1f1f8c3c7474f860e1d3a3d7c7910f5d1cc64138730829b04340a64fd18b06078a7e7c66905813f3655c8fcb8dba2aea7e4c1ef04293f1e1fc84ea8eb31d6412c471b88d6179a066c71b01993f1628f85909eaf10c407a8f569e773cec04e4fc38cc611ea7e0c0eb020a06e27dfc79d0dfd1bee031808b0df63d227dec51f0b113eee2e18fb990321fda7c1cf8303c53ede1db8f9e9e7b3cf40664f1585223c527dac57d03c51eae3cf871590521eaa03cc063019a1c5441386ff00f2001c10d4f3f80c63ed23d0c0cd1e7e053a38cc0cd0e2a1c64413881d0dfe1e847dac07700120fb27d9c32b073d3ec628385909f5f04147d6c06f053a03aa03ec07d1eca078a7d5c57508fd3ea6184874e9f4f00ec04e4f4988a2018c7a44fa580c60fba7d1c0cd0e2a209c3dd847a8e3f1c7c0664fa180c6053a7cfc5ff08393e362be8f8c9f3b3d8c3df4f9b8df60fca381c703103a1dac15a482b8e2a033210dc21b044d206641588190cf13e66031807c9f2f018c11f803f00e93e567b1876a9f273c4c03e4f9182e61642790c57d08fd1d3e0318f470fc61d3c1128013000e3c827a3c0630e0e1cb47a34f3d9e7a08aa3c6c80f0f193cae00c80cd1e561bb23aec7e30eb93e3e371847e8f3320743cc47a78f221e9a77dcefb1edd3cee79d80cc8e2f1c5c0664ec5819a3b1423c4f8d819a11fc762cec50e293e2e7b281dc9e6b07bc79a4f898dba2e7a7c3cf630e1d09561af82549e1301bc7844f85811209523b9c82b0ee53e0e39487409f031f143c887129eb7023408282711eb53dfe55386dd15511bde37b87c49efb0a741184f7b849e3de63bb8753902a1d4a7bbcf6d1759078679281e09eeb05941d44f09853a3c221b1c2c703fe0d8a38ec71d01991f1e41587c69ee70b1c1734f718dc62eaa7b7c2c705c93db63728b8c8e8f040c3a34f6b869a0e7a7b4c2c706c53d9e1a982108eb3033479587588eaf209c3ab474b903a1d2a7b2c7411ec720743814f6180ca033479f815286c70b9477683628f0720b43c14f5f81ce0e7a3b9c77305c91c36414870c9ebb1da41584f198b5e19e478c87e89eb7015c0584f5990521d6279ecf3d0e953d2e0338f4a9eaf06f40ce80cd01363cee38a88270e151d1e046804d01611bee3d386f7819a1bec38f46eb8e8e1d3c37586f70dfe1e9479d4f558e32033279dcf3b00f13d4e1d98f51819a0fbc38c8f4f903a1e827a6c74f0fc61e927a5c1ed044d3d261db83ee8deb019437a4f4780ea00140a64f4582221bd27a1c06502993d0679f80cc8deb1bd40664729903a1ca279fc7291e7b207438c46f58dea1c6a159c2b30edb1bdc3b64f3b80120fba50cc63d14311c9641387249e73019401f80f71e6f01d4789c0cd1e261bfa79ac2a300de0c641184735901e1cd24ffc20713fd1cae3ce873c8deb1bd4395814c9e3b3c743a34f33838a0532798c8270e8d3cbe1a683ae8e6720a439946ef8e1a1bbc39f81dc8f3b209c3ce4f2d819a1ccc795c8290e2d3ca639e81de9e4f0774792c0cd1e261cf2791c39f053e0eba3a6c72b101e1d32790c14d00ea3c7e3928f1d904e1bfa78dc73f0e4320a43904f19905a205a78bc6f70e9d2006415880084371d3c06686f70e39084e109802104353c560f682248ed303343b48f13904e1c52788c9af0dba26c2787c5f505813c3606980d5073d3c2e03782a31e1307bc1184f0780de0a8c0f782329e0b1b742fa86e314b13c0e35c834d02b60b6419b47818d2a0f7c2a784ac8dfb1bf43c04eed9dda1e0a780c6950a061b1277fc1f503ee1a3a77ec15b06713bee40f8ef990561dca77bc697059e0be277ac6b30d220d3c3624ef39d9200da778c37b02723bc23bec82d0ef93bc634882d106ae0be2777c695090e14142a8813b095d3bb641687709dd71a54168814105f13ba616282210619206e40d86788f9320843e44ee780b60852361c6c30b213b9629085908fa320b43e8477590421dd2771c35907513b8615f82b901d53b7e33386d29d8319f47604edd87021b4a76dc48309413b660f883709daf137c26b81248f13209c3c44ed586fe1b4a769c009000a000422984bd07da053c768c7a31d9f203c39545d58b9617543474ecd86ee0b4417b4ecb81ba038c01b4ec983e207cc3474ec788de03aa3eec8270fb93b1641387ba841304cc104803689db0a8432c44e789da1a14273420f841e082c01b44cb89b2132c0bd4ec38cfe3b061c08ebf8aa61b4a3f5c82b0fd52cde2a586d2891b12345a184f316bd123627a84f7166d122e245848d006d) (ReplayFast.packedGroup 6 0x23c87a81b50a9a43b287ac88b070220da0d7c88b106e023404781aea1e71ac436250f1811a023c0b381ae9117036406d839f111543be36883aea1d31b8c45e488ba1d2222c875c37d0751222e87480d90056058487188c1113a212c1a290eb111543b637288b09117222c425801d005a0ea41bf8877042207fc6f550eb9096023400e802d011e0ea41be837f111621dc10881ff1a2e06746d850e99a9e0d644604d4f8dba2312679cd4f034233ca873c19b033a3332872c19f1a21438e35885110d89438678f8f42a1bf0a7486c50dd80b202d21b0c78306c1436e04482890e3943660f78232877b0ef424385eb07d1435e2df83f2924b10ac2a28924a1ab022c22d87e69c4b03e407d8e24a1a715dc2b1504180da4102868c5970b65433e218842f199d43366fc83eca08301c4273431388a641041f9430b861619c418950cb807610c404d50c98bfe106a863c7350e22026a7d2c0491f49431630e8610a18704340888cbe8f4301943d050c180be00da85fc5a10d6e1a3a85ec0d701aa195a85dc2bb06fe18ac0538280a1730a240f5825d04ad42de33182b4a16b074408d81609e8306fc7a08150a1670b3c1c282f8a16309d4857c1050169397e12986331cbd42b61c982d706d542ae2a980af037142a61d781d7214f0a7c1cf50a588de13b2851c5490b21360672583051b0142862ca85aea13f120c27884a2a13b1f943f44f198b2a3c6284dc357213304e417c509782820d4c17c50518a9212b2492c48f0a71248608a8196923b414449089250dbe17e448e478189121e0284ac4890959424e30c86d2a12316b4847c7ed100542363bd82e4a1171a2c2dc50898aca1622843c7b5087542162a18489095d420e1688370a1031f1c3f585ad0ce6128283fc489096541f61a982fca0f71ae419b507987c241de24384b0a0eb121c257507386fa1b4a838c37d05f141be3fa875ea0db1ae40ad8336a0d713bc2c450698c66181a833c545084a14da832c547032214e2831c3790da5418628b8588a0bf1ce482ec129034d416e3b3826aa0b30af41d55057857a19b282ac2c706c9414e045808520a5413e0458089209d414e23a8438a0a31b74492504f8b2e1822826c0670f4a3d3c78b8f55001e089a825c01f042141262a2853c9f733ee42e2504780b202ca822c70d0f3d410e1f790419f7e01d281fc28d071d40f634b8693042d40ee2cf860ea0730a3438e878f071d209e0798433008e209a81bc54d037140d602083ef1bf33efc03b4d0d9a1a10d46fc5033809a02ca818c1d10236065a7d0c0d701aa3e842cf86569feb147c2c7409981323fd40ef502f82420b440cb502d83960c247a1502b8b6e0fa42068543095d40a624785410aca14da813c16109a20602812c213070a084c10a82d305f13fc607a8047086a02727efc61b1fe13ac60cb81230a6d3a7e01f80748bbf169c7ef45db8bb6115422f8e9c8bb73ac42298e9e8b53176c2ef868e878b16a434743c3878a0f0c347475981120a4c1af8758a0473c741134f9783d23e5c78e8224a0430b3c17b501f87020ea280ec4550fcd406e03681d701d540661d286d2a02f00ec21a80771f0e026a80ac61d0c29404e26f8572a0231c947944fcf85423f3a807c41302f540362ca85b2a0170e5c075500983b63b1a803c6590cae40162cf8614a00714042438780a003160c23c4fff87660fb27fec64901d53fee30f82829ff3044c0b04ff783be026c7fac70d0e7d3fce2378fa09d8f0a9c7634ff18b3a18527f7c6190c293fb621a809a9e9b120c7a64feb806a085a7f4c58303bd3f9e2e883fe85df0bbc10b474d829e1d3411646f39d9e1bca7f2cec904293ede34886d29f4f13140a94fa5893e04ba7d0c2a70cb13e7e17f835b073d3e2e25b85bb07fd3d3633c87709e7b0ecc1f7427f8c3e09f213dc27f0d9e09ea79dc7bb08f13ce67c580769e433d8c7cc482d8c3e0a02221c7070eda0aba1dfc3bf077a1a3a13cc05704f2110c05a427784f209da415c0751e3e3cca19dcf6300e90cce1998687067520a67a683ee80fb018c03e4827810a3cea10dc067043520860338f3c8df7116437d46eb80d21baa40ec1bf1e71082609e820884ab022412a481b81f611e240bc4551e4120560458f9e9027022c7db414d837e0532408c1bf1f41203e2298fa4901702147d3407580c601d203dc06300f501de0318076844b019c112409d810a027212bc08904ad061e04381868313021c0c443f180d20fc21f7c06907dd026604280988837022c20d43ed80d20fb21f9c06907e508a60338228845b019c116422780ce089a115c0670455054e0328152829f01940a7415180ca054220cc08b0831026e042809a84b3022412c441d81161072402c82110351fe641087f88fdb20843f646f1903a1bc23ebc81d0fad1c8e40e87228fcf209c41546e9904e1ba23d4c82710151e4e41387a88ef71e4c3bd47678f261d9a3aac7930ea91cee3c9873a8f9b1f9c3e647b78fce1eda39cc7e70e711ffe40a88048ff720543fd47b5902a1ed23f7c8150fdd19e641686788feb20b43ff47e5905a1fd23c8c79110251f8e3c887e48fb71e443ed47c58f221f123cdc7910f351f863f188108fb3203c3f04797901e1f623a1c80f0e851bb641486ec8df320a43cb4679902e19e200cc6f900311bce37980188de31bc400c46ed8dda)) (q (ReplayFast.packedGroup 6 0xe7c420889d11d2020c66e85110be222dc45887d10dce22f23e8c877003a00b42f988b5042a212c10182211c260c1470a451181063374420889d035e037406d80d90a221b143578885116e0e7c46288b90cb618f444f451191161442264c7d10991144628e8841106e22740418cdd035e036c06c802b003a14440a3837d19bd1446046808f1076144244fcd891b0e0c0c6c1484191da23a4420488581ba036c04886830d5e227a420c8ed1062228c420808301ba036c06c8885107e239c444854b127232cc1cf89450cae32b449748e78122234c04b8cab04a624bc7ef891711a6036c06c808d005e007468388e707d20e7c4a283cf071634d2655c1af01b603640468d2119c20c141cf8d2299470df417b48ed90823dd404190e311d9327e10185b491db328c47686e111ed1446047808d193e14446a683071956350a672ccf319d210bc6724cf3886210cc6c64cf185221f9a66fc39f0751337606d802d0461328e04184b7194632d629186c49947037406c8091011e1a142b9853e9147328c45186e11159328e42088ab11d3020c048808f0a8214f434285210d8922262a588e89083341c4448e0f1946210404180db01b20244015801d011e14f41cf868907521b3c1be8615028e352a659c091011a18742254cad8716397a651c6e50a82356a64fccf119ba0c1c6764c9d879e34ba48dc7cd094123f631086d2913f185430b86190cb10d8e28784e881070d641b18083113e222636e888891d3188c87f489f8dc620d4474488f8a2612b242ec5af108f1fbc3bb483b913e066c0cf8cde906b0dfc04682bd21e120ce16282e681070d641b180831a9d20c61c090f4874b1ad47e342118c861f8438e42019aaa0674661408386b20d8c0d78e0f04220e9404188311b5e3412041c02d04b600747b38083011e36b410085f5107508060478dad01b600b411883a3108d020e06d802d0462096c0678091011a020c10081ff111e20cc41a8d7b195a38e468d8065049238cc7e783a31c7a38dc6f68e3b08ba0a6c7ab4835811a08fc42e8c9f193a0e8c65a8ca30612067441a483382de0d4c6828832911f096c06d80cf011a023c67782611e1e36da1d2c25b005a007410a8211035e0d641b18e0f01b6036444783a50dba0e7c48d82031c310e9612d802d003a08541c483a501b600b4118808f108e36b2447c6dd10e1084610886cd06b20d8c12d80cf0122094c47e888f1f9e184a655c1a11ad123f610886d101b603646ac488f8a8223f242ec23f047632ca108c211074120ee70b902910620aac41d48479a8a40a441a43a586a6211a1d0c0dd01b202440478f870ae614ea108c1af06b20d8c70780db005a08c412d801d1ed20df41d083a50422217441a8831106632ac0ba859090bb096c00e802d1ed20df410883a507420d641b18e0f012236bc6828cf31a960d7c7ef8d6b108f211c0ff820710b9211e4238203111d43fe048808d089543f610190fb8b2e16ba7b4c35906c6383c6d78f691082352e68282531a953da67b4825b01b603640678619058235661cf83aa9a97036c06c839f114a33ca682cd4b1a0a06740cf8d589a0b352c0468cc703363412814c08d1a2a06746f44f698122023c369867f0a7936be6838dae9c1f0e0487a8d798dca356e36e890c995707fc6b58d4506be385465582431c45351670c8d790612383a683c091011e150c6ad489f9a8632f40ce8d4486c70d8c2a08f7486c723040d78363113e20fc45580db01b20244046808f0a7a12246d7839f128a0e2c6834daf805600741a98146913f227c2a68f749b57128c1738d998ef61f3a6b5c08d011e33ac6d6825f1b5d356e244853c913f0e04046808f03690d8e6ad889f067e21b41a983631131356e44f88ab01b600b40478d5b046221b46b581ff06a622626adc25b003a00b47b3489f915622146ad889e9ad736ac1848d6a913f0dfc19f808d06a621b444c8f6903f608141418629122d06be06d80d91116227c0d7839f005603640b08d9921c600ac06c8161012240a47bac9070dc225126ccc3591b3220fa2e4c5c90d1d36660b28cf28a2302340478d971a92068467641af913e06bc01580d902c23dd42888d989eeb06bc06c802b02c2227c7ba50f7a07a0a0a878c62505013dd66948d999156356e1c589449a530d64879489f9ab63dd4694889f1b3136763f785ac9b330e2406d80cf0582366244fcd29035e222c6ad8f7521ee0e2436680911b3a366444f90f1071622246a58253114a19a4309489f81b200ac0b08091011e227a87cc2032141366636883aa9a9702340478cef1b3206846a54d299ab643e4499c6e311d31b7449f48a5914a0e2c499489f913e34a424784d10a7d227e04890290a86227c1c5890d09ee23a287bd0f710693dd64458f75108143e636886cd011a439e15e82809eeb356c06c80db073e33cc6cec6d11ee935961a983a891fb1b9447e4d5b81b200ac7c381609a5302341af8d29033e3592679c08d19e6341e8738d5b033e341a679c08d011e33ca420c6dd108133ce6798d9e9a9b02340478d9d19e206846a650738d2e41ca87bc38b10813e1e048808f091e14f2405c03b00ee3e1c405489f913e13dc45150f5811a023c2a681b4a1e31b74456488b870202340478547036906be01580d902c2222c41b90f1035e059487a90f3118143d64458837011a) (ReplayFast.packedGroup 6 0x189c46488cd10f2213c83488d4909f021404488090ece09a4155884e912322440428089118e18ac311861d10fa2444487889304d20aac42d4893811602243af87f520d22462448c085011222444498e8b0c46187449488811d7f413c103905b10113a2e44980850112233443c8619040e2324135906f209d224e312862b1199224674588910c3e224a745c0850112081c135875f0fea413c75f8595123a1b8c2f88e8a9d7f0224042820704d61d84754c7ed0b5d3a2e496861d11a1224643c861d11213a1e10285ae912718ac464904f0b2e200c3f685af040a213a448c87f209e165c40187ed0b5e08144214845908a3a1c44946658cca10e2446c08b0112198430348738a0212b2422c62510e6188444686191122413c40187ed0b2e16bc10188449d0f1b7c44d4e8190121d9c1344e5f8a1e139a72bc37706d5395614e82369ca700c400f82168e331c6400180112199394618a82349c7b07bc11a422990ca08a271dc0f9127d38e634683389c6f1bfc03b4e339e3e01da1f8c3b307e138c67fc81809c4309747eb493f90ca24fa473c1ed11cd385602d81469b4b0f3c8684cfd99fa43946d24e0f8d521a7c3528ba69bdb01ac0818ec69b6b040c8194daf891214e26a6c1d5124133762d1803692c70ed4217841892b30e7c1ba837092ab174c11b494f870633724a3c947129e25541028958929f07fc1018962928f251c4a782071291194e2a683871a990f26048806d06620ca477f868f079200da328c65101d2194a6d5c6830cfa1a2477f8d93853a08ca6c8c059016136360438111038a3caa497c5bf125d038e2a981b881c3038c07086670cad250637186df128136260df80fd0f41361e7c2875d21b533f60d0819b19f93616036817c9b0707346c0c4c5029d35fe2a2844a8def0684078809a88fb1bdc23e47cf8f9e1dec1764d7b8e5e1f8c2b14d6d83da086a6b5c2ed1ab7211c2da4d5985223d2a6a7c23f1f2d353631286d29a9706fc0f14d458dba24226a1c74303c534d63d18f4f1d9e3d54006814e9a5b1a2434184ea9a530a5c7d44cbb8dc2250247ac62b1da923be1db841891d7081c2da48a18c4618642154865802e001c821485f808201dc1ea86f90e010d5e291835690b30dfc42ac2bd075d214e2a2907290a3411404d484d88f21b9c23d44758c521b4a1abc35711de41021abc8ef114223ac038806f00da01ac00d80271976364c72b8ea908ea091411f8e8b1c620d5c2fb821688eb01c4035885510a6130420a85f90bee17c41e6886510b2217c23a8595109a16b41ef87f112362142450c8a1067e01b4035817e914301c4037806d1dea34a41ac88f51c9a1b147438d850d5e12f44504d23876640d268dc8470b5923ae475852311dd341642090a099e73e5415848ef91de038c06f807100da33cc2b948ef81c6037c358857291d7148c75b806d1b2201c447584bd1d4923ae036852300e2139c47548a191de2284110885299e7123c27548f581c6037c879857291d723d437088ea99d30e1c8554ce386ee1b4a670c5470da5337e121823f1c413376314820d21160bda659c6cb21ed32b638287a31e7d32ae0e0903e927f1bac113492f8532089a495c3ef0196089a19dc33b0f7d249e2ec90d892470a8c7d9491381ae035432d48f783823c9a479ceff046123c61bd8ebe91db01940e6871c91d3034406783bb00ba00da473c2910459238e08f84db02c123160d58920917b22f434748c18a0e162245ec4690c1a0f2421548b98fea1dc245bc375215922d63bd88250d7d22c60378233005a03aa457c5970b322c72456c3750da5229e24386b90d1d22962cb85ac914719bc3388daa913f15342c64895869642ca445c6cf0d9a06d40d98055016922163db87f090e3424430148698b2e1fa43fa860290af18c42cc860290930e1c31580af05011f4602c80b88d83024480242cb8fa2144404181af01ba036c06c888b059621a4424886110ae22141cf865b10e21b041c586351d020c1c6c448578106222c36288690fa2144416586e70a42215a434c0830a221f4444582cb10d21b7c4564869810614443e8888b059621a436f892690d30884041888b10d232d4360c511106a037406d865501061f4444582cb005a08c40d780d9005e1ac41ff839f0d82227c45288950c6238f244fcd7f1caa39447298631097a23c244ac08f07160d7c6c088f71ada12f46da4869910a32d2165c83506fe02444538869123e0b2c11086ab113e244c44a85950c3e221430986c50c5e143428c8fb911e6120c4714895906a244c48f886906fe0234495859911461fa485085ad03f6081414188950c560bdc4678687079e1b1428c88e29147247c49585990d5621a411087e50b8a18f449f489f811a18a441d82810506225415481fb06823dec7b7488b81b600b41188511106a0dfc04180dd012217ec7ef883b0caa222c4538869123e24e449583450442227671a8e470bfe393a445c0db005a08c43718923115621b44978899044218c41a08e4e9113165c43bc5af108342343f9483b811a18a410682828a3b147436247d18a2220d445e86e3118223a437388b08a23210428888c10fa243a241bd02300e91f464208511118243b4420851111822274425834501b600b4118808310ee06bc06c808d1062222441b88af012e338c68e8309073e34b2288c0db01b2))) (q (q (ReplayFast.packedGroup 6 0x2a5a7bdcb7f09e22d9276dc3cf1db53dc61e0846508552ea62a38191175102b62a290630d2602b27b4c4f313093d9e153866c815b151420f837901223b5415e90bb0cfe1a0413e82810a720dac0568193072a03ac01382169eaf0e247a5c37f20b12ac67b982e7058a2ac27a0c6b50bcd274e1a1834713a53cae79586e70dc62d12795cb430dca2d52793cf270dbe1b745aa4f2796ae1b8c5ac4f0f9e1e1b7c3708b429e1f2d5c3738b469ddb39b4763ce8b0dbe1b745c74e8b9cda2e443718b929cdb1b8437386e5175d2a567368a950dbe2a62736c6e10dce2ab2735c023042d142628486b109c939a62a5858c9cb7129472bc7cd0fe1394624980369c6307ec2dc4e1f903e3be43e382e71c3b19dc251450d8d6214342724e1b8c6618f45504df382023e8a6f6c4690cd937a6718817e9b7f41547768f6e975314e433f906292830d0c419493b92761b7c36e8ba892773dc45d64935928224ec36e8934900b201440145218a4216226ddc6dd0dc62ab26dbccef0dbe1b8c5574dad97021b745bf4dab95f21b7457b4d2b80ca3d023e7c7cf094d345636e89a099df2ab436e8aaa99bf04540a34cb7968a1b745a34cb38dba264a656ca9718471b7454c4923924615dc2c18c229943248c648496389ee13c45454923984215f464b491180be40aa04cc0f1013124060ec90268eb3071c3ac407d81f601f247cc6c71965238607d8cac8e9f09143a748d5820242da45dc0f703bd229e22a90d2862703ec18946fb81f61bea44ac08d1bd9224e1228cde912307240c4488f8d2a229a443c46121ad220607a8fec90ff03d480b42558526095240bc0ff102d205622e881490271164409487b8a92223a062c547018919862a1866090eb07d4728486788a2258a427c29d12a921161c290988def010c37b484383ae248a41dc37d212d20e61c2909a829b01940a6460785a2395a28cc5cd1b5509d61c1883a834b04e444a40c186b2438a05bc08b010a02240608d27018202dc30c86070c362444422884f010a022c044861f1102081c135875f0f06233445d842d010e36fc70d8057032202e2060c0b70c32181c30d8911108a213c042808b0112187c440820704d61d943db843b079e238421c85fd010e03046778533010a022442d8d2b0af6224a060c0b70c32181c30d8911108a213c042808b0112187c440820704d61d943db843b079e23843af8783119a22ec2fe86cf010e03042998dad1db2015c10c40c1811602144278089110209ac3b287b708721d7c3c188cd11761ce4216885b112624a40438085011220e405c81a500ae15f470f40b7816e211430380c10d9a221c13a888110ce1cdc3c288cd1176146449488388a33021c04281a50b1a24042bf85871a7909de2158489077612ca13ac0b7010a022442286070182221c31082131086345205dc5bf127d02de422860701821b3405b858d0176235448040bb8d9a163428c80bb0116021404486211cda39a46f9857d10f63afc47c40c5832214ea05dc84f0d9a1b1c05d8003018a030c04580850112096c314862504ee09d44888e6d1c36396c8278205100e0ac43db876b0ede10e47b187c500ea11fc65b8577082639aa05bc8450c0e030428c884f085a1b340438089016e035c215803500460eec1e3853910fe02e449481ab09663284422884f085a02e4310821910e902de427842d0d9a021c044888721ba02dc05a8057112224a443a8ca1910222ec43382c70f0a0d92494c6cf0d9a243e0c888df8a7221f6346837090eb213c36680890c4221d44218e1f1c3a16346f4857d11f20f3c46d4843908608140ff887c90eb021c0458085011210ec6dd87b10f7206443c18767119a21d2443c51910ff221c4274519909e1b340458085011224a443f8621121e081c13587650f6e10ec1e683cf11be216c44990950a321b9449648cd810e022482a489180aa41fa42dc6cd20c103063038845109e1b34045808501120304494887f0c42243c103826b0eca1edc21d83cd079e224446f40c1908a181c4278887119a188465082130cd602240458e1b010a349c310884f110e10b472d80c1020632dc124884281830214044808b1a4e000c06080b7016a06640268df3196e09247f0484390b6081c4214ca1908a181c4668621109e221c21680bb0006030c04380850112119c2158035004614cc10c8cef1b5a02d485881031b6e328412488fb8e0601d2466c6cd1199219e04280890ec609ac0ff8866919b233449b852311aa164448048d58dc224f2466c6dd1279221e366808b010a18a43128911209e201c3db843b079a0f3c4708489095a144c28c89010dca24da43fc9290c4a21fa303c845110e181c36f8930919310ec3b387b8910f186c30f884511921ee43b386df110d23263668845109e181c8298fc5112522ce2898590910f02140448887118e246243ac085011222cc43a88c7840e09aa449c84f0d9a022c042808911f6187c30d887b11f2081c13587650f6e10ec1e683cf11b6224624486658a3612b2330c1911b5d181e427860701160224330904f20d2199243cc1ef04611996443862912311986427860710061fb436f88870c5224642cb8e8710dd181e0458085011219843038809100e1d9c3db866504d11986042808910f219841344879811602143b287b70cbe10e2427c08b0112224430d86290c42) (ReplayFast.packedGroup 6 0x188431285f310e21ec44b589650f67423440187ed128d1ec61e7809708761ecc3d887ed0fea369410189c7211a26fa438c5f30c4629e4539908d10061fb45388521128117ce31088df153d02b604a86250c46188420b8a171422287c1e780ad0c4a188450b85970be621c24a0c599128216b61e785ac9283188c53c86dd14ed237e36e9023153a14863668520815b17b436e8a1c812b02b404a85450b1a42b465b4885858a0b92056c0950a8a02b434988ac900b201484640ad812a151405690430b1a42b43dcd0351f2d02b604a8545015a1ee48568545175a1b842c68b8a8f731b74372858d171910e670e82ea815b02b404a87b90a8a221446f88b71282081c2c68545215a165c09489570dc210e456849578b2e10e45734941a15a16340d448df8a8a237a442c5450dba1b9443b88b7110a081c2cb812910ba2504176834713ad22162a2858d148d21de2c68b808f7315143dc854506ea3edc2c68f868f731b74372858d15311b5635a83f909c917ce50c8a1e8a1b10ec44285b2886f0f3c04b87b885cf10ec44288a4812b10dc04a850d13061b74370898105ce25f2286c0950a1a2d4c36e86e116a20dd47db85411681143604a850d0d2617cc84c8cb68a1b025405684170a1a415436a86e106ea21dc2cb8957040e264c04b8ea90ec2200c1368603055218bc33649a980ae02e24c9cb05156a2c0a4abca35156a28c243bcb49156a2cf236ac095015a14342fc8b588a1b1b7445b8a83146e2d2c5618597040e0b141a18876812b10dc04a850d133e1b744ce86910dc242644c6450d886e025428686930be61b544d186e12132264236ac6930dba1b944568541132514360568437012a143420b89a912ae0dd45108acd0dc22b842cb82071b4a1fa43fa86030daa084c61b88ad0a8217e44c84ae1a0a62ad44ca4acd86ea22dc4d1899712e23edc10382c50a5a36941b887f30d0e1dec1728acb867e32d2510c975156a25da4abc95d12be1b841738956935310dc36e88b712be25e44cb8971040e0b141a1884190823692487c2c506860b92286c96b0dba25a437082e712c110de2a3837b121d025604a84370d2617cc2868bad0dc222b42a08b8a8a1b1a4c36e86e521322e3221bc0ad012a10dc09484171352288456580970a1a1b8445b837515c2081c1e787b9087615043d98acd0eea40ca570cb99156a2dea286c1290a192b2e52b8a550dc20b9c5204ab58a823eda510cb1505ce2ca24d4c1290dba2cac286cb9b116e0f3c570443795521b743708aa715260b9e3489098812b17d404a41a994b61b845224095a04e04a47b880ad082e417c04a81a90dc210dc36885410a5214b41b882c305ae143404b900516fe2b2c4d482e70eee1ffc84685ed16f126a61a089f68a1b1b8458c8b11156a41042cb86a70ee219e4241850d161110de0569027012a105c82f8129086e025c80288df86ea3edc242c58d205110de21b8597040e22dc1ba8fb7157210e6162885d05d510de8568b1e8353025420b80ad204e417c0948f71086e1b442a085290a5a0dc416182d7090a025c8028b8115b2237c17387770ef21ed439c84390b0e06a246fc341140512165988b21163640fc3bc87cd213e14345874437812a105c056902720be10dc04b9005215a2e8221bd0ad1661025620b80ad204e417c09490ab012a1b442a0852d06e20b0c16b84370dc228f4510848505ce1ddc3f78da50c7f08144d44485868226a221bca4f148e289c1e781a305ce1ddc3bc87b50f9a3f5a0d1c341136102560569027082e417c8558129216242dc2cb83cf0f72021404a88b706ea22b47db8a2511be1a0416286a703060dac1c490d305ce1ddc3b887790f6a1ffc3be86790e7210dc301830f090612140d184570c7e435e0df87a0a1a70d044d750b7a15a2932858c0ad14b642b634888ac8f7304a421d87b30f721f2439d84a520ba12040c18538a15728bc51686e10d224264515505f82521b9436e8d1b2136025c8028b810a82417a802c207079e401282fc129116e0dd456c88df1282060c82f8778a1372c8445b8597040e217481f4d1b8dba04a45278a2f116e165c1e78a271a3625025adc4f309ee2d6a813d0270d26426c45685f30a823e1a84dc6930dca1b7454c90998a8222b2846c5990c7a180a813c0ad082e42342a0902314e2165c1e790272117025c845508da11a02b420b83751f6e2a7453b8a1d079e025c21d87b30fda369484bc2031389424604b843a98471b94611508d815a105c84385970dba287c53c8097079e422e21d87b30fda16b2843c6dd153d416e154866ca0b319fc3694a31946e1b84518505595022a0c34888ad0dc2150453e4947928e36924bac9790dc225d2829c9970dc22622821c191115a19fc29c50358dca32ca570ca5715c2025c8438776962b2c543708b2a95c3295c81a8ae0a08340fc3708ab5206a28aa81fca2f157640d61039033858a0baa815cb190dc22cc2814cba10dc22dfa588cb110dc22c82813ca1f0dc22852538ca790dc229c2811ca9f0dc22a3a5d4c057016502b61bc80ad1752408a80bc7f10fe61dec3e6901705d5408e15e8ded04fa0a042158057006a02cc06a90570cb617a410b50178cee1292802cda5110a10ea65bccb71ff31b843728b589fdb1b845c54fd7894e160421b4fb3a0d6129a7cbc9a30dc226427c3caaf0dc2)) (q (ReplayFast.packedGroup 6 0x198640f86be8c5b15342c846039f220eba283c0c504ef15347e241438d4a1a9c56440c5828626fc13b80c51b5912ce36e8b80836f13d459a4143818a02b40a185070aa209dc51082d705861a3425986dd148e2b4c1038343036e0f3425685010cc106de31682e4828709dc0628ec714420b4454b868d0a0e154452282c30b2e081c39d88031206241c1bd819120ca198429e856f082e06dc30187c90c5e050a283c4b3108a09dc51082d70d020b0c06286dd196e3a2c5238ad311e2081c1a18841163512ce51082d1018a10da1fdcee1075d09de37282768287154434088ad05ae0b7c16e868b06f6050c01b83fb0a0e0da433583aa84ef21147778a210d1a19820dbc551096606dc21e82768b431ad434785a119b928ae2798b629433140483a4845818a26fc81480c506f628644228a2b1716291454b8597040e288434686810d160b7416b8ec711e22c646d281910a8e14f43f484171ee21fd43e486030c5e141a515c0c50352286442280c514420b0c34082d7086e02b43708e6d040e2b9c478902b1b4a1fcc3bd82e506822832510c37b03220dc250cc0c5196d28467c0847892830a246c348f18c4623c2494c6e10dce17e45cf488b8dbe2b3a062c0c1018921f66cc84a4818b21f477880c490fb0dec0c8887d142121c610388708c5b211c86840c58d2226fc2a388ad0c5a030406240ab8156038a062c37b03221984346836d072e1a442a388ad128224a444580c490e321c450f49298aa624a250bc7170e2a219a494c6231f6d18162cb86048cc3151c0c8837b20ca14f43308928942306441bd904920ca107c33085728c631664355863113d308842e249cf840e22121e1c3c307fd272e72b85b48a130f3c284484585a221124dfc5f71305267606b8572911715cc06b888a908b0d4c42249938e421e7a21cc2c503fe10e24c6c4670855260e4c1898d0bea39b24c6cb930dbe17d45c749838dba17d47454977869a41b24bac34d07260dec1d44965855609924aecac1068227aa4adc3470686272a4abc2c50d420c324a3c343139d250604a892988ce15ca48dc08f06e123f634d86a10d3a2b7a46fc08f06dd22e616e82df006d22be07480d7058121de34988fc90b701947a2466583fe0b92330c1db06dd069e02a80b0812b02542a190610bf2069c056463f8c4a418a0d3c5f9034d1886103863e8b471adc2d1868e8a27015408280b08a0f0dc434385e70a0e0a8c1b7450d86860d1c4e844a78d160daa0d3c0950d2a105c24485430cc222b431286210c46069c2538a9d12d229dc50e8597012e14341e684ad0a2610da286d0970a19129e04a8661094e1ee434a854310b622b2253c1a7012a150c34a88ad0c4a129c42d81a8894f02540d385430d2a22b431286210c46122429c84a70306105c42d902b0cca423437088058bde2e1239dc7750fda0bac40285b28ccb2024403873b0f6e21da253c5430912105c52d8b311742081c04b85970a1a0f3433241a7834e02542a18695115a216c21b41a7812a069c2a18695115a198442d9034834f02542a18695115a1b7442d84890a8614e434a88ad0c42060c20b84a70bde165c34a88ad0c4618943728b1b148e2e1c04b82070a1a42841e687f109661ce409381a690ef025c21d81a7100b0f3409384b28ff3217417647c9972642345c247b38a3612ba3d8c8030ff217122f9c20703fe27a22f6c62520ad148616b83728a13229448d87f08a0f08c42f344a7974212163728b8088730d04172443798463e1a0d1c3cf210102b67bb86dd1fd9025604a80ad0d9a17e47de8cb6815b025420b8929015a068c4cf86dd133a1b84290898c8347188c36681a30872121421b8b2b162a1b742908b28890b18845cd86dd0dc22e642908b7a8873189452b86dd0dc229542908a4083472aa436e86e1154e148454940ad812a24a405681a30872121410383cf094e17e4366858d0f71121604a85070dba17e431086cd0909141e04a86210a0e17e45d04507812a1b3431086e510ed10e604a8623125210e44bc86dd12ea14844bb4439815a068c04a86230c421b3420b81290be614242cb8207087217b436e902b116e2ae42c482c50d4e141c1758f4d161910e63118625087222dc29086e11626410445c908c88731b7431186cd164a40ac84688030b121dd43e484ef087114267b8841716221b7458f88b7156e0b1435385090bda22bc4028b1c8a1312042418509161517ce09486230c42189484d44a78252405c86841a3815a025431289290346129c4af86dd0bda2572253c4a70be60f3c04a8929015a068c3d886dd116e17b409486250d9a06a451290d310661de43e68fb28f63025405686250c4624a40d186211a3617b452d45f3812a18943118929015a068c51786dd0bda28b2253c0950c4a24a405681a30c42293c36e85ed1499068e3108625082e17cc3d881a312b61ecc4af41a3879e189436684170252068c37088df0fd21fc43fa87cd211a129c8358a3e91bf0f3c45241a38252189445b8a2711be1fcc3bd81a31065237e6d28871840a26c23d8c6230c4a28bc36e86e1145a148451545f38c42189452786dd0dc229342908a3c815b02544948417015a17cc3d8896b0dba17b44b447b1882e02543108929015a17cc3d88871079e165c8454871882e17cc3118a790dba17b453b47b1953e1b742f68a9c8be7) (ReplayFast.packedGroup 6 0x16440b48583180613ac6d281bf150a1ca409487411fd11bce2088c1a803313bc33d867f00321bcc46c8c1902d2235a46cd131003244bc2c188d902d231b246cc6f309de19ec33f88d7881613aa379c6930d2a1a5c4f28b35040a29ea00cd13100321bcc615816917f6369439787db09f2160c61946f38d2e1a4c028821703ce102c20886f302d231a46368c6b0b06114c27c8fff0f3a1f4a379c4ef0cf61a5433f84eb11ae2364599858318fa32146038049076604343798d5680331a4c34b8c19182205a40288bf9183e085c032810d03ce3054044840b183a104460d804920460ecc00c513189de445a519c205146544be34986950d2e2cf44f3820514f92626364898901d544b60f482278516089a895cfbf00f5449e2778923224e307a894c79d0f29449e2bc85831925265621e83e892ff1a4c348897f1329214607a900b08622142892c4031789448e07d8d98a2431a4434b8a8b0d221a5459c8129130d447e3488695196d26262b588c092ff1a4c34a897f09ee262288ec6810d96246c0d7511b937604a44a6511988de13927e0c6c90d963f0288bc6c90b213fb60248fec930b1a5434b8985150a04a45995115897a12ec644476982021da219ec6b706790d96163825306c9444e1fc8f4093d31aac4f44afd9ef22bf2888c7e50ee1443e1028341058a2222886c2a311e5046608c8036a217015405c510985a60bda81dc46f08ce40ea6bac1c5037a07246ba510788a6115c73c510580c603e414480cca207121c880c6b902b613aa87bc6950a861b4a87ac6cd0da20a025cdc04d173541d60b290749653167c5944873890e21ca6d0c6cb0d9206ca676c1a1033633b26afc1ef0656357615182308177118405d4d57897a369225ac54f096933d667a819f0336342267accf5034236826a4cd491989354e66b8d53033a357a6a8cd51033a35726a4cd49033a355a4d7ca01138a081c4d74a2383fe080c54e4a0f941e29940ff8a22941f08141018a0e85e70df417983aea17f00fc85f50ed807e01da874c23704660c8477f50e58222053a871c3810369434e2e98232a1a31b744fa50cd8b9a1a3a6b7c1c11add42fe1248074a16f0edc22c83eea16700ec03b4d459a8a078a858c32b063e0eb2856c45708c234da3b4c28f0ed22352855c1bf1f063d0a84dc5491165426614482b48f371e6c3894fe981fe3fa284bc46507820ffa826c2131f920b3c1a4837d00b60be210dd04d07de004400b821aa12b0eec4c6508b88c619120d8c625036142062129048a0f70a9411b506b872a181a832c1291065418e0ad817ea0c303e46798074a0bf114423d505585aa00dc09982f8a07f0ddc17d4a2da0aa28b25bcc34b059e2de481f50578282146c2584145828a42ca82ac6dd145d2d4634b8b50a0a71b44257504b87360eb2821c37d204141061a683aca0430d248104efd8b2e1fbc77e85aea07f0d2c5844e3b851638ea7e1c1011f8500663d38018a073018c79b503382020ac423d87c50edd2dee01e810f033603dc0c38b7b00ed21d643a83ff078600d419082349627073425d8b12a04f117c7ff502388a612f47ff500b88b20edc1f65005821e06f40c348bb8af2070c45d4fa7839a3e9a7f6c3b31faf127c1e94daf8a8636ba7dec1c11e713ece07c80749f2f0814682414d81ee053401e8e329f231c1403b4f878b3e3bc27bbc34d06713d363d18ecf029d3d160c8836d86f60db23d9c55102761eca79cc0f71e7135167b280769977037c01288ad0da60e040cb4903997623fe6a289030bf223fa77ec1fb04f924261bc836a91ff23fc36f89089de3187c3084ec7879a105242fc3b310bd3aa62f1866e9d17085c10a8e6d870638761678e0f86960be2470c45311c1235614788d48bb715542ed4b298c322ca217ec38505f922560ed8894963f0ddc58f4dad8a86425269ac1c1207111260328d34888f11243668446905316fc414892e9b4b06fc5894d99808201da6c3c8e11d9e204400a80052199356e0288ef296832d040624d1b85760adc0754cdd8fd616d265cc3830da532d604780910a7932a60af8338863b0c743474b9b820602d25ccc68b0d060cda5bdc7330e0128fe7078a3e96f307bc5534b51859e42fa592c64b164a19b2132c25304c92d061bd8a209653191c3084b1981222c62592c2a10c2122060238880963f0b4417c4b1d8062412a58cc3bb006d2c564f38221167d2c4e086814e96230af414245db88b6176a586c0f703b92b7e0828ade961717fc12b4b0982b62a9c83d8b05854608ca581c2a70cb506360c6853895ff1adc566868e94e300f403b489394e232a44498e1295fb07fc1274afb959a0cd2570c90102ed0b5616982d5006d2b3616c8acc95bf244c3364ab583b205fa538cab514e12b3616d80368cdf0a9411944a18cde12820c7c18f0a792ade57e863d15f52ad6124823b19612a9e35c8efc95272bbc7b78a8285fb04e417e4a719c7e224c65c471980d21c6208cc11702321a3a52ac61f0da5050e34d81428eb307b43ac4a4193f608845c24a3f8d3a2db2518c6dd15fd28862a686d2937f1d5c39e490781460a021cac395201523c630f854d1da900a61c380a305760a0200dc01b005201ac03883e90829211627785909083356c17248038dc62b923e4c69b0d3e2dd239dc69b0d422b9223ec66308f91a961038205135d)))) (q (q (q (ReplayFast.packedGroup 6 0x183c171833f0032049c36486930d961a5c4cc912103722ccc3488c11186a30cc28f858716c12666093815b0a1e05ea4c2c6930d2e2cca4b0cc5b08063172307c6910d2e183c545896112ff1b247d8460f8c1e1bf6365833f075d183e30786c90b1a2582307c33f0032049c37e860f030213440bb460f867e1b2c1d4829f020e01ac33e86c70d2e25fc0ad816b223a406c80484671932183c6478c550bfe299c1a289c092ff0cfc093817b0a1625863488697086d1bf634b86fc92bb15f40e181e289cb139454044218842183a4adcf9511a9253634086cb0d8e023448d82810a21237641a85108dfb1b7454646a78dba2ab2310cac9068227ca272c3cf14ed11ce07d8d2287fb1a4434a869707fa257454043fd8d2a256c34a869714be0d144db430f868e0d14531430b8d021b2c016801d011a246c47c851083cb0fdc275412b81f603e463040a9969208144f5401989de1b242c8812b07fa13bc093801902f21a4434b80a902b6258c54240a989de049c00c8179223a1a5c1fe812b03ca139434a849f00da1b2434986cb08e64494185830f0372368467480a913762a140e8824907ee0fd468d83e918b511ce1fe812b08e613dc37e447389de1a5c348812b0032049c0bc911d07fa0794272806d152e2a2c4e286a702b208fc12486210b06305c60982bd056e08dc55585bb08e5188646e8c6088e7160c07d8473183a43b47df83f289cb1a4c348869709ca13dc54e89c504062872272c6930d2e26ec54782031429079609583fd093e049c277801903021a4c3488697069a07941098bb9182230bc01e80f7222e100c03b8c3118661c242c184530f8a3e3c54b41e589de1b242c884ef024e00640bc818102560ff40f2862109ca1bf634b869119591396277812702f244743488697093e01b433d86cb0d8e19fc27b896302b2139437e856f1a360a0237ec6970d2227140cc86930d4e1bf46178f5b00ae085c62d81ef12991bf634b8691138a066434980590b0a30447ad8217182e07bc1218c128d4f2edc2c18bca8c43127c34886970c42258427b89688c43447434b81270d921a4c36586950372368467480a3015242d4353803d178a2ee47f583e883cb049c277801907fa127c0bc86c90d96449401e830b033207940dc430b8d2e04ac2778127003205e41fe8691061e298c54b86a10d262a3c1f5911d030201b40a4833f0d96261488d815907ee0fe468d8a91075608842ca83890b8e1bf4185430f8d221a5c89384df12c5079634986951b4233a4054897f216904ae1fe849f09de049c00c817903021b2434986cb0d2a04a40958b3f223a0c3c0dc8da1216a445c31081e519d2028c05486a712ff137c4bf83b907d125fe3498697185e320460d8bc504e2085c0e18c5b03de3f844a6c24318851a9e03684ef0d2619ec36586970cfe13943538c2f18362f1463c8271042e03dc62983ab18b607bc14490091886269c64146a78d261b2c34a86c70d2e0fa401a8217162a0e8c13e41e58d261a5c1098bb9182230bc07b8c330806160c61881e50e862382310c4ef02f2368485a81d10d961b240dc911d0d22060403686930cfa19ec33f86a70756237431084e50ade3b847e08faf05423d042fd462189be188246ec6c90cf619fc68d856f0a6e119427246a783f61b2c36383a30d4e09f4310c693224e188451e81ff13ed1a9e1d181fb03a219f436586910d8e14cc13e8615018a0e7c153866d1dd90c3e59f88dd09de00641fe8b43061e445c09486a70d2e25fc102911a8d4f1a442ba84f712fe08144a8430f89de049c0bc8159058a44743488181025604a424f806d02920cfc4a6857509ee25fc66e877f061e1a9c4d1430f8d222544349867d0cf61b2c34b867f061e0c441c4821d04420eac58a8b451331253609484ef182a303c88b894c982b1a4488b8990981f13bc093817902b20b140c08697223a04ac094806d02920cfc349867d0cf61b2c33f86a10ee60c3c1888389043a08841d59117162a262c5a2c21307f23d0488c8d1a96870ff427786c9224213dc2c88984967f049c2778019166b0d340c048dd91ba0ff2599c27104252c565dc8c111f7a30b246ec69111ba13dc55ec6e115cd28ce33a82e491bb13bc364859111b9269e12180ba91bb1a443fecad10dba2b4a1fec4ef024e00640bc8691030244c41fe87fd0d2a3fe246cc583182117ce2f986930d2a28cc4d345f38d261a542f947fd80da052419f867d0cf61b2c34886950d2e19fc46e8b45166629f4897815902b6139455e82c50d421dcc188830f043a2c541c48f41075611bc7708f2a87fb44c42778127003205e4036814903020cfc34986cb0d221a5434b83eb11b22cd40ac815b223a449c5a28b3d14fa44bc55e86a1058a1ff41fe8773061e0e241d58ee1168e1b7c5a147738ee61dfa3fecb3f162a16542e383110dfb1bf43fe4b358d2a449c59948d9a26213bc093801902f21a4434a84df16721b9459948d781ee01da00cc4ef0032445c88f46f38d221a5434b89e516720d1c53d4019893e1bcc00c86930d22102c2088c7918fa114c2c180ff03ca1d043a28f4f0f8a0fcc23f85bb0cba17ea00cc19909de1b24040807f024e006419f817b00d61b2c36381a1033610445ee8c0f011a02c46da81d1088a107c68d83ae8033006424f86f309de1b2433d86970cfe102c2088c6918fa) (ReplayFast.packedGroup 6 0x10046688f490f4e1c247cc90ed00ee09146618039198a16dc488514399aa03b46678d99227f1bfc3c98866a21b070414687e695f73efc7cc478d86563334152822b02aa055c03682ff012211a407580ed1982331c1e1c1c101120a4c06688f70f1a06647f1838f197e0d6c0cb431781120a4c7aa422b86460c5c1918c9b017e032c0ad82ff02da332c66a845308a2115c6688cd319b6100484b8ccf0b76178c6cc8cc50dfe0914798822a864733540b4815b00da114c228845719a2334c66d80910782425c88686b70bc601fc57d431782b6113c5e9818106460c5c66a845308ae334466d85d1078544ee11291359e3a3e62886c09108aa115c66c8cdb01024022860c24b047e332c18f8cc4a17f0efc86050bd80de2f4c85f8075198600e40f78041006e0efc6674d5381fe0edc0348451011601ac89a8cc9226e44ec3d687bf1eaa07040e181bf037a333466c8cbd197e42f46a9910ca17b023c228865d0cc6336c80490bd0bfa107289ac0ff076e114403581070822433c89a8cd9227e07040df81bd199a32f465f816b011e335c804900119b61efc7a7900b07de12dc2df90b50656331289fc411219e44fc8a0c41319ad44fe07f84510b0640046a187c0a26b104486780ff08a215f423c87bf1e9e44d289dcf4f201612dc3a5913b038206fc0de8ccd197a32fc85a816905fe0cac6658cc5048244f678a8cc6a27744dc22880ff00d2022c3f387bb082603fc2288cd720021044867513981aa035c32c51378512331a89ad00b098a12e465e910d82d6335a7c2ccc90492040414786630562097466345598ab211fa427ccd50062330412d8cc7045e16ec1ad81e708a603fc4278cdb052a3e12427c1ef04f608bc4274f8580d202247c2875b1eb23d3c38b83f3037e12dc86dc1611979229e36c88a6a13303ec03a491183de3a2a406c1c119811dbe3b58cc503de04043d487bb0f221dbc4068f4f0fc21184034847f0ab216ec86c8cc70546436c66681cb197a244411a831f1995244612690988ab311844078f4907e624446698559221a3362899cf33197d44c61db83b519a210146674d6d811235b27efccd50ed716fc23081010cc6269c64d876b0482332c0ba8cd71982354c3df8f4f07de0fcc1db89110972334c46acfdf19b11dae898876b11a944c62df84611e9e1d2c1f78017125d269e0808299134d44be2298cd4a243040466a511f88ae335288ec5fd0855446e0e18cc0906f000c007883691c70584471811d0b513ea67d48cbc9fbf06f47ef510d8a66417e65f8fa1837a3302488c3b719a60ecc667801107620a3c331810108a601a438f871d1f461f143ae842d08fe3e8482f8cd90a5e244466190b9198d417e331881719813e8621683b719a60ec42fe898d1e7f15ec66c4df98e7a03fc0b58fd119ad20a666081bb037a070c0e08cbf19b2333485a8169096e137c64d8cd110523d3c7b18f3e905342d426c84e117a61dac414910d198920a685a84df198e33440b48c9b096e1364270808f00da2f4c4148cdb054e40241cf83a306d233243478243056a19747d048299052221c0048df8905311842df81ed01120a64033882907de090c7a78cc920be3d5488cccc10382420e1d18ccca0bf03dc6604feb8816334404482990b7e11846608411199e0ecc033841319aa335c1f780ff1e9e1efc7aa9001038606f46b38cd91fbf14cc65f4fc182d2332a2e4c5cf0b91386670c839b0bc641ea269c43702521ee2266c4d3099a1a3a7dec4d709ba3bfa7caca5b148e13dc51b4f8f83521b74754c6e5148d386670c85e3212e0a9411b8f031d513cae271868e9c4705640be418d8a8e06326b3ce231ace10cc66a4e23886a10bc6694e198bc60a942368f2b0c32196a70bce231c2e0a3470c4e2385120a4c711433b81f60cec63c4f2b854a178c2368ea903ee185432d4d47986a2fec6188d4717cd36865e289951791355e2368d569b2b1a4c34b81ef042d355e75485e3006a0ffa6aac1bf097a05426a9c4530b0611fa6a3c4bd0031340e02f83e8901703bc4054d0180aa051a4cac0590d261a544ca4cfd885e31e42ff8cad8f7a1c5420d4c8780ba051a4cac3bb132931e6217905e98a702345338282983f03ec23f8f9d00ed2dfe00c80a98d221a5434b80a916fe13c427a8a8096ff02a43488697183e44ba054c6930d2202a489784f316fe08144fd40a98d261a4434a84f109ea02a2602c4bd0972302a5f8cc05190e2fc488a8018983f13cc54b4c1da1be0a0a60ac4631039304e07d90ed1b3230ba607c7a108922d1600a83ec96872ca472a4b3f8d1625621d0c3a101d52cce0908196962b02447f74aab890613cc2514a9199fa354a547c3e110e5299e00e802d042d298e30f86c094bf02348784a3d811a28f414042018402351a0cfcd011b2a067c6aa4a3d811a00740168629042e09ea50ac19f1a0526662b989858a8214f24a8c19d03bd252e7a783ee86df023c1ba836e8dfb023c1bb90828de702447ef46218506041405942e385c61bcc19f89508c1f1b745b342e38032183c171862106860d1c37e812921a20cfc09386c90d9626644c2894a93471b2c1d74621867e1b2c1d7833f0d221a543108b3912a326641fe46218c1e04a41718019024e1b243658691134618844a88341130a25ba4a8c6c90d961a444a88985837226142878c349347)) (q (ReplayFast.packedGroup 6 0x57666a8453004e33140dd8cc101fe05742628cd903b607546668cbf21860a5c184917482bb3354660845301fe361c64d9141198233540dd80ff0b063e0c0138cc51aaa05740fa45859e3e3e622b1c027198a019c0dd8f37010e32fc0e881d31f5233320fac309199905760dd81d703a6076c65e90c31b02336206cc1d703a644cc65e4027804e036464d815703e9036606c8027198203dc03181d919b2075c6668563037601d47b18cc7062e037e22a8cd481b3009c07280df01b22f4c01f80411986333c0f7823304621adc194815d217d0dce2ec8232804f32f40138ffb03e9009e6608cbd1936158c07b802719b630540f78cc3198e00fc03a86ff0e0e1c943b68373199a388432a43738376074c8b690c3029d009e64d911f004e00fc4938cc2804f158c01380f703760dcc03a800d21c10dce0318563037603dc013882b1e6e32fc14d81d3199907d6660856301ca08c40fa840b198e334440e8cbd201e05d466b84bd10ea076c0ea8ccd197e0dcc1af89d90ada16144ed48758ac6039411881f50816334440e8cbd201e05d466b84bd1982336472f85790b1e27ba40eccc703ae07440ec815902d6333465f837319b2335c1af84b913b1158e0dd80e5103a32f40eb81d9199a336466088751f4e08dc0b58cd70ac615e466d84630db210442ec8ccf099633427d3c81d02ae32f240ec81d1f4e21d28b5c72f0f4e0fca40ec8750816039411b85d319a221d466380890376336c23082951982104c40e8cd69f4f45ac2dd85d30bb2336c6688411199e0bfc6608cd508c20ecc07f917307de33343d181d303b63b3c8618fa719b145ae07282371ff70bfc66084130822102c66b8ccf19a233546aa8ed1204521d60728c9b1ff6436411b8cc32182092c65e8ccb063221d27fdcc9b00c606ec06980e50b76174c2ec85d719b633442308ffb197a075c0e881d9199a32fc66c8cc105361b6404380f71a461c5c38e8ccf1eb21f84321865d22d608c40f38cc704aa096c15582c1199145ae06f80d917a608bc860832902ba42fc6614ffb8bb2326c8b58ffb19b2076c43a516b81ca08c40f78cc31936092c665824919920e8c43ac87519813fee66884c503760bfc0a88ecf11c2335260ac0e521a5255676881508cab1954664456381ca055c4aa44cb8972409c2b187d90f450c1626283f2804f18bc17f80d301ca08c411b81ef198e330c0448295060a30540138c9a860b0bfc66382950112039411881ef198608dc0dd8ccd060a332c265840b02ea334466b8461103b12f48b58c0e8997326c40e8461099521d664d80f7199a06ec072806310ea0bfc43c82371986331c2ec85d319a2336c2308d2b862e3d8c8764875993603dc66680e701ca2f4c4938cc30492092c6648ccb0caa336c14d917319a217641198875198e12dc7de808919b2118c695465581ce034c07286690ba63f3c32a837f1ff545ce0dd829b08c245cc2628cd903aa32fc8619175810e1bd28b9cd2b22e302246634927993603dc07281ef10f2249c86c8cd10b76174c66d84611a46333c02f85b71d153e6e17f8230982b076c6608c1519b1009e01384cb8bb23342013ccc1198e336c14a8089045e07bc15180310b762f4c230802707e645c465e816922ca175c77f8cd5099603fc66c81c31f3545c666081bf089245ae07f8cd4804f00c425b9165197a009c26281db19b1052e663808903de330c65e916b098a33640f385bb22e2334c0a58cd4a2e308bc0fa82a303b614cc4ac4027998632f425e8cd7098a33640f3802d004e03ac2338cd519a6052c8b7c4131935052e1db8069007e3d2437d879f02961bb28b6c5d3198e07bc66184b7006a00b4013916919a2131466c900903ee04228b5ccc703de330c25b8035005a009c14a8cdb22ce402466c84c519a2178c8b4c46d07fd459e14a8cdb051233242e981f6a2cb075c0b05163837e33028b0c46719b13d861c18ef692bb03ec4ae472b8e56352a378c04b076603fc22980690f7e1f147a790231ffe32f425b84b919b20764663808903d60a54378871f021645640b0474d8ba619ba007c1cb00ca0c240078f551ec21d2c009822c801f0034007874ca2bf3f7c6624f9b896e16ec1fc8cd100d23e6a6f9c6631be545763f3873d0e3a1e3c17f831f19563f8c65e835b197e1bd4586810b228945660df81c11f5732f478ec32b1999238e0838c9b007e335407680d317a6032c228845308aa115c6698cd119b2336c26f909711c6178c17f90c1198a0894266cf1d00e907de0838c9b1982335407680d522b233140fb915b046507de0768107193633048ac8cc501aa133466881f7046513366608107193606fc044806319aa03b406b80d31b0e131487684b719b21bfc3848f630fce1f1418b8295199a336c7f9865d1f5615ca0fbc0ed020e326c66a8cc122b233140fa81f7006a035c5e983ff099a335c87685830e0a1d0c6a5515b97a61144229845519a6334466c8fbd212d45660df8291047e1d3c6949157a106332a86dc4b7098a436a8aac0810211454e26f8cd89f1b11547c651518e9e453e1d18ccaa29b02446698cd52297102c6a98cd0a29316ec3348658a28f01ac08380ea966b01cc59a438f810e030c0018cbf071e3ce41ad91458332065a8a1c0ed01a23e648768077048a330c01c8cc503de2c62488c073067e060466a80ed2286) (ReplayFast.packedGroup 6 0x21c6c0844f1c66196c40a8cd11f3e336c237846919aa336466981c921aa03343dd87d90af63e9e23f86df0ac13e7e6638fdf19923fac7a9cc9b048a453a40ac65b02aa33147198cc7089e17946668067023632fc0438d8108d611942368cd919a6336c0e4871f0f5e20548988f2b993609141218ccb1dff0e8c664465b8236047c32d8cd108d6119429f465b82aa33147198cc7089e17946668067023632fc0438d810216003c32d8cdb08de33640e480cd0e3a1cd478b88911f3e3c5232dc1ed089e046c65f8d81125e16fc3a88d6d0f4e072432d8cd9076e119c6694759863620a232dc44f07dd179608d8cbf0216179477f87350cb611bc7958cd88cb7179408f811d17a6172401985e51c66046c65f8155198a047408f89250eb2196a795c89106be331a78fc42b0a8a14e23acc0670bfa1d64663492597a63c7c66c845f08b633446699169124a3caa78fcf1f1e4b44bc6684f1f89be45a277fc5e51c66046c65f81c702aa33140338087023e04746c08bd3019a037c66c8cd508a611446688cd309be16a484b45e58bca38ce0fa8cd49c43047408d846308c2117466c8cd119a63b5c84b45e599b6046c65f81c702aa331403380871b02042c663835f223e033439a818882ab055471045dd8bba17943474d819c66360466d4e33852a331a710c031046136066c082870062434a6c0c5851989359e00488d6924b11a43068924995b031c0e788290636333260ac57708aa1f8c88d855e9617326c2bb845503ea100c6678d9922361bfc3ee855e8447018c22a81f50445276e4ed8bd31f7a336466d8cc7052a022422b81f50806102c6678c9b00c6123c77f84e3197a0734111475b88ae334c6b3875b0bfe0ed465649db806a0ffc84b9169089e11ac6698cdb19b2101c205840319ae326c66790cf0aee0ed440d87bd0e2a106c2ff8cc693b30c1c1849156929706fc0858005218645147f0488783963d8c03281f5110d249e0e5806503ea207443a86ff1ec61c940a88f43096e00344068cdb1aae33442298887862e331a43ac1f500ed20760e5806503ea000c0048005007e3d0c661872f0e52437c3d385bb101e33442f18cdb101b115c14d8f548fb7019c0fa824506063c543a5880d062d1bc60338cc701121bfc3f38635901a333227dc2431f65132e1258cc2879315f40e18cd108a60f242dd85bf198a104c86f8cd71986132c3788635102d0f262be81c319a20ecc22983ef1e9e1efc40b841319ae132c31d917109f501866678cd10766114c034809103ea003c23387db19b633040308107228e3eb414f8cc5198e33342df81c112960c5a030c09108ce1f6c66d8cd1199e003c5e98c9b103a16ec2df8cc521be0a747d68cc300c239541198cc7006207dc29783c91979207622981f51a451f6e6688ccf198219a400784670542451c64d845303ea1f6c2dd8d228fb7114c03481f51fe6331c666808903820a4c111475b83ea334c6b3845108f119563a88f310f4e1bfc1f7800900f5158e2308069052a022422444fb83ea01a42088cc1199e070c7a9444983ea33040e18f2512b90d3e233815d19a63d243cf87151026331a116c295161505760fa800f0b76057464d822d198a0a7486f8e55116208cc1608cc3198e11bc23381e706fe096c01f8cdb19a6307414a85ff0c52095c2fd875b069e3d8c665824b00e908b62dd85bf214a336a0aec00f198245346a98cd308ce3eb48a38cc5054216fc66d40c388920fb2013c4bd181d003e66a81f502ba33440138cc5001e115466c81d903b6075465e8ccd197e0c240618c9b1e6603667678705043d030e0ae8cd10caa009c6628cd5001e115466c81db199a076465e83091982075486181f50027160c855400f99aa06ec660800f199a075c0e981db197a430c66c857d0026335c25d814f0e5e1f143ed88170dc613ea009ccd503ea33042b18c9b001e33340eb8cbd03b633642be81d32186009c662817519960c1c855400f99aa07d406c85631936003c6608027198a019c0dd8297019a1d0c0098cbd03b23ed466c4013804e33140338cd503ea003c0dd82971eaa1d2c184822d00261bd2007ccd503ea05746688027198a021c0618cbf03a2074c0ea8cbd199a336400784bb0cab102466b456399aa07d40138cc50ac6021c001800d197e07440e98cbd199a38cc8164563804e33142b185858522331a2b1c15d19a2100c6678cd503ea009c66280670376088e7aa8f631b31087e6cc856283eb03fc66040d982ba334406c840b193503660fa8027198a0a5c111821f199a161406c41f582ba33440fa85638806333a0fac027198a019c0dd80411b32158c37f82210e4a1f9c043800d197e3d0c0e88cbc82bb33540138cc500ce06ec07380e508a6057465e81d703a207646668cbf19b2330414b808701fe3d547a78f8d0cba07d425c8cd70caa336c40e83ef07661034667465599aa195464d8027198a019c0ae8cbd198203fc22981d1197e021c0dd81d7199a0a5c7aa8f631e9e16fc415c07700120fba40ec5bb0cb107d60138cc502ba32f40eb8ccd052e06ec0e88cbf010e335466080ff03b233640338f8d0cba114c7aa8f4f01ce03940fa465599aa114c0ae8cbd03a232fc04381bb004e33140338cc101fe075c66682971eaa3d3c0ec8cd901ce03947c6865d0826335c25c81f587e6221c2dd865919b5))) (q (q (ReplayFast.packedGroup 6 0x946628123060e332c08f8ccd00f2334425e8cd700ca36047aa8f6302aa062477f82430305062601281c882ab08847cc916e823f033465e8025198a0c2409140d9823e336406c8155197d048e08f8cd901b232fc09181558116054e2998cd2824703340a98cbc804b009408f8cd9198e0a9466d80891b020a746649121019a32f403282a3199a072c38f87af01b232fc03c8cd10a66204c669402581b232fc0918033003e0094015803117a608c411985cd15fd047e0668cbd039a01e466884c51b02042c71991710f41036603c8cd1225e0364666811f199208e40079121019a32f40e2808700ca360408587170e66055417f839f06b606220aac11f199244840aa418382ea326a06cc11f1992036466280cd197a0c24197411f823e336c06c8cc5019a32f40e2808700f233446c0810b0056003c1508e330baa451c64d8cd50e9e114c66581830de9175608f8cdb019a32f40e2808700f233440328d81089e11a4237871f19a633643d383b7098a0fb2197d12102aa01e47924239a242047c66d80d9198a033465e807919a20a9c6668309225e055208fce3300f2334406c8cc5023e3f7c664411f819a32f406c8cc513b2047a0c1c309210504967a48cd2823f01e41978cd081b300c406c811f2242364c664411f830603640928031023e0552092c07919a20334018846119b60a94092823881b3060c066803101b20a8c118812585b6125c09240d99c6633342e980d900f2334466d832f88c205560668cbd010e07140a9c10b1b021bd206cc07919a2336c23080cd197a071404380651b02042c0aa8cc922421c5c663873306be062203cc0cd197a458c0668cbd02a61754662830719960c246668eff0816326c19780d90b7636048908243106e01e22eac5d901b10e4666a845519b10cbe06c8cd508ae174466d40d999aa033465e916301b1087e32e86631fe6336a06cc033043e0ffc066840b193607d425b8cbd021603640a7421f819a32f46c0810b089e11ac2328cd919a633540e6808b03ea1e8466a81f5019a32f4032844f08d633640e68d8108ca334c04587e70dfe12ec66b84010812333c6cc8c9a82a7054c2358cd9019a32f422781cd19aa07d40858d8108ca334c04586f482a70cbc76787050816326c1c88cc502a6332410dd121043d054e0188153053a086a1c8c40b19360cbc76787050e5a3c5c6c08391043e332405f8152844b089403a4391848613ec112c00704490cbe0668cbd22c6033465e810b1e85054e0668cbd00ca36040858033065e0a7414f8cc5199a331c0e5808902a638cc7aa432f819a32f46c0810b004a00ac00780eb228e03b464d8cc1037e3d0c37a8ecf00063e4210dd11f19b6178c1194155853a00c47cd41538e521d2c0a98f8b11cd047e17f8234819b033408f8cdb054233241528cc5065e046c65f82a7199a331c1af9121043636040aa8f150606332c0b48c9b1f321bfc38387890eda0e42197c24304823f0464d4155819a047c66d811b197e0a9c6668cc706be086c085832f0e91047e10d80cd023632fc043811f023a36045e9815519920a742ee860d0bca175466845e5998a019c23085e48c1b03340aa8cc9053a3314033821b023632fc0438d810bba38842f2ce330e2d177608d8cbf019a0554664829f199a331c1af821b02160cbe399818882ab0334074811f023a00cc0188bd302aa33141978cd10bba0ffc0af8234865f046c65f8155198a086c043832f1936018c2308031023a047c2f2876919a917965e9824d19960c7c11a85d721990cbe0668155198a0a8c1548fd882ab055412185e482ab44840aa8cd908c60cbc2f2cc9b1fbe15ee2058cd0865f086c033811b197e021c6c08f9282ab447c03391210436033408d8cbf010e047c08e8d8100661c7478b80e9198e07b4497815519a1086e08d905e82ab2f4c26f85d507fd0336660832f19b6447c08d8cbf037a03340aa41c9998a360410d40cd839233440668cd3023632fc043811d1b0216ec84b8ed70806102c66c8ccf19aa088c64d415582aa33146c0802b004a003c2bd80eb01da196c10dcd6d198d07261978cdb0cb600ac012800f0af603ac0768155198a046c65f8d810b7e118410d40cd865e336c22e802b004a003c2bd80eb01da17946668155198a019c08d8cbf010e04746c0810b0c1a3344066815f1dae0e7c66c835b03923cb444840cd8c1a33441978cdb08ba105c32d802b004a003c2bd80eb01da17946668155198a046c65f811f1b02042c01983ff0b7603344cc8cd88c1b0cbc66d8155198a16fc39a432f8cb6003c2f28ccd02aa331408d811f023a00cc5e988210c1a334c7a9832f124a1a3c59f8cc705fe057c78a87490e2a2052197c00f023604742f2832f19993d4e5e9800f0236047408f85e5199a20843068cd30b7616a439a8cd08c1b1834197868e904315ec2f28ccd023e04745e985c916051cd632d802b004a003c2bd80eb01da0554662811b197e360422c821b9f42086a066c067010e072441080cd05fe1cd41cf835b112120562fe859f083a45a41db8cd08cb717946668155198a196c668840b1e55196e015800f0af617946668155198a196c66d8fdf1992451c7a9465b8236047408f857b17a6055466285c90bca3334007865912b219a418d8cc90482332a197c32f12b115ee2f28ccd02aa3314033811b197e) (ReplayFast.packedGroup 6 0x54e18b874b11cd02ee2298061193607d40178063053202ec1228ccb0746330466681c1198e1bc418b8f4f10550496668815d005e018464d821f198a330466a815319b611bc0928cd90f461d0c4ae415380c2326c14c80bb048a332c1d18cc70c6a158c37d81528177018464d81f5017504960308c9b08d2049466a421f84aa1b443668c1d0ba6336c12a82bd00c2326c66a834f043d0956017844f01d2018464d8fcf0582336c32e8cd503ea130c3758865125e331412a8cc3007e426437f87090f3a1f147a4847f19a6119c79f44c380c2326c66a81f50cba113c03184c3198a0954661824b19960e8c6608ccd038234ac66344c380c2326c2278299048a332c1d18cc1199a070437d8cd308ce336440b86d90f861f843214255a1be3c242f4904c82bb3344074806119362f4c0ae8255058219ac80c90731996092c1228cc3198a084c2f490de84ab113c0308c9b00c60094007825b0a321b3c1398cc7198602240f5823f0496331466583a3198206e466680f7038201f4149871d1caa3df43ae884f04aa130a28ccbd31da905760178cd100c2326c66a81f502ba11a46698afb1e91057666880611936335466d815d19a6119c10fccd90ac6331a0aec44f19a200bc0308c9b19aa07d443286eb19b624bc6628bd3082e3d242388f4f0f4e0d3c3df87090cba19ac84c847b0da600e401f90cf198616dc1378fc8805f1464662800f005e19a415c8cdb19aa0a642df8cd100e2101c2018cd7199e05740758cc701221d6c2c18cc082bb11ac2328cd919a6022c111402f8a3233140308c9b005e3f3c1608cdb050e0a7c2df8cd10806333c0208061193633540fa84570de2087a017c519198a16ec0308c9b00c6003c15b8cd503ea057466880710806333c0208cc701120a440f6822319b211ac075808f005e024465f83ff19a6137c22883b51b1a32f2111c403199e018464d911b0445057628c8cc519aa114c0ae8cc719b2018464d806301120a44224451999aa16ec663800f0b72336c14a829d116215ec66880611936113c28c81f50ac633640ae84671fde334c1db85ff00c2326c86f8cc3007e0a7411981e71caa018c5e99043057a1754860824b197a332c6c690e90a6232fa2eac9c1135617d44ff45b98cd23f3c1bf8c1d0c3e19422bdc29d00c215ec64d44cd807e13322bdc33119a912fe8a98cbc879309741584153a2c2334a030c57b00c2332489b8153197a335466081f522820c8e22981bf097a12fc0088c0e80c333048a6832300c2336a191ccd51982003c20585d519a2354c66940618822333c66a8cc1081633441e48d5319b20184669415399aa0c8c66085b9038606f466c8cbf09be33446a981528b730c8c2dc8cc90822178c2ee8cd909be01822f1ccc12296334a2eec5b9199233048a6800f0baa336c20585b91992104466783c91981175623482a1228d0c8e6608025001e0584191816b19ae102c6688cd51aa6334c2ea8411199e0ecc2ee8cd909720fb43ce8df88bbb33542058cd11982354c66985d50b72332420880608bab33040e188d48b7315ec0b58cc108a601a489b81f519ae160c0f1873d22e21f9a261c197197d12fe0df84bd01850d762298f3c844b3344662828b00d207d42278025001e1dac66d846908de334c66c808b076e446c38e87e71eaa3c5c37f8f4f07da436c25c82ff19ae08948b7421d99b611a4669846f19b20edc04581e700d207d42278025001e08740f78cc3198e0a2412e911b0e3a3d544a0875d1e9e42e41f683ef0c02436c26184bf098a3ee465e835d1e390cc6198846d06bf276c1b9433183ee003c458421b801e11ac10d829d03ee22c210dc46b17a6332419883ff096e137c7de8cbd04361bfc392835e878707d415182a5199a331c66d81cb011220321afc23504660bfc151815103963332198c1f5006a0ec41dc83c1199e334c228866f198e336c3318cfc80fb456407b82ff00c60094007833119920d7c66583c3223e336c66a852100fa114c228845519ae33446698cd90bc6133c84b45218496330c2e990de86bf0cc4664830719a90cc6149808922b203dc17f8063001e0aa419882490b72330c8ae81ef06be01dc0378025007201046678b190806334c22c8cd086bf1bfc1af878906b632aa1afc025001e1bfc38287890e863f8c5869145197d0cc6663915905fe33248908025001e1754666835f0662148418f8321062a32f485e894b21c114862ea85b919990d7e6668cc7011e32fc290835f10951756039832b063205da198d15905fe4484012835b05ae32ac3c5878f1ec63d1c85e8331197916e666482ff2242018c0398025001e0f0c115817683ef07dc72a432f920233620fbd0df198600fc6608cd500c603b406a9159060e332c12580751ec608cc8ad8cc7062e07dc7d5430785fe0c7c18c8cbd124e333211cc03f043f235c66041c9848644847904189999e0104121821f0676334c38487070eda090c1459121212e12dc60a8cd909be060c666821f0569060e65e81cb1f510556230828f2242331c044915f19ae3cd471e8ccd063e32f425e81cb181d048e2ce85b8823f07040f140d9854a174c45840cd80d6361203cc29d00f2334411985bb0ba6336c88f8e331a4501e614e8372804b01e4668912f198245c47198025019a32f46c0810b21ad009671980cd197a458c06c80cd197a)) (q (ReplayFast.packedGroup 6 0xbc07680611936018c03ed1710fce1bd437f800500ed003e007815b00e2003c0178061193602ec66281f70d6a01f205dccd5001e02ec66884d519ae137c66c84b700c22c2a05dc02f1982335400784b701da018464d802508a6331c1488719038620a4197407d80fa1e740178071001e12dc06a806119362f4c0fb8f090b76330c4798f7d09b6079c66888e307e501f6007802f00c2326c038807d198a07dc35a86ff01da0344067802517a608e46cc8cc3199e3c240f78329217d01f637f802f19aa003c25b80ed00c2326c03e8245199636646678cc708060a4466884530e321d6431a407d805e03b40308f991935003e038807d19a20094007816104560bfc01780ed00c2326c05d8ccd06560c6c6628ccb048a3e6437f8f31045200bc06b80d502a502ee017807d19a20094007816104560bfc06b80d50176331406f81538b7e452466d40df805e03b40308c9b198207040318153198d02ee0178cc1038201f4668806119363354012800f02c208ac17f80ed00c60c7c0fb8ccb0b76348c4888ccf19a6450c3c686ff1ec6336c3c4838f101901f6203807c80e301c4664407d80c2326c012800f166a0582038c061005e0aa4084402f817633440308c9b005e01f4662824301be055465e81cb199a071465f808f00e2073466c900919b633544ad818282ab0554017807d198a018464d8243004a003c0b082ff03061bfc798913c8307018464d802f00fa331412191211f31055605d8cd107f2055466680df19aa02ec6688061193600bc03e8cc5048644840c18cbd039a33642678cd71f32100c0c44183896e335405d8cd100c2135426f8cd7161633620aac0df017633440e581cf097d037e66380df005e01f4662828b00c2326c890806301123d540308c9b005e01f40e48cc481bf335406f8cd9005e01f4662828b2242018464d824302aa060c66680bb19a201c422b845119b6334c048900882ab02ec6688025001e08ac0b084df072102ee66a8cc700fa33140308c9b005e090c1458453224224fc2dd89a719b60fac11280bb199a0a9c0aa9163197a406c0488cd3076e2c0c0e485fd0f5a10720aac07d198a02242298061193600bc1458243224204960318f92817701f466281ed0112114c0308c9b005e0a2c121912100c63e4c2298061193600bc03e8cc50516090c890913b039632f4017807d198a0a2c89082ff0606049203ec0bb054a336c0178cd5198e022414380db2242018464d8259198601f40aa821b19a105560308c9b03ea16ec0aa895b2131055671e81ef00de018464d80250072010401b8ccf07ba10347e4821702aa3d820fac663043a087a03ec061193600bc89080bb050e331c12c8cc303de335404480db00de00945e9824d1996086c668807d04aa175c0fa421b80c2326c2ec82230436336203ecccf00c2326c017824d1996448405d8287198e0a8c6668259198633541f583b3082a0ac471e807d19810ac60308c9b00c616ec407816d1e9e0f0c65e4259807e092412e844300e909560378061193600945e98249049a330c66581ef1c7a0c840fac05f0b6e0bbc85f40bb99aa00bc0308c9b17a602ec668845303ea16ec2e985d70b9a336c1478663043a087c124824d1986332c3b78f3510f20c7c3218ccd062a32f436c868f0396336437d852f19a5087e89080611936426401c8009008200fc4078ccf19861e942db81ef0eda085412d82b0843b198c22980611936448437f87090f3a1f142ac41f58176334401782a900c2326c00790d9198600fc12490990e0e1db47c28233043a22c20aec289079102ee2ec835f0bb2003c23688b0805f018464d8cc9017633540178cc5053a1764198402f99aa332405d8071001e0574017845708a2336c66982a1012203aa017c33b02ba331c148808900c2326c10f8245199633540fa8cc9017601c40178063001e3d543a588e705fe095466d82a101d6020c1d1836e84ab33240178cc7052233540fa80611936018c19d80891eaa1d2c47382ff0e3e1f8c0ae821f048a332c05d8071004a003c12a8cd3012203ac14f8ccd061232f40b0816d096e137c66b88a719b10956664802f198e0a4466a81f500c2326c031833b01123d543a588e70e3a1d7438f879103da09542ff829f0c8a09641c58ccc8677018464d821f048a332c88c8cc882bb057466342558bfe022438f871d0f221d74320822d0cba096c160421f84aa332c66a81f5199202ec038802f00c2326c031800f198e02241488d590e963c5c19d821f01d6113c235871d19b232b44768cbc843f331c0488861043e334a19dccc7011207d40308c9b00c60a8414f8cdb199a18d4406425599aa332405d807100c2326c0078cc702ba0954669809101d60a8414f8cdb199a115c3ed4255998e3324017815d19aa02ec03880611936003c20b84510fb6333414f80eb10c2087e2e585d10c2e336c2ff886282bb0a440448cd5199202ec0308c9b00c6113c235844919b10366020833a8177331c668802f00c2326c66a80bb19a63d243d28f1708a607d406c8cc50522239c6ac815d0df60bfc1228cbd024b20a466540d999a200bc0308c9b19aa02ec6698f490f3e1c54092800f01b2204c66d40bb99aa049400780911f5a3314668802f0176336c15080eb00da32f4663815d88a6018464d81f500c60a4449f824519960e8c66686350612) (q (ReplayFast.packedGroup 6 0x213e3a4884ba08a3fc2420c1d306d22cca41bcefb0d7d20ae1ba836a823301ac02781189053199c4e388218406081450f481d8dbe25b240ac4571be50c76566831c9027075c1d447f988c2348a3edc54703711f4e76885e88f9f02241448f548f571d2c3d5900a84a33de412847c38896364422247b18a361e023cdc50f02b605ec3cd80310926045c1818b088f430a2c0809123048633ca151c6b905451e6e0ad817b20c6013c0a3479187721c72151c4eb03eb07d415185e28f1f37343318de68f1b29bc4b9812915dd086e163821a85270a5c1498e348f17283437089fa8f1304748b2438f871e14f23b7c6e50ed71b745b1476982861ab4573475d826a04fc01b4601837a1802181c6b506051d6e0de8b7a866f010419b430588be0c12191c0ff06451d6604491048e9f115c7e1474b88b223ba257c549095d145628d8514856b152c15a474988a63ffa0c1c62b03051cd60468fae8e5b03bc85941b1857a06c238ec50522051c6628f91168e2f12e481346f183364012375c34d20951b6628090788c8b1af432246c380d6356a34dc0fd1a69199e17088708cb7186459246458d3628fa31ac54b1f89185e1a189568b470b642d1460d8c4637b2301c05b1de5180607889508bd3071487245e580ca072c38e45e38d0a38e2108c1cf0db208422f0c2a3046d177631282bd089e2c422eac38121ed145609f83e3096112be28a84ae8b97172c55286df1551173e2ca89e88b730f3c2dc8eda8b9717e47bf45b99b3a1f2a2d8c54b0b2106261bf818885d716bc42382ea8b0b0d2c82a813d1ded15ee0ff8203153515962a784ac89ff13fc2b2858e8ad32c7470a4563846e0a8c1b542eb858e0baa2acc37d06aa0bdc34386c48a4316542d6451987260b5c83641238c36048a26dcb7920851356229847a8997011c1e9879b0135130e10387eb1df228cc2d744bf81761a2484044759dc201f2227d0f1042503062ef8fee80df11bc153854703b6438c1c0806f0182023c1fd81911ed5030606086c7054e151c871846f0a66401a060c54708de03047e2812488932824070c6dd141503062a383811dbe15940608eec81a31af4776406f854e076c2a390e308de0344070857303220e7c03789350cce32ea037c06f06af1a041a68aa681c3151c1c081b901c23fcc334860281c30a9c0ed854721c601bc03685cf01c21a040c88f77073d03861c080d1089224d2068c0d10702151c2aa8fb706ae038430f8fcf0d860eba224c6671441110e2298d86883b06fc0ef43c9858e21021e1c59d01750e462e9907a871f065c0ea853680c31174030438b99ca362a1b7c1290f9d0d7e2a2844c869f0d4c651433b86a62c7a05fc4f90fa61f5c3ce874107da032405f81de866f22ec7b288d686633fa478d8fa4836b06d402a81b2865f0e0c1a9885486570dfc31290f68653380c2198d0e86430154059431b840a1fe218ac6e516350c1e45b8af88607143c7e342ef8ad2063215ac67b11e9087e102821f05d90ac62d380ba84c7011c078819d218e061a12cc031003e085212ac623166d08e63238f868457192c7fe422986fa41f2112c37d2086016c70e4223870e06ca10fc8470b610876167834b154d086e102888883ef1b441d441f58d0a1a3419b41ed8d2611d20e4d08d0b321ec20c4c2bd074d060e2a2815482f3098c7ed82e482ab1a5c65c414b89e63b6a092c1db0ae5037e30f86148177109480a407d87020eaa03cc0ff203901c61be8e1c80c30ed4864402f80b22c62012c6510cb211a430a400f804a0bfc05d8cc5001e32f403e802f00e23c246619167198d0096030802f021202ec662807d001e32f401780d1019e018464d802517a607dc03c8ccd198e459c14a8cc319b63c240f785e1064a037a03cc02f19aa02ec6628079001e32f40308c9b00fa032c076881d110e01d205dc58500f901e603e8061193601e4662828b052e09148ab8cc880f301f40658061193601e4666828d0536332466a8cdb02aa0c1c2908cca80f301f406580611936052c18c80790996332a03ec07d225e33440078061080e05e203cc02f01aa07bc11986b701a2033c0308c9b004a2f4c18c8325199642fc1268ccf00f2332203ec02f01a2033c0308c9b004a2f4c03e80bb198a04940a58319064a0cb4665824d0496332466181ef01bf037c03c8cce8297003c65e802f01da03540308c9b046208dc2ec8cd5198233440a58d8682a70b4481f4125801e32f48b180bb198a45c40078cbd005e03b40308c9b00c63cdc002803f0dea330c17f8182817702ec0078cbd005e03b40a98cc9024a1c1438387430eda330415a81bf1fa5049605d802f01da018464d80750312000c0924189801e458c65e4125817600bc0768061024a326a0a9c07d001e32f401780ed00c2326c66081bf22a102ee03e80611e5501f60078cbd005e03b40308c9b00c633340e580bb198a0c2403e40bb82a6332405d8ccd02ab018464d8f09198600fc017800f197a33540e580ed00c6331c18b8f6310e9054e05d806119360554124824302a6330c0f78cc482ab00bc07680611936003c65e8ccd039605546948cc482ab02ec0308c9b02aa00fc661818383de00bc06a823082ab003c65e8ccd0396018464d8063005e03b48b88f3682a700bc06a80611936090c1188cc481bf07bc85f40bb85fe003c65e8ccd0396) (ReplayFast.packedGroup 6 0x3a742198e8e804f23d40f7805101862c142f58217027205047e485d30b9a17bc2f885bb1e160bfc192832d002615547fa840b124e052472f81cd134e10446ca806b023211740fa8209076208c46da842d12ba0544393872f0e2a1e9c18280271d3a071c74780611cc508c60f785eb042e0bd40a085d30b9a17bc2f885bb05fe15547fa81491cbe07346ca899904620fc401383f312b611dc24689728463176c2f58fc904b616ec0e68065038e1eb43d78111098a24420fac08d21ea14ea061c0130aaa3fd406185f1021717bc77640c391ea05bc0f78d930759009e01381011295009e22a81cd00ca09bc6ed88631b4636f433180891f19004e47a816f03de004c43a4011981e0044061401391ea01446ca81ef00d6175c2f585cd042e0bc422e8013085a042c0288d950822249c47a89a7081616ec2eb85cd03de17ac10b813905e236d4013845703ea06fc11880ff02de0a8c17f88868547019413782a30e3e1bd43d3801507de37542188cf6854702140458cf884df021c42d423191ea07bc02885eb042e0bc42e685d71b2a04620fac1f51a1a0466048868f078e04620fac431085e3422013c0271bf6381c347852f0651009e0df80271a6e42b469e8d3b097a244434781110a6233ea013c1bf010a03c40fa8e951d1e118401341f5810a10cc4b68ea51d3a14bc347410b802610b420589a711ea249c20880511b2a07bc44885d70bd617342e9821702720bc46da810b1d763a6469f868f086614bc759410b821607d41918e9b086a35020face91086a34e2085cdfd086a344a009c40b11ea05bc4d38927082207bc028806b046209bc08580130a3a071e0f785eb0ba6085c75c8ea71c1239ec74c82f512ae12f40df80fd07663acc22c80c28217229c47a4013846209bc20588f502de269c493814900ca104402881ef00d60bfc1f88233160a19bc06d80e501d207d415188270202004c7468e0b1d5639c40e5845301121bd434d88f7021604441ad8199032e379a009c10105fe218400985331c1a0c8c7564013820205240e388cb119e114c6ed80131c01233e03286f51eaa04443948ddb1aaa36a2465c089010e371a430c16f02922e6417f806b079623cc01b810b022a071c4c286f50ae626aa1f8c2ff029236540f785bb0bae17ac2e685d3042e0bc417a895708ba23cc430882702020fc475a8ea106463812413c8ef1cfd0fc604580650e3e1bd43d38111216e376a137c081082201440f7806b21be3c2414e85eb0bde0b0410b826f04e2255c22388d28463102c47a89a7124e10440288d9503de01ac31788910be2175c2f585ef0b9a3f2410b82f107e23e1c118827104e624fc1af8945119e18cc465423185ea0bc46ca81ef07e608c406d893e87e7115c2dd82ff12ae117441389c107e642dc1ae84bd1d2527064e08dd51b9e0ed422b88631b7a37546e78663020233f24e0c45700ca021c0e28111102a1bd44a5c0ff1be9209e3d18f4f1d9e1efc799874f10c50fc647a81ef00a222442f5821705e217342eb840b134e249c2088d9500d60fc23d7c94b1d1d1eb66e88dcb19f6209c6ee43f18b7607bc1f8845d811e24fa1f8c3f10f5a071422e47ad9bbe37046eb8dd1097a118434783f30a5e1e7c4e08ddc88bb0194043811113b2398c7478dff0d1e14bc74e845d00c21eb43d787290e3e3d0c07e82ff1e1239ca4ecc461122212f474a8e6f0d1e0ecc29783ef1d5e1e7c4e0c71500c124468b5814e87e33a9475b8e971bc2244425e83f102223d324d5c089010e3712448c8f503de2242431cdc910c6366a4a2c9331289269e0b888f4929701947398d371d3a37fc147845d037e209a321c457051e198c32148f583de23d44a5476b8ed62d8204ec451086211e47c0809c93330224042808b1a4d25ce07a80ff1a2125b61d9895a91eb01440f785eb1d1625b40f780510bd6085c79a88f491df23bc6fb496d924e0524807495d92ba12f424684bb1cee3a943318eac92bb01944b684c51d6e379475e895d1cf925b67518dd91d5639d44aec0871029213e25e884e92b701a42308f5092972c1471e8d932081249e0f789271c7a364c858892712960d3471e494ba01e07bc4938891960a364c4484927929607bc02885eb042e175c16785cd1b2a01ac493808d127d249e4a581ef00a217ac10b8fc9070610440358927088e255e04889250b09249e0f780511b2a175c2f585cd042e252c167806b124e024449f49279296249c208838b11a707bc02885eb042e175c16785cd0be217bc6ca806b11a624fa4a8c6dd0dc62cba469c93311a5252e02881ef0bd6085c7858f091f920e0c1a983a68917122c82b493f8d1e125e24b893e89230c0c2488e50927f125401b492783de01442f582171abe058c74588f59e1223d2492c3c716a10e2e672838b19ce10d46c74911829206fc6ba81cd1b4d235646a8f42920313cc27b89ee91eb0d4c1d648f388a6115c2288ea091df0c8c73c48ed88c245ac0a848e388ae198c23f48d5897a45aa009c1110025229e785889182de0eb2443cf091e160eb243acd930a3b2c141d6435186a21acc28e44418882411a438c0df08d23bc2246c48d171e2dcc2788b5490cb187c2d3861090c70c8c6e641c7838e07140df81cb1b3d071e43181bd038e35ca431cd6f1ad121864308d77037a35c2430c1c5037e36a242ac3791059)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fe07b81e294671b9c56949e98dbe2b9a4cec6e1173d03a60748f5e873b0ebc1d490a7053e0e722c9c5931c61253e0fd826a927f19cc252463d811a0a0a314d02f127d159628284870ac916662cc863d13d10f963128c5287bb150c54743838c521a4c67042f7969613cc5b34275933a29ec27a8a7c841b083413a8383129e0bdc1ee83e505a922962a48a8e8937126c4524a2b840a221250ac2d505ed282672a907b0cd925ce12189728d5f188c35748e38202238a3b4c69f0ed1218607f8860888703dc22149ff833e40a23c7cd070f1d122e1bc848a8f130c9c3c449ef88a233f218dc3470635072631e81c8902b0a3c40a45df8dfa177a4bdc0fd221901e60e1807890c3114c800483b90c213dc27a897a904f209c21580e7124220ea4edc05d07d1276635e86dd1e4e13cc5ba49c183b6429a138c271215d26ae0bf898922c9269e4dd84f7136d267627b84f31509266634f86a1158926260c0811302fd26161628ab292fb140483b4973851641824aec6a10d3a2b52431c86309ee28aa4abc2bf22a925566a48ced142a365a0dbcb5b036d23fe34e88fe92972d3c27b8b86928b21040e9893f92420be249ac1590605139e56984f71585118e0ed81d709cd035606a80d301ae0e7c23a421188c60842493c13d05a9249633985b29223146c6d649038dba29b2480c0971a2d23fe34f86a1158d216e42d827c91ef209c84248f58dba2b922d0c6950b41145e28b85b091e7025c094800e91df1af465b48d58dba234e3728ad2919f1b74465c6e513f922e636e89d691670df41a9839707f5229e053844a8373015c02d81b891231af479348878a9a3b7243cc2cf0282383a070c6e301c121d6072839d81a60b02199c9010739079628781e482af0d341cd81570665218e5a384f5167521867b4897c90b72ea4140420f8266083a429c20b0b091e3e28d90850f1e36b2427c5410da5008e01a80230429212e3728b86907736bc23388278912150c08ac38f022a14f2400c997149e025c59047f781a626722eec37f0bb906de0db8b3c873b279427a89e6866b0cd419c839d20351ebe13e86b7050105161a481448f5b17c41d5478f87b619823aec6e31f11159e2b3889e8e4f0e6c075471f87f21c721a5c383059e39b41a5820905ed1bd619f88588c9f188c429458d89de18b212ac54d206e194c12a8b9b15c216320aac54b02a91936326864f01d51ade02b82168d5f0afc336469b858a3412302c7e90fea18122d0c4870b4110ce219869b086210bc697469b9d0610d469844339a663a242198e848aa3154445944978c5e27a200dc01b092d124600d84908c07006c301466180361d7218ec01b0639161600d85848183006c06045a18036168223ac01b08e908ae00d822a805f006c0174627803626221d0c01b074117c600d8d1a8bbf006c835439580360e5216ac01b05a9176e00d8acc87f7006c1fd45d7803622e22e6c01b201114c600d8ee08413006c104420f8036083a075c01b01d500de00d80368a5f20043fb41c78d2e071a0aac62b02a9147634b83852125138e758853a8347068c33040c3a1f6030c3f944a7803642040ca9067084a18640608613201202860508d7e8917129c06f44858c3a109405d86130b3e3fca23dd0670d1202ea23bc2071a09117634784478036177a1f9c50521090fc62a28fdc86c3138c35b83fe865b189c19243298c3a0c962a5907286470e041d74305824e01c217ac4531a4508ee11d8bba80db0aa4035c09704d9006e03582f50dca23fc00d893480d70d64036806b0a4605fa17ac2f50a3e240a17ac90305a715042c842a38a82424a14ac54320fd09be22983ec8037426c31a851f0bea006a132c1c303bd08c61208ca683eb1abc36241c786ee09520d7c25306c21fa2066c51b019905f61be8d64819b20ec346837d02820d4c77b8eeb096203340e381af082205f20e3c83b0d1a0d4c1be81c703e9080636e8af883eb145482a83db0915071e169883a833f1b7424241518402067c0d0819b19d504661cd83a881971b242c440c38ece099205eca450dba291a030c2f300e1009e39e8d4a802701446ca81ef00d6104449388f5134e102c0098287018e032c86c88790b76175c2f585cd0ba60bfc7e4821702720bc4030845d004e02341388db5041210b41d88925017a030c25e895507dd030e0618e79052a3962061c289051e399a05ec0cb017a04640618e750512399208cc7a31e9e3b3c3df8f330f1e11ea013c06b00a207bc6ca88f50816004c14390d910f2175c2e685d30bd6085c178892708ba269c0308fc904b60bfc2dd80cb018e1044013811902a23aac74d8d411096030a0a8c15102223ccc46a87271d2234e43868ff082a3376c6e9884f19fd046606580c7052a04640a88dbd032f12f4476415182223ccc46a87270e1a34947f88e608233370c799872f0f4e3994061c35d216e3a4a030c2ff0b76032c0638d9503de11740308295018501866f18eb900c23a9a061ce6f1b82398c030c11111a9009e009828721b221e40f780510bd6085c47a82f500d6255a009c8f503de014403580c31e162c142f5821705ea255c493801301863c2c17f81ef160a16ec08c88f500a217ac10b8133004e22dc09c839b032e3f2413881cd081610442ed844711a6018415180f501fe342a08cc1cd098a255418240619a6e) (ReplayFast.packedGroup 6 0x27ba242c6fd116511ee253848508f516362298e3a84c706f413141c98d4607222b3c61f14c640ec2f84189862a062446543c9840a1af41e482c7111202b20c4c6bd0dca3bb4056910f03122b4a196cf2706370b841e785b50fe61dec442878d065a0bb218ac31511960c6c1e4414b931a1af40a58eec87931b9457c431b8d7a08141e483cf196d052e0d8814a85df20c42b382ee860f2f346318249186906261a6839303110a5634a861f1549052e2c6829506361b74333814b0dca19cc3f9877b1ede0c1a339c6e50d7a3bb433390a10ce317bc5c3458d8636410c35e84370297083418d9043052a1b7484d814a89432a8c37185ef1559052e0a58667094216344a886710fe61dec7b7897515d519c685085ef164d1636250814b0cce163447786e5079e0f244ba8af88b1b12840a586670fa2130c40f86730fe61dec17286710b1a1afa3e8ca37079e0f244ba8a288943052c2508b0712f2228c2798983161d128633384a10f1a1ddc3f786738b6a19cc1e789ec8f1b3dbc17688b70f1919ce64f83cf0ce62b72250ca3712be0f3c0948d6a8297271c5418a1f14f20f3c3728c9f15321fc43e6814b151a260c2c683cf0942068a14ac20d052a1af413b89fe852b083418d90430dba21f44008a4f20862a7c50181ff052a0d3468b42958fa2442c14a487d932e2a7c5a588a313060bda18dc9d90636233c10688b50636067c36e86e50d7a2a645698eed221e2ca45c64821840a286a18dc9d90636083484d86dd13da26c450189e313ae271c1e789a7108e23aa18dd09b04ee276436e88b5041a277c18d8673079e17bc4a846738d7a17bc793431b841a277c18d88210b6a1fcc3bd85ef0d7a1b8c6db89cf11e90c6e4af8a27145e287c51b8129079e0c6c339887c93bf1b8c2f78b9e92970f3c2da48b5929622d410680cd0dba067c34dc6bd0dca235421b8b870cce1a6a4e9cd612216345a4a5d09b116b276445a447d851e11f245ac98d041a252c4c688fd041a22d44ef49a79362280c4e789c6916b263436e86bd0dca235421b88b5148d252e4e9819f15fe269c36e894b0cce428257fc6dd129620848504a43811e024429d49d98d7a08a41a7813905a224024e9c6bd0fe61dec36e84e71f2a10dc4e789fe813b03d404e49bb80aa1882106c20d100709dc48143838dba218a106c90321360e0c40185f5041a260c45cc6e313b1200e84d820d0bea22e44014983869a1e6a413c8f7210a36b41dd882690071b7435e880291731af46db834701c1200e3718db71e4e228c4d0455187023cba27bc34d20c50e0e10683830bea274a1c1c3830bea200a1c1c5f501c21af445c85f507061544776438389ee22e41c38382920717d406844f78bea240c4c189bb09ee22d24ddc9830bea1b8c52149838bea240c78288b509de1b743718b5709e62bfa27bc6e30dba13da4a3c61b0d26221a481c5f5137522e64c188b91306251c10689029307251c1a2820d0686260a451c1291146387c35f49478bea1b8c47a894716a222425adc5411f612d4610686e30d4e1b8c0688d150dba1a84832877b104a1afc09487790f9a2aac2778aff8a8242245ba49d38dc62bfc4e9834514d12626208840d030226246434b498d7a2d1e4c68eec967f0dfc427487d825221f483249bb841a36ea401c6dd1005251e2fa8b3e861f1b941878947137522d635088b5087129761a28a5c967f426c0684b37966e2cf61a28903868e240a59bc983068622e257fc9d31385260e36e89c6865b04a44b8420d841a2bfc821832d05a20d3a196c6bd120217d41968eec92031b744808b37068a2cf2480c9830dba1b944808af11635240636e8b3f168e1b94114835315e2442c3dc8a47040624025a3caf113fd2cfe36e8b36967b2bc44694b3795e2232a4c1c98315e30d4c1be83af02fa27047fa4aed8dc62d5c0d1895095bb2d3c5a589ed21f228da099c133027a00da302c60521f50f1676483c489e32bdc57684f115e129161c2813906a608a41d787db04e3015c1384a438dca290a51dd09d21f1276e4ed8d0305f527de51a8a3b09e2291242bc35321dd14be42b852f0c61142624184f10a1108d611a8e3d2211279e7bd8b48841b0d4c10646ad8d5a2b243548adc8d5b1aac3568b6a86670ccc4fd89f309e227aa4efc6e513ee277c0d189e6930326444c084f1130d2a3e12c8a8e965b395c84f498d8a3e0b4a08ac1150856263407389210a712c2e5858b2c801f33d46a8800e966b00fc84c4b1984561842223c447163200da55bcab716292c9601b842901812c862ca85c4956f1a2465a4ab5879e396c2d642ef85de03aa305c5a70c15196655a8de88c17182c5474651956e2c022e1c5950b8642742d7460b8ca2111c30580db0cb12c7e1e086148c43188413e44f796ae13dc5c84b1d9af23dd232cc5a5151e3b2c32c4b1988464052588d02b161b1b7418a4b0b879e2d52584cae50dc22b3a57fc35305f92bee7e4821c95df233c3c54ae183b60e7a56ac66b20e52b362b6856b0a612b1e2e6866c958b1b845684ab39e0e437c1d34aa99eb60eba165c6fd05952a962a48ed4804b00943084a8f8c22184c048844686ab0df41aa83ae950b0a2c07c824311f529f67848f0b074d296637186dd14b1204e1a98a6e849b05fc4098de8848b093412582451c2121a643490fa94f70cfc537c37d075d)) (q (ReplayFast.packedGroup 6 0x206a2eec08919e1168e392879d098a117c5a28d828b2f010403b912301ee37c22a7c483156914c6237871a89c726344ff44db94061b74500449ba01e05da210c7b10f1e12240108ec90c410c5638e83f50cc10bae35c8420848f142c31682ea8233263408c42418e8e138a08cc2410bea0462120c24b1dd90466125811913fd06a64cb8a9f02522d2a08cc98d0231062e0f7818a826f19ac2fd4119893617bc24d833f10b204640d28137048e410c2d5822509360cfc1be8aa900462acc06681fb0f161ee40d48cb70c9e0fa48158097079e16d468f87f304821f420a8c225062a136a08cc247026e16ac08c808f003a00ac046886d1132299c1028531106220fc0a8909b028d14c61238119026e3dd2271d10b03010e5e80b85b48233263408c42eba136260a08cc247086e126c1238137067e0bac2a8811910b222dc15f85310d4a0aa40d484e3072e2bda271c1a90dc22c041cbc0c3015a186411584270c250bae24d8247026e0cfc42c8397116e26443528af709c632dc09482eb0b2a2012271caf70d4a146c402859505d6049c84243978d4a1ee437084e31ff204a445b85ef072d138e45b86a50dc2146c2d19085024e0e5a24dc2471dd912463d8882688eb18cc302424b8a463bd2123c6b3159509162a284e2836711d40d9423d847a20844d6423d8406081c4e14231847a09141188ca4847b091c11e824b195d11d637384478dbe27f21cbcb01072e2e9a211cb4d0dbe2d3a210c2db19510fee57a86df15f10f2636783ae82330e0408c439f8c3a2c7c21183ca872f16541754395952e258c540436d96620f3c5ac4137931a0db409b85ab2086413410e80710d7a126c0fd8127019a1b7435e86e5196e2d8c58d8aab079e272a1b6c36d0b5604dc45982130c6a0c3a1b6c27711650c560ad8303092208bc2f142ef9c36172a139c619163106e63158273061d06ce2508a0a831719bc86f866c826f263437a80d0826310440c040ab81562912084c239005229142d58239015600a2071c4070bcd02ae1c0813906a60bf40558ce9204900a659b802881c33c8c1d440a58312180a014c2390052029435e80e11dda035615e8848814b038411c80a5018a1af436e88cb079210da055c1370155029635e80e11dda00a411c80d50c3a3b0458a838102620e5c0c580d7014a0afc08483fb02de038a0c5c397162a18741ca822b084104c62a9838121261a0403e836d057e062c18a40d5847200a430e8ec105de06e403e8b43162a03542d582130aa60e048498681062a07540d981b5026207e422343158c3a3b0458a822b084211d2177c0290472187476190668373076c1cf82a72189038613b8238805300a435e8eed01c213bc316823881c300a435e80e11dd9062601a8e6a81c316ac1f8802903121b7437180e10e760a5457641899b7600a62d5802906560fc2014c54f005206e436e8189110906e62a782bd047201f42d5838107ca177405185ed0b9a227a014c5ab04720e042a783e5057a052c03e81b9005217b432486dd072a0c5444240298c4a00a20dcc3810a9a194c0dc867f207a177443280a30c960bba2a7c5ab07e3084c0a542398dba0fc411c86350a9e0d14465454f847218d446a45178c6a3bb2273c34f124e08a21f8c6bd07e208e434d849b8c9e3bb21f8c6dd07e2126c27386e511aa443c4fe44e78dba221424dc2390a2e1a6c1f886bd0a9e32dc36e84e7093640d22a7c69b1845126e16286a10b2e419445187770ee21fbc24d867887e308e4344862b07e2153c34a8ed487e31a2436e876907e23db411c86dd0a962d4c4cf884511450fc63c6823906fe20d41f844e792e2139c4518ac287e318ac2a2842507e219fc33e8537209243140ea88a704551da634485cb1b7608e435e8437106a0dfc2a590930bda1a0433e864b0ed23d2c5708e688d131a243c6c69b01a11a26344869b8c6a08e2344c6dd0bde1a6a245c37f0c560af477e447b8f263cea06fc42501be122c344847a8ed3242443890bb072908e62d58239131a2c32250c6e113f108e611c898d0dba232c1a288d28473263435e8eed131a0c3c11c86dd03f617bc47e88cb1096165485088d50fd208843f285c50c5e17b211cc2390dba033411c830f004626a44c68ea91a061af43dc8cb7012e0d4c64e449786fa1a5c1514239892e08e44a8449784721da4250849704720c3c0fd8fcb058a1b744448b2a89430c3c25086470bda084a250c2390ed2125c11c830f03f63f2c1628d050dba2c9a11cc6dd0f1a1b7418786bd092e08e477681fb0dca2354162831b9a0a19c211cc30f0472084c14a831b01c10cb6163898481c31b8c35e80e115ca443c49d431b8656084a11cc30f03f61af4109832d06362b0c4f682c5221e34145a98239169d125e36e84a1061e07ec35e859521421fa43f282131b6e0af4312866d14da125c4e3428393760a0a252c3cf0949168e34a84890b461e3a45ac20304d50c3e0a58801068e26341879043184520064c688ce8ed320041a3834313910c3e0a5898d0ed20c3c1978b488ed3052c4c68769208622ce6118347119d22163728a9890fb081c04b8d188fa31d9c136450d8a1a1f42400ca5d13691f464de834514c91da60a5833f0ed22cda3c6cb3d138e0d0c4eb47698d7a3b344804673868228aa2c6c2430b19199e25b876884230a6c10844a7876a) (ReplayFast.packedGroup 6 0x32471f8d1d1bde391426784df1c9635f42c181bf1062358c027825f0e1e1c4439487d70e8617a427c841d1b6612640cc902f19bd097e7248ff1042f097c71a40c98006390c0818d1d008e392421a84b70e921e7c38a870d0a19000e724800308a6014e2018e44800739240018e4b081e32c40648dee8007000c10b84ef01361a1c34680cf00a6098c27583b90bae176c78642639bde040c68e8053096e026c72480cf064e137c72281631ac6068402188511c8e0eec2eb8f0c842f000c25b809b1c9232c46f782171afa0c9c26f8e4511c21d0c13181bd1b660da478642638b0603b40f142179c9237bc2c180ed037e3e0c08fcdef037e12dc72480ed102200140634003800637ba06bc21705e2358a001ce41000632c408383ac800707040018d1d1c9203b401d80c9018e392a001ce4901da040c0828cb11c7e37bc0e080c91c96031c001818e8193133c2688e44818f160c6a2409b9c9203b406382631c9611ec658809b1a3a37bc2c180c91c86035c1df811f077a235c72087050382350a1dfcc3f08ae114c2288e4f1c8a391c26b84dd087a22f21dec0d7013634740648e4300b2098c725847b196237bc7248583020a38fc06380ed187e047c46b8c1f0e12197433187c51c9e11e47f9842d077a172208fc0d7096e03247218def08f632c40638e49019e30fc01e803f1ac6384c37b8e45088635f427084d9077d035e72486f71c8a114c04d8d1d04c6392c23d8cb11bde041471f80c7023e235c001818f01ae39020c7c063038225ec0c7411f9c92098c7258def0b06031c07687050e86035c08f8e4081af035c16981248def2154064c2631c9611ec658809b1a3a37bc7248583020a38fc06383170b2e1c1438487430f8a21140648a3e8ac31144723409b9bde11ec658803b04c6392c0638e490b06235c38087050e121c343a187c50c0236cc04d84310f75026e72480ed013611e4228883288f7098c72580c71c9203b40818d1d1bde160c2b08e43086a1bdc3e88e4708a211ec43346f78206347472485611c8610d41318e4b1bde160c07688810e221c4c3a187c508f203247f445618ac210147224561820634746f782631c96031c72480ed0dee10c472385331b6606740de87ab0de2061c6b181110ac11eae2c187311e511bde72484531bde040c68e82631c96031c43087bf0f7a3d3c38a870d0dee358c286800907da12f42b0c1631af914360818d1d0ac237ba131c0c7080e39142868d1d109620847218e49086a098c6d985331c8e1eac25b87f684c7392421a8def04c6043c4024821881e212a3fbcdef1c92114c07687f70aea11e43de870d1041212e06384071c8a14346f7874b9a3a32c4724845301da1acc3a087bf0e9611e430088498862203e6d987bb8a66391a3a5c5871c911586076809b0e9620ca29ac453086a2132268c4b709a2110c6be450d818e101c18b840d1c850c5e6f781051c7e040c6588e491c8a114c03480ed0082348c03b85bb0e123d8c3e2850d0cba198c7278ff31c82070418b8e348a1b39246f781051c7e114c03480ed18f2391c2998db3037a1582063ce491c9a031c2be8dee818f39340638e450a1a34746f7808500d2392422a80ed038614d403c8f550f761acc23c8cb1086a1f7e2088e428a6b14d40e18e4908aa03b435987bf0fbe3e9a286c0c71c8a1434726463b996208c459a8e128a1b37bc0e181051c7e01a4724845501da14342d4cf630ac31f3c71a450d9bde070c0828e3f00d2392422a80ed0a1a38d43e785a91e9e15822d4cdef0206359c65845619c92041471f88e31c9e1154076847f0cba040c658880f0b7644e2286cdef020632c472480ed0a1a2122063c84b018e3474286c1050a19031e726884b018e14d665881070a1b221471f40c78a1a391c0638e4908aa03b461f8def0e5a1bfc38287090fba1d0c3e2847908fe10d4721855f0ac212dc31d90970802393c2d48e4b0a6a22ec0ce8db28a1b392422a88710f7e3d8c4428e3f020a041c2868d1c910b0a2471a48719c9203b423c842f10ab100c721484b9c92393422a883b1a3a040c0828e3f108a32c46f78e4901da212603187bf0f763d8c03c800300ed211672480ed08fe238c32e8e4f0ba244e241fc4011c9520ee6f780851c92393422a883f107601e241fce4901da1bfc3dd8479086a390c20290b3196120ee0318081196120ce3e88e46906306848088da482d705ac6be48218dee20160b88d628fa306742998db28a1b1cb4658418f8e7a03e47e84029823200a4286401b8036063c01b47b1a27213b442d478d832a2c923bac5b30f9a24fa3b4c63514891cee5d386e1131a2e12360c34910b11936360864c8d471aac3518ae68e37174c15290d88d673d8c396439782520e5a32ac34714c116fe1a0834515150d0e4f983431371005e23085bf0caa24bc00b800722560fba037c89500dd1a962e6808d00dd1a864d786a114461a9450e46a19402288c52644398556088457e8438836318641ba82bd036221543d78e5300ae3b6429680c08d3708144b287610eea1fb433286751d0d1a2641d898089ab10d438987c50e1e1e647a783b306ba13541ea85bb0cba16ac2fd43bf82260efc30142318462224a33ccae70dbe17d4571466b89063c62329c6df15c5192e10189d48c93081c80646338c62444441945c78b2a171a2f1c451085e))) (q (q (ReplayFast.packedGroup 6 0xc2ba80fb022e002423c409d8e5a1c243e287050e8603bc001857508f211542288e4d1c8e14cc04e8db2823b03242c88002822f031c72480010642000c2ba80fb020503b606380030aea026c8918f9d1035031e0018575033203b468e81ab1bde36cc0de81171c86392407f81df0e823d8c89180c71961045e001854d022e32c40b88590822f03b468e8def035636cc0de80030aea066472480ff03be1d047b181ad000230fc8768e1304f22882081c42d087a158423c40ed800606642ba80c7196237bc72480cf81de1cb407687051c9a1d0c13240c7800605c4316409d8c0237ba027c2750729009e14380ea800739240648e4b009e000a004c4311a39000e0678e430192392c7248def01fe000c20281631c8a35f425e8453037e009c3ce872507da00540a740039c9237bc07f809d1c9a033c72180c91c9632c406380091a3a1cb407687090f8a1f4472384510005002607f8001011a0c84216843d1c8e022c22884790f7e1ef47b1871511ae43b40048e1308363d6c44e8e3f0b9a063c72040c7996239246f7809d1c9a066407680c71a3903b607f872d0e021c1438687432196180440740c7833232c40648e4b1c9206ac6d981bd1fd21d0439f8f630e66235c0028186813b033c72180c91c9639240638199013a35f40b18cb11bde03b425c805281db22ec3a188e100a5027672480c91c96033c721809d01da32c204ec0c7033239240678e43080a391404e8dee818f031c6f740ed80a603ec0e68ed30b4638da063c0c9019e390c06380d3882205fa063c1c31c9203fc22a80c91c9615dc0678e430002058c658802f08f210b48238d1d0076031a017c1c3005e1f02067c0c91c9639240698e4d0aee11546f780cf1afa058c6589123066e1c240cc87c50136206a067c1c308aa15dc25d855f01fe1f643f187c10e8a11e4067841c81a737bc1e680c901a635f40ec8163082a11ac80940d381a639240648e4b0b0603fc6a540d39c92034c65880c91c961d047a7902308163912069c149019201cc0bf40c98192101c72240cf8332026a064c40d02ce35f46f78e4902e232c422184c51c9a114c07f80011c86010489183b31a461bfc38087091ec61c943e285351a3a03246d981ab0a4e14cc0d38fd50641032622184c1098e06fc03180ff010e044479986ed059a166c40c8fb90efe203418640a58fa61d2204ec0ff0afa168c39e841c8137000421684350642347204cc1c3147d01be28d8dad0a36392c724849900020f7c2548411080632c4722806f1a3a1ecc190406f8e5a1c1438487430f8a01bc25c8e4d1bde160c300884910c101be470879709f2013e2c18dee808b299c0524007886a132a001c43108f1000600180071b66000468e819d1bdd0006000809b0d1a001c29c85450da21b346d78db3000606646f7819b1ac6045c8858d0105e20a0a003c003033239240008e4d08aa026c4208e41039e38d40038d1d020604146588e3f1bde1d642be802f8e8628fa003c09b000606644208e41000239340e78e4901da37bc2be804503c5000e6f780031a3a39240008e4d08aa026c076857d0386013c720802f1afa01bc72180070002393426284bb107e3912037c43514222202027c0011c9a070c724857d0006347407681df008b000472681c31c9215f4042845501da1cf4149883b0fce01a472240039c9200047268455013603b40828def0afa000c1d6802f83861e2425b80078abe1f8c3a281de800739240008e4d1bde15f40818cb101da35f420e87410e7a3d8c2d1859710aa3912000c09b000637bc06480011c86001c65880411e72011468e8def009e36cc0cd8d6300aa026c08b80011c86001c18b8cb10b2e1bfc3c9802f1c92033c4338e4707820b544888d00809f000472180071962165c37f87931c9214cc12f40458002390c0038cb10b2e1bfc3c98def1c921f4412f4007805e00046f7809b01a6040c68e8007033a06846d98d63024240bc027814702e236b2017c0011c8639240cc802f020e040c71f8d1d086a220438987c50e9e393c03783ac805f06640008e430136000c6f780c91962010479c40078002390c04d80031bde032472480ed020634743778880800300bc6588001081e392a000c02f1962040c68e81071c7e026c0018def0192392407680d30b0601140cc819d0fa236cc72382171666114404e835b0002001c4a08e34808b00bc65881031a3a026c0018def019239247f487450f8a026402283b907763914723843110c102667248def0136000c0648583005e32c40818d1d020e38fc10b8098819307040df8e410f1235f2022c1031a3a026c343868d019e30fc02280431c26358c08b86c2805f01cc01780c902fd035e3ad8db2819337bc0178d7d037e01cc0318e4901da100472284530e96041402c8e3f0b5201cc04d8e4901da01dc31d803d03e216dc06b402f80e6018c6f780030136392407680d30f1204740b08e4105b203246b18181007a100403b8e450dfe114c3a58105005e38fc723808b12f5032604d800301a604740b082cf05b20b5c3c48e411bde39240b388e91c96391c04584510192066447b8c86819307047248fe9031e1d0471f86b3020a3472001ce49096e000c72180c91962448c37f879d0e4a1d2472284cf09be392c08f8d7c84bf219c72340c98006390c25b809b1c9203b406981070206) (ReplayFast.packedGroup 6 0x3fc0e180071c8e00041db800b1c86103472584b904de1e8c7a787430f7e010c7f4400b800e391c1db80091c9215f407f845b085e023c23c8cb10f7e002c7a7826e8017026c004c0071c8e00242288e488013002c72081c1000e391c04580031ac60024658803d01ee0a4c02340098016390400a800905260132004c0091c96001c72380031ac601a47228e49080a390c24f842f005d01360058e410382002472580071c8e022c3f3873d03c6160c724404780c63c4c46b40438332040c823402f800e391c1da80031ac601241e987950f26106200ac0ff1c91002e0048e4b1c9a001c72380031ac6000472480cf01fe160c68e808d0b9a393c0058cb1007a023c46b8c1f1c861bfc384866300b21d5c3e28e3f020602d4138825b1c6a384c006c1eb0459002e0678d1d0012392c72480ff1c9a001c72380031ac6002c72284111c8610bc006842f1fd9002e000808d0b9a393c0ed80071c8e11ac075829f1c6a38fc33184a7001500262068e43000e391c7248413196244fc89140078006358c6f78009000e3472004c0471c9237bc0218e4d0afa115400a8e4501fe10b40048479081200bc6584043802a39146f78009000601346b140158006358c6f780431b66066c0de8087002a01e40238e49085a0244000809d050e03ac0ed82931c810276229806901fe3e8c37381e0808714cc00ac0471c92005472184531bde03fc2168e4d0afa11e43df802f1e9e010c6584079883e011a026c533081236cc3ad8cb0808f01346588b9b1b6a011c00185330a8e088a026ce49002a390c0238def0006358c89186ff0e6214cc3788db2808f37bc72480ff1c9a070c2be81e3002a390c00487411ec6448c65880c9002a390c3a08f63224632c47a78e4d0087026c3a4402788a6360c262872f0f4e3ffa00ac40d00130054021800900171014721400980f2010c0768d1d002a01340138e4d001636cc72580031ac60004059843d096a39247218577093e011c27c84fd096e1af400480bf0d11011e0018d63021e1f5439080bf1f49010e0768d1d002a01340138e4d1c96000c6b180011c8a12e402180b3085a10f47248e430e9244a47f64043804e39347258e45002a000c6b1800b1b66043c0cc809d0fbd00560138e4d082e00547244027808e009c0768d1d087a390c724842d1c96000c6b1840b1c8a3fb43cc87bf008502fe0cd8dee804f000c6b1800b1b6603b468e8027009a32c43ad8dee804f009c72180ed1a3a00040598079833237bc0018d631c96002c6d9810f037a0cc4724402781da34740008c3f21ba149484a9047070e2952005c00b0a663932006c7990f7e2182005ce4901da347472584170006358c2bb801501de37bc0e180bf01fe077c3a087450e521f145898d7d03a2046c0058e43087a205c06b8091000203ac063842a801703fc2bb81c303be1d143e287410e461cf404884170006358c0008fa5102e002c00680d7004e01e2077c0ed1a3a105c7248015009a392c2bb84550122000c6b18001033236d4216843d1c86012424f80ef08f21efc7a787290f321f5c38b8b1307a60f5c27e8e451afa0ec411c846520620d842ed833481df392407f8dee802b32c407d8014818f17f4143804d173600dc12d81e710ca38d412b89bf018d02fe2bc80031ac60ec41dd83c11c86391424f84b9017d03b60018d63000e37ba067c0031ac6001e0d08006802b392c72380910006358c658803d00c60004724857708aa01dc60f86ff0e0a1c243ce87250f521e5c3e28b1308f235f421680d7019e390c24f871709f2391425b8f71212e17f484285bb0ba2005472780eb050e422c2ad800911b61f9a06bce4708d2197c72740cf9962392c72480031ac600f403b86ff0fba15dc22a8c1f0806391425c86df0ab900560018d6303a2035c6f74007802a1044003404390c237ba00accb11bde39242c380ce800f392472188810e1e1c8c43f8cb10006358c02180ed1c96001c24e8015025a0324440870f0f323d3c3858435010a01a41d9874906ba0f5437486a903fa0b2478c40158006358c086816a800f2204387872301ea010c0038015025d03b6440870f0e4603d424f8fa5002a001a064c4091c89031e1508e3f01fa0772052c10d098a35ec6c1409d8e2e264c7d2409b897213140b58e4a8013147c004408fa2463e742f1406f811611442178ec4808f000c0c040098006102c0c040038002000c06380c90012390c0378e45008e35f40898e490136428c0b18cb1013a03b468e845508a202340d38d011c9a391c26f83c106961962023c08f1b6607146f780091c86032406380030aea0004724809b01fe029468e8047033a3fda052c5b10641023e04780c90b1e000a047c08f00ca01bc72280091c86000423581d50a6603ac7238287011637bc0df8e4908a203fc50b406f80de031c0018001022e03bc68e81a7014a35f408981551a01029608b8001018e03bc68e81a70c56000c2a580c91c96002472184bd1c9211140528db30a663fd208bc001018e0c8468e80ef9c92032472580091c86031c001857508a6026c07a80ed08f232c43df81631e9e408c6be40098192000c08e84031c8a002472385250b1d00260638001023a110468e80030192392c2ba8459076e002465881631afa12f46f783ed01e21caa004c459018e000408e84411a3a1cb438487c51c92)) (q (ReplayFast.packedGroup 6 0x163c1d4855507121b6a05dc047017604c20bdc17b0bee267205dc10300a6003c36286830b2a05fc2ac80cd01ea07ec05d85af0fe21f340d98f0f09062ad458b41b38dc2427c5ab417f82fe011c54a417f80a616540818047001e426c0f68a7f0a9e29d2098c13102f617dc54d417b81ea17dc5be41318bee24a2096c047155a03d45c84103808e43cc5ba8a8902f603d61be86c50d0e3bd42c783a9075e3b940ed90a70a4e0dc2023c05303ea3bd402385f901ea0b4c0238ef50bf22c2207ac0f50305011e36f804702061974029812d0365011e02390f31dea163c20886588207011c8798ef508221b9c56980c90b1d011e36286851dea011c36f85f715b2275c1028a330c5a41444b88ac3072e0f3c31a8aba808f1b9c32e8053001e1b1434181f521e63bd42fb8103008e06cc34290510261011e162822102fe00041c880470d9e0dfc3198f970c222922098c2c50dbe27d44f68a030906165455a847713c60ad44d8410382420d04223405380a607d40818b870dce17e45d241038dc21b7c2fc8b8280a7426c0fa810300a617e45a64053820618b402986c503ea43cc77a813106fe0ad442c8adb123e2c8c2c783a9075e09340ed8a05056e10448a38db50682119c21941318bf2040c029800f03ea43cc5b48a51090607b459185f7172a081c0ee41038bee014c00781f521e61b7c5b68b4f172e120c0f68b2703ba0814503405383ea040c2fc8423019a014a081c1f521e6040c5b685f90dbe2da2081c00f03ea120c02985590bf217dc0fd810302622e0c5ca863503ba2c8a098c1f5001e17e42fb855903f6040c36f813083bb0f3c4e584a48263120c5cb8b8702621fc43e684a50c6a2c9a098c5b521f60f3c5d18329164d040e37081e080a707d4081400f801e1b14343812720e207d40298103954617e40f140538262003c09381f500a607740f5405380a604c4007812703ea0774370810280a7049c362868721e63bd402941ed8a963b920f5c99b02522d3a081c1031315078e36f8aa083c31b9c5d241818dc22d720bdc6e116bd003e00786c50d0e049c8798ef50262010c029c17b1dca42d436881f706e2014a098c6c50d0a049c09884b080a73bd4854817a808f178472a83a6801f014c094800f008e049c09681dd12a504b60fa8ef501e9014e2fc86c50d0e049c8388a95001e1b14343812720e243cc02381f51dea18b44b5818102f642d40f089c6801f049c029812d001e18b4362868720e217e436f8966801f014c096800f0c5a011c09381f521e63bd40c0817b216a0782007c62d0d8a1a1c093907121e63bd44a4818102f63b9485a854b1b6a1044548849f001d04b6029804703ea3bd407a85f90dbe04b207ac22101e907861108ee50a9607dc6da85e112a9014e36f8053025217e409381dd0dc2263a029c6c50d0e049c83881d0808f078c2fc8ef503c2011c02981291039014e0f585f903c63bd402941eb8d8a1a140938ef5095e17e40f186e11115011e77a86c50d0e049c83881e30bf2011a0f1c5f90d8a1a1c09390711dea29b43428ae503c225c40948ac3095e28ca0f0c12703bb0e04362868721e63bd477183af02f60a7c85a81d712b10746370811c839f17341d541c5827613bc169413b870604ec084819f0ede13d437186dd0bea2e4209dc4ef0f0222dc0e2813b09de209a0e2c4ef210906f61a68858835b07fc51c41ab9ee603f20c3c221030d068602f8fe483370424568419382321954564418f8b2a19cc102885c830f08d40004183941604b4250417f868210e20b8c0670bb905ae58a827282c71a54552400986a600220a9c34d0a31053e47f86ac827304641fe412f8b3e182a096c44902431504772411f94822b4208eca95184617e454b411ba1f242742cc41178dba2b62089c11906822b8a087c2ab03fe094433241038252010a07ecdab01fa17dc57940fd84960fec08485f915ed03d61a080011caa17841d640ef87560ea4154833f049d02d605a8a2481db0dfc52a40df916e042206bcf0b04f9033e0ba858a8193147c32c40c78d3e20da059c05500ae054a050ca0f1366269410389d0812b20a45018a4f03fe2a7a03cc5450c46028403c80b3012a14cc04788ac817f1a8461540798c46151403c80a1017e17bc06340a18c4615142128ab7097e0ac4309878d0326028411540c78c46112c56f87c2817f06440478b40816b192c56b408f8d96023a059c69719c502765f380191869026e36583aa80f3188c2a283790da621dc0c18079057a1a041bc83e50c460a0448480a7158d023e340837080f3151452180790a8a0de431190590a6d01e606f8183012901b608c806d15ae046433c406d823229ac0368a2502322b9c37a865280db046457386530232275403c896f0232192c573833f0dc22b4428f85ef0e7643e43f987670c6a1644877806d157101e608c825b0b562b9c34b833f02720bf41c2825904aa2b1202cc54920e5014e36f8abe809b0e041404049a2ca05ea023c6df14d1010e65b85f91e1d00be4dc8203142500ae54b89fb06822b4200ac5911dd9002e34e86a2801300cc015803105aa04cc838400786fe07b2000c0011bdd000e2378b0280030024724857d01fe001c723845b0006358c0008e450016390c02483b5085e023c23c8cb10f7e10243cc8fd71c95002e0298001819e34740048e490afa) (ReplayFast.packedGroup 6 0x23c44b894310d60df4042808920e6152447280ed0eca1b7c1358937040617d448a408f809a20f403e8883010e021404482e1016e023c1ba88bf119a1e143c387630f6a1ce4463905d122a23940a2894f0245023e03e8883011e213c0af408f810a022434b86c70d2a1b2c349889711ca24540768765118d01f6026883d02be0214044837f052a187c47280ed0f0e01f445f884f0d2e023c5eb8897032a34040948bea80fb0dfc0af88cd00f903b6026883d02be021c042873920ba01f644b8697109d0136076807d02be250c36f89370c4a0af402680a3113e1a9433640ed82be03b4496888310d604143b48896820b021404481ff020a1d7c1354105820a24542fa8937011602243fa90691285041604280891d7d03b6435888302be251c48a854d07020214044820301da0c8c19f8105126e0aac34d8267112e1d8406683290fda23944a588d0820b022428e90930426309a076c15f128e24544418203010a022415482670ec21fb487c891d0bde0224042888304060aa4133875f0f061d843f6807d053e0e240af854d010e0b0408285af21c619d41b38191117d01f60af854d0702022c042808900fa0aa40bc88970d2e033443588e501da220c0aa892d128e3f7448a88d104060f3c464826682ab250c4358155122a17d40bfc6df126d055604280890406413c837826681db057c80f8179112e0d2445480cd11ca250c43586970a9a022c04280891e960554076893711a224b4834852f100e24743db85eb08760f3c48a417982be1534044894302fe22fc0bc8f4b000e24dc4358915040a066c23a892c833723c4340890882f305fc45f901f067e01f415480850112220c43581ff02f20b0c7a2417f80fa0aa40428089119a1e143b1817f04d2220a0bfc8cd0f0a1ffc044808702be407c19f8dbf1286022c7a5893710d641a4102892d128e24520afc15f02f7148c007415f92861b844824145879a022c0428089118e245484883e711a104fe063813582320422063c0c70212057c0a286bd027e04d421b415f825e40d209fc6dd0d7a1b943388eec826b1af41038d050dca0b14163819b116e03f2063c6dd021222dc09a8863027e042408c86bd0dca10dc1008b63040e031a09fc109025e069481a413584b616ac0848135026f410c1128afa826b1b7408488b702321af461182070dca3bb410082c7063504be37286dd13fa080c48681990472046406f80fd025e2e1c34e90f90fe61fbc3bd88231ede1afc08e834902a20334431412f8d7a042a06ec109033d036e1cc872680a706ac08e40479222011c1bf86950a86424c023861f090e145450c8135025e1e3c023861f1dde400c1bf869510ca185421384210d6a1ec2023c501008e003c029854901b5014e1bf8045008e014c06e88c10ada15ac3d640dd808e140400780db9e963bb2029c0530751011e777850120060114201846302f604fc280840302f6057c0a08eef20060c3c1f0804506fe12dc09b802d01b603741f2891b0cae1a2c0078d5d10da3d0439d88ab122e226449c8341008d04de09a84ab0a020f6c1f084870a2a3bbc801804506fe19842eb85a10c4205fc83a8f01026e0f220bfcd2d0bc207e20afc4870a2a3bbc801837f02be28620bdc4870d2a05ec35a8ec90f1d05ee1f9813509560f6c1f08eef0a02121c34a8d070922180c358863f0bf504fe78690a7208e09ea022c71d02b604fc1ee8045025a1ae4243869506060fd41e2413f8e3a100c80185051dde0dfc2439077095a04fc0afc6cd0c41050e1728cee808b011416c86d91a0e0c52022ceef02860b6c16786b906fe121c34a85050aca25f425680450d9a0a0a0a1c3e305b20b6c6838791006d04b609682d905b6050c0af8091006e0f0438e415f825a187c3458614828704fc38e84030e3a101c83b413185ca0472096c131111e16742d3861f0d720dfc243869512fa04b41f18e8b0c7a1172098c6b90262223c09a85a50b3a169c30f837f090e1a54022863d0cc104c61bf8878825b143c249815f074a04b41cc803104660d34175412d85b625da08dc05f00a21052081c1430cce2dda07ac4d51fe102ee0f786b6801f0d640074083840a0f3c17487770ef21fbc3ba402f810600bc5434083840a06b2029c8df0105011e11082c50d5616541028e870fd21fcc3be87e50eaa0c3418885c50b8e093c0e5829b0c6e0ab4008400f8bf2011c07a80470ab2040c0fd85f700a6003c87980bb140642843f887cd019a04c205dc12d0206011c2ac81fb0bee0df4362868705f207d477a82cb0176014c00786830d0a43cc0bd8b8116c62b4c2ca90a10fd21f940668209008618c42418b8d156a046c58d417b8dce02ea096c047025a0d52098c9f513fa427c4f6412d9dea011c2ac837d0d8a1a1c0bd812d026207d487985f7004622bc1ff84ed10ea15cc3418685107226ac4158629082a276c8628f1f0a7d05ee457837d0102177c1ce4131819a011a096c0f5008d046e1ec839e808f011c54a8053008e17dc0818a9f0b2a43cc546800f213618d4541854f14f1040e36f80bb8206014c007811b0ab203340bd81fb0b2a02ec3708b57165a16ba05dc11b0ab207ec0bd80f5030602ec0298ef5171204b45678599213a43ea08dc0bb008e014c362869903ea3bd45348aad0b960bbc2fb8a9b0306166408d87fb143620bc1bf86e1023a)))) (q (q (q (ReplayFast.packedGroup 6 0x1340ad80b6817f30846258c77186a03dc14b8d4e816f02dc02680ef0cf61a0419c83a3067902de02680ef0bb219fc0ac40738d261a4434b8213017d0136349869700e6084c02680ef0d22027436e86a0813b0274615407385760adc185815f0d2201cc07386271dd901ce18580ef0cfe24d42f8404d82be1a4c05b807306161a4c3488697155e28345d08205021e30ac78480ef0cfa19ec33f89350099043e348869317421a5c5578a0d040a01cc15d80ef0cfa1a04363867f07460274784882b22262c0410d8bad126a193204ec4b70cfe0c0c2878165013901ce0af80ef0d221a5c0bb8179155e2ebc5068ae714b60b144e7810f0eee01cc3f783f90a1e3b1c64f41798d261a445d041778d2602da0afc5ef01dd0566287910081df1a4434980ef0bf5041e09786a081df1a4c34b82bd0426056408386c90d22143c7e280ef0d4230946198c3511b2047a077c6c91f8a04240af40a18d261a5c1098c9118de30d46258bcd193203ec22b83a3014208fc04a803f053203bc1c68c7682bf1a4c34889fe82b30d5c083c1070a1e0562083c29d0cf619fc6c98107005a08dc0ad8f0303ca036a0acc29d09ee08da0a6cbfb029a2f9a0aac1c101a503ce0798261055d051616e837082633be4372813081131af404440fd823a3dbc07e4143947a299c0dc863c81130224353412196da0604090873b0dba2db209ec01f1dd104be36e8094824b17d46dd40518d7a01447768051069a24cc3718119213604943e488b90d7d04960a8824680a306f409781250a16049409785f5069a16c4831862d061e004c028821d154e07c410c412f8dca1b7435e812f148e04fc09dc5f513fd04be09286dd0dca011415e890d069a05442a8879a824b1b9408c86dd024a2d8c34f86bf0276218c30c85d50bea40d45c0812f0656291a092c1bd0232049435f85ef0c8904960e2861909de17d408c85b107e2052c11288130cd22a3a003c00708f9048e003896c822f001c4ad4113800e0842082c0070bc903be003903881db001c40a40e9800e3622069c0071f4502c60038f5c810f11bc0924083a0a60bea03ec3cf040a007c04186750cee16cc72b84a480db05ec2fd401f803e01f2026c50f0be214c436a401f8bf2007c026833f21d5013607686cd009a046446e80e91e1a01b40eb901b214e3d9a036c04d023203bc08b89c10cd2013400f81191e1a0cfc2fa80ab11ba03a442c80ed020a044c05886cd151e021c1af842b00d9021e19f840d01a501b60368345003e17bc39d86ab0bea0cfc1be80ab0232013446e8f0d10b2041408980b103f625144c680cd07d240ac29f838b0902021c8144117867e43bc0764113827a01fc0bb410586fa08a409e8a1481df0cfc00f837d0bea02ac08c804d10b225140778023069e1a3453789c10a7d03be00f85f500da0d14076898d0782105c066864f0a4a10a472f90290bde1cec0568221205607245c98b590a122dda076c119009a17d400f80ab06fa0cfc07683a9138203a44a2907301de22841e3853881df007c2fa80ab01da0cfc1be8119009a0ea44e089450a7503b653d801e810f0c0478c404d803e0cfc19d8ecd05e6007c2fa860715aa0cfc42c8485067604f419f8ecd05a20df434b8119042a3b640f9852b0a4e14b43478087009a0bca043c50f0bde1aea026c119067e19a4238804d07ee0932026c40b08e1007e036801f0bea0d1419f85f90bde1cec55786ab01da2a0442c86a1009a13bc28f850f023a02142ab8483010d013603683450bf2007c557804d0c6a0742026c06d068a17e42fa801f153a03b4557833f09ca1b8408e827713120132076c01f0bf2032684d843680db01f42fa8119003e05ec03680b98212045a05bc1090eb901f60bd8b46803f0d1c0bd834102322b9c170801f0dbe01f200fc3410232007c37a8a24803f04641a082e1003e096c1708341023202dc57185f504262b5c455833f2136147c13b86351f8a3fd4560896f157209048778acd01920f3c208887c816f0d0408c89e8809b013412082130d42346200fcabd0055002600f800881671a3434384eb02b20382047c38901dd022e01489d481130cb40a140878682287454e90f91e321fa418084c880fb01f46774085810a16fc1a140858232064c4e6407d8226112202cc0b30171013653b8969012e2872003c085009a001c043808900fa046436e889b10de17d402c82051b7e037c461407d8bea01f4003404d809a02142fa8058810b001c36e8084809b001c36e804d010b1b8c49e404d800e042482181fb009a24c41be869705461b94485405980b2001a03ec10900b31b7448c404da1f6423c827400782be04840458089009a20f403e892d000e023c48a85f5126e02dc441805911ca021444b837d128603b44039068810b021c042808920ba1cdc3b187ff111a09a202cc04d107a02dc441807d125a057c04789150d26001c043808b010a02242a48059115a225c45f83650f0a1d8c3da87ff028a09ac2c98608816f023c48a8693000e2cfc0af408f800e01f4496815f209e201c047888306fe03b40b188e4811f413c4048767011e21aa003c6cd00fa24b40458085011221ac4a180b7122a001c2fa8883126e41a41558e80816f250c435807d125a413c4048767011e220c312817e811f021404488b480fb250c03e861902fd01f603e888302be) (ReplayFast.packedGroup 6 0x312c331874f11c607145aa8b9d0a122dca02ac6930d2a1a5c20189951a06311462380af1e92051c3d3805517d1014e34b86c7002a1b2c349800d009a084c3d7802105020624729801b0b761a546308bbf18a230f4095805318b625844ca8d0318be02bc7a481470f4e2fb402ac70914e1014e2dd80150082014c17a8c5c80a71a4c34b8e530b7600542e883f918ce115c03b86ff1e6205c447381bb05fe05845ff81bf182d0076348800d009a112400d85bb002a1b2c363805300aa2f2c5dd8663225a2f443a8801d0ba21e9c142805b978e42dc1ae8da080ab006c348800d009a112402985bb002a1b2c363812b00aa31243318c4f003a17441428c451d3e1bfc3ce8f4906ba311c4ca8c4280ab006c348800d009a1124029803f0b7644b479886ff09f5014e2dd800d17723094619858d0cc630c42e88c38809b01340298bb904863092029c2490475013600a8bbf185208fc61e401d803616ec3498691003a003400a86970892013461486e30d4101362dd866300722ee46128c390b1a174461840398d261a4434b8106803b003400a8bcb18923184619812b04861334896401b8d261a442fd400d8d261a442fd800d0d261a4434b85d90036084c00e8bcb1772174c5e8866319de060c11e81ff149500762ec801b001a00742e986910d261a5c10985bb081a00e4026866318723264124803f0d42014c64584f30625014e34a86970be626da026c183003e092461a809d00971b2434886951f8a123201ccc95190a30cc1478249007e00b437f87070f3a1db485b80f3191a26545ef401d8d261a5c2ec801b042600342dd85d3003a012c642401d802e16ec00e8c8b190630e41ae8fbf005900763318183049230c4617835d0f4a3d3c3f087bf0c861b84471401b84b600342dd80150d961b1c00d85d317a200745e58663051e2f1c0808bc506ba0acc3d2401b801a00e464285d31916198c0c18249003630c201cc5d304b600342dd86930d2e00e4025804d190601041ae879f0f4e1c343848ff1005a2f8c05d8c38809b114c00a812b001a16ec3318183003e01346918c68809b005436586c7009a035c1d5404d88a60c6418f804d1a46300a026c4530216198c147845300c6072c089810501da045c09186fb19021f8421683b118f6119c88e8640809700540958c950ff231f201cc0150d961b1c00ec04b04f9003600a86cb0d8e31845df85d901f6317401c827d002a16ec5df85d918ba174c6338c61009a2f6407d80391852441c34986910d2e1a84014814b085a00742398c5b132a317c7a4879f18a23d64006401d802a2efc01f8c6118ba03ec2dd801d081a316c1d9835d0f3e1e9c37c870907aa080c03a401d802a2efc62e86970d2610544ca8c5f076e0074371857a809b005463080fb007230a434986cb0d221b1c34b8093050a041a01cc0150d261a4434b804b1b2a02ec1098c5b00722f6412d80f48097017c6ca402d84923eca00ec03f0b76005403d86ff0f3a3cc41f7801d08c230f42e98c66803b07a44954017802e2f140258bb88037005434986cb0d8e1a5c0f787af0425005e020803f185d005600a86cb0d02246c046801d005a23e4288834d003a00b404688f90d961a0448d851102321a5c3498a670d921b1c03990ff0295005602686c90d261b2c3488017011604641a688b707523064421849b00b6005400d814b1f8a40a200dc34d023210b431a810f18da101c209840d01fe31ac5e0885f18d100560458119069a005c36583a9116e210c24d805b1856049c1cd8c19002a013436486c70d2e015400d80510296207c31a8ef9021e02a40638c6d00a6104c206857d01de111463884670e69006e0458119069a306400b86cb075222dc4218c01037e126c1cd82ff0d921a4c33e86c70cfe02dc03982bd00da16ec2e985d9045e31cc63588ed032e13146378c71081a119c2b384450796006c08a405580b61b2434886950d8e008402a805d00fe2c141b9874d089a2f6c6348bc10b7617bc6358c7302962c2c1b680f10c72348a02dc05b1b29022e00b80150d2208dc2f787191dd9005e0a680e30d921a4c34b806d057a19a47e282130142101c0458119069a005a045c6930d2e038c03682bd009a1a440a780db003e021404580290272271450084830e761a841628f1881b7038c0a686c90d2601b47e280a1080e1a5c15e82130cd2036c00bcbc1000231ac6398c2b047e005a06dc0e3029a1b24349806d1f8a028415e83a302da0374349869704261a4435080db184a30b41848bfa81431a4c34b806d057a084c334804d0d961a4434a810f049a0cfc05080a901ee30cc6128c110212160c08f414d81c6013436486930d221a5434b84131f8a01b415e8213021e056c0a6801f00520ccc3508c3482b71a4c34b80e300da0af4109841308161a440b4816f020e351a0a6c6930d2a01cc6378109036d043e08c834d18de02a4615402b8d261a4434a8697003e00a401583331941038e3648fc501c5042e5e18d2318e903de0db89e681c71a4408540158d921a4c33e867b0d220ae414e82a100da038c00a40ef8d921b1c216844d081a2f844058bcc81531a4c34886950d2e013c19980a9040a06dc5b240db8d261a4434b82130d4201cc5dc8c1102e605b40a640b78d9604641a680730576036c1d4404d809a1a4c348801f0d2e00a44bf878a809b)) (q (ReplayFast.packedGroup 6 0x1b1c33680110d261b2c34a8697003200140148041002e113c5f782131ca6016c70a4029800a00cc25b8019002a003420185ef02561b1c33680110d261b2c34a869700ee1bfc39280290426394c0c5825b00aa013c70a844f00b7024405780a31ee215c4115404f801a197400a8bed17e61e845f44029802a1b1c34986cb0d221a5c014802b84fa041a014c005006612dc015801117f617a42998c0c800b00cc25b84030056013c00a812b00521efc7b1800500ed013e00a800d0bde1b1c336801108d619f415286151c32244c4584029802a0034095865d0d261a5c014821304b6001402a804f001a197400a8c6118f2317a02ac00d0cba005402a4005802a00140208c5b18fa310c63d8c0308a20a2c0748c1a80ab316c4b98c42809f25cc6238c79189100a600b804d009e00bc014800d0cba2a14623404f802a04ac006865d18fa31ec228858108fd00ce00a800d0806101c2f7812b0d8e19b434986910d2a1a5c02e8d57212e062400b804d00ea1c243e28033222e0cca014c0150256013403a87090f8a003432e802f18f2312414580288067003432e8c7f192231e4647402b8022003400a86930d221a54363869703b2137c336840700ba355c0c48033009a058417f8719010e0ccc05f402981f223ea008c011005200ac25b804f17662f3402a8bc105c6059c5d84055809e00a45d9801102da2f32027c02b0022013c2878c90809f0054006802b009e04ac008865d0a1e016c4d1404f8cf619fc1b1402b80520044006865d00aa00ac6038c0b1812103460191230e121f1440b8bf880570054027801500aa04ac00680110cba1b242c48c9100b631bc08c802a80b7325c22a816512462fd423f8f9d14e10156014801117662f3400a804f82da268a017c00d0cba00546308bbf01b2317a014c1490cf619fc1b180650022003400a86c70cda18bc34986910d2e00bc0fd8a670426394c0c4871b04b60174014808500aa073402d804f00be01b403986910d262d9434b8a8b0d2a2ce40fd800d0cba005470a898702520dbc5d88bed17d20f444b94073802a1b1c33686cb0cfe0634483822a80db1a443498b650d9219fc5b78869082e14da02fc6930c1e017c36e869508be073434b8b3b151a1b94052807c80bf1b74587810900a2005436586c70cfe208c77e906716e1013e348804e80ab1a4434b808500220054006865d0d261a546498bcf18ca3224626828b08a6090c2c6903313e227cc4f285c1034500a600a800d0d8e19b434b8693005e062402e821304b61c6c008865d0d221a5402f8c93179e31946448c4d0516114c121858d206600a42de80550b7227aa014c6930d2a1a5c014869f0d7e207c3f586dd13da1484501405f80ca0734262805a80bb11b47f3405b801a197400a8c8518ba2f1c622805308aa0a2c12180b0805f004400680150d8e19b434986cb0d221a5c017805b009a355c13e8107186e1314618405b8d221a542f7805500b627ac39d85950b72278434885ef0e76005434986c70d961a5c02e8c3704fa1a8202ec6a90d2a1a444f584830d2e271400a86c70cda18bc2628fbb058e01e44ee405b80aa3fd400a86c70d961a4409f827d1e210156349869109b500be348802f009f43444f9402f802a003403280110d8e19b4365804d1aae09f4025840d005e2ee46198c371852309c6188c2f0256073422a87cf1e9e1d22017c6930d2e00ba025c015060d004600680150d8e19b4364867b0d221a5433f84ef0b12012c0a484e90bde0ccc054801f009e30ac61b8c29009a073425d8a090632355c70b8c3308aa04040088c30809f13bc33d867f0096052427486950d921624348800d002a0ccc00f85ef0d2e013c34980f70d8e19b40c49169082a44541e681210032165410f4053802a0152025c01500a6012c02ac12b02022efa029c6c909de162400680150d8e19b43498697180e324c02a8bf3003212dc25c8c850bde11b41ff8b7f031230ca025c4ef00a62f3c0258bb300b601545d8405b8032127c25c8bc508062f1a02ac01502ca268a029c00d00aa15dc02987bf0f823d8c3a191231f3243b43968a71003e016c04c8be502ca2fe202dc6930d2a1a5c6348c2b17b626241098189015e340a02acc0b002a17bc4d1801518ca19743638165069a2fdc504803d150a3132029c57708aa003432e847e80971a540658042803b1b740d4401b89e60062006c00d002a006c2dd804b003a2efc6288c3d025644d46ac401d8096006c2dd800d002a1a4c36586c70d2e007410987af03ce014c0958055189244d41134055802a04ac34b86c7002a1b2c34982130f5e079c01082810312394c2dd8f990dfe3cc4113805480a71a5c36380150d961a4c00e82130f5e079c14086910096112400d85bb001a2f2c5dd8663044e2f443a885d10f4e016a025c01b0b76003400a86930d961b1c34b801f009a084c140805300ba2f2c5dd8bc1177a019c02f806d178e17441fc840717a22f34331804a80db0f345e5810107d6114c1ae84151e9e05b43e78bb3037e2eda02fc6970d26062434a8bc5224a10344ca8d03178e2f345e4842d216e3d3c3df8861176d017634b86c7002a1b2c34982130f5e079c01082810312394c09582431892015661d828904b616ec34986910d2a015462191230dfe1c243ab879d0f8a095c1ae85fd188a17441fc8407189e) (ReplayFast.packedGroup 6 0xf0c01e40258bea00fc45b837510023c140ff86e300221b745728ba5121e0b1411087770ee6185c3a9808e800b00f4026803f000a012c30d859d06fa0d24012839907510136020804b800a1b041be804d007a012c187800500761bcc1058585009f17d4011404d892e00f2025c03d0c3a0c94025800d0d7a04ea025c03d0c3a0c940684005931a240c006819f001a00f4578875d0c320012024c54b00290106006875c807f00342f5803e807b263435e8eed0bea003401e86e50dba426c5c0403f8bde1d7201ec03f007a01040e28051103e1f1c008800d0dba265c5a58b6711462aac1828a9e808300f436e8011038a00344cc86bf103e1f1c4cb8b4b16ce228c5558a9f024e067c1a9800902fa147c024403f96b600ea01ec27700771af400689fe8023007c400400d826a00342448109001a033401d800d0296014440f87eb03f616d41e6887b0b5e19d4098400d821200440068051103e1fac01d86bd007a252c0fd830f04ee3bb201ec00d00762542008c891001b00ec0a58051103e3be40fd8011001a1b7406f8a92801b003415e8060802307ec006837f00a2207c3e387eb007a01c42f7812715561b7400890a116d900f601d8051103e33741e78ef90fd6037c2f790a115d23dbc539403b807a00fc006803b014e0234084862b057a19b4375822a807f00f408480511046003435e8635091602b201dc03b007b1af428b403b801a18ac1bf90e6801b1b740848051103e3be408c85ab007a037c514800d012a3dbc50f400d801a00ec01e8a570c320424028881f0fd616ac821822503f62a3c32390a114a500f601d800d0212014440f87eb027e00f482181fb2142125c2f78ba2807b042401d811900a2207c261800d0fd616ac04a85cb21422ca4551403b8212014440f87eb0b5643ec0fd9043025d003652c81090232014440f84c3027e1f1c3f586bd0dba1b8c677904300e2060c0fd812721fa2eac1948b2f019a00345ab403985fe007c0c3873a806b2b347fa40138c46004a00bc1b1002d00ce1bf8625005100be0d790fc805b081c176400380060682015c003109d00a60018ce0804f000c443402180060c7200dc0032125006600186c2802f000c31f4015800622b2009c0030da500461a482bd14be0542006c3cf124a1292002c00306ee213a001c017002213bc0068003002a1b24349867d0cf61a44363867f000a05bc3368591081617ec27585e70152004c6a34017802a000c0b489a28023003400a86c70cda00340088c99002a318c00186930cfa19ec36586910d8e1a5c2058c910cc633bc2fd81830bce004c61a81ff040a09f4525400d800600140b4817502de005c205841117e2003400c8c09192231fc64b810d004d0036002800302ea05bc0b4801708162fc433f867b06c61b242c5800d0d22449c6028b608033000c0ba801a801b003400bc017069a001200bc00301020054365894d039d00460088004801b0014001800d002e05d400c401b82de2fd200bc005000605d401081270332003434a80150d26005c00d8c631842325c648810103861154491804303be1d143e28479079e12ca010c005000605d40028021001a1a5434b80170032006c6488923008604740948cb280371a5424f80428033008434a80030cf619fc5fa816906c60e0a00bc695002e010c00c801b17dd00860b780028033104400140178006104463f401182ea000a006c00500061b240674005802a268a001c00d002a1b1c33680110032076c0018681054e256433f8017000a056200bc00d002a1b1c3368011002e006600a809a800700442998011001a001433e80190bde197400a86c70c2a00840018029177e2f1c5dd8bc9178601a41458459005a00ac5e58bc500a610bc0aa8bb6805b005436586c7177209f401c402980521b2c006867d0bde004436386150042000c00a802b04fa00b401c8c28805b00440ea86cb0d020dac019802f005900ce01e803b007e2f544628be6805f0a2c00a8019009a0034095865d11f500b600c804d001a19746208c3b051a309401f825d20c100ae365868106d6005436486930d2a1a5c33f81890426394c2278d03015e0e3a014c0630d961a0400680050cfa00642f780110d8e1854010800306d6075432e8015005204ac20a802b005a31146218c491882311c229828d01b210bc00f80d30002072c0b68bfc805b003432e824305161c0c27d402b800a1054006867d003217bc00886c70c2a0084001865d002a318462e8c5b18b2314462f8c3d08a600bc148842f003e034c62b81cb02da2ffa014c03d008200ec5f788c517b9008600680150d8e19b200cc005001a197400a86930d961a54363866d0bde1c6c3378a0904fa008401a811900722ee46198c29186238946138c2b00c6114c144831f06322fec61681cb0f9e034c7b1842d07d2304a002c00d002a1a4c36586910d8e1a5c002866d00321c6c0158bb88033005436583ab000a101c5e68bcb176e160c00a8bbf17760a2c0338053001a1b1c3368403178a004434082a703b600645d981bf00de2f242998bb512b2044417f90aa8033003400a86c70cda004426f80178e32021a002c00d0cba005409584070806001463f8c630082005c61a804b005a1c1c3b6815d18a9005e00a8c63001a17bc32e86930d8e1a5c109818b04b625cc6254005806612dc00a800d0806))) (q (q (ReplayFast.packedGroup 5 0xb402e88b709c6004430c80370552005c01a8aee802f01742718595116e002c00e87e90fe61f943b38b210b9e0124012801700c2071c039826c803719a400d40118022012c01f8a3b0b9d006e016837710ae006a024c05d15de017c2e78068803b16bc00e8049001d00762d685af145a080c00e402d96b610da001c02d0bea000c2f7802c801f2bbc1018f8e80070334007805d0006011627180c9131a009e01386e115de063c3fe402d89fe3bb4007c503001d000e001854310e5000e1f0802d0282000a016c54306a2138c50c8127008a046443983cd0e3e017484d8437005a3e3a001c6b9008a121c167850112fa000c04140378dfa0142014c03700ee031403d86190051009e013818f008101ee776803780fe0dec0c8837106f606440a2854d00f61a3416f853d012206d401b407f80ee141a014c37b005101ee24a84290a7901de13b807680eb123c03a853880ef008477640758ae215bc1d04073804a025c7e6402d805a211c324406f823203f2003c10108ae001a036c853204100ce86e87da80430084036800d06fe006c41a82bd0bea1894416827f065e01bc019885a80df015c21f8e5301810086036800d065e0af41bf882d013e189442c8f4b04fe006c41a85f503621ebc0c48e531e1a169c0108529018101b615e806d0c4a19b406a806f01ce18342378079048901be2f782bd0c4a19b42fe8b031e9501b62f685fd0bde244c019837f057a189442d40698dc2009a01cc5ef00b90016002803880cb00144fb4063800a040a030c0050169017e002811e80bb001439d405b800a192a02ac00509e1014e002865080a3001444c404d800a2b22025c0051581011e00289fa80830014506403f800a28d201ec00514b500ee0028b76805700145c94027800a2b9a012c0051449007600289e0802f00144b74011800a27aa006c005001a26345c5400d800a1b845d640058dc60044002803d001a1b745cf8619004e067a008c803000b00142fa803d004a187c068837f00550016002803b007a009430f8011001a1b740cf899702c62d2c17b88a2800b012c012800d0022007401d8005007a0dfc0a18041002e2ac405c87710efa00fc4ae88010dba2e5c7ab813c803b00340028025008e0072025c03d004a04b40028982807700140069087000a0492012c00d000a00ec01290868077001437180250bea1a9a012c005004a084c1878635007600963718005007e20040088f0503fe00942fa804b009a014404488ff0ef60f8441286bf09de36b2028c01100a2207c77c8f6f146101362fa804b114a0342025c5f5041a3c1437180050ad2012c36e89a913422d5c4798b2e8097) (ReplayFast.packedGroup 4 0x19c02a800d04a639746908db90c0a030c2c08097030a001a005c00300e2049c0108017008602f4023876b0016120c271800f0945005e7fc800300e2049c01086e1007a010401d800b213e138c007c7cb0fde43e401c400b80422c74027837d00d9002602f800500d1000e2fa850f0042000c1be81370a2200241a784e707ea02ca004c021000604dc28884e30a1e00241be81fb0046003c34682c30d0e1a2c2f782f105aa006402e80571c46002c4ab811b07d60fdc1d480eb0b860e2432d8f8f15de014c017800c801f0df401080ab20e22aa44ab8ee703e607ec09b84e30a1e003c07283a908c6074c0ed83eb07f20174005864f091e01d429f86cd1ee2184431785c2801f0df4010813701c2000e0148b5b0006054c00780118bea138c01380388007000c2f7800f96b63bb2001cb47005a000c00885f5131a138c006805d116e002c1bb8aef196e3e3c3dc800f21f21fa43f987e50ece005c0098b11012e0f3c173826b0bfe0124590401785a20d3c366805d15de138c7c790f90fe61d9c3f487e5001e1ee465b837705a222dc2b180230a8a01645888d03012e0f3c00b8d1f0c5e0122008c61900ba00dc2fa80110c5e006c01a866c8037138c30c8aef1f1e1ee400790f90fe61d9c00b80791621005e82d806a8023186400d866d0006)) (q (ReplayFast.packedGroup 3 0x1ee42698d61000e345c0048deb033a36c44908d4d03a638bc713857f0dae00aa004c5450029001e3a381a70a263404357823100621d32002c98d0006007c0008b47004200147c78cb716221ee4269809713a500165a385f5168e26345888cb70702000c00f802109c601f41e78127075e38a415f8032800726345774001968e0d4c4c6800115de00848218ca30bea138c161800300c617bc1be805d000a012c026802500b619aa000c98d15de2d1c1a9898d06fa001c53e801f000217bc004400783f6000c1be8021023201c458e804f001601940d2820f02662aa434484e3209a43ac0f989570002055c1c9894502d6) (q (ReplayFast.packedGroup 2 0xd3484d851b1c5a138c2ca80030042041c2d787f30ef6046410988b71c5616040374003819a00060018b4700022634008843680070d345a385f5168e000400180210425000e000898d086e26340018b47004200140ff8f8e800b2d1c00280070702154c0094007968e0014311898d0006007c0008021196e) (ReplayFast.packedGroup 1 0xbd800121363bb42f780030bea2d1a001c5fb000a000c000804500b9001608c800300020084109810700ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29922 : (runProg 6 (evenMask 217) (s29922,get4 s29922 0) p29922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h64 h76 h80 h84 h85 h96 h100 h104 h109 h116 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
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
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z876,(R Z5181 u84 84),Z876,Z876⟩,⟨(R u100 Z1846 100),Z6194,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2738,(R Z7473 u80 80),Z2738,Z2738⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4243,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1126 u85 85),Z5380,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z2083,Z6618,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7740,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4663,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1344,(R Z5586 u127 127),Z1344,Z1344⟩,⟨(R u100 Z2270 100),(R Z6932 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3352⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5019,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5842 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u64 Z2471 64),Z7223,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z5215,Z926,Z926⟩,⟨Z1900,(R Z6334 u80 80),Z1900,Z1900⟩,⟨(R u126 Z2809 126),Z7512,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z286,Z4334,Z286,Z286⟩,⟨(R u71 Z1165 71),Z5409,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6767 u85 85),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7822,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4703,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R Z5742 u127 127),Z1376,Z1376⟩,⟨(R u76 Z2287 76),(R Z6972 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3413⟩,⟨⟨Z663,(R Z5055 u127 127),Z663,Z663⟩,⟨(R u96 Z1633 96),(R Z5862 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 Z2547 121),(R Z7299 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z975,Z5294,Z975,Z975⟩,⟨Z1968,Z6414,Z1968,Z1968⟩,⟨Z2848,Z7588,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z308 7),Z4416,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1231 u84 84),Z5471,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,(R Z6886 u80 80),Z2204,Z2204⟩,(R u116 Z3105 116)⟩,⟨⟨(R u76 Z482 76),(R Z4730 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1396,Z5770,Z1396,Z1396⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7033,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R Z5084 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5990,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2633,(R (R Z7338 u85 85) u104 104),Z2633,Z2633⟩,Z3692⟩⟩,⟨⟨⟨Z87,(R Z4172 u84 84),Z87,Z87⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z6514 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z2887 64),(R Z7660 u85 85),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4579,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z5505 u127 127),Z1288,Z1288⟩,⟨Z2234,(R Z6905 u85 85),Z2234,Z2234⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z545,Z4945,Z545,Z545⟩,⟨(R (R Z1469 u30 30) u61 61),Z5800,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2425 u45 45),Z7085,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3530⟩,⟨⟨(R Z782 u32 32),(R Z5146 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1752 100),Z6086,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,(R Z7389 u104 104),Z2657,Z2657⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,(R Z5190 u84 84),Z895,Z895⟩,⟨(R u100 Z1853 100),Z6218,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7482 u80 80) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4252 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5387,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6642,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2961 121),(R Z7754 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4670 u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1358,Z5718,Z1358,Z1358⟩,⟨Z2274,(R Z6938 u80 80),Z2274,Z2274⟩,Z3359⟩,⟨⟨(R Z625 u45 45),Z5036,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1553,Z5847,Z1553,Z1553⟩,⟨(R (R Z2501 u104 104) u128 128),Z7264,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z5234 u127 127),Z941,Z941⟩,⟨(R u109 Z1914 109),Z6358,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2816 126),Z7523,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,Z4363,Z290,Z290⟩,⟨Z1182,(R Z5414 u127 127),Z1182,Z1182⟩,⟨Z2171,Z6796,Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z7827,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z459,Z4711,Z459,Z459⟩,⟨Z1381,Z5748,Z1381,Z1381⟩,⟨(R u109 Z2326 109),(R Z6978 u85 85),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3425⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5066 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5869,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2556,(R Z7306 u80 80),Z2556,Z2556⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4132 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z982,Z5299,Z982,Z982⟩,⟨(R Z1973 u104 104),(R Z6430 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2854,(R Z7592 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z315 7),Z4539,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1244 57),Z5479,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,(R u126 Z3205 126)⟩,⟨⟨Z493,(R Z4905 u84 84),Z493,Z493⟩,⟨(R u96 Z1421 96),Z5777,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2386 126),Z7055,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3500⟩,⟨⟨(R u7 Z720 7),(R Z5091 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6006,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2640 116),Z7346,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4180 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5324,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6538,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),(R (R Z7673 u85 85) u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4588 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1312 u58 58),Z5537,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2238,(R Z6912 u104 104),Z2238,Z2238⟩,Z3317⟩,⟨⟨(R u76 Z580 76),Z4950,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1485,Z5808,Z1485,Z1485⟩,⟨(R u109 Z2431 109),(R Z7173 u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3545⟩,⟨⟨(R u1 Z814 1),(R Z5151 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨(R u116 Z2693 116),(R (R Z7399 u80 80) u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z911 u84 84),Z5197,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6294 u80 80),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2767 u85 85) u125 125),Z7490,(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4299,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5398,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z6674 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7802,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4683,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,Z5732,Z1365,Z1365⟩,⟨(R u76 Z2278 76),(R Z6942 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3376⟩,⟨⟨(R u109 Z635 109),Z5040,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1577 u32 32),(R Z5851 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7284 u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5270,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z6374,Z1928,Z1928⟩,⟨Z2826,Z7561,Z2826,Z2826⟩⟩,⟨⟨Z294,Z4396,Z294,Z294⟩,⟨Z1205,Z5425,Z1205,Z1205⟩,⟨Z2186,Z6808,Z2186,Z2186⟩,⟨(R u121 Z3047 121),(R Z7834 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4719 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1387,(R Z5752 u127 127),Z1387,Z1387⟩,⟨(R u109 Z2334 109),Z6995,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3441⟩,⟨⟨(R Z700 u80 80),(R (R Z5072 u84 84) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨(R (R Z2584 u52 52) u58 58),Z7310,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z996 u52 52),Z5304,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1981 7),(R Z6450 u85 85),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u127 127),Z7598,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4547,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z5492,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6894,Z2222,Z2222⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z518 u12 12),(R Z4919 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1430 76),Z5784,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2393 126),Z7060,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩,⟨⟨(R u71 Z742 71),(R Z5096 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,Z6026,Z1732,Z1732⟩,⟨(R u116 Z2645 116),(R Z7372 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4188 u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5366,Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z6558,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2941 57),(R Z7684 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4608,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1322,Z5557,Z1322,Z1322⟩,⟨Z2243,Z6922,Z2243,Z2243⟩,Z3321⟩,⟨⟨(R u76 Z587 76),(R Z4965 u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1498 u85 85) u125 125),(R Z5813 u127 127),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R u109 Z2440 109),Z7187,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3563⟩,⟨⟨(R u65 Z845 65),(R Z5159 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1789 u36 36),Z6142,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R (R Z7418 u80 80) u104 104),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5203,Z915,Z915⟩,⟨(R Z1893 u45 45),(R Z6310 u80 80),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2800 126),(R Z7503 u85 85),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z268,Z4308,Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5402 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6698,Z2136,Z2136⟩,⟨Z3018,(R Z7811 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R Z4691 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨(R u100 Z2282 100),Z6951,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3385⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨(R u96 Z1584 96),Z5858,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2518 57),(R (R Z7295 u80 80) u85 85),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z4111,Z35,Z35⟩,⟨Z969,Z5279,Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),Z6398,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2833,(R Z7572 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z298,Z4408,Z298,Z298⟩,⟨(R u96 Z1217 96),Z5462,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2194,Z6829,Z2194,Z2194⟩,⟨(R u121 Z3060 121),(R Z7845 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4724,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1391,Z5759,Z1391,Z1391⟩,⟨(R (R u109 Z2344 109) u125 125),Z7021,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3456⟩,⟨⟨(R Z704 u80 80),(R Z5079 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),Z5974,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z7333 u85 85),Z2611,Z2611⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4166 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5311 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),(R Z7636 u85 85),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4555,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z5498 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z6898,Z2228,Z2228⟩,Z3231⟩,⟨⟨(R u76 Z526 76),Z4931,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5788 u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2408,(R (R Z7070 u80 80) u85 85),Z2408,Z2408⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R Z5106 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1739 100),Z6058,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u116 Z2649 116),Z7379,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3729⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4211,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1121,(R Z5372 u127 127),Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z6602,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7717,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4651,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1337,(R Z5571 u127 127),Z1337,Z1337⟩,⟨(R (R Z2264 u12 12) u36 36),Z6926,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3327⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5011 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 Z1535 126),Z5838,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2461,(R Z7203 u85 85),Z2461,Z2461⟩,Z3569⟩,⟨⟨(R Z859 u85 85),(R Z5175 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u100 Z1799 100),(R Z6174 u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z7462 u80 80),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,(R (R Z5182 u84 84) u127 127),Z877,Z877⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6202,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7474 u80 80) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z194,Z4247,Z194,Z194⟩,⟨(R Z1127 u85 85),(R Z5381 u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u57 Z2086 57),Z6626,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7742,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4666,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1346,Z5710,Z1346,Z1346⟩,⟨Z2271,(R Z6933 u80 80),Z2271,Z2271⟩,Z3353⟩,⟨⟨Z599,(R Z5020 u127 127),Z599,Z599⟩,⟨(R u126 Z1544 126),Z5844,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2472,Z7226,Z2472,Z2472⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5216,Z935,Z935⟩,⟨Z1903,(R Z6338 u80 80),Z1903,Z1903⟩,⟨(R u126 Z2812 126),Z7513,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z287,Z4344,Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5411 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6781 u80 80) u85 85),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z7823 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,Z5744,Z1377,Z1377⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6973 u85 85),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3415⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5056 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1637 96),(R Z5865 u127 127),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2548 121),(R Z7300 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z5295,Z976,Z976⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,⟨Z2850,Z7589,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z309 7),(R Z4419 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R Z5472 u127 127),Z1235,Z1235⟩,⟨Z2206,Z6887,Z2206,Z2206⟩,(R u116 Z3117 116)⟩,⟨⟨Z484,(R Z4731 u127 127),Z484,Z484⟩,⟨Z1398,Z5771,Z1398,Z1398⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7037,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3472⟩,⟨⟨(R u7 Z714 7),(R Z5085 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5994,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),(R Z7339 u85 85),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),Z5320,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1997 7),Z6518,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,(R (R Z7668 u85 85) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),Z4580,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1302,Z5506,Z1302,Z1302⟩,⟨Z2235,Z6907,Z2235,Z2235⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z574 76),Z4946,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5801 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,Z7097,Z2426,Z2426⟩,Z3531⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5147 u84 84) u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1753 100),Z6098,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,(R Z7391 u104 104),Z2658,Z2658⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,(R (R Z5191 u84 84) u127 127),Z899,Z899⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6222,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2746,(R Z7485 u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4260,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5388,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6650,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z7763,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4671 u127 127),Z387,Z387⟩,⟨Z1362,Z5719,Z1362,Z1362⟩,⟨(R u76 Z2275 76),(R Z6939 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3372⟩,⟨⟨Z628,Z5037,Z628,Z628⟩,⟨Z1566,Z5848,Z1566,Z1566⟩,⟨(R (R Z2503 u80 80) u128 128),Z7266,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,Z5261,Z942,Z942⟩,⟨Z1920,Z6362,Z1920,Z1920⟩,⟨(R u126 Z2818 126),(R Z7526 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,Z4364,Z291,Z291⟩,⟨Z1195,Z5415,Z1195,Z1195⟩,⟨Z2180,Z6797,Z2180,Z2180⟩,⟨(R u57 Z3033 57),Z7829,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z460,Z4712,Z460,Z460⟩,⟨Z1384,(R Z5749 u127 127),Z1384,Z1384⟩,⟨(R u109 Z2328 109),(R Z6979 u85 85),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3427⟩,⟨⟨Z683,(R Z5069 u84 84),Z683,Z683⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5870 u127 127),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2560,Z7307,Z2560,Z2560⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4136 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,Z5300,Z984,Z984⟩,⟨(R Z1974 u104 104),Z6434,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2855,Z7593,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z316 7),Z4540,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6891,Z2216,Z2216⟩,(R u126 Z3206 126)⟩,⟨⟨Z506,(R Z4906 u84 84),Z506,Z506⟩,⟨(R u76 Z1423 76),(R Z5778 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2388 126),(R Z7056 u85 85),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3501⟩,⟨⟨(R u7 Z722 7),(R Z5092 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R Z6010 u104 104),Z1706,Z1706⟩,⟨(R u116 Z2642 116),(R Z7348 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5325,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6542,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2917 116),(R Z7674 u85 85),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4594,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5541 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2239,Z6918,Z2239,Z2239⟩,Z3318⟩,⟨⟨(R u76 Z581 76),(R Z4951 u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5809,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2432,Z7174,Z2432,Z2432⟩,Z3547⟩,⟨⟨(R u1 Z817 1),(R Z5155 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z6122 u85 85),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z7401 u80 80),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u84 84),Z5199,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6298 u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R Z2769 u85 85) u125 125),Z7491,(R (R Z2769 u85 85) u125 125),(R (R Z2769 u85 85) u125 125)⟩⟩,⟨⟨Z247,Z4303,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5399,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),(R Z6678 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7804,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4684,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1366,Z5733,Z1366,Z1366⟩,⟨(R u100 Z2279 100),(R Z6945 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3380⟩,⟨⟨(R u109 Z641 109),(R Z5041 u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1580 96),(R Z5852 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2507,Z7287,Z2507,Z2507⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z5271,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z6382 u104 104),Z1931,Z1931⟩,⟨Z2827,(R Z7567 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z295,Z4399,Z295,Z295⟩,⟨(R Z1206 u32 32),Z5428,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2187,(R Z6818 u85 85),Z2187,Z2187⟩,⟨(R u121 Z3048 121),(R Z7836 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4720 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1388,Z5754,Z1388,Z1388⟩,⟨(R u109 Z2336 109),(R Z6996 u104 104),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3443⟩,⟨⟨(R Z701 u80 80),(R Z5073 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7322,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z5306 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1984 7),(R Z6462 u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u127 127),Z7601,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R Z5493 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z6895,Z2223,Z2223⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨Z519,(R (R Z4920 u84 84) u127 127),Z519,Z519⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z5785 u127 127),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u126 Z2394 126),Z7064,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3512⟩,⟨⟨(R u71 Z745 71),(R Z5099 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),Z6030,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2646 116),Z7376,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3725⟩⟩,⟨⟨⟨Z141,Z4191,Z141,Z141⟩,⟨Z1115,Z5368,Z1115,Z1115⟩,⟨Z2038,Z6566,Z2038,Z2038⟩,⟨(R u57 Z2945 57),(R Z7713 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4612,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,Z5566,Z1328,Z1328⟩,⟨Z2245,Z6923,Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u76 Z588 76),(R Z4978 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1499 u85 85) u125 125),Z5814,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R Z2452 u127 127),(R Z7193 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3564⟩,⟨⟨(R u65 Z847 65),(R Z5163 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u36 36),(R Z6150 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2703 116),(R (R Z7428 u80 80) u85 85),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z916 u84 84),Z5205,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1894,(R Z6318 u80 80),Z1894,Z1894⟩,⟨(R u126 Z2803 126),(R Z7506 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z269,(R Z4311 u127 127),Z269,Z269⟩,⟨(R u7 Z1149 7),Z5405,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2138,Z6713,Z2138,Z2138⟩,⟨(R u57 Z3019 57),Z7814,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4692 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5737 u127 127),Z1373,Z1373⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6959 u85 85),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3386⟩,⟨⟨Z653,(R Z5050 u127 127),Z653,Z653⟩,⟨(R u96 Z1585 96),(R Z5859 u127 127),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u57 Z2522 57),(R Z7296 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,Z5283,Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6402 u85 85),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2834,(R (R Z7573 u85 85) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z302 7),Z4411,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u96 Z1222 96),(R Z5463 u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,⟨(R Z3069 u127 127),(R Z7847 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4726 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1392,(R Z5760 u127 127),Z1392,Z1392⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7027 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3458⟩,⟨⟨Z705,(R Z5081 u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7335 u85 85),Z2613,Z2613⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4167 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5312 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u127 127),(R Z7637 u85 85),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4563,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6900,Z2230,Z2230⟩,(R Z3237 u61 61)⟩,⟨⟨(R u76 Z529 76),Z4932,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1447,Z5796,Z1447,Z1447⟩,⟨Z2420,(R Z7073 u80 80),Z2420,Z2420⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R Z5108 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1740 100),Z6062,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2651,Z7382,Z2651,Z2651⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4227,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1123 u85 85),Z5373,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z2053 u36 36),Z6606,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2949 121),(R Z7726 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4659,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1339,Z5579,Z1339,Z1339⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6927 u104 104),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3328⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5012,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1536 126),Z5839,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2462 64),(R Z7215 u85 85),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3570⟩,⟨⟨Z864,(R Z5176 u84 84),Z864,Z864⟩,⟨Z1805,Z6178,Z1805,Z1805⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z7463 u80 80) u104 104),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R Z5184 u84 84),Z879,Z879⟩,⟨(R u100 Z1848 100),Z6206,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7478 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4248,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5383,Z1128,Z1128⟩,⟨(R u57 Z2093 57),(R Z6634 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),(R Z7743 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4667,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1347,Z5715,Z1347,Z1347⟩,⟨(R u76 Z2272 76),(R (R Z6934 u80 80) u85 85),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3355⟩,⟨⟨Z602,Z5022,Z602,Z602⟩,⟨(R u126 Z1545 126),Z5845,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u64 Z2473 64),Z7254,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z5220,Z938,Z938⟩,⟨(R u109 Z1905 109),Z6350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2813 126),(R Z7517 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z288,Z4356,Z288,Z288⟩,⟨(R u71 Z1174 71),Z5412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6793,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7824 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z436,(R Z4707 u127 127),Z436,Z436⟩,⟨Z1378,Z5745,Z1378,Z1378⟩,⟨(R u109 Z2323 109),(R Z6975 u85 85),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3422⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5058 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1643 96),(R Z5867 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2550 121),(R Z7303 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4127 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,Z5296,Z978,Z978⟩,⟨(R Z1971 u104 104),Z6422,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2851,Z7590,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z310 7),(R Z4420 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1239 57),Z5475,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,(R Z3120 u128 128)⟩,⟨⟨Z485,(R Z4732 u127 127),Z485,Z485⟩,⟨Z1403,Z5772,Z1403,Z1403⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7038 u80 80),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3475⟩,⟨⟨(R u7 Z716 7),(R Z5086 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5998,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z7340 u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4178 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5321,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z6522,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2898 64),(R Z7669 u85 85),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5507 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2236,Z6909,Z2236,Z2236⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z575 76),Z4947,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5805,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u109 Z2428 109),(R Z7114 u85 85),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3533⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5148 u84 84),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u100 Z1754 100),(R Z6110 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,Z7392,Z2659,Z2659⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R (R Z5192 u84 84) u127 127),Z908,Z908⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6238,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2757,(R Z7487 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4291,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5389 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z6654 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7793,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4672 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,Z5723,Z1363,Z1363⟩,⟨(R u100 Z2276 100),(R Z6940 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3373⟩,⟨⟨(R u109 Z629 109),Z5038,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1572,(R Z5849 u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z7267 u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z5266,Z943,Z943⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,⟨Z2821,Z7527,Z2821,Z2821⟩⟩,⟨⟨Z292,(R Z4368 u127 127),Z292,Z292⟩,⟨Z1201,(R Z5416 u127 127),Z1201,Z1201⟩,⟨Z2183,(R Z6806 u85 85),Z2183,Z2183⟩,⟨(R u57 Z3034 57),Z7831,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4715,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1385,Z5750,Z1385,Z1385⟩,⟨(R u109 Z2330 109),Z6992,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3428⟩,⟨⟨Z695,(R Z5070 u84 84),Z695,Z695⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5871 u127 127),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7308 u85 85),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z987,Z5301,Z987,Z987⟩,⟨(R Z1976 u104 104),Z6438,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2863,Z7594,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),Z4543,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),Z5490,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2217,Z6892,Z2217,Z2217⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z514 u12 12),(R Z4914 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5780,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u126 Z2390 126),Z7058,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩,⟨⟨(R u7 Z723 7),(R Z5093 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨(R u116 Z2643 116),Z7349,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5326 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z6550 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7675 u85 85),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z334,Z4596,Z334,Z334⟩,⟨(R (R Z1314 u30 30) u58 58),Z5549,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2240,Z6919,Z2240,Z2240⟩,Z3319⟩,⟨⟨(R u76 Z582 76),Z4963,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1496 u125 125),(R Z5810 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2434,Z7175,Z2434,Z2434⟩,Z3550⟩,⟨⟨(R u1 Z823 1),(R (R Z5156 u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u36 36),Z6126,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2697 116),(R (R Z7411 u80 80) u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z5201,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z6302 u80 80) u85 85),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2770 u85 85) u125 125),Z7492,(R (R Z2770 u85 85) u125 125),(R (R Z2770 u85 85) u125 125)⟩⟩,⟨⟨Z262,Z4304,Z262,Z262⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6686 u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7808 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4687,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z5734,Z1369,Z1369⟩,⟨Z2280,(R Z6947 u85 85),Z2280,Z2280⟩,Z3382⟩,⟨⟨(R u109 Z644 109),Z5045,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1581 96),Z5854,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2509 57),(R Z7293 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4064,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z5275,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z6386,Z1937,Z1937⟩,⟨Z2830,(R Z7568 u85 85),Z2830,Z2830⟩⟩,⟨⟨Z296,Z4400,Z296,Z296⟩,⟨(R Z1207 u32 32),Z5457,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2188,(R Z6820 u85 85),Z2188,Z2188⟩,⟨(R u121 Z3058 121),Z7839,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4722,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1389,Z5755,Z1389,Z1389⟩,⟨(R u109 Z2339 109),Z7001,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3446⟩,⟨⟨(R Z702 u80 80),(R Z5077 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1666 1),Z5966,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7325,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,Z5308,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z6478 u85 85),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,Z7604,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z321 71),(R Z4551 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z5494,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R Z6896 u104 104),Z2224,Z2224⟩,(R u64 Z3219 64)⟩,⟨⟨(R u76 Z522 76),Z4921,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u96 Z1433 96),Z5786,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2401,(R Z7068 u80 80),Z2401,Z2401⟩,Z3515⟩,⟨⟨(R u71 Z746 71),(R Z5100 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),Z6046,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2647 116),Z7377,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3726⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4199,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,Z5370,Z1118,Z1118⟩,⟨Z2044,Z6570,Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7714,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4618 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1331,Z5569,Z1331,Z1331⟩,⟨Z2248,Z6924,Z2248,Z2248⟩,Z3324⟩,⟨⟨(R u76 Z592 76),Z5005,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5815 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2454,(R Z7199 u80 80),Z2454,Z2454⟩,Z3566⟩,⟨⟨(R u65 Z851 65),(R (R Z5164 u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1793 100),Z6154,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z7437 u80 80),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z5206,Z917,Z917⟩,⟨(R Z1897 u45 45),(R Z6322 u80 80),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2806 126),(R (R Z7507 u85 85) u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z6719 u85 85),Z2145,Z2145⟩,⟨(R u57 Z3020 57),(R Z7818 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4699,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,Z5738,Z1374,Z1374⟩,⟨(R u76 Z2284 76),Z6961,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3388⟩,⟨⟨Z654,Z5052,Z654,Z654⟩,⟨Z1590,Z5860,Z1590,Z1590⟩,⟨(R u121 Z2538 121),(R Z7297 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,Z5292,Z972,Z972⟩,⟨Z1957,Z6406,Z1957,Z1957⟩,⟨Z2836,(R Z7577 u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),Z4412,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1223 96),Z5466,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,⟨Z3071,Z7850,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z480 76),(R Z4727 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1393,Z5768,Z1393,Z1393⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7028 u104 104),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3469⟩,⟨⟨(R u7 Z707 7),(R Z5082 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5982 u85 85),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z7336 u85 85),Z2629,Z2629⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,Z5316,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R (R Z7647 u85 85) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),Z4564,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z5501,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6901,Z2232,Z2232⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z531,Z4935,Z531,Z531⟩,⟨Z1458,Z5797,Z1458,Z1458⟩,⟨(R Z2422 u45 45),(R Z7074 u80 80),(R Z2422 u45 45),(R Z2422 u45 45)⟩,Z3524⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5113 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1741 100),Z6070,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,(R Z7383 u104 104),Z2655,Z2655⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4231,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1124 u85 85),Z5375,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2054,(R Z6610 u104 104),Z2054,Z2054⟩,⟨(R u121 Z2951 121),Z7727,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4660,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1340,Z5582,Z1340,Z1340⟩,⟨(R (R Z2268 u12 12) u36 36),Z6928,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3339⟩,⟨⟨(R u76 Z596 76),Z5014,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5840,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2463,Z7217,Z2463,Z2463⟩,Z3572⟩,⟨⟨Z873,(R (R Z5177 u84 84) u127 127),Z873,Z873⟩,⟨Z1808,Z6182,Z1808,Z1808⟩,⟨Z2719,(R Z7467 u80 80),Z2719,Z2719⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R Z5186 u84 84) u127 127),Z882,Z882⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z6214 u104 104),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7480 u80 80) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5384,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6638,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z7751,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4668,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1349,(R Z5716 u127 127),Z1349,Z1349⟩,⟨(R u100 Z2273 100),(R Z6937 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3357⟩,⟨⟨(R Z621 u45 45),Z5027,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u126 Z1546 126),(R Z5846 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u64 Z2474 64),Z7256,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5221 u127 127),Z940,Z940⟩,⟨(R u109 Z1911 109),(R Z6354 u85 85),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u126 Z2815 126),Z7522,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z289,Z4360,Z289,Z289⟩,⟨(R u71 Z1175 71),Z5413,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6795,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z7826 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z440,(R Z4708 u127 127),Z440,Z440⟩,⟨Z1379,(R Z5746 u127 127),Z1379,Z1379⟩,⟨(R u109 Z2325 109),(R Z6976 u85 85),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3424⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5063 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5868 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2551 121),(R Z7304 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4128 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,(R Z5297 u127 127),Z981,Z981⟩,⟨(R Z1972 u104 104),Z6426,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2852,Z7591,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z314 7),Z4531,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1242 57),Z5476,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,(R Z6889 u85 85),Z2209,Z2209⟩,(R u126 Z3204 126)⟩,⟨⟨Z491,(R Z4904 u84 84),Z491,Z491⟩,⟨Z1409,(R Z5773 u127 127),Z1409,Z1409⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7054,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3498⟩,⟨⟨(R u7 Z719 7),(R (R Z5087 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6002,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z7342 u85 85),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4179 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1099 u54 54),Z5323,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2018 71),Z6530,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2905 116),(R Z7672 u85 85),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4584,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5508 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2237,Z6911,Z2237,Z2237⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u76 Z576 76),Z4949,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1473 u61 61),(R Z5806 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u109 Z2429 109),(R Z7158 u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3534⟩,⟨⟨Z811,(R Z5150 u84 84),Z811,Z811⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨Z2665,Z7394,Z2665,Z2665⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,Z5193,Z910,Z910⟩,⟨(R u100 Z1859 100),Z6262,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2766 u125 125),(R Z7489 u85 85),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4292,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5397,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6658,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7798 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4679,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z5724 u127 127),Z1364,Z1364⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6941 u80 80) u104 104),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3375⟩,⟨⟨(R u109 Z632 109),Z5039,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1574 u32 32),Z5850,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z7278 u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,(R Z5267 u127 127),Z958,Z958⟩,⟨Z1925,Z6370,Z1925,Z1925⟩,⟨Z2825,Z7528,Z2825,Z2825⟩⟩,⟨⟨Z293,Z4380,Z293,Z293⟩,⟨(R Z1203 u32 32),(R Z5417 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2185,Z6807,Z2185,Z2185⟩,⟨(R u121 Z3046 121),(R Z7833 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4716,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1386,(R Z5751 u127 127),Z1386,Z1386⟩,⟨(R u109 Z2332 109),Z6993,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3430⟩,⟨⟨(R Z699 u80 80),(R Z5071 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5872 u127 127),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7309,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4147 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z992 u52 52),(R Z5302 u127 127),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1977,Z6446,Z1977,Z1977⟩,⟨Z2864,Z7596,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),Z4544,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1265 121),Z5491,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,Z6893,Z2220,Z2220⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z515 u12 12),(R Z4915 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u96 Z1427 96),(R Z5782 u127 127),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2391 126),Z7059,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩,⟨⟨(R u7 Z725 7),(R Z5095 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6018,Z1729,Z1729⟩,⟨(R u116 Z2644 116),Z7370,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4187 u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,(R Z5339 u127 127),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6554,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R (R Z7678 u85 85) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4602,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1316,(R Z5550 u127 127),Z1316,Z1316⟩,⟨Z2242,(R Z6920 u85 85),Z2242,Z2242⟩,Z3320⟩,⟨⟨(R u76 Z586 76),Z4964,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1497 u85 85) u125 125),Z5812,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨(R u109 Z2438 109),Z7179,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3551⟩,⟨⟨(R u65 Z840 65),(R Z5158 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u36 36),Z6138,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z7413 u80 80),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z914 u84 84),Z5202,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1871,(R Z6306 u80 80),Z1871,Z1871⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7501 u85 85),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩⟩,⟨⟨Z267,Z4307,Z267,Z267⟩,⟨(R u7 Z1146 7),Z5401,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6690,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7809 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5735,Z1370,Z1370⟩,⟨(R u76 Z2281 76),Z6949,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3384⟩,⟨⟨Z646,(R Z5046 u127 127),Z646,Z646⟩,⟨(R u96 Z1582 96),(R Z5856 u127 127),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 Z2512 57),(R Z7294 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R Z5276 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6390,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2831,(R Z7569 u85 85),Z2831,Z2831⟩⟩,⟨⟨Z297,Z4404,Z297,Z297⟩,⟨(R u96 Z1210 96),Z5458,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2189,(R Z6823 u85 85),Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R Z7843 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4723,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,Z5758,Z1390,Z1390⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7017 u104 104),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3455⟩,⟨⟨Z703,(R Z5078 u84 84),Z703,Z703⟩,⟨(R u1 Z1672 1),(R Z5970 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R Z7332 u85 85),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4164 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5309 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6494,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u127 127),Z7627,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4553,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z5497,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z6897,Z2226,Z2226⟩,(R u64 Z3221 64)⟩,⟨⟨(R u76 Z525 76),Z4930,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1436 76),(R Z5787 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2407,(R Z7069 u80 80),Z2407,Z2407⟩,Z3517⟩,⟨⟨(R u71 Z748 71),(R (R Z5101 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1738 u36 36),(R Z6054 u85 85),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u116 Z2648 116),(R Z7378 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4200,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1119,Z5371,Z1119,Z1119⟩,⟨Z2046,Z6586,Z2046,Z2046⟩,⟨(R u57 Z2947 57),Z7715,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4620 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1336,Z5570,Z1336,Z1336⟩,⟨Z2254,Z6925,Z2254,Z2254⟩,Z3326⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5010,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u126 Z1533 126),(R Z5816 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2459,(R Z7201 u80 80),Z2459,Z2459⟩,Z3568⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1796 100),Z6158,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z7443 u80 80),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5207 u127 127),Z924,Z924⟩,⟨(R u109 Z1899 109),(R (R Z6330 u80 80) u104 104),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2807 126),(R Z7509 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z285,Z4332,Z285,Z285⟩,⟨(R u71 Z1163 71),(R Z5407 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R Z6752 u85 85),Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z7820,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4700,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,Z5741,Z1375,Z1375⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6963,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3390⟩,⟨⟨Z657,(R Z5053 u127 127),Z657,Z657⟩,⟨(R Z1605 u127 127),(R Z5861 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2544 121),(R Z7298 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5293,Z973,Z973⟩,⟨Z1959,Z6410,Z1959,Z1959⟩,⟨Z2840,Z7578,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z306 7),Z4415,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1228 96),Z5470,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2200,Z6885,Z2200,Z2200⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u76 Z481 76),(R Z4728 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1394,Z5769,Z1394,Z1394⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7030 u104 104),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R Z5083 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5986,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z7337 u85 85),Z2632,Z2632⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4170 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,Z5317,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6510,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2886 64),(R Z7659 u85 85),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4575,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5502 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6902 u80 80),Z2233,Z2233⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z535,(R Z4936 u127 127),Z535,Z535⟩,⟨Z1461,Z5799,Z1461,Z1461⟩,⟨(R Z2423 u45 45),(R Z7078 u80 80),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3527⟩,⟨⟨(R Z780 u12 12),(R Z5141 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1749 100),(R Z6082 u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2656,(R Z7388 u104 104),Z2656,Z2656⟩,Z3753⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4239,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1125 u85 85),Z5379,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R Z2055 u36 36),Z6614,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2952 121),Z7729,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4662,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5585 u127 127),Z1341,Z1341⟩,⟨Z2269,Z6931,Z2269,Z2269⟩,Z3351⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5015,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5841,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u64 Z2464 64),Z7218,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3574⟩,⟨⟨Z875,(R Z5179 u84 84),Z875,Z875⟩,⟨Z1817,Z6190,Z1817,Z1817⟩,⟨Z2735,(R (R Z7469 u80 80) u104 104),Z2735,Z2735⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29922 ok29922)
