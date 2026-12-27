import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s33276 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 10805829783) (lf 128657491320938) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 8412679167994082541622) (lf 69823350956087) (lf 69823350956087)) (node (lf 6376071249) (lf 8191029990041315360788) (lf 6376071249) (lf 6376071249))) (node (node (lf 9731907717) (lf 3375473) (lf 9731907717) (lf 9731907717)) (node (lf 56628540137507) (lf 8412535036313332006936) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369543875) (lf 8855464086054305038408) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068073544) (lf 828753601639006240) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 11879456909) (lf 109961632866376) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 119859653607488) (lf 4228259887) (lf 4228259887)) (node (lf 12175328513094792527882) (lf 630578720528236552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507057660081) (lf 8191246172719034187814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026205551422750854) (lf 1026920779659116598) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 828761849185206420) (lf 8855473077860397006892) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698569875) (lf 882780299661443080) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 999910174259609674) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597573) (lf 3408193) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 1117018059967332363) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926223028272) (lf 9150639002936354357302) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 6493974572352735019030) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 900803496814116888) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768226848774) (lf 1080983771698561110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986469458493610) (lf 999900283084193824) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 10470121598) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1035945572509204566) (lf 16040583343) (lf 16040583343)) (node (lf 129756332376260) (lf 8781325793804024987656) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023603) (lf 891809489148756016) (lf 2023603) (lf 2023603))) (node (node (lf 84122774184073) (lf 119859653435456) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322647) (lf 8633941016587685855284) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 6125012663782550487052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 3422871587) (lf 1117021358502264843) (lf 3422871587) (lf 3422871587)) (node (lf 141300197630113) (lf 8855401031261475225664) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062975421309026468) (lf 792716003695263766) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 253963) (lf 810731505138958360) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 9150611964845915668504) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 1053967671760863332) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 828755800930730020) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537312403) (lf 819754097288069172) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 1117019161895043174) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 7305649318299359805448) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 108863999901766) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421711769747) (lf 1026930675263766600) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614297241) (lf 1035947773143072820) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426882121) (lf 828753600296828940) (lf 66526426882121) (lf 66526426882121)) (lf 3326229))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 1026906487148806168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 1116998269160849472) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 8191246163922941165590) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 1053925884748972056) (lf 1695903) (lf 1695903)) (node (lf 1351104630041640972) (lf 963869286773473332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5973352521) (lf 1035953267077333092) (lf 5973352521) (lf 5973352521)) (node (lf 1080995317913796814) (lf 828759099599880230) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517438318590189256710) (lf 1053941275965161483) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 8412616112101741101100) (lf 12148170915) (lf 12148170915)) (node (lf 14027399313) (lf 8781442887394336833544) (lf 14027399313) (lf 14027399313)) (node (lf 2105533) (lf 1071961172301512766) (lf 2105533) (lf 2105533))) (node (node (lf 846764701413228692) (lf 1035945571099918422) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 104466222563498) (lf 1053941277307781172) (lf 104466222563498) (lf 104466222563498)) (node (lf 999919527894007962) (lf 909828289194442764) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173)))) (node (node (node (node (lf 548869) (lf 3424565) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 136354072682616) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 1026940574022533174) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 729121) (lf 720657310145576980) (lf 729121) (lf 729121))) (node (node (lf 13490069641) (lf 3539313) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912193109417990) (lf 7896071238244798824472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369576645) (lf 8855473093253559795784) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098570) (lf 8191102054232423186464) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14026940553) (lf 14631010315) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 1116998271174115392) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 666607517547266056) (lf 14698504387) (lf 14698504387)) (node (lf 1085498367919390896) (lf 792726998811541546) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 48929945346069) (lf 1035927979182309430) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 9150666019036560490540) (lf 34638307581975) (lf 34638307581975)) (node (lf 14094467220) (lf 8191246156226359771144) (lf 14094467220) (lf 14094467220)) (node (lf 3416479) (lf 1071978764487606360) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 125353654730852) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926222913568) (lf 7896107289032050409536) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 720658409657204758) (lf 15504007331) (lf 15504007331))) (node (node (lf 1206988890464952330) (lf 3383707) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12416589989) (lf 8855401009271242670104) (lf 12416589989) (lf 12416589989)) (node (lf 127007083520195) (lf 8634103164865969160278) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726117) (lf 8191210140623480274976) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 900814492534374444) (lf 12013723795) (lf 12013723795)) (node (lf 35737416605713) (lf 125358956576868) (lf 35737416605713) (lf 35737416605713)) (node (lf 129756332327052) (lf 7453178234893030866952) (lf 129756332327052) (lf 129756332327052)) (node (lf 135255098540210) (lf 8781650074967428808752) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 88520954912905) (lf 1035933474257109003) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 8412616116499787612212) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 7305604284502109274124) (lf 135804653068487) (lf 135804653068487)) (lf 3293453))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 1117024657037197323) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595480224) (lf 1053962172457893952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927719) (lf 909828289865531414) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187979) (lf 900803493189844999) (lf 1187979) (lf 1187979)) (node (lf 15772000427) (lf 1053925884144992280) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 1053968771272491110) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 7010555471708161441828) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10537345173) (lf 900818890580885556) (lf 10537345173) (lf 10537345173)) (node (lf 132503030833297) (lf 131951865348208) (lf 132503030833297) (lf 132503030833297)) (node (lf 13893198023) (lf 828753600028393480) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 114361558040656) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 1053952273028038728) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 119858848055348) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 7010528436916257636364) (lf 5973286937) (lf 5973286937)) (lf 3277079))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 85772108546072) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 8634040106774604464200) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1071939182068957206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 1116976279532273688) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 1053941279321047092) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 1080989263351119972) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317645164718) (lf 891813892429758502) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 100615582834835) (lf 1116991672695062580) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 900814491930394668) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 909828288926007304) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 8781541999571487998020) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 1117010364392734806) (lf 1302559) (lf 1302559)) (node (lf 104465551409306) (lf 981890284097372214) (lf 104465551409306) (lf 104465551409306)) (node (lf 8523604047) (lf 7453340366678639755276) (lf 8523604047) (lf 8523604047)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 14630764555) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 1117012566570106934) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 101165002588180) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 864774699795087384) (lf 15503515811) (lf 15503515811)) (node (lf 1613957) (lf 9150639012831959007304) (lf 1613957) (lf 1613957)) (node (lf 131407546245347) (lf 7674638256163890004000) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7674638256168252833928) (lf 126454307012619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1026930676673052744) (lf 11879702699) (lf 11879702699)) (node (lf 129207314768067) (lf 6272568599774962565128) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 936849888971980842) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 1116992772206690358) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 981884786404933684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 999873890375893000) (lf 52232775721031) (lf 52232775721031)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 864779649745649816) (lf 1080990363735162982) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744825) (lf 8633977051981774651456) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 6493992586751244533782) (lf 1876069) (lf 1876069))) (node (node (lf 11611021453) (lf 3506559) (lf 11611021453) (lf 11611021453)) (node (lf 828759099600830600) (lf 1035947771264024600) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023044291) (lf 8634112172065223917654) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974509) (lf 8191246169420499304480) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 1026915279751708683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 136354072854648) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 828750301493461000) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 104465953390654) (lf 8121147479) (lf 8121147479))) (node (node (lf 720660063086346376) (lf 1116998269764829248) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639157) (lf 9150485879449511854132) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 8781343810401557757964) (lf 999917328870719638) (lf 999917328870719638)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 136348502573176) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 8486529200181396406336) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 1071957876451164182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 963853892201398296) (lf 1695889) (lf 1695889)) (node (lf 8633859947400709554314) (lf 819749700650844204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 1080992568060018794) (lf 48933166964745) (lf 48933166964745)) (node (lf 110620845065368920025317422) (lf 891813892295540772) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 119858848129076) (lf 10537312389) (lf 10537312389)) (node (lf 8855301943827497320592) (lf 981883686356418604) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714439) (lf 8191102041038283653128) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161176) (lf 130854232637528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 1117002668079775816) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184537) (lf 9150611980239078457396) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 8191120057635816423436) (lf 122610245066955) (lf 122610245066955)) (lf 3490073))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 7896017195049270280216) (lf 12148056197) (lf 12148056197)) (node (lf 1459205866317692932) (lf 1026940575230492744) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121098343) (lf 7453277323980437848090) (lf 8121098343) (lf 8121098343))) (node (node (lf 2214731785) (lf 98966516588596) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 900819991501799478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114362699792580) (lf 1117019159881777254) (lf 114362699792580) (lf 114362699792580)) (node (lf 7584210993) (lf 999900283486847014) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782161559) (lf 864791193073483830) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347856932) (lf 1026940573351444524) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761491) (lf 1071957875511640072) (lf 1761491) (lf 1761491)) (node (lf 17249018097) (lf 909835982286176326) (lf 17249018097) (lf 17249018097))) (node (node (lf 6375612447) (lf 125358956118023) (lf 6375612447) (lf 6375612447)) (node (lf 1548445) (lf 7896107283534492270646) (lf 1548445) (lf 1548445)) (node (lf 1004422578034032798) (lf 891789697939456012) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 1053967664244621323) (lf 4362346521) (lf 4362346521)) (node (lf 12819292319) (lf 9150611981338590085174) (lf 12819292319) (lf 12819292319)) (node (lf 7181459523) (lf 999880487445659668) (lf 7181459523) (lf 7181459523))) (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 8486403077401597247512) (lf 127005875298467) (lf 127005875298467)) (node (lf 47834058006599) (lf 1117002667207360584) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 855785095008075808) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5570207763) (lf 136349911810059) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 1117002669220626504) (lf 12819226795) (lf 12819226795)) (node (lf 15906463941) (lf 7305586267904576503816) (lf 15906463941) (lf 15906463941)) (node (lf 679987) (lf 891813893100847152) (lf 679987) (lf 679987))) (node (node (lf 10330573015638421454868) (lf 100064014286859) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802102669479) (lf 9150404814656219037748) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 6272568601973985820684) (lf 52232641372183) (lf 52232641372183)) (lf 3227913))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 126452897923174) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 981902379396546624) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 7305658333195195957270) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11611119757) (lf 85772108619800) (lf 11611119757) (lf 11611119757)) (node (lf 101166882275464) (lf 119856969007128) (lf 101166882275464) (lf 101166882275464)) (node (lf 8486466154191170060422) (lf 9150666042126304673878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941677) (lf 8781587015776552484896) (lf 1941677) (lf 1941677))) (node (node (lf 1243006692703223812) (lf 1116987274648551468) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 132503030849709) (lf 1080989265364385892) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 8191075019440519381000) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 936856486981271620) (lf 8523800631) (lf 8523800631))) (node (node (lf 828750302635262088) (lf 963880280480464968) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288719513) (lf 8486466143189543338036) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 720652912099065868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 810733705034629144) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8855473088855513284672) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 8781505945485701529622) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 1026904286984699928) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1026915283510263852) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 131956026097776) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 891802892078989348) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 7379562415175108132908) (lf 3691405347) (lf 3691405347)) (node (lf 12396716465226540187664) (lf 7305676339897124077576) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140754200477880) (lf 8781541996272953114686) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86322065875085) (lf 119861129830486) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684976283) (lf 9150620987438333214772) (lf 12684976283) (lf 12684976283)) (node (lf 122060489244874) (lf 792710506137124876) (lf 122060489244874) (lf 122060489244874)) (lf 3277083))) (node (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 8855247886883911794712) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495683) (lf 1117012567778066504) (lf 13490495683) (lf 13490495683)) (node (lf 7584129097) (lf 999883785980543002) (lf 7584129097) (lf 7584129097))) (node (node (lf 5436088337) (lf 100066028249142) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 1080963976596946998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114362699792520) (lf 5903588682303826657288) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192107217) (lf 8781505954281794551846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 900819990360948790) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 1117012565899018284) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 8191210127429340741640) (lf 14698602707) (lf 14698602707)) (node (lf 3162371) (lf 8781587036667273412678) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 126458468032614) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 8855337975369133785142) (lf 12685058221) (lf 12685058221)) (node (lf 1004422578034032798) (lf 936825694213242892) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457325))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 131956026171504) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956079) (lf 8486466144289054965814) (lf 69823350956079) (lf 69823350956079)) (node (lf 6376071201) (lf 828750302298767380) (lf 6376071201) (lf 6376071201))) (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 8486322012608304431128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646789) (lf 9150611991234194735176) (lf 1646789) (lf 1646789)) (node (lf 1621361844068057160) (lf 7305658338692754096160) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 14026940557) (lf 109961632350219) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 1026926278626541632) (lf 7449485359) (lf 7449485359)) (node (lf 13893198019) (lf 828743704423596040) (lf 13893198019) (lf 13893198019)) (node (lf 141303419117745) (lf 8781559997477323096102) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1253401) (lf 1026920777309929483) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 9150620983040286703660) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14161584277) (lf 7453376393276635529224) (lf 14161584277) (lf 14161584277)) (node (lf 3260675) (lf 999913472794493008) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138823) (lf 3440961) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 1117018061242564708) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028256) (lf 1053942376819408950) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 828750302432985110) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416589991) (lf 981902376712192024) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 1117012568717590614) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062978719843958954) (lf 1071957877122252832) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 810742494416699403) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1080981568782991446) (lf 1450033) (lf 1450033)) (node (lf 114362766885004) (lf 828747002958528520) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859795) (lf 8781541988576371720240) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 119859652853771) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 8855301945472603127860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 6272586616372495335436) (lf 122609976631495) (lf 122609976631495)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 6644097059) (lf 1117021359777448042) (lf 6644097059) (lf 6644097059)) (node (lf 7121298999747529801888) (lf 963875881829974080) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 129757741613220) (lf 855785094336987158) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 647199) (lf 819738704125280280) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 1026904286380720152) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 1080989269525135460) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574799) (lf 7010528450110397169700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925139) (lf 864790093561856052) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 126454307209318) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 738665111585325064) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 999907981276201030) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671595675) (lf 1026930675532202056) (lf 10671595675) (lf 10671595675)) (node (lf 12953526453) (lf 1053962171652587572) (lf 12953526453) (lf 12953526453)) (node (lf 48934106505241) (lf 7305658327697637818380) (lf 48934106505241) (lf 48934106505241)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 1035913686403563544) (lf 11611185315) (lf 11611185315)) (node (lf 14161600707) (lf 981902379933417544) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 8781541974282720559126) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 1053925885017407512) (lf 1695919) (lf 1695919)) (node (lf 1351106279510409228) (lf 119858848301108) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852041) (lf 8855491123045232099428) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913796782) (lf 8781442903887011250214) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546404981246148614) (lf 1053941278180196404) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 8486403088396713525292) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 855785093397463048) (lf 16174948497) (lf 16174948497)) (node (lf 1941693) (lf 7453376426261984362564) (lf 1941693) (lf 1941693))) (node (node (lf 846764701413228684) (lf 1035945571368353878) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 104466222563482) (lf 9150666023434607001652) (lf 104466222563482) (lf 104466222563482)) (node (lf 1826911) (lf 936849886958714892) (lf 1826911) (lf 1826911)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 136354072559627) (lf 14966579355) (lf 14966579355)) (node (lf 11732696719070564040734) (lf 1035947773277290550) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 663585) (lf 828753600833699860) (lf 663585) (lf 663585))) (node (node (lf 13490135177) (lf 3359091) (lf 13490135177) (lf 13490135177)) (node (lf 88859811120685952352403462) (lf 981890282084106264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 9150620998433449492552) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545429098538) (lf 828755800662294560) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879587985) (lf 14631010443) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 105563586281536) (lf 4228243495) (lf 4228243495)) (node (lf 15772246211) (lf 5903633718300100444168) (lf 15772246211) (lf 15772246211)) (node (lf 9445818464107209818288) (lf 8781442906086034505770) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143619768329) (lf 1053942375476805643) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437260579116744491030) (lf 1080958477025542188) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14094467220) (lf 8781541966586139164680) (lf 14094467220) (lf 14094467220)) (lf 3449251))) (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 106113677861009) (lf 1053968765970890854) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421873) (lf 981894682815037504) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442819) (lf 8191075027137100775446) (lf 15772442819) (lf 15772442819))) (node (node (lf 9731940485) (lf 3408255) (lf 9731940485) (lf 9731940485)) (node (lf 11879620745) (lf 9150548914451132366872) (lf 11879620745) (lf 11879620745)) (node (lf 118211393167559) (lf 8855464093750886432854) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941739) (lf 7305793446681575456800) (lf 1941739) (lf 1941739))) (node (node (lf 14161207443) (lf 119858311258156) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 126458468204646) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 6051252706886319079432) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 891817192172601406) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349909) (lf 1035933476740448320) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 8486403092794760036404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 7453178237092054122508) (lf 122609976533143) (lf 122609976533143)) (lf 3326221))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 1117024658312331376) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 1080983770222166080) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6912794663) (lf 936849887629803542) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187975) (lf 900803497418096664) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 9150666008041444212760) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 1080990369036763238) (lf 5436416071) (lf 5436416071)) (node (lf 69826438324271) (lf 792723700276658212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190661) (lf 900818886352863243) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 136349911859320) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 7305658325498614562824) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 999913478834339920) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 1080973870792310856) (lf 14698127515) (lf 14698127515)) (node (lf 136901614280857) (lf 8486529193584326639668) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120901657) (lf 7305676342096147333132) (lf 8120901657) (lf 8120901657)) (lf 3293463))) (node (node (node (lf 581639) (lf 3228009) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 7379472332187444281368) (lf 12148121765) (lf 12148121765)) (node (lf 8338874188302428700867) (lf 8855401035659521736776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584145509) (lf 7453205266386399789082) (lf 7584145509) (lf 7584145509))) (node (node (lf 2214731789) (lf 1116976279800709144) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 1080962877085319220) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 1117018060370149476) (lf 110514274869385) (lf 110514274869385)) (node (lf 1076488969238724782) (lf 909828290939273254) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 118207768879251) (lf 1116991672963498036) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466531) (lf 981902378054369324) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 936849886690279432) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640382) (lf 936856480538820676) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 1117010364661170262) (lf 2214846491) (lf 2214846491)) (node (lf 1581245) (lf 8412580088802280210486) (lf 1581245) (lf 1581245)) (node (lf 122610245099727) (lf 855760900920426508) (lf 122610245099727) (lf 122610245099727)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 14630871166) (lf 1318945) (lf 1318945)) (node (lf 106115691372719) (lf 119858982273078) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 855765298966937620) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 12282355879) (lf 7896107267041817853976) (lf 12282355879) (lf 12282355879)) (node (lf 15369543813) (lf 1053952272424058952) (lf 15369543813) (lf 15369543813)) (node (lf 131407546245323) (lf 792721501253402656) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1204243) (lf 128653330300939) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 1035937875927810120) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478159274122) (lf 6493929528659879837704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 999900283755282474) (lf 974899) (lf 974899))) (node (node (lf 48930482233365) (lf 1116992771199516683) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503480342) (lf 8412535051706494795828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232775720983) (lf 1071931485487562760) (lf 52232775720983) (lf 52232775720983)) (lf 3383707))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 864779649745649808) (lf 1117019160485757030) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691323553) (lf 8855337980866691924032) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806309) (lf 738672808166719510) (lf 6778806309) (lf 6778806309))) (node (node (lf 95118293049477) (lf 3539327) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275492) (lf 1053962169773539352) (lf 101166882275492) (lf 101166882275492)) (node (lf 127008023109831) (lf 8855473100950141190230) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177901) (lf 909815091565248544) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126800) (lf 14631010430) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449747535) (lf 7305631303900850290696) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 999903583229689918) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278484) (lf 1116998270033264704) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107974297) (lf 900818889976905780) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951382) (lf 6272613637970259607564) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 136347898544139) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8855464081656258527296) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 7305766419586253045782) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 119856969080856) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 864785696924631084) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 1117021365079048298) (lf 4899528713) (lf 4899528713)) (node (lf 132507192090855) (lf 936849888569327652) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147990677) (lf 119858847449099) (lf 12147990677) (lf 12147990677)) (node (lf 1466419) (lf 8412526040109193527340) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 8781397851398063046664) (lf 16040845519) (lf 16040845519)) (node (lf 141303956299961) (lf 1071978769453793374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043492070650799079562) (lf 109960223506504) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 1026919679543509044) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 828759097855049740) (lf 122610245066907) (lf 122610245066907)) (lf 3162395))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 981883685014241304) (lf 15369412773) (lf 15369412773)) (node (lf 11953940559313576148996) (lf 1035947774485250120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145481) (lf 909828290133966874) (lf 7584145481) (lf 7584145481))) (node (node (lf 3288473609) (lf 98966515908619) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 119858982518838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 9150666053121420951658) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856716849) (lf 1071957877524906022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171532435) (lf 864791188308672523) (lf 118208171532435) (lf 118208171532435)) (node (lf 169328347856916) (lf 1035947772606201900) (lf 169328347856916) (lf 169328347856916)) (node (lf 1794259) (lf 7305766411889671651336) (lf 1794259) (lf 1794259)) (node (lf 17249018049) (lf 8191264204709729747014) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 125358956404836) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 981894682143948854) (lf 12953559221) (lf 12953559221)) (node (lf 122610177982622) (lf 8781541968785162420236) (lf 122610177982622) (lf 122610177982622)) (lf 3375405)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 1080989263955099748) (lf 4362346513) (lf 4362346513)) (node (lf 864796144030826654) (lf 1026920779055136822) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459491) (lf 7453178242589612261398) (lf 7181459491) (lf 7181459491))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8633977029991542095896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 1026940576170016854) (lf 56630687899719) (lf 56630687899719)) (node (lf 129207851638955) (lf 891813892027105312) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 136349911965816) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 109961632792648) (lf 16040452267) (lf 16040452267)) (node (lf 13624713357) (lf 7453160220494521352200) (lf 13624713357) (lf 13624713357)) (node (lf 1666396739890462770) (lf 936849889374634032) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10330573011789929414664) (lf 900825487650652224) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642841255) (lf 7379562419573154644020) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 6493929530858903093260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260681))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 126453166358630) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171361) (lf 8412679173491640680512) (lf 106115557171361) (lf 106115557171361)) (node (lf 129757741859012) (lf 747680007421476886) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 6346382602072256233604) (lf 85772108652568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882259080) (lf 8486529178191163850776) (lf 101166882259080) (lf 101166882259080)) (node (lf 8486466157489772093574) (lf 1080981566769725526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 999887084515426336) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 1116987273641295883) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460911) (lf 1117018062383415396) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 8781370829800298774536) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 107764488273988) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270031589404983306) (lf 963880277192015883) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136902151184567) (lf 8634040095779488186420) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973401673) (lf 828752500785184780) (lf 5973401673) (lf 5973401673)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 900805697582202904) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 1035933475868033088) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7305793441184017317910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 1026904284635267083) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1080958479038808108) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 136354072608888) (lf 5973286981) (lf 5973286981)) (node (lf 132507192058031) (lf 999889283538681892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830433718291) (lf 1035926877187244043) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 981890283426283564) (lf 3691405331) (lf 3691405331)) (node (lf 14027448521) (lf 828759097586614280) (lf 14027448521) (lf 14027448521)) (node (lf 16712122552) (lf 936853182003937342) (lf 16712122552) (lf 16712122552))) (node (node (lf 88521223348365) (lf 119861129429003) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819259547) (lf 1035926878798266420) (lf 12819259547) (lf 12819259547)) (node (lf 122060489244826) (lf 8781442889593360089100) (lf 122060489244826) (lf 122060489244826)) (lf 3293467))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 9150395792063801491480) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 119860190232648) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121000009) (lf 7305649331493499338784) (lf 8121000009) (lf 8121000009))) (node (node (lf 5436219409) (lf 105563586355264) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1116992773615976502) (lf 1433647) (lf 1433647)) (node (lf 114362699776136) (lf 828739306377019400) (lf 114362699776136) (lf 114362699776136)) (node (lf 141303419363537) (lf 7305793449980110340134) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7895918115861830975622) (lf 963870384875814966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 119858311184428) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 8781505937789120135176) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 999907975236354118) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 126458467762187) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 9150485880549023481910) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 828744804740546580) (lf 778329) (lf 778329)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 131956025982987) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956063) (lf 8855401025763917086774) (lf 69823350956063) (lf 69823350956063)) (node (lf 6376005665) (lf 7010483405318030360596) (lf 6376005665) (lf 6376005665))) (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 9150404799263056248856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369576645) (lf 1026930674659786824) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 7674593220167616217120) (lf 1925227) (lf 1925227))) (node (node (lf 10805715081) (lf 117658214260822) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1035933477881299008) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 7010429355525432049672) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837136) (lf 999890383050309670) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 18143619768341) (lf 1026920779927552054) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 1035922480751755308) (lf 1499191) (lf 1499191)) (node (lf 1720516) (lf 7674737322161552801800) (lf 1720516) (lf 1720516)) (node (lf 3318163) (lf 1071971067906162768) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 125353386295396) (lf 88521223381137) (lf 88521223381137)) (node (lf 1441187619047604256) (lf 9150666024534118629430) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 7010483406417541988374) (lf 15772475619) (lf 15772475619))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879637129) (lf 8412679151501408124952) (lf 11879637129) (lf 11879637129)) (node (lf 113812943986883) (lf 119861129756758) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071985919098699946) (lf 7674701306558673305632) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 1117010365802020950) (lf 35737416622125) (lf 35737416622125)) (node (lf 129756332376204) (lf 7010456377123196321800) (lf 129756332376204) (lf 129756332376204)) (node (lf 1859763) (lf 936845485422542896) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 1026926274868150283) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925158) (lf 7896107282434980642868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 828747003226963980) (lf 122609976631447) (lf 122609976631447)) (lf 3244301))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 128651317035019) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 1026940574693621824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 882806692101259286) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 864774700399067160) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 8855473066865280729112) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 1117018066544164964) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574767) (lf 765702102512386084) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 864790088797028363) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 1117021360918298730) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 8191093033839028895752) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 1071965575314260038) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184565) (lf 1080983769416859700) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882073) (lf 7453232280287582666764) (lf 66526426882073) (lf 66526426882073)) (lf 3211543))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 1080949682677350424) (lf 12148056227) (lf 12148056227)) (node (lf 15235342531) (lf 8412679177889687191624) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 936831191771381782) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7600842271574581133446) (lf 1080947482513244184) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 1026919681556774964) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416009) (lf 9150639028225121796196) (lf 5436416009) (lf 5436416009)) (node (lf 8855513644349823500462) (lf 855785095410728998) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546408279781031942) (lf 1080962875676033076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499315) (lf 8855337969871575646252) (lf 1499315) (lf 1499315)) (node (lf 132505178546321) (lf 882806691161735176) (lf 132505178546321) (lf 132505178546321)) (node (lf 17181802684) (lf 7674737355146901635140) (lf 17181802684) (lf 17181802684))) (node (node (lf 846763051944411276) (lf 1080981567373705302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 104466222497946) (lf 1116991672091082804) (lf 104466222497946) (lf 104466222497946)) (node (lf 6376054863) (lf 101164465717260) (lf 6376054863) (lf 6376054863)) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3522869) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 136354072715384) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 1053962171786805302) (lf 12953575607) (lf 12953575607)) (node (lf 5973352481) (lf 747678907909849108) (lf 5973352481) (lf 5973352481))) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 8412580072309605793816) (lf 11745419427) (lf 11745419427)) (node (lf 125907571875973) (lf 1035937873914544200) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 765699903489130528) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027071633) (lf 125354795368459) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 963880281889751112) (lf 7449468967) (lf 7449468967)) (node (lf 15772377291) (lf 6051207670890045292552) (lf 15772377291) (lf 15772377291)) (node (lf 1153054011731607728) (lf 891813892698193962) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 48930482233367) (lf 1080963975187660854) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578662) (lf 1116987274044571692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1605780) (lf 909801897425715208) (lf 1605780) (lf 1605780)) (lf 3482023))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 7084274890716363292816) (lf 1080990363466727526) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691421857) (lf 8412616123096857378880) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442787) (lf 8781370837496880168982) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416491657) (lf 963853891597418520) (lf 12416491657) (lf 12416491657)) (node (lf 127007486189767) (lf 9150611998930776129622) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726061) (lf 7674737335355692335136) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 119858310512651) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672337) (lf 128657491460202) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465227) (lf 6125039683181291503624) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 909831590682116158) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094446217) (lf 1053947874981527616) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 8633977045384704884788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 693631314334793740) (lf 135804653068439) (lf 135804653068439)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 131950456062064) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 1117012567241195584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808365607) (lf 101165136805910) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 900803493189845003) (lf 1302673) (lf 1302673)) (node (lf 15772016811) (lf 1080947481909264408) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 1117019166055792742) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 8781442902787499622436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268876933) (lf 963869285364187188) (lf 10268876933) (lf 10268876933)) (node (lf 16174817457) (lf 6715425585324827770924) (lf 16174817457) (lf 16174817457)) (node (lf 16040714443) (lf 7453232278088559411208) (lf 16040714443) (lf 16040714443)) (node (lf 1117028512710705334) (lf 1071971072872398928) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10671579283) (lf 1080973871060746312) (lf 10671579283) (lf 10671579283)) (node (lf 12953526425) (lf 8634103146174271488052) (lf 12953526425) (lf 12953526425)) (node (lf 66526426767385) (lf 7453250294686092181516) (lf 66526426767385) (lf 66526426767385)) (lf 3326231))) (node (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 981879286967664664) (lf 11611185285) (lf 11611185285)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 8121016421) (lf 828753601236353050) (lf 8121016421) (lf 8121016421))) (node (node (lf 3288473613) (lf 83571944439832) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 1116991674104348724) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 9150666050922397696102) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 936849888703545382) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 98965107228724) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466515) (lf 8486466138791496826924) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 101164197281800) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563509310) (lf 8781650085962545086532) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 117656804900950) (lf 2214846487) (lf 2214846487)) (node (lf 1548469) (lf 8486367065097252634678) (lf 1548469) (lf 1548469)) (node (lf 122610245099679) (lf 7305793435686459179020) (lf 122610245099679) (lf 122610245099679)) (lf 3326247)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 4362346527) (lf 1035953267681312868) (lf 4362346527) (lf 4362346527)) (node (lf 106115691372703) (lf 8486529194683838267446) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 891794095985967124) (lf 7181475939) (lf 7181475939))) (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 15503581351) (lf 981894680130682904) (lf 15503581351) (lf 15503581351)) (node (lf 15369543813) (lf 9150666034429723279432) (lf 15369543813) (lf 15369543813)) (node (lf 130307900137643) (lf 8191147090228696973344) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1543675923) (lf 131951865233419) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1053952274437324872) (lf 16040468655) (lf 16040468655)) (node (lf 14027415749) (lf 828744803935240200) (lf 14027415749) (lf 14027415749)) (node (lf 811091) (lf 8781559999676346351658) (lf 811091) (lf 811091))) (node (node (lf 48929945329673) (lf 1116992772475125814) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091735) (lf 8633895980591412068404) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 5682272791614206427148) (lf 48934106488855) (lf 48934106488855)) (lf 3178761))) (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 864779649745617040) (lf 1117019159478976523) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197744817) (lf 9150485886046581620800) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 828753600967917590) (lf 6778560549) (lf 6778560549))) (node (node (lf 10537246853) (lf 83571943604235) (lf 10537246853) (lf 10537246853)) (node (lf 96768164659336) (lf 1080983767537811480) (lf 96768164659336) (lf 96768164659336)) (node (lf 7896134315035445444742) (lf 1035945570495938646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 936836689329520672) (lf 1941733) (lf 1941733))) (node (node (lf 29138736029715) (lf 1053936877918584843) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124835161333678096) (lf 1035953269090599012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 7674566185375712411656) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 1071961177267748926) (lf 8523800679) (lf 8523800679))) (node (node (lf 828746454143238280) (lf 105562176995392) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297269) (lf 981902378591240244) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 7305631306099873546252) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3342681) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 136348771008632) (lf 15235113123) (lf 15235113123)) (node (lf 5570650179) (lf 9150611986836148224064) (lf 5570650179) (lf 5570650179)) (node (lf 127008828350631) (lf 855766398478565398) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 119856968171531) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 900814493943660588) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 128657491214442) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192090831) (lf 999900283352629284) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147925125) (lf 1026919680147488820) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 8855247897879028072492) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 828755799051681800) (lf 1712209) (lf 1712209)) (node (lf 17181909238) (lf 891817185730150462) (lf 17181909238) (lf 17181909238))) (node (node (lf 88521223397525) (lf 109959619084299) (lf 88521223397525) (lf 88521223397525)) (node (lf 9150449853405433594008) (lf 8634112153373526245428) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245001371) (lf 7010555458514021908492) (lf 122610245001371) (lf 122610245001371)) (lf 3195163))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (node (lf 15369281669) (lf 8412526029114077249560) (lf 15369281669) (lf 15369281669)) (node (lf 1459221259681832964) (lf 1053962172994764872) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8121016393) (lf 936849887898239002) (lf 8121016393) (lf 8121016393))) (node (node (lf 5435957257) (lf 100066028216374) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 1026920781068402742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936859236700815496) (lf 1117024657439916144) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7583965233) (lf 855775194571587622) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 900819990092513334) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 1053962171115716652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728707) (lf 7453340364479616499720) (lf 1728707) (lf 1728707)) (node (lf 17248952513) (lf 8781560015069509140550) (lf 17248952513) (lf 17248952513))) (node (node (lf 4228112411) (lf 125358956118027) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 8412616117599299239990) (lf 12953559213) (lf 12953559213)) (node (lf 122610177917086) (lf 8191264172823892541452) (lf 122610177917086) (lf 122610177917086)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808763408) (lf 1080989262411497483) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1581121) (lf 8855473083357955145782) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 6051252714582900473878) (lf 15504023779) (lf 15504023779))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 8855337958876459368472) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 1035947775424774230) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458690250) (lf 936849888300892192) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570224147) (lf 10470088830) (lf 5570224147) (lf 5570224147)) (node (lf 12819226791) (lf 119861130002518) (lf 12819226791) (lf 12819226791)) (node (lf 15906513093) (lf 675614716802023432) (lf 15906513093) (lf 15906513093)) (node (lf 2023651) (lf 101166881636400) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454856) (lf 900825487919087680) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015642841239) (lf 981890283963154484) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 828744804203675660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 1080992560946429963) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 8486466149786613104704) (lf 106115288670369) (lf 106115288670369)) (node (lf 129757741858980) (lf 8191102048734865047574) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 253969) (lf 774702708119928856) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 8634103130781108699160) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 1117010363788755030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 1071944679627096096) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268876947) (lf 1116987274916986924) (lf 10268876947) (lf 10268876947)) (node (lf 16174686383) (lf 125354795581540) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 828752500516749320) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 999906881764573252) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270031589404983306) (lf 963880280748900424) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416639129) (lf 8855401024664405458996) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 7010501415318493364236) (lf 8120901719) (lf 8120901719)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 963856092365504536) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1053947874377547840) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 7674737329858134196246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458404) (lf 1116987276057837612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166948361) (lf 8855473108646722584676) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 8781650068370359042084) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 47832447000599) (lf 1053941275965161479) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 7896107278036934131756) (lf 12282405043) (lf 12282405043)) (node (lf 16174948559) (lf 7305703361494888349704) (lf 16174948559) (lf 16174948559)) (node (lf 17181909176) (lf 8191291221909447508030) (lf 17181909176) (lf 17181909176))) (node (node (lf 103914654638229) (lf 1026938371845161046) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819194011) (lf 8855491096656953032756) (lf 12819194011) (lf 12819194011)) (node (lf 122060489179290) (lf 855785093665898508) (lf 122060489179290) (lf 122060489179290)) (lf 3178785))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 7379517368183718068248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 8486529204579442917448) (lf 1614019) (lf 1614019)) (node (lf 8121098313) (lf 7674584212968361459744) (lf 8121098313) (lf 8121098313))) (node (node (lf 9731940489) (lf 105563585773579) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 900825489059938368) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 7010393326728413020168) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 7453376409769309945894) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026202252887867526) (lf 119858982346806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163571364) (lf 8855464070661142249516) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 7305793433487435923464) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 1071965570348023878) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 126458468065382) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 900819989488533558) (lf 12684992669) (lf 12684992669)) (node (lf 778321) (lf 7010438369321756573716) (lf 778321) (lf 778321)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 131956026204272) (lf 10671579287) (lf 10671579287)) (node (lf 69823216672799) (lf 963870384271835190) (lf 69823216672799) (lf 69823216672799)) (node (lf 729169) (lf 7305631310497920057364) (lf 729169) (lf 729169))) (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 7379562404179991855128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490495621) (lf 8634112164368642523208) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 747685504979615776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 14631010439) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 1080969474155085888) (lf 4228243499) (lf 4228243499)) (node (lf 15772278987) (lf 7305577260705321746440) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731837104) (lf 7010555475006696325162) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13745439023113) (lf 1035927978913873974) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 1053936879261270060) (lf 30239992635415) (lf 30239992635415)) (node (lf 1720468) (lf 891787498916200456) (lf 1720468) (lf 1720468)) (node (lf 3326211) (lf 8781650092559614853200) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 106113677893785) (lf 125352782102539) (lf 106113677893785) (lf 106113677893785)) (node (lf 1441187619047604256) (lf 1116992771602710582) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 7305631311597431685142) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416508041) (lf 8486466127796380549144) (lf 12416508041) (lf 12416508041)) (node (lf 118210990497987) (lf 8486529212276024311894) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177963) (lf 855771896036704288) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 117658214187094) (lf 62126769446959) (lf 62126769446959)) (node (lf 129755929673868) (lf 7305604282303086018568) (lf 129755929673868) (lf 129755929673868)) (node (lf 1728691) (lf 1071953475720118320) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349911) (lf 1035933476472012864) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925142) (lf 981894682009731124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 7010456379322219577356) (lf 118211661586583) (lf 118211661586583)) (lf 3260685))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1117024658043895920) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 1035947773948379200) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927751) (lf 891813891356016662) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723245044590002182) (lf 864774700667502616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 9150638986443679940632) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 125358956331108) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 828759099465662500) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 99516339658901) (lf 900818886352863239) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 1117024659453182064) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040730831) (lf 6272640657369000624136) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 111063023157322) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 1035937872303685643) (lf 10537361555) (lf 10537361555)) (node (lf 12416622745) (lf 1117012566435889204) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 828755799320117260) (lf 8120901705) (lf 8120901705)) (lf 3227927))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 1116978479696379928) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 8486466154184659615816) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 999881586957287446) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 1080947480969019403) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1035926880811532340) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286921) (lf 9150666049822886068324) (lf 5973286921) (lf 5973286921)) (node (lf 1080995317913600174) (lf 882806693175001126) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 87421443301523) (lf 1080962874132037643) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388643) (lf 9150485875051465343020) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823360086160) (lf 891813890416492552) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 69826438225983) (lf 891820484265033796) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846764701413179532) (lf 1080981565829988363) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 103366039781530) (lf 7379562420672666271798) (lf 103366039781530) (lf 103366039781530)) (node (lf 8523604055) (lf 1071957875780075532) (lf 8523604055) (lf 8523604055)) (lf 3227943)))) (node (node (node (node (lf 548875) (lf 3359031) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 14630838398) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 1080983769551077430) (lf 12953575599) (lf 12953575599)) (node (lf 1585318751787155488) (lf 936849887495585812) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 12282290339) (lf 9150449835259330035736) (lf 12282290339) (lf 12282290339)) (node (lf 1876165) (lf 8855491107652069310536) (lf 1876165) (lf 1876165)) (node (lf 1630361895557480490) (lf 7305703374689027883040) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027202705) (lf 126454307283046) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 119860190478408) (lf 7449600047) (lf 7449600047)) (node (lf 129207314800843) (lf 6124994647185017716744) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011597390000) (lf 909828291207708714) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 48929945346057) (lf 1080963973643681803) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578646) (lf 7379517383576880857140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1761367) (lf 936823495189987336) (lf 1761367) (lf 1761367)) (lf 3514795))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 725166411895472272) (lf 1080990361923141643) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 106115691389089) (lf 8486403099391829803072) (lf 106115691389089) (lf 106115691389089)) (node (lf 8634112179769926238370) (lf 6272631657866327261206) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10537279629) (lf 3473791) (lf 10537279629) (lf 10537279629)) (node (lf 12416589961) (lf 1026940572009267224) (lf 12416589961) (lf 12416589961)) (node (lf 127008023060679) (lf 1026938371241181270) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 891800693055733792) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 119858311290924) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 131956026343536) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465223) (lf 6493974564656153624584) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 936853188446388286) (lf 8121147495) (lf 8121147495))) (node (node (lf 6789122479188201341064) (lf 1080969472745799744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719541) (lf 8855337974269622157364) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 8191048000041778364428) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 131949851967499) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 119859653361728) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 999900282413105174) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 900803497686532120) (lf 1433745) (lf 1433745)) (node (lf 15771984035) (lf 1116976278928293912) (lf 15771984035) (lf 15771984035)) (node (lf 5973286983) (lf 126458467958886) (lf 5973286983) (lf 5973286983)) (node (lf 69826438291503) (lf 855785095276511268) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957909) (lf 963869282075574283) (lf 12147957909) (lf 12147957909)) (node (lf 16174686353) (lf 7379508371979579588652) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 747672310840082440) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 122058139484248) (lf 2039929) (lf 2039929))) (node (node (lf 14698143899) (lf 1117002667811340360) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 8855464075059188760628) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601495359512) (lf 765688908372852748) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3424537))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 7379508360984463310872) (lf 15369347237) (lf 15369347237)) (node (lf 1459221259681833026) (lf 963880279876485192) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 6913040457) (lf 7453250302382673575962) (lf 6913040457) (lf 6913040457))) (node (node (lf 5435957261) (lf 94568469331979) (lf 5435957261) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 98966516514868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 1080990362862747750) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584211025) (lf 101166210547750) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171548823) (lf 98964502642699) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 8855401020266358947884) (lf 1482805) (lf 1482805)) (node (lf 1522263958621798418) (lf 999900281473581064) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 1720444884026638398) (lf 7674755370644922777670) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228128799) (lf 117656200593419) (lf 4228128799) (lf 4228128799)) (node (lf 1548461) (lf 9150449851752004452406) (lf 1548461) (lf 1548461)) (node (lf 122610177982670) (lf 7453376395475658784780) (lf 122610177982670) (lf 122610177982670)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 1035953265466703883) (lf 2214797329) (lf 2214797329)) (node (lf 12819292335) (lf 8855464076158700388406) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 8191246162823429537812) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 15503646887) (lf 8412616101106624823320) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 1080973870188331080) (lf 1630279) (lf 1630279)) (node (lf 131407411962027) (lf 8781442900588476366880) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812111379) (lf 136349911933048) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1080973872201597000) (lf 11745452199) (lf 11745452199)) (node (lf 14027415693) (lf 7010438362724686807048) (lf 14027415693) (lf 14027415693)) (node (lf 811059) (lf 855785096081817648) (lf 811059) (lf 811059))) (node (node (lf 48930482233353) (lf 100064618856502) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802505339063) (lf 8855256909476329340980) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 6051207673089068548108) (lf 47834326425623) (lf 47834326425623)) (lf 3211529))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649611399312) (lf 1117019160754192486) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 141300197744801) (lf 900825487046672448) (lf 141300197744801) (lf 141300197744801)) (node (lf 1603336999258325028) (lf 7010510428015306260502) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11610988677) (lf 10470088715) (lf 11610988677) (lf 11610988677)) (node (lf 101166211170440) (lf 1117012564556840984) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 9150639020528540401750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 8191291205416773091360) (lf 15906676909) (lf 15906676909))) (node (node (lf 29138736029701) (lf 1080958476085461003) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702701) (lf 1053967667600113764) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 720650713075810312) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 891820490707484740) (lf 8523800663) (lf 8523800663))) (node (node (lf 828750302635278472) (lf 963880277192015879) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526455) (lf 8412679166894570913844) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 7674566187574735667212) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 774704908015599640) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 1026926276613275712) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941383) (lf 8191210135125922136086) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 119856969113624) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 119858311430188) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416069) (lf 1117024663613931632) (lf 5436416069) (lf 5436416069)) (node (lf 132507192090799) (lf 1071957877390688292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641530511650192507012) (lf 1026919677798285323) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 981884785868062764) (lf 3557187603) (lf 3557187603)) (node (lf 7583965257) (lf 7010528434717234380808) (lf 7583965257) (lf 7583965257)) (node (lf 140754200477880) (lf 8191246185913173721150) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88521223397517) (lf 109960491941960) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819341467) (lf 8855473082258443518004) (lf 12819341467) (lf 12819341467)) (node (lf 120410684874907) (lf 7305703363693911605260) (lf 120410684874907) (lf 120410684874907)) (lf 3244315))) (node (node (node (lf 9739988966106397196292) (lf 3457387) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 8633886957998994522136) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495683) (lf 1080983770759037000) (lf 13490495683) (lf 13490495683)) (node (lf 8121098341) (lf 936833390794637338) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288604689) (lf 100066027552779) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 1035927980323160118) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514207752328) (lf 5534653800828964536328) (lf 110514207752328) (lf 110514207752328)) (node (lf 1657386792661942320) (lf 8191210143922015158310) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118209782210711) (lf 900819985864507403) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347742228) (lf 1080983768879988780) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728659) (lf 855758701897170952) (lf 1728659) (lf 1728659)) (node (lf 141303889133760) (lf 936857580050448454) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 6375596059) (lf 125358956437604) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 8486403093894271664182) (lf 12953559197) (lf 12953559197)) (node (lf 122609909481630) (lf 8781559983183671934988) (lf 122609909481630) (lf 122609909481630)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 88521357631641) (lf 1117018060974129252) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356162593) (lf 1035927978309894198) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 6125039690877872898070) (lf 15772459235) (lf 15772459235))) (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 9150485864056349065240) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1053962173934288982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690218) (lf 101165807894560) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 10470014987) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 1026938373254447190) (lf 16040452263) (lf 16040452263)) (node (lf 14027366541) (lf 8191029983444245594120) (lf 14027366541) (lf 14027366541)) (node (lf 2023635) (lf 999900284157935664) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929301) (lf 963875882433953856) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 8412580087702768582708) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 7305586270103599759372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 1117021359509012586) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 8634040102376557953088) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909249589412) (lf 6494019608349008805910) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647185) (lf 810731504870522904) (lf 647185) (lf 647185)) (node (lf 10994466657705893576714) (lf 8855464059666025971736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646665) (lf 1035953273251348580) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 828753601907441700) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626131) (lf 94566456066059) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 1080990364876013670) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 7010501413119470108680) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 936857586492899398) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270031589404983306) (lf 119860190339144) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711622839) (lf 1026940573888315444) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 738667310608580620) (lf 5973401625) (lf 5973401625)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 119857237655576) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 1080969472141819968) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 891795195497594902) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433759) (lf 1035911484024225803) (lf 1433759) (lf 1433759)) (node (lf 1351106279510458380) (lf 900818891990171700) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 4899512329) (lf 9150621013826612281444) (lf 4899512329) (lf 4899512329)) (node (lf 131407411994799) (lf 828755801064947750) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84022336846697872777953286) (lf 1053941277911760948) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482931) (lf 981894681472860204) (lf 1482931) (lf 1482931)) (node (lf 16174948553) (lf 792708307113869320) (lf 16174948553) (lf 16174948553)) (node (lf 2105581) (lf 999903577189843006) (lf 2105581) (lf 2105581))) (node (node (lf 720662262378037388) (lf 1026938369496236043) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12013887643) (lf 9150639001836842729524) (lf 12013887643) (lf 12013887643)) (node (lf 120410617757850) (lf 891813890684928012) (lf 120410617757850) (lf 120410617757850)) (lf 3277089))) (node (node (node (lf 9740205143287027277830) (lf 3309935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 981884784525885464) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 8634103157169387765832) (lf 15369543875) (lf 15369543875)) (node (lf 1621357445350457416) (lf 738678305724858400) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 10805715085) (lf 105563586388032) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 963875883843240000) (lf 3288719399) (lf 3288719399)) (node (lf 1486230763019452426) (lf 7305541231908302716936) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 132507191877809) (lf 891803991590617126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026205551489900678) (lf 119858981683211) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163571348) (lf 9150611975841031946284) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14698569923) (lf 7674728314962298044424) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 8191291228506517274698) (lf 3219847) (lf 3219847))) (node (node (lf 10805829787) (lf 128657491288170) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 981902378725457974) (lf 1564735) (lf 1564735)) (node (lf 778273) (lf 675621313871790100) (lf 778273) (lf 778273)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p33276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c08b81baa1bf18ac01b47bb8f2e228c3dd8138a1bb0b8440587f9910e1fe2842c0f32109436e0378201034a05e286cc3f921af1ae417850d58e861d5284bc1f500d20e2484b44bd80e612f2869c5f50bee206e2bc85de8897215c40d444388961d8422150d18bce2daa867c55f0a411f4e45087d2a19b024407682db008a028a865c115030a057a864c121006d431e10080e4a18b147c2c250c382d204c2860c4af0b693ede0298fb698170c6c37547b39816303c3358c08850b01a414240c78f66031a85fc6f50ab142f608790bb8a8a039285cc33b01c942de19e80e48f7f21f43df4843883e08723e1c7c311421ee409c47ad818e210c3d650b5a0b61e52859c3bd074942c604c809f0a4941b683680c6a15f20cc41fc8a3107d42b604e831101c942ae1a480e4a0df042c1174835818e41bc0b047b1818e1eb43d888a111261e5441a807900121272289c09f0a2542a63798558814f00ec05347b78f6e031a853c0c70f5a22843ca807aa14b01940c58160908722844218558a1471eb40635051a0a20a12418c831114220a4238488d914a223438d506180ca418283ac799100101fe032807ea0c300fc03b47eb831603c417f87eaa0b3019483047eb80ca41d442b87eb050600440039058a0eb01943ce87cb20e941b68368288903321f440c50a18f8e1f5a3f8c8570fe1427e18a86ea905b224c416509d848e0bd2843c11f210d20ee40e883a8f5f1ebc063509ba12610a284cc7990f49425e08d815e857f025415f5095909220743d547a98fe2215c3d45079813204041759078a127208c44cc89b11311ed63da80c6a123214442e88b0a11f06141b95039a0720dc2846c7370bce1db27d7c89f1f5d412e07f904a914f22a4453903ea117151c07250898aa617d23f1c0fd0fc5421e037820d072a05e23f3c8930fcd1e664498798a10b01a48424fdd809e3f72842c03d00ed1e8e45187a28ffb1ff4199508388da161283cc05701751fbe45187eea0db41b43f3506980d241e25c0c0ed05b60cca3f1c099009a02ea3c2c6bf17011dee3f187eb0ef61e143ca883920d142063d880c6a0d341a403d507f818e127c3d8907d912620d283dc7eb10ae20e283cc23f050941de2298599094541d603b800502bd0cc605183310fff1e8c45187fea0e7027c838c54101c941ae83580c68f8f224c3e3506f8f8e41b644987b0a0d71ecc7ec815ea0d3002424f506788fe18ea825c09903b6412a832c8a10f8506f603381bca0c7019c01f80f10316418603b904d818e41343ca47d990fa1f6282fc1f302bd417645087e28fab228c3ea505b914220c23bfc0c70faa228c3d741bd8236031c3d7877f0faa06f23f4c11f02f11f263e4887d0fd141660af807720af1f0c45087949f9f027c7e750558f0a1faa829c8ab10e7229443950518fd6031c3c287b4a09f0cc43fec0c70ffa413645087aca097015405d4885877e1d5a3c6c78d11094126247863a902b12242c247918f222052823c24f04a21ca27fac3f71fe91e4e3c988a6a08b05c41d45043815e14a2820c133036140fe396876ca07b1d4481dc3732073225c403c8a5100d40de2b9902c8f1722643c588230841213642687938f2622543a8503586461082819c73b0936166a818c35d06fd40be2b98586a05b120c2c2502b82660dca3c4c789100e0dcc0998586a0531d143b983bb0eb1409e3b88756a04b1dc43aa50238e5a1d42810cfd3006d406e2b8901aa03f1ce43b6501587e2051c80a501d8432108a80dc1530b0d406640f880f9152203a80bc0e30bed40561af83cb06fd404e112901182920782807c571201b05242c3500b81c6106a801c3ed2005202640484230f16208a804c8a711522012801c3c72005401e1aa8372a00b022c27c500386be053c1bf4f798d82126c7bc500182ba0e3a447c773079e1d623e8c88f0e351e3e3c787d09fff1e2c409838e9ffb22a44264ffb87c60f941b582d09ff3226c4044ff784aa0c6c1684ff5845202bc0f14317862e0b427f9c6ab0a1a14827f8c73908020e32124c249048e0f9a7f7c3e307ce0274123831905a1000629786f500013fb604f854908c2144a7f5c19f1fd3047c0ab4fe79fce363c2658d869fcf13842678d849fcb0fbc1f34fe38a9e083c2d585f09fc30344070822e9fbf01cc25b874709693f760368105035202327edc8371fb321f43e44fd787da0d7c1be4fd581ae037401b4fd38492092c3944fd180e6152425a4fcf8a96144a7e6c0730eaa1d043a184bc96fb1ac435c8b7c9f97154c0724fc98e3a1c8c2d94e178a8a16da700ce191c02165470b45b7840a17c2000c0090002132c24e85b70ab13f1e3b9875c9f8b1d043ad4fc3820a08040d2822e846f032c06c8232846308dc06682309f8315142b34fbf81be08ca7dec10b06a116de41888a1108516c62db871f0b613eee2a28567019a17d27dcc5b30b621d1c2f9c54300e613a422c84b68bdf17cc07085ee9f67150c7d94fb780da0424277808c9f6b150c27684b49f6713b42b34fb18e663ebe2e587509f5b1ae47d5c3fd0ec93ea61fb876490c722944314fa78d721d927d2c7270e3e0ef47d1c29707513e8602e81e69f3f1dac7cec8951f3722a44534f998e6217143a84f97825e074a7cac7330ea13e4e2ba8577006d3e463a88f8f8e260dc27c6c24d062e0a6a7c5c32b05b9) (ReplayFast.packedGroup 6 0xd941f051db8172079a8ecc3c906fd475e1e78fc687970f2c0a3837ea3ab09ac1be51d38ee61d928e4c5790bb5471e35f876a93f70ffc84648df91be27ea8d7c5851bf31c8c31d48dfa06e237a6d6c319083528d62b98584945f1dc489049c78d4e1d924d4c5530dd1256e3b983d10eb124ce23084b691bf237c8e3858492231c7c2c248df92b624cc35c88df0eca0ff448848df92b624cc8e489c7235e28d404980910ee61dc44d48a2f0aae244405c814911be08642e48db91bf236b40ff810d0469256e4ad91c8942f1dc43b2495b88da04cc2478a1723a6256c0a98910a3a7024404a825d05c21fdc7fc886506ea1c5c31b51d18d5e1c3a8e7c7550e3a18f28e6c4830b19472e1af83e6a393161c8e3c57313f547162b9858aa38702e40e581e4a3831d2c2dc51bf8e960e9a8dec775069a1c1a8ddc5710b1146e61aa8401071d46de2b88586a36b123c2c651b3839646c628685dea35f27ec2b98585205a123c4e3867b142d46b62478640a3571d2c0b883a6a3530b247f251a78d7e1a328d2c61f0d39468e28685d8a3431d2c0b885b2a33f072c2ed519d8ec61d84382519b811613ea8ccc775069a11328cbc8970ea146563ba8764a31f463c1b9519382a2162a8c8c6230c4200da8c7c7130ea146362b985d8a1570ce4855518ba126108a8c4c1530705461e19582dea30b1aac8c1c3f10ec946061f787648ff71fec170517f891e16128bec3ff084545ee164869ea2f30b241f05177848e0b428bac097012a45ba8b9c89910e945c644c8750a2df1854347400d80d220e483e905521020034142516d812e14e441e516b813203fc07251698f4620ca8b3c45309a6459624f9163a16a01ea85dc205021a42ea8b0c6250d39457e85a8078a2bb1ae429345d38ba63e5a8adc6250dcd45667e38232a2af07e41c4815ea21b11642d5910ca2271aa48895155840210cc11a50df840608d27bfc2110bed3dce05c81e29edf18b486f46578cae14c429d8f6e8caf3dfc2978f728ca3194432b8728a2a715cc2ef51518c5e1ca28a7c55f06a1453623284630e51452e2418520a12f0e2484b87c9050545262a184b6a28f15c42c2513383b644ca21ac42b086a1d9283dc48301190a1e83d8286a28b0d741be514380de0834072443988721d928a0c03b09b244fe4458078a27b068c0ab513b841e05e237ec6b10dfa1d9289cc6ab0d4544de80c8420a26b187c31d512788360fc48935133833e08b2898c33f0fc5431e03790c68e031c0c3808764a25f184c31b512d823606fa895c385083544a620d912786ca0f9a892c41101c9448e18982112179448635887649f9708447e5511f8dd21b9c88ec6250d45446e2b8902ca233113c24e46d58daa039288bc11f03014386106806f21c144562a990ec87430e841ce87289f970c847e551138c3e1a8a83dd07b094144463128664a21f1a9c351510d8a9e12d2885c88b00ed44263258deea20f150c25a510586e2201c4108420a2071f24145478382c23f643c151019f6e163287fc59902c943f63ea81be827f04fc1328036a1f7084445050f982721efc3c150f788b212f287acfd304f943ce2a890f188b212da451c0f309c6228a877c787100943b619086e8a1d7150c25e50cb841a0bce08f817885df0bcc3b182eea14b049481650a38abe1c3a83bc6ab0ec92146018812906fe09f238dc8510e3541b63cc8076a0c700f43dd8076a0bf1ab417a50518f7a04e2454c10d045d2296412842288bf117c22e872891471bcc299855891430c8420d489b901e2012449c7710eb922461d1817a91171e5c3d180a487571e9405243a38e960e92144c3a30e420eaa0fbc28920f6127a0dec1f703790cc60488330910f01a4828487f80d241b23bdc06b0ef521f60f6906290ef14dc83b400181f60002438c1ed219521ae0f690a48fd707b43f540a78122029a03dc06500f501de032807680fb019403e407980ca01e2141c069050506fe04981be893f01ac24f40a38122028a280c0970a011276035849c894701ac25144a180d61282143c069050d0a2e034828a851301a4144416580ce05920b0c06702c1058e033816282bf019c0af44ff812e13fa052c091014902a604880a88fa3226c3e8484f9136213a409c89b10251f3e44d87ce90cb226c43247f5914a1fd23c0c8930f012176449886a8f7b224c3de483d9142428a3bcc8a10ef1209e450883c904b209c412480d904e20323fdc8270ff5216e42e885a90a32174428486f910e21da433c88710cd1e1e4548786903b22a4438456f903a15ba436c81d10dd215640e885490932074424482f903a20ba42bc85710fd212e42b886c8fbf21f43ef477d91461df2415c8a310551f8645187e08e37224438d478791161c6a2b7c84b0add005e3c380168f071e0c00b47818f02005a3bec77d002d1de63bc801683d7046c033905e837707ac0dd50e98e821d52873c7430eb13fde04e8ff6862f027418b4b7d8d6a2df27dac0731f693ece0848fb2a1cb04347e0429b80e20a6a168c09d05a112de03984b682f301bc0bc417f80de05fa0c0c06f03010236036808c8177026405d417d80de05f20bdc06f02f53e5e04d8f9683a7026c0e944b980e612e225dc073097512d603984b4a10f068c84350e38e8240927e8c4611fa13e360388f8ca1c30c8484547e9840201bc0cf87e88377)) (q (ReplayFast.packedGroup 6 0x114c29a80dd01b219142fb858f257e128a70ac07309ce3852333ca330cf6123c50a46638cce1c7433152d180e64b3e27384d31e814b3638082b89c4f01cc03684cb1c4e4b1e6b384e31e81389e27292c69bff062c6ff4e0780e601bc71381871c0d4b2e3968768a593143434e52c789963544039806d258e171c2e4860d0b7627a44748d33035646da963c4cb00da01cc6c352c58baa17d2961c6b9017214a2443c23b110d4b062fb8d90a57f42bc27f52bd88a613fa914c1f324514aee06c80cb030608d49565205a40a0292950c3bf2541459600a800722c94ad6357863a889b0fd41a3844ca55b01bc03692aca5671e5482d849ca2d345a405252b182ba399a882c35522094a8e3a18e2aa1df43bc1b8507580e601b46c9864f1b0d0cce83a83329aa34acc6a84f4381ba0364039806f0bee4ac42fa4f0180e201bc0368d4f1c76062c7434e619cc216fc2e489b89cc3232c2dd88d09c5701cc037920e9aa33d0c1e780711c563c140378e671aa238f47a180db01b2032c95182351d76062c1df88c30712106c7af4e2b9aa23d0c78092b507a638f403780731cc2134406c80cb046a38ac94892b980e601b495bc48309ed4ad61e78f429e033d0c1e78d510b2a38f40c78f4325460efc03980d900e23c0406d88c30712106c7ab52a387a63d0a71ec07300de01b46c88d1f0b2a36226a8c06f00e616c47a180db01b201b46a88e3d1b224ad44cf92b711a20f0420d92a312f54ade06c80cb00da060c10c82351a714ad6037806d1a3e0f441dd88d112f60634951842f1a7138f67a183cf1c79456e332915b0ccd38f603780730b6227b47a180db01b2267c71e92b511a20f0420d897b0802395a95ac0d9019601bc0c18219046a38aa71ec06f00e616c44cf8f4301b2032c1e9823511a208640c78eba9aa301bc03985b113da036c06c807100da3c146a88e3d031e23441e883c1133e106c4bd84011ded3d0e959806f00e616c40388f4f1e86393c77885950eb61d0432589e0a567037406c807300de17dc2fa8743256315e42da52af9ada063468a52ad9c064ab4681806f00da061468a52ad80de380c0368d309c07380c0c581911bf5380e70181871c454aae9528764a553036406592a7846a0fdc11752a581ba032c3588566a54701bc0368d1f071235e2950c07100de1d141b283a8a53f100480f929d88424a6e41288b2a533006401386b50d7209f28edc3fd23b54a5e1f881cb03c14a564038372a527096419182b4a523232c10c899aa51f0fb43b2528d80e601bc0368e471ace062c74d503380e201bc1ae83a88e771874332471b8e761c6c81940098f3620dc266849d001201e2006c2ff0019221e17f88868ef71dec142528b8e461c9c12b528987de0f8a943c44f09861272942c5bd163d4a0e11d830d05094a0602680fd011949fe0108029005e00d493ecf930b111fc67ea84b68f531b74312865e8f4f034406786ea857f0b5c15f81bf000a00443d442bf8fb61f643f887a7057e001c051527ba30602ea3d4c2fd0f5149e623487288e1b067c0bd428b860a0a2a384c7090ebe1c320b2c1f902c949de0bd83aca3bb0fac8ee527580de05ec01580e4a4e70fac3b252718ae249be3a58728a1d713dc87584fa910b1d14442526d8e9616ca935c3b323c549a610191faa4cf1a248298768a4cb143429352638c3a18ea930c74b0b5d497e1b18143070549761fe86b901720bd292dc4010845447604f809d2239496676f8eeb0d0e3bca918c7412461495e24484f6a4ab3ff42ce525381ae035404f809d0e3a1d043525251a48e2832927c09f01361772926c08b036d492e3578764a4930d3438752398132026c91c46a58d461a9435386e8a487219c40550c184de0bba764c3f5013202741a392429c27026404d81e49c1b1d1c8604dd585b20b546ea4dbd9b7a0b5c7644d059a0a063c1c48e0c9a0b34140c78e12a0031cfc8005247813e026c8a9524587a6439a921c6b305e9459e01d853522cd490639992409fff3ffc456523fa47e0e3a920c38f0ea248fe3c8889ea47b159c292523b813e026c40d40a78076029c03c523987ee089c0f152378132026c0f152358fa222b2919c74324631dcc3ac522f84a60954394522d8ec20dac915c72904aa0f9a914c11b1069489e04b8537107933e607680f719f1489639a876aa447042c910c20301c9487e085921d840a03927c8c4231042208c40388991f21486e028808ca43319ec33b8c88a42f19c433a866d1901229e453889488cb15ec2d484650e51458e0379162a42b15e48cf52138c2a18da908d1fb01ca026c1f3518ba3163e52907c5710b69457e8af849ca2c701cc2d84e639cc6192471c43938a5e13348b184a087170e2c38983928f530b5c05187a9057d4836101920b8626106a904c0cf0469481e22c8584a25b07cc89651e9808a47a2902d0510f49480e83687a4a4031ad431d51ff81d200ec05251fd809604e28fdc09d063203928fcc6ab0d3d1eee26e87bb00f147de3938586814f1e5c3d180a6906b019c41a50a183e606fc8508160a3eb017c01b423d847a0b6415f51f38c4e47c63a48728a3df0d141fa86b923db02c417a51eb8a7a191c24f51e985b61ffe05187ff0665479e1038127030147962a784ba9267152449951e386ba0fec1bf51e18d160ffc15e83e0a3bf3fe441151dd881a) (ReplayFast.packedGroup 6 0xc346af8d9325ea1bfc47283bf0cfa23a20b1c07725fe199c25f80dd0196159c0b1877508764aaa0b1c4bf01ba032c00680770e36159c038806d1a9e0454333884d1a02010c3e1858f02c61f143e587a320aa02940768d5f0dfe364c83a82a92506350a0b1c06d00e2353c06d80d922ae058c8958d768f8701b403b80d90e3603744268d0125820034021811500ee1f0c176484d80da1ee628f92ea8e370034099858d097e01dc036800d0306061469b92ff0a3a037406c80cb0e35199e006806d0cce1ee40c381891ad91ee603b806f00da34542688e4c8e3746542b34667a5e201b41c380770cce35946b64667801a01b403783871a2a04540388d4900ee12fc06e80cb0a3e33ec02185151ad214d422985670e361f148ab86671ac607cc69183d725991c6e048807100da352406d8063004e20fc3d1877d2602140411d8d550d0a34f416882d305ca028c0768d5a8ccf0e1c036800d00de345403b811502c216546b6438789a601da176c1fb0b32058203bc7b900e64b3c03b87b900e60e1c333800d0f721c6c03982ec8e371c6c039884d09ce061c03980711dfe42143cb87a323fd21362738df08e3701cc037887688af0cac21443ab855218f21c3c43d00e612fc06c80cb25b24bec11983fd00e64b6421e80db01960d441f8870085db4b6428f92f880ef1ee4006807705da01cc01e8db501d20eac0398db501d204cc703871a85db01cc27284df1d5a147c755407785da01dc3dc800d00de01cc72e8115032203c483142ed89ca1ee20ddc731109a166a03bc1bb03da1ee4006806f00e60644078803d09be396c03b851f0f2e367c3d192fc83771ee400684bf01ba032c952856703760bb41c384568e3700f48364457832203c401e807300c61d9438086fb09be01dc3ca87970f464bf46eb8df31bda0bfc28a916d1bdd0e1e06e80cb097e159c952851f0a2e0644078803d00e6018c3b286fb1ed20c3426f8f6325ba01da176c7b900e6003403882ed1b86147c26f8efa85db01bc03980711c7204540c880f1007a48120ddc7b909be0bb43dc800d032203c401e807300e206ec6e1920325f906ee17687b9001a0644078803d00e601dc3ca87970fa61e8c97e81bb1bda14541c341bb80e60f640dd8da8870f0644078803d00e601bc03180770f2a1e5c832905d0f464bf46cf8def1b960454435887109ce0c149809069070e489c2b584570e350bb63b080dd019612fc2b392a500324c0c176927a8273045409c53038ec2032c00c9303068649ea7b4c4df1ed14c0e038806d05694aa6099858c8f7301cc036800d1ace4aa43dc8d869c4f18147135301812a08fc3be52fd81d6029295fc6b10c7942863a583ac8f7301b4039806f1a32062409980d9004a40bc3dc8cff2142349c0e981d7257d4286036807300de34640c48115214143f687e87c4a57f06c48db88d08f7301b4039806f1a3204543dc90a11a4d1ee6021806d00e601bc68c811500e2352c09c87b90f7a41943d2915702c235cc05e83dd01464afc6ac52a9801a01b4039806f1a32163c6c3859325523622979c04302714aa609992a8a5df010c0759204a5b71c8c2c552bf85ae0b646ae82a91a813df603980710e8e199221fc4cb257d10e621f84389ee308ec1414f218d8210049124ed98e4e1c842dc4e159aca359c26e8f369acb13442618d649a0f1cc43a8400d801a4bd243bc4e71cbd199e2738f20801b199c70a800d09a6139c039807100de018c7908e5f1dfe4be407981fb05fe145428f8f711be2489c01d87a101490036039806d25de341c70a86670bc6458c25f800d1cc206ac267807300da4c12006c07300e201bc03680631abe361c68e8d4f0a7607ec262864b1b02145428f8d8d1a0221dc076800c9a0f01cc0368d069c2b01cc0368ed91c2a341e68384cf1a11385670a8ed98cce4bf497a807326024b3c25f80dd01960aa497985670dfe134c039807100de4be428a84e71db23abc72f8eff1efa3dc429f830d25b54c0625f80dd019601cc036930125e6159c37f93031b0e4c163018d32a60701c403986630bc6458c037806d099e34746a790750b322782980c07300da4bba978c07325e24c0426884cd1e914c067a084e31e7d4bf697e92f4a5ff01cc03684d31fcd4bf625f92fb81ba032c3808566a5f3137c2738f66a5eb4be426992f4a5f301cc0368fe6847b0c1411e52f7860a41a297ac07325b14bce0d5802500320de40ee8156a5e301cc0368d671ada13246b552ef9ace133c6b652ed9b0e4bae2628d80a5cf133c97352e983960d941f152e789b635f2972c897100e401a96cc4e509ce3dda954c0dd01b2090e81785f88483090c12087868ccf01b495492d90cce3422971c83720fa3f64840800b02c1199e96c92a900e601b43338d86a5b3354406e80d900e601bc2e385bb13d216c42fa92d9205d199e6a892d90ccd4afe2628d7e8ccf4aa47138d5100e201b46c78d911a9e13143258d810a2a363495f8666a5c3187431e52df8e461c742da52dda2da1e5296dc09710f94b662e385c911d2052448b52d793d21d1c71552d18df61d92954ce1525a2389c25f80dd01b2032c03984d309ce4b5c7bb8eaf0ace4a9495452d781e2137c273807300de397c7b38f770316147c6f8803b22154b563ba9272a55306ac8cad2a9232a08d270ac4d31c294b4e4038376a57f))) (q (q (ReplayFast.packedGroup 6 0x15049b58512a76b1abc7f6861d26f218ec2a6847f0a2537b69b793770bf637b29d9c41b07c14ec61b283e8a75f09749d6c4012209140e04f80e301c2140c01b841b06da0f829d5c323270d4dbe9bb90532751215e357936e9073215c41c52f18c464bc29d4c6c70e6a1da28cbc355111a465a9b9c29726e53e3e7fc8f8ea74f0d0c92e536fa6d64dbc28953a585a20f82894c1d322520f921ddc36523ba10343a283bb062e0e929d1c5e70ed140d61ff9034a7430d34222539f8d764e02921d24306ed4e7694e9328a13f427c38743ab87561d5a9cdc36527331d241d453978e8640929cac61d0c5f1d24317539384ba4d769ae8f94a723097481cc35520721d429c7c1010e114e363b88884a7170c5c1db8e5ca7134c4c5d05387842610a29c2c72707d142de1a790b6a7071d1c25785aea7030c8c384537f8d764ca29bec25d26f70d541b84eff87e23bfa93cc46724f14de69708663053a1c228e9c3eb23a54dde30b86c70d114dd61f58365081a0f8a9b9c7491cb94dc63b8936f8a82153438251eda3da1c229b6c35526d918be14b866488d311a4317536d84b20dc29b5c46908b618ea9b4c58103a2176a9b3c7470cbd4c4e9898be0a3db027c2a6832123d9229645288b2a253074c894536598263e5466d53638412074a9afc3ef26bd4d86855935b04d20bc29afc5170e020bd29aec35520714d6e8558037016e0bd28f6d0ab23da0392097c467025e3f5428953598a2a15042c285750ae6144a6f9cdf30b614d5e2a08566a6ab1d0433452eb87ea4baa9a9c5bd193d4b4e9698750a6a3027c7c985850b0e116c0a08036a69f19dc33d8baea69b19dc33d8b16a697144c2a08528a18704f486153498b8e172c54b53478042124405b85130aba14a29a2c0e10835432604f85850b0e116c86453438bce326a9a0c1d301c2144a99fc6770cf2324299ec491232545c63969170a6770edc14453398242055a99bc00d139d266e006899aa31710048c55335801a272297aca4d0bce2792901c1d1058a0fbc2b99203006e02c424885290b16043c97a5333992e33bc3378ce8a663038c289532f86aa0dd2991c56101c900a60149322a65b15ec01b509ba1361d42995c34305f14ca639c84010ed54c9e10f80e4a64b070c0f1532381ba144a990d2c30a8218ec98fc4690a254c763a185aea6371c8c38e85aea63312149315317874e4c56103812703a54c4e2008b94a62304342b3530f8c3a4c22911c33f24454c3639a86c10ed14c2e20c83a685cb0ae417282b6a6131d0432f53079ff20dda982c6bf0d8e3222981c6bf0d8e2f5a969d2d3112d4c0601b836d25ff15f439452fd8afa05d48e052fba3be10a297cc0fb0f5935966b281b6a5eb016c17c52f381be08d2453c8a70ea14bc61238640a5d70cfc17c4d019a02323a972c1590b394b7602f8528a5b3121c29452cfa5ca3e5281dd03b1f294b168d386bf258321bc457876aa557124c13d8640a54b1b04912527b83fe03924a4c00d129149ae1378642a4c32c6433b8b16a44f09bc31e522384de0be290cc31b0e0d485e0ff8232a4070b040e780e49bab0c6c37342bf86020afa09fc271027d214608f8850866303b4198400981ea00226decdd51b7947fe2bc91a0872703d41c950978616425a6f8c7251be110ee356843aa2ab042c8aa51c3822e4bca8d2c069260110fe269843ea32b134c97c51738cda48628b2c0ef014945061899222a267010c051512b87e2470a851c6b12145421607791408f8714b43e1471b84161c6a226c77508991c36100870c99f303cc67c43cb87f60f2a836c401203d1ec61af87b0a0d31aa48d25063828e49aa1e8c3d12465174e10585d29fef1a5c7fb47fb8122025448988ef0ff6243282ec05704f93f9e15787089ed3193c3bd4f638396177277fc1cb0bb61c9c1f34efb8aa60c6c0724eab84ba0b82730c1cb10e11fee8ba825d0ff621e272ec3650749396e1e9875c9c0f381c4a586b112ce1ad433c89569c4f1c7c3ac4e07a06e254a6f9d2610fd11ec61f683e080071ec4001800f22bd37c61f183e907de3fda6f7c11f236d37b68b987509baf1c943324dcb8c3e1aa431e4dc381e61dea6cfc727075136361af83ed07c535960bf911703711dee8b2877a9ab7154c6aac2110be90a2e11f828a9a7b0cdc13e4cdf8cf219cc33e8cde85d7040417583509a47340464686bd1925340636086bf190d33ee7f384d325b1322e33586790cee322a45acc83242e31f243bc23b06160a0a438c5730bb52136394845f106318a401b47cb88b2441a3e1c45109fd1ee620d83eb07cd0c5e12683168f27080407f91328e37152c96246e38d5618ac285869c8dc3116c2c24667848a0a6a24cc6e101c61b8a21dc2c905e10f5e02c80ba80ef1354023852f089e16fc4189286801b01dc00684d300de01b42678d1c870f04cc8db41df8f261da20b1c0db01960f341a8400d870e01dc006813302c616548db85c70cce12fc73083d313d1058e006811500ee01b438d81631a6e07b40ef852f093214d46c781611b1a1f1428a87a31b02012c97e85171a01077e38d806d001a04cc0378163036234dc0388d4f0cce01dc21d83891aee1ee42628d810a3e22e40f383d703bd1ee60368d371c4e363a21dc8b503da01b408a8063118610ec83580f901d6363c3dc8d00887701c40368d4f05fe) (ReplayFast.packedGroup 6 0x4dca9f1c7e309e94ede01b836b10994c760ae83cf1c9d338e2b8931c991f323c33b867d18fd323e671867b191d308e39687331845069e2b88b2d034e33529b8ccd118922dd46608c0d26b70cac12e9104a68f0c5c859534188da16328cec48f10fe4672978c05501754676247920090ff1c8c2c2402990fe00a410a8b2c8a07227c7ca40298a0602e4358887f268e0fbc0149351058a098c17b45038a06085443f8b2d19aa4dc4669919d19824bc49a985cb201e2aca978d1ed18924f24606836526b64f4c3368cc8a33b4dc48f68cd30ae2069e9a981a693f705242c641a78e5a15d428980e10ae215dc393871f1892327c9e48751181a22540d388579f3627ea281c6b110fe4edc2478503268e4b0c2c28029013e4d041628f928a07123c35891ed10ae4bc4281487f90fe1ac450b85050d621dc4871935923394f5635d8706a7a31acc8c0487fa6b208542b98e610bb640b4282850926d2027c43f93d0a66b16f42e38c6890ff15cc81693350d62123c43f86070b1614a402a80bb019e04043758708a7a32cdc5a2867b16294bc6311863a842b4bc410a93718d624dc428986e188ce1b82978c21521c64bc29bbc3ad1cba0f040bd536388024232978c215146a14543b886b10eca14148ced09f23391e2e12e9242842b1e2c10a8bc727a24bc4358821526c54bc69e883f123da1ac43c5821500523fb404f84fd25e21c7c39187270aea144c07180e10aba15349b78f9326ee106c1f083170cd24f549eccc11189a100466d53778aea144c2a680e10ae215dc393871f1fda13f49bb93d9034f0fc41f08317075a39740bd81a70292079c9eec51b0b194bc68f693dd25e2331430a8c1116f2313466d83550e7209742008eb7104622b492d85ff0ed94bc69db850306d64bc29eec6b106ca4d6c9ac80350a26038c97893d3198a0fc427e93dd08da4f541ff83e1057a45bc43a886524264f8612e8b78a7bb0fc404f84fd0b1614a40ec8ffb27b30ffc9eacccd277a336a9e9c7490c521ca2978c3f10d62123c978858b0a5207641f353d18f16085459853b580aa040405d53a7862e0f829bbc7230e3e4f729adc3f10d6200a404f836526b24c840e3935b1f264dbe05a936b892214a29adc09f267a00dc22d852903b2162a990c3e707c60c64168450387e247b43588029091e4edc9b592f1264214a42898365016a140a990c3f10d62123c9db936b25e214a428983e7016a071c7ea478ba3da1e2c10a935b26414d8e9a3802926a20b149d3535b80523fb4336935b0922116c24193510a2619ec2a693d518e54d6e7f6935b0b0a1c7c39185750a26153432f535b8cda19ec639855f09e14c869ad9320a6831c9c2bb934126c63f929add3d109064cc633d8b0ea6433fb4358867b26b62c3a3c5c2150f1537b68078c648f174cc43c58b01264231123c5c6b126624d1c1f780291bda4c84663872d26de120c9a88c71058a0dac2e3925d07c21d4419183ff0f154dbe96185410a26119c2c253218d62123c9904ded89fa2ca459993b7276a1cb46f68b2aa6631ac427e93d32662311462793b726d64ed42898c470a9a1b1c9b785fd0bf63e12998c0291fda13f4998848f0922116c2418cc70a264d44638872d0a9a171c3a893c9112e30244399377197e18a43a493dca6631ac47f684fd27b20c5c9788cc70b0a1c7c39185750ae2144c64d854d0bce19a49b78cbea5e34dac99892f0a7b30fc435885850e4e15d41f385130aba4f6429453df86ca49c29eec2990cd14f6e3a8858b112e4a560999294a7b307642c653d390ae2ca29a0c7270aea15dc9a083e8a7a31ac49a38029013e4f441629360a7a30d0c358934707de00a404f82f104c64d867c98584a6b7120c2af84f50fc614a2901c4e109b6133c7b251f18e4a0f8242bc6b110ae123c9db936b0ec214a428980e301a2038497880bb003a44a210ac21523db1ac496a4eb79ff221941ba935b0c6d085610a8add8ae645fa480c62304ce18f243fc6af039e0fbc90193608c0f1abc93142158ae639848f6821515da181c56e825d0b0a40bc3fdc46d0266490a303ce61167508562b98e61205a0854581867b15f908568f693d11cc21fec2b9902d042a21fc44b89010c0e18242fd85c70b964d648178eb71e9606ac52d49018ea219ec3968b1a90ff4f4c12e867b15a908567308573205a2c442e382150ea21cb459e42159cc215cc8168b110b8e2b64480850926d2027c27e8897113e201c439882527b2085430887170c2e0dcc59a81330b162cf424893c9006e2bd41b591f0842b1a24347830905aa10a459e821b0bfe086410a93c926ee1b24530887f15ea2cd41de82971de14f66439880726d239842b9809f09fa0ddc9bd837102662bd41a9858b09222cf49bb93c516694f5e3a38728a7a715cc9e953d58522198a921d24324254f4e431880724264d6c1bb53d18ae639848168ae50cf62b7a9afc2910c52095a9adc46d0266162a8f6c5730bb64da473085050a121acc1f781cf0ae6027c8f68901801a40b448051eda40642ac9ad935f06d647b41f053cf86ca105c1f053cd88024f2430485fb2797108c94d901ea79310047ca918b112a17fc7cd901ea78f04cc81753c58e9221329e1c5732783017c9dfc05b0b154ef6363937720a648929ddc3650e8a1ca2978d2f105a149263ba9248a7731c8433253b78d5e)) (q (ReplayFast.packedGroup 6 0xdc412e8b7a8623508c18892090a460d941f88a2f06be1c9c1b694190f0a04cc1b58b8716a50c46291872706da0fc4a0c836b06222e1e1ff8ffb01b6033c06f823503c602d45aac037169b11f42c2431186222e1c90485230e4e0d9481683f128321e140998353145e508c5a691df14da4bec55a4b4d98964fe49b886bf280e1dba3ecc5e715450c465c383f10a460d7ca0c83650e4e48242f78a2f28621f641ff83e51ff60c4418d80cf01c640b42b39389174610045a68bdb172d1f66904852306be50c45c383f128320db41b2817d0e4e17bc5178bc3205a29c45aa8e671ebe39e4a388067225a07cc1908093019e038c17d87d91f1208d42b386c91d763e0c07c80c696ab2f0c2f780df019a03841a885670dce2e8c7948b4f17162d52794d431178a2f6e35f832b1e512e8e5d18b9b1717155c7c34b8787e2148c1af83650e4e28bc9048bc9205a2e1a3c2c3f103c21e14a094b87989e2dec97d8cd88f0b037c1018ffa8a47148ca14813307e20f8c1ff8fef145e4824a1187850e8a52245a947858a4650a409983f107c60ffc1f38317264200c49048a2f2846054c3c28b528a470fc499083e704aa28bc29193bb11060b2c0668351062e007c7f7902d170b023415a4b6fa5825272291d2090bde0fc41f19429264200c40a985230e3e528c5ed813307ce0c5c5c2878507e20f8c1ff83e7057a4824441820303c602849818b6f1156201c5ba837328a60d5435f8c0e970b48242f783f107c650a4990803102a6148c38f94a317b604cc1f38317170a1e1620c8784970b0fc41f382bd07c64824441820303c602849818f6d170a2e1c5c586bd29392f6e24c8a7128622f0c7c48bdb1789528e1f8932107ce095418b803527e1514ea29949d8c2a1a2aa29c87510de3fe4457945306e5148e1f8932100621c7c1f383170a460384441878582f60efc1d44523a85248241f89321006a1c7c812858302a604cc1f183ff07ce095418b82bd004e3fbca1185231baa1064101866103c602843c28b5396a631146048aaf260f0d548ef4b53973e2d4c5e98bcf172650c476ec32b253d1e16812878526e22f0a3c2d0250c2a3b74983930316de22ac439868b0d8e1e125b7d08d16de4a945b6530796f64c0e12e930705c13db643a8ff906e60d546094edd8bde50c45e493031eda18d476e4bdba6061af45ed520983960fc4a4d8743247648542bc85ed0bc6177c6a8850924560d94a0a80b528e2527490481e2a45748ac99054a18dee20943058424a93f1424a0a549d828a02d40f2549b8ae652660e583f10bbe467c28293ef0bed525e1e790e6a91b11f4a0a52fb865619e454a948d04324bea8ecc3f106be054c8ec51dfa03a477c1b942e390ca0b8aa4ac1532399524e24189faa9230fc499083e70ae648ba991c55b2645148e28991fb015e1584291548f8396454aa46cbf326fa2d7aa45c1cb285152261e48fd6a90f16cc2da854f0be9521606885f69f3f3e7c3a85483843229b2a40c12b02f951fe2bd84a708d551f61d8837ea8f715ec394547987e20d7ca218037285a036c20d87b0a8ef01640f254758d7e4ca28f0c3bf0eb536b61e0875a91070f9c6d683e291031cd46334711910622044398f9b0ed21dbc38891e0a8e71afc39c8768a8e3106c7fd54618e8e5182a37c2910cc951b630e863ea6cf12bc9b3546b86aa0e3aa34c74928c1519e35792e0a8cb178c96554638d5e190aa30c4af0cc9517e10c8428a8bb014c15a545b84ea190aa2cd0dd06e1515e35a8021016a124c9a5545586aa1ccc1c654538e261daaa28c4231042201c9bd8c10a7df034c9f7544f8a8a1414290544d8a9617da91ec099013e032406b923ca897003446540238136008ca105449a82a0f82a23c02704ae0b2c072542da85a505aa22c4b50cc5510e04d802d2641510639687330e5e307aa11c48f284550fe2e5943d8b8e29baa1dc5bd174950e65e385bd176950de0a0858aa86b185c35e868aa84728d4a1154338cca197c14a86e694e329c453785bf174929c62e485bb14e137e62c2875f1bf150c6a178bc89f0f1afc7c3942f8bce2ed2a16c0db05a150ae2e585bd14e150a61f8941307c6509e10181e0a84b19f45d554238b1a161435a83f10e461c9c2ba91ad1fde07649a5542187c60f9404e9414a83f026c04e83e4a83b2adc2df8ca2a837172c2de85c71525506606480d3046a48daa0bc3f1282a00dc7aec1c726413aa60e1817a9d4b3a947ae860d1d513a9630186011d493d6e7538f5b0c0a3d7aa0ac36b06da00daa09c1e103ca03fc11a534ba696149aa08c1030acd503e1958420a81b0c44168540b857a0f92a04c509006d501e8048372a80b1afc965540386d6188c3945401853e1d5a9ffc3d31f894ff655b900f1945489630b86c723c2489299ac5cb0b8e4cd48078a9aa7f71d2414b861d0cc140ae2b4871920554fe62f38c38a7ef1abc50b53f5a53a1daa9f9c40d06ca0eb472e83b902f54fc633286610aa212d29f7c0df04223fea98cc6b526314fb635a9182a7d704cc81e502ba056162a9f4c57122fd4dde3a2836507e20f841f183170386071c9bb42df87e21fdc411842108520ffc10983e103ce0af405082dea7cf1ad4931c48f24c54c1e98387f685c70cac1f887f710463e2c17182bd01420f840f383ff042610929c5c40d23ba1d2c9c553e587fe) (q (ReplayFast.packedGroup 6 0x1cdc9ba83e318220ffc1aa87d121191c4610f92c10ede0fc4a21937125f61c442b8874b2456072c5e38b7919a6282412e93770266162c236921310c23e6c40e9225199a4cf49e253778ae24dda3e8c8ab115a1f444464711a6e2087c38881cb1946179c9608bc716f209742f78c4d19a6070c97d942307e24e249ce83bd1daa4e9c1ff83e112b6091c38f827d00be162a9d3c7370bce423445588ad1166218c403884f104a524c9098371084631e438c8609098a166a9cec21f1946179c2f78c4d0ede508c1f88ab7283a05ec76d939d07fe0f84123827d267a0c5c38f83aca73b423494d901ca713072c65185e70292075455b941d1ebb086475d4711a6e2087c96083f107c60f9ca4d83ff057a2f1c5bc8cd31946423412e86150bce22ac38888630fea21cc35f92131d561a3c66b846d014213f47ae52fba6e24b0410f92fb0b1e4e240e58bc716f231349fe93d904ba0864a2853898ae2403c10f83f107c60f9c441942924560ffc15e93ef02661d1c7308ccd178e334c3639452a5f74dc4960821f25f6072c5e38b79189a3044651825d0bce2e5a97dc3f107c64beca138882a6e3087c1f89371263a15c43a5938924554dde2c2846d24854dc69bb821f26e2403c9c49428a6e34ddc10f92c126e24e2410f83f107ce0794a4d82bd01422de46088b8786aa2e1a9bbd2c126e20fc410f813302924ddc9c4c1cb19b54dde1f183ff18c2309c9838acea6e3087c5f2531d843e526c66d53038bda220a97dc1490266087c1f883e307fe526c5e38c4d156e4c1c60852c187e2054c1bf83c307e2054c1c18fef03860dfc3b7826504e20ec4a3c92b18aea161a94ec7310e662ffa918d1b7241316f42e58aa2a3c33e4c8ecc47d0b15465e1328271006d44b63a482970c4e12a433250ef88360c8418e8662a10f3064672919f0bc651cc7b68ce69feb0fc40e583e704aa0f8c20892150bd63fd4a23505392d225ac1f88ff51eda03945f1840f28163e1a80ac3cd2331404e35890cea0231ac42944fa38af6189c9eb4f878d7e51cc7c1d0530d153db63ba8c9e9ebb1ac42934f298e66465a75bc34f0aca1c2264fc6b123052f6e2a285f09747072c2b994910bbe4cf4a4f4b5388021afc9ce495b86ca4e9c72e48b186aa43ba457c32b25391dbe1f880311eb917f63a291e0877702d40f3421f843e0eec1e2c773292d0eee1f89423043e0eec1e2949b198e4d0c2f7878d115e302464d931d155d0f1610f83bb07e21dbca4d85ef078a327c606878d0bce22bc98e8ab2878b508c10f83c50ede526c2f783f10bfa28bc650866b10ae32722fec3f1145e0eec2fe88570f6517f62f383f107761e3445785fd04ba4c7453645fd8bce185445888ad0bfa4ea442b8cca91630d5429187d18ad23ada3b7c21f07e2526c5178cd90cd6215c667452386aa1cfc3e843c5843e0fc41e2949b0bde50c451783bb07e22f1433c8ba7292622bc3b743c5843e0fc41af83c50a4522be8f3817d006222261b6932090af0f3c918478d92b61c7c806476f976a2e4453985bf256117f6a3985fc8e235274829876e8a47054c1bf4311a28e1fec8db421f843e403c1f8821f241250643a183f10ae2451c8db81412546054423e8311282a00dc0e1922f290e0f84843875a884b126476b43118e860fc42b8914725460544a46922a85c70f4c3ad421f87e228bc9049423043e330c10f942324120fc45178cc7188a508c9a183f116e2330464d832b0d7e1cdc188876906ca4ddc459871107fe528210fc3f1145e482410f901505c6148c2128edd202a2ddc5e28cd11942097430a8b97181e4ddc1ff908d115627ec37bc8630c1711b431b4425884a524c33c8b5e884b0cac80a86f70f1a182c39b8739176a10942fe478da9262f6a37bc5e7292619e463145fd8bfa327c5ff86bf26ee0ffc3b745fd8e6e42343b483ff0d7e4ddc606452398962d6c9fc8c4916a62e74212c9fb11560974236886324250b8e10f83f1145e48246278b7b19b240545e48cd504ba05244fd900d0c2a11b439382e30c6d087e1f88a2f2412148c10f8b5b16ee43445368b6b16ea08642df87370d7e182c3b488b110b61bd4307421f8a46087c0e192090bde0fc45178ba3084a3b7455a8ca1043247645e2825d172e303c9bb83ff114a4232212c32b0bfa1bdc64f8aa30d7e182c10c873917fe4ddc1ff876f2536109237bc5fd06561cdc444860b17862acc12e8219172e10a4606881f10ae4dda305c3f10d7e1da445588af116621cc3c68825293a1bdc15e85570c1610941ff840126ee0f845f98727205922261f88889292a2f6e33c8c7491130d7c19586bf0e221da437b88b30c16209422b45fd8656179c2fe8c9f0d7e1bdc444882517b53b762f38ca097b70caca2f87d897470fc451793f9189630e46248a8b16a61afc2df88ab10e6527415e866b0cf2311c6158741205a1c9c3ad8f8907c20efc4504b539872312439b86bf0ed1148e10f81c3038e05ec1f88a2f24122dec5a98bc904ba313c55c8cd904320cac2148821100e148c335937b06a6333c6098741077e3e8a5a9c3f1145e3364a4a867918f50c469a18c091dba330a10fc31107e228bc5a9831117160fc4441821f20212e5e836900926f52e2e393900c970f0974a2c4b5386ca1d141e0937707ce3fbc20b83170292404c1a883a903c206941584523900e) (ReplayFast.packedGroup 6 0x33120d3c1a706da0dac393821f06520dd42c38585029205442cd93350b9611e447088e32829166e5218a3f158e00dc2e4847919210dd619481a706ca166c1ba86c9181a4e4c5ba46c986ca0d4c39383f10396177c6688133184640f21bac329043e334c194821f147e290c1ba81a68b370ca40d3835f1786069c1af832912be258c1bac36d06d61c9c1f881cb0bbe33440a894088653069c1b283750652166c5af8b6b16aa312439686c896d7069c1af83290b362d7c8f6911b178a19e45d34b5f8652069c1b587210e4e0fc40e585df19a2054471593508b370ca41ba8615034e0d941a9872707e21e1480794190b362d7c5368b7b16b64e9c5ab4b5f84ba4dc41b88c1314fe20343968fae96ab19ec88d8b5e8b370d941af836d06d61c84393859b173a4d945e4459ba01e171c2e58e2b0b0e1614537815108f200da194c375034e0d943938b5529320ca466a8b6b16f616f42cd4cd5a53a1b22194c1a706be1c9c5aa949906520dd25aac375034e0d941af8cd50bde2d5494e931d16d62d5c5ad93ef16f52d5666a8375034e0d941af821f27122f221bac3751d522d5410f8f82973312c432f43759d522d540d3836506be0db41b583530e4e087c1f88e610396177c2f185ed0bd6334409981511732491c1ba893928110dd612e83751016219c8419212973318545cc905317c93aa65aa81a706a61c9c10f87851d524f841b8880b10ce484c236858b02664dda754c1a716aa1e141af821f178d1e161f8900f28320d941b6836b0e4e39840e585df0bda1e14a38815101b650225aac21f034e1c9ca4c836d06d62834504933d16a92e8e3908ba299ab069c393949899a3162c28d81e499931c8c650c57527e131d63a387291063189c4184c638d62120c8674b738ede0fc41f083e3062e070c93b49518c5251ba430c861293524ae1f885730396526c91588a78e964bea426c1cb07c51fee210855f273d1e2e39b815d20da42442ce47178e8e2132388c72d114d069e38881a70e2e2184807857112a21fec2e592310b0a29b4559813308da1e2a3fdc951034e1c5c43087110ff62dd466a825d0e5a40e49c58c0c8ff7069c38b938b12a2069c38b886107e215c480787112886312439686c916ae24ac5368fb1112e22544398f9b244a1fec5b94c4996f6304c39986c892a3069c38b938b2582069c38b886117860fc42b88bc9201e29cc4a8871128862e447d88897112a21cc7cd922517821fee3a387290c52189c99e94168e2f069c38892c10ede0fc4a4d83291fea1cb438b85bd26a648245b58615029222c42c38bff0e3e0edc206895a8e2f0fc42cd840d23ba4dd418b81c327e61d24336867719961bde1db82de8b371cb42cd872d0d9219dc8f68b768d931854458867723da303a2cdcb7527223032194c67723da2f12192c6b10abe492216fc7752741085684691711159069e38892c107e2510c66481a70e96403c2b8922b03960b7c192872d06522dd45ad8a6d0b961d4444b8895113e21cc7cd8825267a489480e821516e50ca62b8825d0652172c91885850ff62aca194c72d24e2184412e857125a61d4409988970dee162a192c3f1034e15c4664874b2456072c388911b0cf631ea16fc3f10ae21d2c91581cb201e510c5ce8bc314e6172c10c8bc90e5a1d4499e8897112a227c4398f9b104a48942118bc1042b0ffc8f993d3285a0f820d3ccc90e221dbc1f88ff50e5a526c0d390d116ea2dac2de8751112e22544398f9b244a40fc5b983ff0e920a5c1f183ad21663aa20d3d49b0e22069c2de85c72412524c63141a79f4a09747fa949b0bde1c4439692c1042a1d449698897112a227444c867b0cee04cc431880710e63e6c7fe885b05be0dc419283290e2e1c6431b846d0b16166c66881a7202631d22cdd1750b36318c9e28ca08b371cb42f3908d0b364b2c202841f00d61b243d6860e842b312433d8677185608546254ff5a9361c449608cd50bde19ec33b8c7b19b208562af86b1042a452a7d2ccc90e224b041f89443043e3fd4a4d895128722f0ca178bb51f4a4cf498188951f364ea45e0939da3e64f4ca0b5303976a3e64539867b29262e9a7d2c72d0ad21c7c7d288ad211a0ffc1f08317075a1d440ac9255a4aa22527d2c5691132213c7cc866d0b3a29cc5e081591f4933263889303273a4ff497d900f19922d6c5ab93a714d933262b8872d0cda19ec66488b122362fca664c6110c2a1ca43a38cc8a7fb4e7438893030e5a4b04a4d85ef263a2d6c5ab8b6b27df16f49e4531da63a185433d88b117e619dc2418c0f278b085480948b184ba22c42b49370a73b4c0c38892c1273a4bec5ce8b91201e29cc9d3c5cb27914e7698187112582087ca4d9389a8722e749b2d3c917214c0e981936525f62dec97d857119aa304c30a937184ba0d541b8880b10ce420c31b5365a6061c4410f949b16f6304c652937d0b7a203444f9364a63b4a74606935327214c0e9608ff517924bee1f88e6103964c0a7fad2c129362f223e8c8651ff20ddc1b881330e2e182e305858a8e23087c38887d110c23e0e7b6911b19ae19e463c486187e2510c0e58fef26420f9c18b8ff48fa31c4410f92c10ede0fc4a4d8b7919a6328c30a931d178e09742f3886103861f4460891dd057a0c5c9f98749199a1b1c7c193a88fa31cdc30a83550fa251cc7b68cd690c3))))) (q (q (q (ReplayFast.packedGroup 6 0x394aa4cc71f01ba03642fb8a090bb6072c48b549794a2179c4f4549592f6179c4cb5491a9221d0c88d9336a9231d1c006949122362712a48c71f0b0a446c006848f0cda2702a46c66d130125564a484890cda2552a44c775224151f6039806d28f7157c27c54798e4a1c741d454718d661dd41a38706a2f30fbc8bc50338e9240caa37c07300e2198aa2dd17b059247c28bdc6ad22f5488e1fa9222801314bc0045447830a511a32bc5e30cad3c1e3538f06a8b302e48ae476f87e61dba955c6b9255546b635a91ac88770fbc21d52658d564992899c0eb226509a635b8268a8a70fb41bf470d823e1c32a28c18920a141ae033906a9a0b061c68241bd812606f2971c06725c5511e0f692c6a88b13640208078a2bf062c00484cd1fb221ac009800522bd48a60499228a887013c04651d587f24752a1cc3f91f4d50be086908aa85b0c5490f509fa13e1c12708ce111ada061c726542981be038437353a78d5e4e9c1fe80b904de4caaa11c099013e149aa0bc09b013e177a976d19525d9504e0ba92dea81705d4a04c5b5247e16caa03c7610e1d4ff60ba83a8a7e70e9c14f83aca7df14dc95e50919f3e42429f0c16907514f6e19e86db0e114f163909486a75f0cf436b8708a74f1abc0d3861f2091008e1f8809b013a034c06a91270045419e3a4829727e13d1e3109066857f03b415f4de59ada37947a38f4122cf03a48b353a18d5e4e7e24a945aa73b0a2414e863d0e4a1c741d35391851e095a9c5c6590e514e263a48664a6ef384c0a4941884d3188c134863ca6e304940f25365819e4bca9a9c037038e50829a8c3652025424e3a5947a884f424c21353478406220a38bc5710e2d3c260a4902e9e0f1b4c34f4ec3813602741f34dc98ec2079a6decdbd1e0e372416d8ec29bff027c6ff4ecb8bea1c6c762c21107c537663b087069b7f36fc7848dd905b23b2a6dfcdbf05aa0b6c6e74dbf9b7e0b5c762533f9f3e49ba99ac5450bed4c9e3318ba31fa133460e48cd0a4df15e4937531d97465112981c20702f54bfe02f863aa2cb011c8b2437f86be0dfa704c207024e05e26ffc45b006d34260c88e091bfe3422963c11502c106469638d1d032238a2963c185030e34da32bc5370cad4b061d483a5253b08340bd480990120dc294ac7230bbd49dea2685dea4930c84375523f8a9e12da918c1c103c2080409851b98e7246e2912c5992451484e284852091232244144489ba6f6226c8dc41c5838a176a8e0c3f1039615cc2ed888324e217da8b8c72d247e408a8a5c7491f3e1ca2892c3a9219f04ac39450a189964b1a848c74b25fd0d8e1b08363006d3e7e1b38369006d3c7e3968f9e83bf1cb40ef4e4f9de235bc78f8e4f0fd63a82843cf2f0c1a3a62651c5e71945414e0e485dea08b3d343b38f2ea0771d2c2be83690e5140e67c980370282161a6adcd5b0bea17bc10790a0a0271d2c8224ff5817214927f7c17105113ebe39383a49e3b3cc478e841f1d3d000e03580029f4b05dc8e04f83902622b2091c123024a1ca2754c0d101c208d2679c2050bed33b6112932699ab02b40f14cd18b02176a654c6ad05920ff405c8c4984de0bda611c40f22490d161fe80ad068a0bd2606d33f19e52d561f8836516a92f662a784f891631ccc4584ba38e8e19823e8c25d0fa21fdc16e4b9d8b6a44ec2d74abd8e4e4cf40e58abc971319b433b8bd697070a3c9454b75801a24a25b9c1cb0bbd2dae06780cd08352d7e5c1825d17b12af63939247293e177a51fc259056127ce22c84b892572f8c33c8bb091c7185434448618572486c15947858cde33b23b7c3c323310df68cb837c8d931004210459b81e201ea1bac32b275d0ca65c4825d17c5087e20088a52651069e0d3821f28460ca4672859b06ea33022cdc5bd0b9632a48078abc86eb508c10f81a7065233941f885730396177c6688153179a1b24430892a8653069ca1183290b361c9c3b78375201e1614241934886eb166c1b2835f06a61c9c19481a728461e145df8c0913ee27cc99e873306e91e161af836506a61c9c1f881cb248e177c668813302a21e14396903d12aa527a3c2cbd32076306a3b7c59b06ca0d7c1a987270652069ca1194990f090dd61ba94148b37166c0d3942310c2238c604938b0b36069c430942311c630249ba81c323ba0c5c8f68cc30ede0ca49f987490ce232fa471c1a72846166c43091ed19860ca4471911b0cfa31c2471c329034e508c2cd88610e6647b46618c9b0b7a1d4444a8f9b198e4d0ca0248e18b7a28fa2cdc329034e508c47183650b3623848078c09188a331c9d38aae91c70ca40d3942307e2510c471892b0ae2403c6228cc713e62abc99e872d0b964f243a88c09112e22544398f9b244a4e7465f48e38652069ca1183f111c624ac6638c9b0e5a16f43a88897112a21cc7cd9225211a32fc1ff874907c24d1c5b94b5582a651f251fc5cb1549238e19481a7284624ac6048c45198e4fbc64d48e186ca0d7c1a987270f0b2efc604933d0e6627dc4f98c9b282a16f41bac47d27b50ca6a1181a7043e0ca45e883750f0a1c9c1a98365198a069ca11821f19d60fc40e590870bbe22ac94a8cd08f0b0dd40d3821f28462184662459b8e4e1e14a4c4375a846069c10f8cc52846069c10f8a1f14462e8c4954329834e087ca11835f07e2054c1c18fef0396) (ReplayFast.packedGroup 6 0x3642fb8e61141d04de0a4891c8153072c39383e280c7018c4ec8063293e354406e80d90bee282439b85bd00e23c140378e6700e63dec2cb925501b2009400c80a902ae074c0c18e7903e6046c87e81ea815316f40378e671c7a0524054818b11a502a639b85bd00e23c140378e6700e63dec2cb925501b2032c75d823503aa107473c81f3023606fc3ed871108960c2c204406381ba03642fb80a9026e38f46a885730bb600140378139122e018c80681d51cce23a40c58eba82731cdc039807100de16f47bd8f051cce165c92a80710ae601bc09c900d11ea0d940b2d4af075904e60128019233e055a09bc573294d02a62b9800d205a5262002c71f120e0014054874f1aa21d143a18007293e525409b900d205e526c09985bf13da25347589306826f02a43a18d51293e40bc4838237015201bc03680250032055c1e981b68153241c09b88fb000a02a42de94ad026e001405485c701ba03643a5874722c617d48b185e3146a059409c898712ea1224a4641659472274c244866d144904e6038806d253e0c8c15a88f104b22e5a09bc0050152172c483871f027204dc80788c48273172c2de900d11a104de00280a90b961d2c3a391630bc604e40b2813712b222fc4aa89fa82cb403c461413780e201b409b4139a01e23b2054c917120e0014390871f01ba036403180a913d2229c2fa40638b7e40344744005920e0014031813901ba163c06c85f71aa2001c38f80cb122e403447482351eb904e64838005000e018c6a8896900e201b44f4874b1322294409bd29f25262e5a031c907000a001c06d80d900e601c42f1806301521d143a08743083652544f089ed08023d543258ef48153458c4f44063800a163ca4b85e7120e0014003807300e21d0451c806307a647047a040638e8a179c4cb858f01b2032c0378235293608640ae8e28800f26c46a8874300c5001648381b10bc600140039163133d001e4838005000e06c2031c99f000f179c4da4005800a06c43f5806311a6001c39589070e3e01bc0368e8912f9018e0d88005000e1cac3f58751113e20943a7890700e201b40c1821908520c8c1ea92bb026628fc96940078e96527a002c1b10bfe1c7c0d885e30bb61fac45b800d120e00140038063015225ec88d897481531c7c3a594a680c706c4006858f293201cc036947b25e9001e3f5872b295100163958751113e20942148323112e201c038806d000a17942f48e59132e4dec12c82b4800b1d4444f882508520cbc22b8423060207f444b8807001a01cc038806f00c6031c3db87af0f6a3f6440c883b0f4641540548005207a4b4c1aa8357081621dc2f3867102ca128471c400580c607f441e87950f6a41540638fd90f7e01c4037806d027200140038049007a04dc9bd906b0506343a09cc1fd00e601c4037806d00f604e46858d331a5a0e2408a90fe82730364065806f00da08d411981d7030604e467b47eb836225b42f1807300de179c2d8894c8363280c483872b0e3a037406c8751112a3e6c69c858f03621d242fb87eb134e26d49d4930d03be26b44d786bb0d4e1a7428689a08fd70e143958751113e2094038806f00da2504211842104260c8c72783971dee35e43f58e56928301c403783ff077a0a220d8c72b0ea222547cd8943036225b4836894083631cac50189070e3e06c2820c89f104a227442d821b0c1e03ec21441b180de01b4806823711ea06c41aa93ea9287280c483872b0e3e01bc036894312e23a261aa900d046e410481e4d39920e1c8406e80d900e601bc69c8e89251a16c42fa92fb11f54a3669c80d9120e3a243958751112a3e6c39080dd00e601bca48928d11e9524606e80d900e601bc836891d251b16c497d85f49d131cac3a888951f36267c4bd906d13d934e638f80dd01b21d2c2fb8905233e2762501c9070e56037406c80cb00e601c40368235140652440068e89251a1d2c4cf85f71a714a367448a03120e524438880cb01b208d43a7807107aa4a3475887471d3e08644d391c18c963bba758c99f080225ea744ca0301b2524448380cb046a1cac38e8721001a037406c858f0bee01cc038806d1a7223ec8e089a09a731c440ef830f04323a247588d39213614f43258dc2a923280c483871f01ba036446287110802230c3a588b90bee467c4694a038e9e241c5018e5907aa524495d88eca92300640128157120e1c7439080dd01b247045074e598e9627b2501c9070196036411a80dd00e601c42c78a030e9228e44da85f711da0864744864b1d61280e2c789070196036411a874f01ba0f544da85f711da086475049ff839627e61f883e2920f528c50794912946529472c807300e2077c35d866303be27e448386c10d8e0fdc50189ff0eea271aa48d4911cb216f44ec94a39cb25244a5185bd0b8e28d424189b8a9470374a4880d90bee1c7ca5894a2a9530d54a5454b181ba524406c85f7294a3964a5887110e3e467c47a94b380e201bc78283891ccd52c6a528e5900e201bc99d94af87fe1c4245bd19f116d52b600689b929571c7c81654a9a78e40f2a52d491294a527c2f1871f294f467c48254a5a922179ca4f85e30e3e528e8cf891ca943120c2c552558e220e2492a8d06a93f283c2f389d8a93723b42f388d09cb3475c72c54999372179c4e94e59a922526271bc07300e201bc72c8e370c9e)) (q (ReplayFast.packedGroup 6 0x100467e8d751a4a355c29a8d1912d60f541aa81831a4e09644049105172e226c07582fd2449349e68c8d3f117a390268cc09b1b1933fe52a8cff0e92231a67fc99514020c144d94a018802358a463c2970cca1c941d248bd813a026c1f783e4860b027404d823f87d60f9210dc09d01360fb48e541bd837a52e404d809d1ab2027c6c180d701aa034c3a0821b0eae1d7c3b8911d223e434c6c585dd1401086e3a0809d1ab2026442b83d3079208fc151829f043635741778d4105aa22f211fc645013602746ac801b005a352c33292f70e4a1f943f7823f1a823f9413e423f813a356404c823d19fd086e069802b077e0f4c0bc8d190192086a0dec0d501a60324015802d296252eca5b83cf07a60efc0bc829b1a32352c3248d8b037a086e10d82351a65086e0c68d86837b02746ac823f060a034c01581791a32026c693809f1b06032484b88c71ae608d487d8d331b12086c29b81bca977288c337866b13a2292c04f80990abe1ac429254b994aa035c069809f0136434c04d809f1b12179c50689eb0af21782a5bc09b013a356404f8d8301ae035406994b70eae1d7c3b8911f21a617746c586a114031a1c50054b781ae035401692530e8a1bac14d94b59b1619246a554b181ae034c51b8a3b29621d6c3a185f713c6179c6c454b19476035406983cf077e26ac20d8989080235ca38ac0d701aa1b9c87186ea8c1715a438a860aa95f1acc50b416b827a05ac0da52db891e4b6c8d6500ba95e1ddc2fb8745201552be3a18776a6d702c41f786b905ee0be4162810f26d600da173c3ef05ce0c4c1f3820901c952b681684830aea4d2aa54c2270292476aa53c3ef294a0b14a2454a5806e0744a1054a388fa14248ae442d83962af47ad842d07c5527e04e809f2225526e1fc826b05e152662838520a92f0c8434f54918a9a43b290dc105243552363368ac497132e245e58671179d51ee0e5937480fb01f485ad0b50b2d15be16491dc802f15bc00b5445a0b620a28b4c0ef22d2165aa17c1f9258d50b607a9444a7d700a42ec53a98aa6197a986c40110750a4e19e829305714c1e36d87068897012c22553038fb22ae297dc74907594bd6312869ea0df07fc83752bb870e0dca957c32b1d8d174623385d10a254a361d283a9041a4494938817aa50f0b147f242798d6e09e4970525584de1adc31e5235820a08ba848d091006d489e2a9942ca3830acc15a808b07a93b161058ec486130c2418282fd1dc5009e01a802d004e007c1f89448a18715cc1b281d1218546862b8874b02e216d28a2c571236e1614758c05d1d6144f62b891a0a22346dc881c05d0b0943fe35f868aa1fb154c6a14f078c4a3c1a3ddc5330f7542a635a8642a14f0ec48a250718da6458282ac5851f5f1c7c7d741f78c960c2c0fb504f8e8e25444a680369ed314f47b4503181d201ea7ffc54309753fee1db8f75852e0aca427c813109e0e3c38c859e9e074a6c92d4efd9eea3bf43238f029eeb192c3248f749fd31b9c88886e89c83288c49e825d12d5357e01f8078866300ec1984d4386421b9a689d2af032e062c7264d0d9a1a065c0c58e409a1b350c68942379a1a065c11b4d43831a357a686cd43031a34327bdc03102ad3d7608d81609eb70fdc0f14ef789d21f2a758c11f22793a9601d80789d2b1ccc3988bf09d1304ac0c04a938b2a2a4a73cc20f02fd396604a80931b45393e31c897c9c7b0fac22347ab905e1eaa71cca6304322c12719c105040208d270ccea51eb5049e09393029c03013c7f44dd5820a08d26e1c54908c212f23f6c64925061fb4436867e9af3179c69ccaff04322972685cb0b043229a241cc8390da133de35791bc84831aa4120478180ce01a41c8456b8f8e1e042b592c6947f047c0be4a0f841a05fa504c3eb0bb6177c2a5845b18465082501c171036d0cce079833300f527b618f866693b3089c1fb9014935b25347cf9012934314b42ac4997a5963e0c1c8497d80be09f24b6c6d90cc125a63a1875a842b16f410a495587da0e0a4a6c627096219924a1d2350ed9250631286608447088c20a844291a70fcc469491d87e609cc46949078a22176247dc57d0b6911261f583e5089207fca1748f18772089c22143af875e40c2469c3af2289231607d8531209d230e02f8dfe917f1acc96a48b780de50840938036914f1ce444d487785fe370a41dc7391ffe407a40cc3f107ca02748c186ab0d723fea3f5d0bb0a8616ba3edc2cd0582069a3dfc1ff0136043483847bb81f642a23dbc83b002d1ed60ec81d28f5f019485345e98a764a1a2cbc53508a61272250c4e9221910de01e87ba885b10dc21687648897113c261847088171a646ea43579d2a3a3c2cc8e20865f1ab430f92268483187c34f4237831638ca0f5ceef07123cc20d8c1332389061e312917a827315cca5041378e6e3ffc846406380c6037406c85f700e601c4037813702721cb40f59023112a3e6c0d885e7211a38f47bd8f051cce3804a59830b0b2e192c08a81f9030e057c1209102836304e409b81eb00c6037406c85f703620034039807100de01b47bd8f051cce364470c81df0e22192c29e84a1022a07e40c388371fb205820f5c13900c616f481789d8827304dc031813913d235440d8d02f293d04e62f38d51205e282209bc063205e283a031c0250032018c09b815701ba) (q (ReplayFast.packedGroup 6 0x34c04e809b2052223c18287210f71064601580d3073e06442fe8178832301d445d819503210e7e00d802b02ae035406988bb0756248447f85fd02f223e420d8401073d0eae069802b20520f3c0bc8e02873f38146fe818b11750e6e3a28757037b1d841454181873606040de8885271a1d7c91e848528450a2e1b28ec2837b0604145839f127a10ac4d985f9075628dc0c0949f14860a2c1cd80d7013a026c9d8836524920f9c52a87630d8e128c0de832b149517e621589b303020a2c1cf893d075628dca4f8a4301ae035404c809d0bf21b9452586bd06563c2c6ed8d6105b20a8476645f983020a2ca4f83ab07361abc251c0d7013a026c9d88365249237641f3442b8736026c9ba428b8736026c9ba84a303020e6c21583ab146e527c52180d7013e027404d829d05564ec49248a551dfa1b1c145864b1b15128e0c0839b0756128c357848f0c85128e2158a3701aa03241a88a4b0d6e09bc3398643090a2742215c0d50192026404e8885271a1d7c3b08c4906a10eae1cd939503010e6e0c0949f01ae03542fc839b07560aac152946708550eae30e92550946035406483510756519c14e86ea89471874a4f80d701aa034c04e809b060a1ee4390834d286510ae373866287570354064835128ce0aa438a89951366280452a439b8302032406a89ab0bf20e6c1a886af013a026c21584a307d21dc43908725075510ae06a896b073706042fc8687013a026c182842b07360f9a4d5c181013a026c4d54687813a026c34389aba4aa1c947f2468785560354064868706a21abc31e872501aa034c04e809b08360fa2343c09d01360c1421583e70e4a46b22fcc0d501a6027404d868713121ee43938721111e17e24c4c0d512d7034c20d439b87361c844478a3691371abc96a46eb81aa034c04e809b0bc21ee2343c4a303021a1c18286eb0e2a0e6c4d546eb83021a1ca4f80d701aa1c54375839b11361dc43578706873703540c0949f01ae1bac016829b073652d244dc0d501ae1bac5188a3b131228ac35f84011af51c56a4f80d701aa4c3c37386af0ee21c521cdc64b07351c5630e87410cca500497046a58d6a4b82343c4a3013a026c1f483e50e421c943b187610eae0ab431e44a3813a026c1f283d187e2246a1cfc099013a43020decee30c963c8a0c0c0d50192006c0168181037a0e7c51183d1011a128c51b829b0cd61a1c38a8305043622f435247159496026400d809d005a086c38a827d0d6621061f782f48e2b086c15991c1085e0fac91b891a8d0f0e7c51184a3146e19ac52580d5005a0a6c1558343055e086c7208ed10c963afa251c39f013a026c38a84a3054a17841f444a3873e0f4438a84a3149622f449e801b005a086c18283d504fa1a1a38ac0d501a6026404e809b0f72178410d82a7054a0a84177893d1c823b0476382d71b751a9613e91c08d0f390495789b287a30e7c51183d1146e022c4e886791496128c04589d101aa034c04c802b00360274016809b08361ee41f5834d1d921c9c390821b202a24f413e90db1b7e16d42dd89ea89470274783899501320c144d98a550802128c15282a105de36f449e45f9a82e28322f0c7211bad128e331809d01360fa46f893b887a319bc04589d0873f0e7c3b88e5b073e1dc43ae801b019202341cf90250e3e494c2c2871509de3f9a1cfc39f07a20f4c00d80c9295602321e8c09f01321d743af8525284613bc91e439f81aa034c06b80c9013e026400d809d01361d6c3aa83d3054e1d7c0468fe921a61a842ee94ac837b17f404e809b037a4ec420e80d501a6027404d9127123506f604d9375136506060c080d501a6027404d93b123ba0d948938ec30ec20604442891a830306040de839b0c960e7c393941713f90e6e06a80d701a6027404d83d10dd60e54392839a87a30354016829b013e353404e828b1aa6191c51586ab0d410e7e06a80d3013a026c1cdc7b907d10e5606b80d5013e0274352428b9a8e1a1c6a9418181aa034c04e809b1136060439087490f71060644d80d501a6027404d84a30bf2060432f87250729060625185f9073e06041458159113606f406b80d501a6027c00d809d005a447c6a186ad07a21c9c1cd85b90bc243ba1e8c0d501a602741e845f981ae03548ad44a3873e226c06a80d3013a026c25187250f724e3450644a3873e06041458159113606f4069801b005a19942518727073616e48778ec90bc3086c42b8e4104fa27ac2cc8d4489470274332889b01aa034c1e8c09b07290e7e44d80d501a6027c04e809b0bbe1c7c39187270cca0e5614b87b885170a2c92381818302035c06985f90e8e483a0c0c89b01ae034c0c0923b0be9060606b80d3013e00ac04d81810bf20e7c94a93888517226c04e828b07a23442145c96b11360354069802b013a026c14584a3013e0e546b443d181aa034c04f802b013a026c42090ef0f7205e40c083d10e4e1784506484181ae035404f809b0e920e541cf866327123fa439185e1204e2832145c1bd1136191414544a38f72060439387210b5d0a2e229853501a600ac27f884120fa1f9c251849f0b1e133c0c08385073e0a2c6a7496b8c8a06f404f8d1f1a3614ec22984ff108241f425185911a39226e44d8741013a026c1f287610ea9226e04e809b276233fc52a81bd132a1ce404f8099011e027404d83051366) (ReplayFast.packedGroup 6 0x3e341f041f78a8e07da8a2c7470b6922464488178838b17b40e2511d87e2285a717c3ef05f10b7e2a383f505be46640868d309b331a8c34e831b0dd10b5671782d51b31421e8438f30a23318749eb510f821608d287dc5b5023e2e72877c74305c5436e13f8ff0a19f0b3c12b429b863a0a6a80cd019071934463548d108f57011c23887ab014943066ac8723236142fe03380650339425e2e59022a12b13f48c6508b8b8e408a830c3c121cd415e6a186609c4f40341e98e26a04f16f4683501587e2079a804cf6f221d3fd633c867719313f96297915e9f9b064c8fe439b8ee20e6a6abc61f1ab21ad46889265048e015c1748d569c7f12148544e2f81420b5471782db1c7d3ed68a684b49e471afca4e40bf90661e5c24e80bf00f110de08b84369e1b20d429792b29e17078c02a81e09e07016c02b81e49dfb032406982329dc70a3c8094edd824a4cb266fc3bd19bd302e605924907c13b463b890e69d9b04840e94ec9824207fc0e94ec79a1608c474f4cdf852e4d4245ac8b519be1e1433d867519b91e1666f878519cd3b0635592c88f0b18c466f87849d1718b46ac4e5b8ee2396a724c6ad059239061f782f69c631acc136932a9c5715c42ba90669c274dec80493289c2305b41b2930a9c0b1b4c0c34e038eea1acc1a3870e8dab1b5c36a43b38922162a1c0c6ab0abe14a20a5c35d0766052c1c04dfd895e2e6614b86628c4f189c5cc4dfb80b601440da4de587f209ac8534ddb806600840ab4dbb813e152c90e44458ebe1d8c2224447888e36ea51dcd132941111e6ed81d5088e28ec4ca4ddf8bce32726edca3b0242111c0e981ff132936f676e8cd8888f36ec0908ddb03a607fc1b283eb0886111c1d3875f0eea1d249ce8dbc9bb736ec0a88dbb051204840388d13051e37fc2c24a3b8512376c0ea8a3a9bb70a2451d8dd783fe48d26decaaf156a19ac5584dbb9a26161a6cdc4830a51340e7088d031bf6065468a4d03831e06246814d8789064d2a689c71f0e4e0e9a4e8c347088913664e884d91b0d09160388244932b344c4ca4d9786ca35ca6c5c3fb231135ce1f88d729b1303dc3fe4d83871e164c80f4d7ba046100444f8f1f104a1aec9c084209aeb0ffc78f4d73a33e523c762944c88631ab416486a2872f0e5c218841a9ad3499423e8d61806e18b41678d589abb05549e189549ab3143489c427784ee05541c14d578176033c0818ff305a1354e8f080369a9b1aac35c81a69a97148429381030175351e05a84910a4d351635c8ff49a871c9438e83a49a831adc13792e09a7f00147154d3186424882693c06d20711ed609087b49a4b0c5437f8350875f0fcc1d748b5916a45cc6458c949a3f1264374854d0d45346e04c83f1016a4d4a67ec50719f925561af895482bf057c82b90609a331e7c42490be848b09145034a5588b212d2500c04109b2280241ac4cd1401003e29781ed031a13242ca8a55001e20d252ac18d099207b42ca8a549a23187c3204c49821e312203fc07f02c133fe94482d08cbb195432e872899fb1aac8b046538ca64e2a624c3152115306e078819700f12956971849c850f130488c41f78dfe159a00ac3890c96134c2cc81f7002a0a1a03fd05700fd0cd618186f10669292e2a884bc948714b4228850094770a9422149a18dea2682379c6f325f128c609490ce8f93004c00a81610f920a12515c095060e4202511d14d1f69281e22f91f4850700441414a0181ea01ea4fec64b050917462a585d093d717547f649d193a236042668f6a93a313042638d8e937f181474549b38d660d0ca4d49ab8cce0aea4cace9f1a62063c71149899f2a306a48dc3ef12350b564c482d905aa366a4c4cd9705ae38c24b5c17724d9029e07480a687570eac17b416782ce04c24a0d0950ab124f63698940906b20d497189218026127248dcfe504120f8247fc62526a923e62fa924701c922ee084944291031cdc440488f89ae3dda3f8c57127ad1ee614b82b88303491c0c0465f813e027488741818cbe060404f86e518c627dc33d89be8cbf060432f8a070cfa19c44df931913f91c5604f809d01360fa439385de8dcb1ad437246eb891246ba372c48f28451a1e12c92e08cbf0604503867713ed190e35b92228bf30fdc89043ab803600b41d544a387f6054c709442f9e0641b21e8c099013a417a0c0c18124a10eae1a1827c8303060406b802f0056006c01683ab0fe2446c25e43ab875606041e8885701ae00bc25a900f1f9a10ae3b0941887a31d0417180d7005e06041d584b50e82034c01592470ae21d6ca43914502f20ed47e243ab8132491c874875f223a52b21cfc3eb1d850e6e1a1870686631ab488e42fd8d7246020c0c21b0301064639087250cbd06060c08191013a0bf419891dd13650cc60c08191083a00bc00d802312350bf60c0819107a2027417e80d501a6026c20d83e485fb0bf40c081912472246a17ec1810322246c17e898907e2507a17ec18101a600ac0bc807501aa026404e802d083a0c141fb9237085e10cc15c829b0c8a0e6c7868f191bbe0bf416b8330873706040c8809f01320e6c72491671b390e6e4758075013e02640c78de4832306441cf83d301aa034c04e809b0736106c1f483e50e421d843ab419183220eac1f8923687570e7c06980c9046906461cf80d3019208b40c8439f81aa)))) (q (q (ReplayFast.packedGroup 6 0x26d445c81b581b2032c037806d036a06dc0a48232936b060c06c80cb00de01b411a8994936307ac72649af8b2a3bba47fc07300e21aec36086bf138a23fc4e449a781ba036c03980710e82456a003c0071369267e2448d9e93373b0439191a292e31a7c0d340079336037406c807100de001c4cf80630bee179c6a889b1042a16f40ef83ff29661b044b8911d134d001e039806f22c64b7c7a189af000d44761ae92fa9efb3d5c72a49af9efa19c44d3499b935e44742af899aa23b01b488e4cd584523352985c72725224be616783e6a5cb0174a3b52e3859246a41f2872506ca0844450917aa5ab15cc7cb52c987be1ca21e6c3cd036925ee398873312f506d6036806f03694af62ae856311f14ace7e890689bf312246fc8754a4f71aec709509182ba229a40ac71f10293c9ea0193009ba700cc01291e3027e429a647c6ef0dea3c9a606cc8f181a3392447c09b24f503ee4478de301f6374a447c0ed01de3c6a262c4c5111d36ae04880971b5541fe1f783e09ef31cc47bc4f5fa12642427abcf570b32164c7aa4f579eae16547af453d80d614f483f52af9eca1622239c04b08e54a5639492918b0215fc01b5255840608ca929c4310a9a45ea03fc18f00fd3af60c78ebc9d0f063c743505f87de0b2482f525183a2160409849a181f6135c4d04fc99f922e8a77dc09d1df548e60748f68a46f033407085669f3b18ac3168f649f0b0fac1f04f259f2a3e7499446f38a661bca67acf850de23c92678ccf119ea19ac6755235a82a220a912c47724253f6e7ed81f2a43b043c2b3520f8b1e506c2df8a9ea15f3b248578596a4131c3c292810107ad481e1648240a3c70ec48f151e98e4e15d42bb91971b15229645292a4a397506c55585c918d9394e2c885931ca5472639087250cc10f5e29283d70a41463e05c86b926950b1e163862d272146267da8668a30b15dc0ab5173a2fe1c8c8d65019a032108a8acc5710b0a468489e8459247d455e2b891b72342481c7b242ef81320bba89ac17502614496615867b1889447603984f913354446131826d006d43de58d867b1679436e21188211046201c44c918ea0e315e42d94eb982660eca495d34f12553a5e74b8e910de23ae274bc6f50dde3a5a183c30b060e3b7a818c00d252140869a68b389ef31ccc3968c069947328c66d4f65827a053401b4f5d821a46225ddd1851775003e07c800e9e431cdc9d14ecb840a08d215fc1f5057d3b2629a92bc83ef043c0fb4eb58d72472a143c52f050d189e3a3862684ef0fe413b4d25821e3492700c1a11c01393e1258e4e9d4b03a47524e65807640c2719c1a51c6525363a3894c8817153420545e98b2217a2111c3b90445008e01780229cb307547644d9f8d5244d26c2c6a720e135f60488e589acb15c48884d5b822a5142689c54b1d9534161f8935297c30da48924bdf8aa6356a5eec7410cc12f5603a8d04979b03b48f44bc3a4125072428c01d10a1008e00d8022975b0d9c9e94ba18d5e4de2097c5d7025d1f2e7e887cb0a492e561f59420935726ac15c4ae980b640820f9c1f31eb91ffe0d688ba85071f1c3f3828322ad138e2ea8fce89bb03b43ff44d98e3e367a21fc43f09b2138c26e84d51b09138e7b284e31af9136626c8f6694ef05440a0883092c345646b24557805246320adc15b17be25845e643c58eee0bf20adcbc315d215cc7328d130ee22f745f08bc315d215cc81b8bad0ce62f540ad8ba1201a29dc10c8557078a183c42c8f9b20da2e5473bc3bf1f8939962f1919e9a272ba45ddcfad034d258e816871f20491c5e24789fa878b0f145dd911b078a2eec3a18bad0b9229dc9cb8bdd0eb6056c5d083c10e2d0f162df896314ed056e1e28bbb17c21cdc2f3815b179b2f0c7308ae892c748945e143c5878a2f7c4b08ae9242a2f0a4afc5710b710b7ea3882df1c051c5e5ca8be10e72257c4b1841d2626344c2f185e7179a2eec5e18a7707aa15e410c87430846208c40f88131f361dac79086bb17aa399439291c915d207248a3933d0e2d39963948ba306a6436a5e6cbe10bce2f32689d31317c22e5483688b3104a407453b83d317be08545e6d20f177525862f18be10e5a056a4aec4fb21ee13e23bfc56925ca344a361c5731b2d056e8b9858f0bde056c5ee86c317be1ac488e8ae88d87163c5f08215243a2ba20add237175a45cc91a815b0cfa2f7a0adcbad0aae1bb453b85bf0b1e2f844ae8961179a17dc06681e9040a083c10594291f823ad47328e771f0a085c0ad81bf0d861b143bf4bcd975a155c2a9854f0a8a3de45ea930f0cf22f3291bd1730b1e40dc2f75235a2e6163c2f792259e122ba2911c3fd295d48762b9921d1742365c9895173977645cc9078a76a44305342458588a41f403c5745173a41e45cc90ec77522420fdc5745173a41e2f845d0821922e648845ef51738432172c8b9921ca4432f849c68b9526264f2a90ec2190b96408c0ef889d0d76216c38485550c1d483e5dd920f27d22f32907cbdd177619ac5ea87470cee19e45ef8bad0bfa435442b8969095e483c3b083d30e4a4b7c1078e091105483e9d49432a22f4a6c3b64e899d12445c2c351f5858a0f9a8f0c5530dcd472e242926aa3330a5c99d51898a8e34c28b9c3232135459e2ba8ddb23b13dde247860689b313647bb49d187ea1dd44e8515f8536) (ReplayFast.packedGroup 6 0x149488907006d0df67b191830d2a3bfa1a4c005236207446b043398e5207ae0028f6e82bf00141be40ad815a417a06ec6ab24e5036690791ca81970b1405c80cb08ba119c8ae40cb800a0fc4682803707ba4dc2039c1ff03aa08b2038c1db214a055a037c0f302bd01b600286ad20be0b2421886a10e4a246c62440639f323182012c0050172272419c834923b60794447855d1a8a141c2a589550051006608f817a801b28c40bd4005800a00341e780051f8e003600c907500190066241800da66e001447f833f00c600641e183b708720034a258b75129225d42e5939301b9006699b88ff000a0d34031801911ca19f44654019801a23fc002801900e201b40128433086a4ab40a99299056d009699b85cb00de01c4144897500e201bc4d8401980c622e400280190786018c06c80cb00de01b4117899480330064012806302ae46dc00c802500c601cc0ab81eb239a512a0f5c91711fe0064012806300e6055c48285c5087901ce00283c306fe00141e188ff00e624744699033079a23fc002834d148e393450f407380c6006400283c3019623fc19f80bb00e601bc036800d03d623a44f48991266e05747238d151b3a00ec73287971056120c7228869889e11c20f5c063000a23fc1a681eb11a2229447288690cee2362452c06311a223fc002834d0b8a2794434867713b907ae4bd8751113a1e3c47a8063117204cc00283c311fe01bc0368995000a01c4109843303d6066221ec00500de01b4681843d1a110f361398005069a0f34452911d079b19b433b8a2c80c7018c0a783cc914b00141a682731435018e452806291ff23fc69f490f8eea474247fc00500e201b41e182b891db09644e448dd8ad2161a468c8dd0b9a170446848dd919617144dc437f87e60dfa1e6c3cd000922964da91b690ff054c8fb8d8a90ef179c7a7486980e601b492b44859a5e38840c78e92836b0fc49744163812e024c70d40dd8d6a270206dc6b71f5500561358d8a800f08643074005800a005403880730cc6058c00380dd01b60364065806f00da3fa44d387490e8e106c0da88e914a226444f4840102ba395468b8e53032e395c7658e24836b058c0da89a701b601cc038866301ba3fa43a483d50e8e1b9c4348a4d11ca27942e2848490d31d1c039800d00da21a443b89b909ee19dc24489dc90ef058c039806d0b8a4adca2548698e8e1d242428677144a09cc6e5448580e201cc33186bb000e077c7929494802b0014434801510d20014516807300da00344e284f7090a28e406d80dd0dd2058c46e800701b201c403792a10836261c200890f1ec23bd472a8f551aee1b140c58bd524723a9c0ed8dea890b28e4003816311ba06d400689c501b60364039806f0912285433b8a3307924a8495189590836261c4f0835508020574729883a802b01b4039800d138a13dc51684851e862852002c86902c606d4006807300da001400a89d3147223b427b84f928de1bfc28a8876802b21a40b1800d01b2032c039807100de01b411a947d266e512c81889c50b96198c7808e291a6e3abc35d81df1e3e14ec00a487781b2058c065823510d20034003821910ee172c2df92d690ef01cc0368f011a6e3abc7598e930a6a21da434c86910fe00140da487f90d223fc3228163000e037406d80d90dd224e446c8a2514364a844c0841b0802229443f8e36927321a449c83bf036924e649c8869036a0f2406d80d90836191406e86e9000e01cc3358a4d12ca263439a8355080240643248f589273036c32280dd0dd201cc038806f00da24e443f89cb1cc6065c3258d0e9273058c33588e490ff06340c58d4e90d323fc43f8163000e23a450f8939043221a249cc06d0c8a01c449c82b504d634fa49cc3431e86291a434ca1f0c2601b4039800d139e13e406d80cb00e221a48a782b490d3287c49c806d00e600344e784f909ee11b400382590c6e21a441284570abe291a47fc07300da495c47f49cb80e601c40378e3b0c96397a002d0250792001247fc87f02c606d4006800701b6036499b944b07924a844e9894912ea106c20088ff13961dc49cb86af239e26e412c909091ff274c32280dd01b601cc03886ed11fe1ba477c8f598c963d6243fc66d10fe19c48b1487f8cda003495c9075138221fc95a52b98cda058c95c944b0912236295cc163000e03640658073046a172c10c8f010c963aba8b1c00d00e601b44e59257143541d6039806d09ed353e038806d20ea353a69fcd3f00c5058e0da83bd02c524a61fe82f082c706d400692b902c60f4c4e74163836a4ae496f92b9001a25d41aa80070e6601c40368163056a09649bd935d100a3e6c40789d3080241b46c185e322c626e20b1c1b5257200344ba800706460aa40b188210d92274a0b1d2b9001a25d40b18929100e456c8034929801a2704006800700e601c4036866d138a198c4e986bb1c26096412e82b5068624a2989c34313914b7e1e3894882c7003495c89cb02c619dc4e04163a57206d400689cb12ea001c1e3894902c609641378b7506564eb44e94163836a4ae40b1515b82664b6a0b1c00d139601c40368671056a058c4e24f579eae395a88ec67114293d0e33b8e4d8cd628ca0b1cd4102c5354619189c987fa02e435c82f8936b053c69f41b5936a06d44e491b71a7e054c45c49c980c627240a994529393)) (q (ReplayFast.packedGroup 6 0x30b41be8f6587fe06d46224169981a19c40b48c511ede3d8e55d8ce10b9619c47b183ff1ec93dbe3388f6507fe338410a900f194d3d960da8cbe9ec7408c44f88251e3e3be6378842082d319f4606874f26e60ffc0b48ef91df630b454b8eaf0432109a77cc74906ca0a5c1d4815926e60ffc0c0837d1df2172c2de8aa5251a3d8653b91b69df30a5c4288219084e2f4c80e8f91104609643e782b71d2701d40ce44279e3e408c378842690a32b0c10a8f1f154a1aec6fe437d98ae386c5468dfd0b961aec78f4169a6e60ffc14b867d0e9e4d44428937307fe0a5c9a8874906ca0ea40b4874f0eee106420b8c0d030244b404587b9056e34fc1a881a701a217dc1be8cc7042a326a70dcc57042a30ea6f2c40d076e4dca63fd11b024d303659c867d0ce22c4459a8c0d07622b9433e8b110ce22cd460683b716060ef453082190b961d241b2848322362ca458f85730e62409c394858b2136225c308862502660cac3788873166e436c56c868b07fe0af483f4c0d852e4dcc1ff8b3d042a2c7c6fe93510d7629842e58f1e90a33bec10a8c648c173f5c1388de507da0d940c08749052e0ea4428815f106245349c443af86ba0ebc3058be1823e0ea2482c7490cc224149c4492ba71245348334905895a1b9a47fcbe1258123b614b946891a706043a482970f72198419d834b0dba234c20a80e491a7060415c8289069605b4072414b84e2052a458c5e70b7a077a305c9dd11a50d1625791a0847f0fbca2d4005920a0d1400288ff125619dc11f8b65116218546068e93162d08fe4828345000a23fc4958677162e0cfc45a823f2952303430a8677153a395c7d88f29112e218c403860b026623b4997460b91da182a47fc6770786514c0a98b169077343c9eb433192b22d3211fc331047d0d1658880051df62fd41a28e1b034d0d165888c811076425c8138dec847f1ab41648187068a08fa41dc89510763e6c63f86bf28e6178c47f4e1b886a31c247fcf2118e24854632483b93861ab416483450ce231f40c3823f8dba1b7c50d80e5038608fa002c00524c22c42002c9051df63d8477c8677125623fc1aa840118ee39842b980050bc6408c41d842f031a403454e4005912a3e6c44b8873100e072c01183f120da178c8cf8eff1ec61c9c15e84fd109a220c8b782031c363c2c0998005200e056a7b0cefb120a30b42008ef917520d546388e610ae6178c388883b085e06348068a969ebf1aec12c8e129df3008c77c4f5d9a9e162a7acc6d3237937b66f68a969eab18242174f4387fa3dca793c15d026d3c0628693588947128c77cc1531df124164828bf49df732147fa8c968f531b7436f80e48a931b743d4854922c119a633491609df3353c2c34ef58c2a22c276ec57118e93ace4ac85869d5f4d24641413182620ecc01b4ea7866e0d040724e7f819e0c7c5c24e1d819e3efa695c20102fd08de11b8d2b1cfe063c70e4d2b846e34aa749c43518ed35469ae873304b2354484d4e63a6f6401c12c81331c8d00561af80149caf19dc2e58a9c9cab4cf46764e4da45e241a723d1db27562722722c29125150ac682382b09c4338845d8490787fa241a71dc2b70566014c083808c9c6f29dc3304e2b8e4638aa712c7230e4e4622710c25d16cd386e104942694a30d2c5284005800a4c2a6ffc00524f937ae0028efa911f00144474dbb800a4a526cec0052521362e0028f5e9aef00149574d69800a3e726b0c0051e4d354e002915695d300145744d4f800a47a269fc005222134de0028f64972b00145ca4d31800a48d253bc00514ed34be0028f5c85bf001416f4d1b800a42da68bc005201134560028dba9a1f001476e4831800a20c263ac00518e926b600289ac8dab001436a4d09800a346a682c00520e5281e0028a06918700144614c49800a3122681c0051a6133b60028d5285cf00141734c61800a529a611c00522952f5600294a4885b00142164b75800a464247cc00511f12dce002936a957b00149804a51800a42e2526c00526c1291e002904e94730014a244a09800a28223dfc0050f7d1fae00287ea946700149134449800a1122518c0051a0928b60028cec944b00146ff4a1f800a4cfa50dc00518452856002903886c700141b149e9800a3e7a4f2c00515792786002932293bb00148cb49d3800a50524e7c0052841272e00293b6938b001486449c1800a49a24dcc005215926d6002921e936300148fd49a7800a48424c8c0052281263600290aa930f00148b54981800a42ea09fc005027d25ee0028fca92eb00148914965800a42f2072c00501c900de002803692b300147c94949824e0e9a49cc35f078e475248ed38d17e119a67e88668922f001405c91db258651643df81e4920f1ae405c82f6920b2fe433b8bfa91ff30cc33b8c3491eb02e40f2439b8d660e6a474c0050c3e143489c82cf11d24a442498d9e91d30014286861f22720b3c8d888b911960f64249847f294923961f792e291b311f4468c4910691232e00291b1039e468c28686a71fe6158c95e86d5059a1a8245cc005236207448d1850d0d4e0f7480486a11f96158c055c0ab0a49229616491f10861119e0028d6909224992054c3f101522dca21ec72716e510e621c83dd236110e6355850d1ab21a843129114879b468c39183cc886b15cc8d943cd8a1a35641ee85dc86ff) (q (ReplayFast.packedGroup 6 0x3c842f383ff082915460ce8551195e19ec637455181060674a0d873121ee10a671581810b0e04cc53b903d20ce0d4c8f943b9958619ec550419d81060604896819d0772172c52e874f120a2f0a1dcc5bd033b020c0b4819d2046227c41283b907fe1fec78f43b9868a1544811889f104a22743c7836f0e920a5c69c84290646297458e83651f2215cc97d83b902b23a4c15a4551a04622547fe8f9b0e5a15421a2c2970e920d122a8c2971e42179c20ac6bb1732472424b92fb02b216820cec083033a0ffc20a8d0b0846208c44c8d07164d10561ff8169082a1544556821921b604cc09c8ca48aa31d2414b893d1a0e225c44f8873104a407456485499ba6185435d868909fa318a20ac611158506768968083052e06042a48075010a27a497d8159082a342c5938d07113a1e3c0ce8a68882b020c14b8181225a152404289e925f6049c04481691ba61b6436d9275082a083c4388ca48a93020c0b48749052e24f42a48d0b164e0a5c3a487311a0e426c44b88950646201c7fe82b51ede09641b8871906a64bec3948159024e167c24b8df1173115268968169052e06046a18dd3082a3294241855f0ae6194427a44158e9206043988d07112a3ff47b7872914ee5282041c749052e06041de8c0d01060a4c20a867b1c562eb41d08afc882b0ef414b8749181a06047158bad16060e860a48e5485d730dc33d8c56852705a41ae83bd0e920a5c49e912d01160a4c3dc82b706860d3c17590790d6240dc6c341b98ae60ee2041c16906ba0ef414b8749181a06040dc8e2b06ca0ea45d683a123e635dc4188a0701060ada0dcc35d07fe0ef414b808b05261ee415b832306860d3c12c842105d620844038377026606e21d2c03106ce0e9420a83a889ef150c7da44ab8abe1c221aec3bd052e1d240c090b3118e0a248e4855102da1b6c0728d1b010e1ee20a5c3bd052e1d246068181029506e692a81b885d71d241b283f11c22069c4d386a70a9105a60b48f6305d505ae2b88181077a022c8d0900f227a05ac9108a030956129c01b8e1d136a0a3c15c41699bca0d743a781690cf6498427b82ea86bb0bac0b486770cf60d74619877f19be395a3bfc1690cf61d3c77d82eb0cee408c44f8825201e2a7480e83ff036a31da1aec85105d5052e1ae814b106224aa1bec70d0b0d0bae0b4866d0cee0bac59f81690cda19dc1758cb306fa2b1471b8c5919de179c1db85bd0e62341c10a889507fe3ff43bf8d97199538de0b4866d0cee3e64665889f104a089480e437d82d219b433b82eb06fa2cfa566c553062a03921bec6770cda3c2466542eb82d219dc33d874f05d63bec6359021052e1d240c088b11c561aec71b858686770d94206931726e90bae0b48677052e0bac19d837d076e2b344d68b22959b19dc5664d438e4e27a42459192959b0fdc0c083b70e920a5c8968aa91ba61aec78f83ff23323ebc6a18127184600341108f0a86fb0cec39681690cee0bac55482970e922b345918a65160e179c7cc8711135a22541ff83b11ffa3e447b7837d07722cba566c1690cee0a5c3a48dd30d762b326e9c2970e9206043308c5f8e462d8653b8586959b2aa45b08f1e86770bac0b48677169237940b4867706752aa62e585bd15510cee8968749030232ec5668c5f0b7a341c44f8825203a33641ff857302720df40a08ae885d70a5c0b48677077a0bac59189ad16910bae3a48297077a30340c0912d01160adc69f87b91ba60cec1758fbd0292405219dc749052e0ef46068181225a022c15b89dd067513de257874b03020a5c89688ed1bfa25443129413263600dc8f08085062a13dc02f82b49f3f11dc2904f9d828600da7c9c2b91cba0c8c1ff8421253640fa71ec40d1c793e461b283ad024e4a227b7c7490ad21c8c3939389075a125c0ac859e9ba71d246e9460b8762182a6e9c313062a415a606c36927c12d861ff834487f704cc8e6434586ca27e409383ac835f0a649c4413f8e92418c1fd835d0302478c6e983b1214e0a5c09f83a50752253494e4169835e3d8c0b48c0d19560d941a289f919d20ffc10a43458396330a0d7c169181a06bc2de85c716c232ac1a28c80835f37940b48c0d18a606bc55f8f6f19d121460c088509edf408c44f8825203a330c112c3ff036906be14b8181077a3dbc65581af1fde404c11291c90bc215446814f6f877a0a5c4d68ce882d330345aa8168882b10540bd4905890624124d6c749042a22c435d83ff20ad24162b98bad0b164cf4469c141006d0ee69e190f486770a5c3a483f7044e0ee404587b9056e0cfc19d87230c5243d482e814503cd0cee1dc808b0f720cec14b88d3120906be14b8749030205c44d68145010606ba7b1c74f1ec3446c45a442795d2162a1bed027113a1e3c398912d052e060410c909b06460ad403a8085033a27a40ac92fa82d330340b4840d036a19c46f28cbe82d305a46068671077a0df47b18c5086fb303433e8169077a2d841be874f0eee109a5b0c74f03023abc2e585bd154a21467b088ec884f19f4606874f084e3bec54b872d0432426c1958fad16c1109e60684270d172f4c561861107fe06d466346118432436c21181331046226481391b7195d109e14b8c0d07e20d94811889710e6109c1ff81b513f20f8497d8127057a23b46fe86110c4a1aec3458cc0884f109c10c885086fb) (ReplayFast.packedGroup 6 0x5a437683850e5e19d43a8889d113e1e3c42d88250efe086480e90bf0806101458f890d0bce22c482080070d9a1eb23bfc77f15491dbe0b586750c16446c588461182d619d4305856502d206046168b030b7215947b28e1a8b731d2c2dc93de8adb0d0c21d406382d619d4305856500c606041de876f06ca18443fd81490ada16f4806902f0b1a319438f85752686122c0458f93051e28522b6c7fb00c615941b28611077a182c41d41bb8bce1cbc1c28d07042a22c444a904107fe100c20286cd0c8e3ff40da81bb0b4227d42b6906a90773c242f793431e9d1fee031856506ca18443b7816b0c160e149428183163e1dfe2f3872f1a0e085445888952082100c20286cd0c8e3ff40dd85a10ada2434835476f82d619d4305856502d21dbc61646c389ea0f5a0b5c60b0aca018c36185cb0b7a171c55d8ca702d631f2361c60b00c633843bf8ca70d8608523bfc60b00c60d9467085650c222aec2b2806318a2408c44f8825203a1b0e1ff8cbf036a2cd2308c16b0c21182e031866d0efe182c88d8b430d86333a2dcc57107e2327c3af91b7228e02040a0847903d6285457481a7245a48bc2dc477f8efe182c33d866d00c620ec3fd8840909b11e450a48418e5a237c4208219212e22743c7885b217e446c42888c70e2221340ef48c78bc6179c7308c9c90a3086484b889d0f1e42fc42d872d11be2c842f38215116221360038403080a1bcc84d4841a2362a9c10a83ff14c606d4558483b8c1619b42b28063223630f4336856500c6085458283ff036a311a3fdc5cb0b7a446c553477f82d2182c3b7c55f0def120c8cd465586860b2492e460b80c619b433d8565185e32343058a990b9608648118b13113e0d941f8882518e645f4426460b80c619b433d83650c1616f463386118e9644f48d0914d247d182e031866d0cf6182c633821507fe2c4c0da8c728c170d941de80630cda19ec8d583ff0e22178c8ff8c728b73076417b456582d215461f5840d0ded07162bc81c48a931dd4222870689eb0334a4244ad8ae61ca2214c763280d105604080368773256461143af858a0bc21d2c7631bb10dbe02a82f886bb105c20c80e485d7121c05b934a85bf02044e2422382aa3e720b2c1650b0e161423e8d3682cb15d44ac8d37092216320a5c5f70416177a09fcd370b0d020e39186550b710206881858680c71d240b48181052e018c4a68081076e0d341d782df05661ee402889e90752105487a408182d20a5c3a4893d01060204305813f02ca1aec0ce81df0bc6052a0b2c16900c6020c3058081027e1d2414b893d2392198c0a581650339052e2ab8bbf0cf62e9a09fc0630106182c0408cdf287d02061b7816900c6337c14b8749030215c40408ba32392198c09f84b30b560eb41088d1b0e1216141a2851f0d62158c72789b1108102060318081010605a466f82970d76052c11185e3259622ac40382eb17be0d4c95d42eb8db215c414b894d03020d748178bad13d220ec63a86512825052e2e583b881030dbc040808305d61d2414b806302d2020c0a591c90cc605945d1893d224a1c8c9f5414b810605a435d81df0bc6052c892408182d2018c1b78749052e02048e48663074a04fc0b2c5e30b5605921d2c063052e020433184b3239205a466f808306de1d241dc8219027e16ac1d683ff0422436c9e385f4827f0a5c33184b317461c8c4a68749030216cc4b581751a3620c409f91bb02a22ba470082b4868b1c247db82b4810305a40318297129a1d240c086bb0db21b6c1a28f1f07fe0e9497d817502ee039468d8415010231d220ac7230b4e4e221d2c0630e5a0a5c4a681810e4e0d4c4f48eb920790d160b486d90106018c66f8297030215c41a283650ca22f7c1d292fb02ea0d7452343a5877208641ff90db0266522c87b435d830217b49e18a351a3651721a2c06302d2088e1b285710db61b6414b894d0e92060432892fd1f4a291c0728d1b0103020409f84270569052e14b8749127a155a09fc05f28b9020e0b48063052e06042578dfd027e178436d808302960394044856509f1052e2f68bde810737f436d88ed0e460a5c09f84af03024bf47d28a4701ca346c0428565056a017c27a406382d2020c031413f8db212b43314139a28606da041c2970e9206041db834d05be3fec3dc8051010604e41d2921b0ede09f209cc3b7069a1ee47fd8051052e1d240c08c0d06ba088c0438831082625b4072408380a20edc14b8749225a022c1d783a504f9018e14b80630106052ca0d81390c16506c20a82928273067409f81388297020c0318297077a052c0ce89ad05272e9433d8bb6833b2ecc33d8bd28107018c0418293033a0d143058ae0868b04fca158dd3068a1aec6ba419d8852020e03180830c162bba09cc3b11d8d020e8968749030204fc6a18bc90ae604e453b872880c70a5c041819d00c6506c1758415187619ec6144063833a020c0b48749052e24f4031854918762a2461f85cb212e225c57f88731ba61aec0ef88e30bc642549fc454980c610a614b85bd0829018e0ce80830e9e05a43a48297127a31745488c4318ae018c44b88730a922c2a0cec083033a506c2a886110e5a1dfc33d842916191dfe811889f104a1cb41b78297154a407421483ff19360d949b992fb205e3ac451a4611a8360a5c20ad023112a3ff47cd872d042a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40b2534d48d157d298e1b1815e948f0b1412b49c5938a25622dec2790106018c2de8677233a298a2dec5bd0906291a531cae515ea446c8e68133250a4b3a2ded11b0b79297660085c5150116f62de8b22948f2cbc57c8aeb140f471409992ce9407060438f895112b127465618a8108022a324e2c2c51c8925b62a386e692d746dc3a648a1841222824afc6630cc23bdc488494780b61632444c4e3111112be2578a46927336343d881c30fb60392487c1cf11ba17743938ec491bb073c2ef48899d8a220a3d6c66d15491dbe391943716e91b66358855f2236120c63185291b864f8a333c1d1111115261b69250863b0d3415d82b90cce0c7c18e85488d17403c313c747095e15c487d91b68af7054c7ae4565816a4b62213c57b17390fe6108820d0b6109e604182778abe120c63190370d15020e13c80830e9e22d4139827684f309dc04183f9034e09dc13c86d904ee020c31383f980c60e861fc86b3136609ac1a18f8d05f20ad415983c7250109e6358848f236a518c0a1842684ef09dc13c80630e9e46740024279810609e413b8bab0cda2ea49d3827904ee2b7a13cc08304f215943a783fd068622fc03181810172272492e8e3104c63e340658a15006611f41d092c307aa158c4304565834e09e62b2827904ee1b660418b110cda2c4a2b2c5650db219b413b8b108db3018c0418277190e15945b18bf71dea31f213bc0830cf619d413b87ad17964e9c33a8ae68cb3123c3b74277810619d433e82770cf6467466e4277810609dc31386750cf6018c9d38c150e66171c3a88897100e19d433d8063182a0d0c9b689c88c4f069c13b42798d66123c93542778aca020c33d819d8cea2cd20b3c26f1391020e041862700c6059c3a7827906be09dc00286b307f2060449c8343136609ac17c82c524be4a044ac8831056a1ca432c90c50e11020e0b380630e9e189c0ce88dd116e00141a193d10d660ff40c080b9139238c41318a1508fa1b6429486fb010522de0c088b691bb0674313816700c61d3c0c088bf000a22de35b8269273e1b2e7a38a14833b189c6a0862702ce018c3a7800515e222fc57e8b11121e1ccc3a8819d112e0d549ae92cf0c6604cc46e888c833b059c031874f000a1bb431382d302b6252c4a386cb0339189e0b380630e9e189c9f380048c4f059c0d3862723da22dc0b381a715fa243e4878b1a916f018c578462782ce018c0d391ed0c4e2bf49e48b1a8c4f069c578429380b216320b3d3e702ce19f433d8063182e0a4c3138c53116e2afc10c895f179e0054810495f8b8e354459c48b78b8e3e5444f8825112e201c49c8bcf26f6401c12c81331c8e2ce2313c1670cfa19ec1fa82d316722df405c842d198506a60d485868527059c33d867d034e2ce20b3c96b1a8225ac0b3826b12d6059c1fc86b303020d7c4aa8277029e171c1a189b305f20b149408959056a194c32e87090a3e4bb20b3c96d0cf625ac03186270b8e3de43a888951f36059c12c829325a604cc131818104da3aca149c06317262e7c0ce936305251b6623e94a312be45720b3c96b00c625b431383ef06861acc3a782f105f20b0416289c5116e1b640b392d108fa1484909895f8bde00a20b3c1811a6e02dc4ac89d3006e059c32980e5010e0ad245bc34307de1acc17882c505f21c2445b8575218922de0c08d37016e147c6ff462792d625b40c089d104c6020c45b89a70c4e12c44a684e7099e0a7c1508d66916f25ac136826307de0d0c35980630e9e0f5445b84b1129a0a8496888c7a14235ac2698f3e916f15c43a383ef0302274c329865110c203345b58c61116e42244af46278302269c258894d053e0a847a084d31ad9020e3a389d104da098c1f7834300c61d3c0c086270e1234fc4e98abd134e0f5446387470302158c0ef886102e63b1404149d187de0d0c35980630e9e060417882f9058a26b44e2c3d525020aea4d6c571169a269e69b91b692db22fc4b5d3e712d5059e0e6816692d7069c8f685c70cf6018c57a8b0327922cf2365c4011e4a1c443658f95113e2094792853f23161b240f88d88921f17ec7aa490593ba2552463c0cf052a2182458c8310cc112ce36c84b30cc5216e10785f090831884420485181a20d42420c47f2401015e02b805b03cd1cee30e873b08b24fc241dc03716ea424a3fdc57d0b711846240861084e709cc8b947ad8f5a19c4a1247ad975e19d45eb4063a33a018a3bfc48f1b3d1bae35a86ea8edf1ad48da90a90282109a366c5770d991cbe71590670de712042c2460b8e9606043548dcb1b3e182c4808365140d1b3613a8267006d04fe4ac813e8d173fb427846118c3a12541dc44279e8e060431d87230e3a109a305c61f2075100e244840282db05b420c82888b731d2ca0544039e8e060420145658d5e123c8d7444d889a0604a388e031a5e2742202d44f0bed100e8da863b0c4634da0efc5630aba03920ddc34d121d05ae06880e1046505a668d82b480c7182c2b2806318ae05a456185cb167a2d5434541698c16018c59e8f09198d018e0b5872f0cea182c0b4818100c6184436685b911c21cbc33a8751113a227c3c7885b104a06ec10c901d213642fc1ff8403080a06d49a189f5000e1bcc0ef41bb83762a922dcc74f0b1e16e46f68eaf0ea2227c412901d044a31c2366c61100c605ac305876f11c2) (ReplayFast.packedGroup 6 0x1462457c083184e32f46738b7f183233ac62a88af265133a68c68c7c8a33074c1bc815f07da0d7c14a821b12aa050c0aa94ab106212b428c88b0852b0a5418b8c7486f30de4672d1cd03a531d61f0841b04130f8410483e686f30cc41e4815f06f231d266ec4790445332649990f30d3932f662a8c19080233aa65bc0e319264e92630c2910569309e6308ce6984330840ae8cb686c732f41b18ace8a3350a463e436382ba309a0e9c3310792074c45a42578b0e46dc38f8cc883a7057c19883c9078e095c156877707da0d7c4aa804f011a03344418bbb024203340e9876506c613d451a85192319095e2518256920b086c111890484af0d7c1f6821b06620f240af87770eca0f0ca1c907712aa497c0aa8edd106233742c1847d0a32088c148825705960ad4643835118fa13d42ec4cdd8662086c1e1895502aa0d7c1f6925f1dba057c66e82910b0a28d438f8c7d01c250a47124cdf80a602320d8c15503611a46316869099bb055452646c3a66a1b0a66ac52919974d5c293469183d61a4404e8b369983072c2bf85110bbd129e25385b09927038c9a24c5d819e03443744691893207ac34b869101aa3172647c31506a1131690184c51ed6132c7b344a588c212946cc427984f233c20d8c95903612c1e0418b30957f2afc5834331a8a6086c1988fd6957f19f433d8abe866309941388331044521460718850990f037c066835098fb074c4414c758eee41da630cceb0d7e339213cc2790ce219dc6704bdf97be36f262bc62b18ad30362f78c0c872b0e546c54c5d8c562cdc7ea86e898af142c89c4c4383b6149a61fd2770bb511ae285846a981b328c7a74c0188823d6a5efcbd50cd62f5e9a18cc697ab377c6674bc38a16444a5dec6ab247a07aa5c4d23f096e2e242d944df89be139c26d84e11afd2e66976919525cd2e4e31287f0971303841794b2783664a0226fcb2709ae137c6c743838e4e15d4111838296fb4dd42068b73824e0a22585c6ab0a4d13362668d48960f2b2c33c8ac081b32c2c06c4aff960e2bfa585d41b16152d56777818f1c69131e70a84c696932d24324864b1e892d2677486471de5133677484cd1dd92cfe68f869e966f1a7c350809f03d52c9e7b584e51b010b6675f8dc105b23b7a591c54324392c1e6918b0694ab153c52a4b1f92da198a585c5c90b762aaa263c4c71e752c1e9828c96898f35b42638f4095ff34046494af99a3647423b7cb7513d249c2372c6e5091e1dba577d1f31062308a573c25905c10bde04e809905ed0eae359809d01320eac17a4ac982920fbc7618ac91a6d2b8606480d506a12b261b582c507ce246c76643af806a0d0c69f86b307de0eba544cfcf00512a060a8814116e929a69618a251a89298e4f289fe94c309ac9894a5d828234fa462c3011189171622785c4948f157c6bd4a3999fe0fa2504c4012001281e9bd88bd200d27c60be817f025248c245ec25922b5229610c8b06913b12e42318584909f40dca56461981c61862002c74f000900961fe80248fd70fd466a478f81e23f9239fc3ef11491cc60868eca8e2b024c6d5456b8e6e360a08ec11d0ad51bae0648b728c670f4c0d94449a82e2822182c3050891189e0298d2685cf0264173461b8e7e213a30cc0d70fd5179601e8d5a8b8b13347864437832a10da233d24708cd16f6108900a8b3f1c545ea459d917a31822bdd41f147112c6581821914c10fce1f783f2893f008405b805d2695109e5a6822287e7246c9d941b1836216121e1c26504e20dec7594363a47615e463a415f87e60f0c10d815f0b0a02042c3814308fa298a10bc72723b2085a1b0c0330962109a10bc36104460ecc1b1415f87860fcc39385770aea057a0d8c48b08f2088c7594199991e33d20a7c291148d04d67c191c681071bac09a8083029e18ca09ac0630106085c33b81350ce230540cc81b10b7a2e4c3458c010e6230242b984830b1604cc81e83531ae506c60418217026a0604241857b0cee018c57a41998c4e297209ac083026a18cc09a8083029f053c8e641358dd6085c33b80830b8a2a244708483026a29d496781b1155d04d604182170cee19c437585c51512120c39988e10ea222743c788951ffa3e6c25f8a0702ba04d409992cf0332056c2ff940517a504d60ae87330b1647142b48bbf198227d44f8859d1e52167c9ae92cf0bca186c30c849f009204d43db4a07976e281c64d45c58106446c041818115c21bac10b867714c22c7c2e282170cee1bac58f8f95112a3e6c59b8b3d0ef71afc79046eb8dd6020a2d0c75f0ec20bc210bc083042e1684319d4930b791686801821684f333a43368cee842f09e404180631502085c2418c0f034e35341f88e610396279405c92c31d8a078c21685610469085e564827901062b9c10b80630c4e46dc5c48a690266172c96742178106120c399827915521d4444e878f112a3ff4407889710e6201c5738ac9042e4b3c9ae902b02663ca48e286331985085e13c8aa90e66020c25f815b14f22f3c5de866d0c2a05745e291c5026606640cd82170bfe16842ce871920020e441858f690ef614d43444ae78302020c5408ae182a6353ca504ac98cb22a02556ca3d22ea2872540c27915022c1c13c806315f229942e5821923162d22548c83109592a2688d80829503060404185bd07863f5c132827112b2)) (q (ReplayFast.packedGroup 6 0x380ca38855d0ac61b5c50d82c90609101633b86310cf6020c8f68005080a2cba45cc6bb030d0c2e28684310e7e1c8c18548af859245e492991ef1435101628686ab0ae6446c241918d2362082c20240dd8eea037236fc2c9030e1b7c63a48898bce2c723a6c36b0e9921fe7cd880f0ad521f68bc9035087520d63128c22902b189447647fb8d4e3d623e7d49f11d11d3631690ce875f00b41d7414f8c52053a37ec0330ff51b6e1fe891685070e2414146d98aea2d3234bc8151bf119a65d1895e82634ac4098465380ea470208ec06702390bae01082ea8c4f0c5473f443980ea43d2216c3f10859053e1b5814e879b107471c40cb813a032a038c05500e10dfe927837e861722e421c83cc85070c2c14144b388f2189a173c10105cd125615e8eaa88cb1ab4164917b12361ea459f410788ca1d24a33861d052e51b49fd81070e76125481d84b30192323c5c24611a48e15cc51a8bad0c21041e1de94671eea0a5c9fd82b7020e323a2dcd159094d152614790ce8a331c8c540858a84cb1d2c13244b78ae212042dc84b3892a12043b744ad8b0e020499c44ab86ca0fac206895b09561c7493844ab86ca0fac20691dd062e0992253d1b71aca15c46ed85b902ad1236167859e88c31184807943c88f7123423d8a3089470b3c50a4465891251b2230c5c72875109e286843087e71d1c55e43c98a1a3b046cc8c5d0a8e0f5a1e3cdcb01050f0e22f83628763278429443a196ea36ea1c1c1df08510e068e6923d12b10dee312866886f3141c07243639fa645421afc7230d390d166cf80828663077c384429589362a7a13bcbd912b909ce064808c84e300dc687811f0b6509ae01f883484cb2dcc1f142238daa1a7a0d8c1b10cbd074e01b85111a2d01d610d807504e209944ac84270b0d01d603a8fd6839b154c6cc41b18e46505a03ac3b100e905a619193d482ab1b4c0a1c62526cd02ee10c8b0880eb02ec0e9826b12aa086c111807506be06c419883c902aa446c0a18c6282ab02ec0d88075074102ee25180ba82871d3493c40bb80ea057c05d814306be0fb460580e1196e15342a9803119d1050e05d835f07da086c0d88331078e0f240af86d718ea0b3c34b814302aa05a406c8571169a088c8db415582be0cc41e481b101761b5c1f6835f18ea1a9c34c82cf00ea3e343b286fd0df6055429083d704e211f45b5859f1661050e0af83ed06be31d4167807504360cc41e4814312aa09c44ac896b0e5105a60af81b10d4e0fb403a94410ea222547cd88970fea02ec1af86d718ea1a641678f8d057a1aec3b286fd0df60554290852507ae0964138847d01422dac2cf8b0116660b849948ad082ab0ad43f18524817706c405d80750db1050e03a815f06620f1c1f6835f0f9e0f240a184a681770cc41e4815f01760f1c1f6835f0f9e05541bd8265256224142a48b0682ab0cc41e4815f017606c40e6807506be0fb410d83c702d209cc15a833d069e31d412a80350062007c3e7827702aa12b4380874d0d620f5c44485b084ef020c3e78c7d01c23b1428984b70b620e02139cf8d16fd05a68af8cb7068a05a20e6c2ad1fce1ffc4aa40bb83621a9c0af8331078e0fb41af87cf043602ec1bd826504e20aa43848dff12b2145434e86a10c5607ac1668131039a077a05dc0bb03610556499918d247e11948f240bb8d4e25541f6821b24be055459b81eb059e1a74285822280eb06c403a8a6100ea02ec0d3407580ea06c405d827683371ac42af8d9a80eb06c41af821b06620f1c139807504d60d0c3598e2f12aa4a0402a82b5138a194a03ac15f06be02ec1f68295036209cc36d8c751fee0cc41e391770fe2255409994670d76020c3e783c901b20d8c37e82b50d6201d494087ff0a4a13f41bc8b0914ce066c9948afa86f312c457a821f18a909ce05d808303620cc41f6821b079209cc13583430d6626cc17c87090582145c0ef890f16610d1606f82d1041109ce0af835f01760fb414a821b06620de41e18331078e0f2413981b10cc6057c05d808306be0fb410d895524be05541c0918d146a3b142a78d1b06890e0606c82310f9e31f42f78ca3019a3c147c08f891d763b6c733808d061a025c29c887d1b210de6198815f03620d7c05d83ed052a0f1c3e7835f07da086c3a384b3129a2e8c7e487230c523b149158d1b0bea07444ee803712aa013c15a42738cc602ec0af83ed06be3fb499384610c5222249b48904817706c410d83311e0e1b4c70282cf04e63adc1bc895501760cc40d886d304e621fc1bcc2a9095502ee0aa8cdd01760e02139c33103621b4c6c28625264e3c1c167829f12aa0fb410d925f02aa0e0c512858483a70b141f941b184e6057c19883c903a614641bc88af07e60b141358955043606c21f9c26b06be057c1f9833721b122be04188af034e2d1a457c8af0106128c3358b409337178c35d899a8287057c19883c707da0d7c3e7821b028625548e2854908f227720a1c5731aba0d7c1f6821b06620f240af837b028607ac394874d228e337486782cf16ff0a3463a44a786be0fb410d814302aa31f40f58ec504120b3c4ac82230e52129c3a647cf9c12220c10683e28a331464135835f0f9e255410d81b103a51f3e314814e86c708c468583631c511466198851906f633920cdc8ab115a21cc3e788e31842066a28cc379034e) (ReplayFast.packedGroup 6 0x3aa411887550b1a438c3af876103ca070c11a910f019e0434122871f0eaa1d7c2ba85710e4647349b78b7f27e20a644cd42458dce069c5ee824505f1303600d802d1dfa4ddc3b190e3070109ce00d827298170fbc164912897c3274c1f4412d8e523f4c09688c2841b083400c4bd980c617e24a3d3a716ee017c4a34b9989be45245cc4b7d8ee2327a5bbc24700ea09f2213c47d092228521e4c6ab084e0f225b4d1a90e4a10c2474c3ef0c3e481c16492ab18ae15ec4e9832111d12c9612e912e8b5316942d68fd28b4716a42d18fd29613403438f875a9243209c3e1453ba0ca416c2cc853b12420bb2374cea918ba4bcc37449559ca63d5a454c1e7184e079225cd34725110a56754931081b3018c06c41bd8402302a06cc4b901b20a541b281bc852b3f1458440d989720734454895501b20a546068b851b2d255625c874512aa1d145b48b7f1bb6055c4f48be0915322a4584c0d9161122a65ec85868973018c454429581b20a546ed84b91e812c268178c0c915322a49c681cd01b2303414b828f01b232dc7a08b7f05290f367108c82852b03641188e9f16122c9410c8295079928ee35c8e2e91530a5c2fe88b48f731d846e481e503fe37521a6c5470dd1073636681cc82cf0cfc0b341cd99ca07341db87b9054a0d323dcc7b9076e2df23dccce5039a10341478085109a0edc2218dd726e912ae0428eb3051e111e5c28586839b33941db81cd0e920a5c3dc8955067e0adc5bb827c839b33940e683b7069b2e1481641cd99ce22a41478ce5076e4dd420683eb1292049c38e8a3b076e0cfc255840d26ea0d348378e3d0ebe073407081cf088e36620e6c34d14a23b3428781cc99cf33941db840d07d6252438f94a0970b1c7c5c24a3b82a22132454c40d076e110c6748ce5076e110c51d88a903aa4dd2454cfe11152257251dc3b719ce28ea674c1ff26e9339e1db8443040205ec095870d294133968148de50aa222d2444c8891665337619087068beb152c2fa4cbd8e464aac4ac4c2783fe443a379c74b184d04fe09f89590de529361b48a4c996f47946e184b908c61762308c6af12024e844208036896f28d430884b688cb1424232472f8c3a1cba366c6d922e61b348bf4c8f8c3e3b0263ecb9f043229d24a4c36512920f8a540c1df202111962bf9213266a17620dec749150102ce0de9060815b0d948bc91a9082e02cc2328341015902ce31581c703d634fc0598e48984f0da49fe4c2383ae0bd20e6c1cd23190b1e1b382c698430544972858a9817049c61f446b8d5612942354bd98e8a2e16391872711fd2e0e99e8a1496ff1b6450a849102a216325bbc2970e920074042848b25820adc39393be96e70da408f8abc96d300740408727258105161fb8227028924f63a4829712792cde5b4825d17651f2e7e887cb0a4d2c1e62e8c8e875f0ebc01b42c784c60b1a57dd1a31d8235648d884f5041637aa57bc573187d2b46806816504c60b145c145cb8d56468c28681cc88c3172c2304abd852e4e62554c05b04f92a069cc811f258129861b38ee28a930d942a442238d4e088a52ec7010a4921a6a228868949b15f489a4a2d813a026417a4027858a009a285cc5708fa142c1748526938b103472e42ef813a0bba030c0b304da0214245815100c125560188367051e4b02426c84d149920668169185239917e64aa89c50ac6157c0aa82c301061d3c03a81810cf619b41f8843518e6189478386d31b0a17e43d487db059e1b8c28b83d50386078c0f28203117628c440c8f0305771c0c15d49dd87e21aac9b789b308cd2766355850b1f3d17e63128f070da636142fc87db0a0e28b22fcc3f10bf127160aa82c3010626cc355936f12aa4ebc4cd49b38d5611f4285852093370fc401189d3094631d24b5c0b525b907360e6869c92bf142c01b495585861d3c3bb80830d56460c0aa45f9828a04ec48242c380ea0b0a254c50b08ee18aca3f43058ac2410a161c0830cf606040aa863109520c1400280b90d560cfc975925d0586120ca2c86db0a162972254c4a90eea17e40aa44a9895219ec33b8631000a255488d8aa892ab19ec31880050cee40dc5e28b772726303a254c15513b2055433d86312926001209dc1c702760782252c4a909490eee0a883ba929b256419c448d8112123248bc1092085241637191f9059e00da3d4c7a906f105160a283ba91b30fdc3928ec30c5a18ac6848a311f4218b431587250d563e14684869b0a4d1236057834b0ac204421bcc6ab23f21a743ed837888cf236451843479c1205e41b689f8820715cc92391ed206e468c8d8834703a23f04081846682ab01d40aa848d0cee2cba246c67b0c62055481b8004880b0fbc16482e7120a1b7a0aac083091a1b4c3128e051d82245c2af81550e120c8c2028af3129a2ccc9d6825d15ad2536a18929f179110162028083091a1b4c3128ec11601245e04186251d824cc2246c66d030210140418917129a123457b93cd199d12362af86ab0a1a0c2c9128ff30a4a0f5c24380cf16d604044e98429091a31d24a6c66d0cf62c4a48bc66d1609241662b890486934ac42b983b3069124161b68d3e85cf0fbc164843b1c92315c04c80b713a615ec64982e690fb392443e80b713a523b6994899b20d923a61648c7491a3234446548d9859e15ea1a3c57311b23fca182c775068e))) (q (q (ReplayFast.packedGroup 6 0x18c5a5837b1d4635c401f80f10f0a01ec3ce884b07220ca43414391967619ac5af437b8a7e1d9c74c8d6303e21e1401f80f100f61e74425837b0f5e2884524866b11bd0dee36286cf0d010de61c28f331ea63b5475081ef061e102440b87990fce3dc477882a51b9635bc0318785007e166a0dec26526ea0d941cf83b700ea4774166840d037909961b2839f23ba1a6c03a840d04ca23c493881cc84cb4dd40e18365073e47742a8840b0d360d2c1bc405786ea4774167856f26ea0fac13281c711860dec22080571b3e2dda1bdd1dd059e4dd4132869b0d2a0edc1b2839f1bca01d4166840d11e2110c0e687bf12d60e52132d37506ca0e7c1db807523ba0b342068265037b110c0de91bf039a08ac283888e837b477434d8365059a4dd498a926f0bae143c0de822b111d09961db8365073e4dd4206829d02db0994144816d262a143c5284375a3ba1a54939432d84520392132c40d07d60d9413289c4864f05444ac4245842226c206dc0db192a018c00280830d523d1c6e58d9f00be2c5c4e682671429085e45b81a6828f124c6889456826b187c95583ef06160b248bd8431178615ec4e99491235222bc48d86df1f2e20d206dcb17048a051c54e81351866086406d8c81139a0c9c12c825d16ca241c1628b7e828f2c5c0a3878d1865051e64b832d06f6005c84688b3104a22ac403837517f22c5c06d8c81028e2ebc9be8e6316c9051e58b89cd028e085c1e5437ba01e2c5a1bacb1706ea403c00b4375962e418c5d78c97065a036c64089cd211a22ac43189fb27fe2b442368c89164a2d92193cc97065a108c404881f0e263e6c846876d002e178c193432d992e17f45fc8401186604d63b98bbb162d036e2fe8bf9026a0cb47e2832301b630cc03a8baf06ea178c64b85e7002e31dc3a185790b5e24cc2ec4375992e10041aa813505ba2e5c13f825905650cb65fc80db00ea2ebc1aa8c970e7218c46198401275a4fd4210882310261fb47f840db8ee62c5c06d8fa8864f485463b42dd8e720e347c1901e853f0d5420091de826b0efc09a83d3153904d614f8017030604d42b88743228e161c2408b8921f50a7e09a8c9717f201d45d783d3153a05741e78c332372229c3c882591166372c57f9328826b1a945fc813521aa01d45d78bf904b24dec402880f06aa325c00b83d310ae2a745048c32826b1d0403a8baf192e1d7c3b992e1186609647098b97114e1aec2f185e702b204d48388c7681b7036c35481a6848b01d45d74017864e0a7c614801718ca226c5868245053e30a43b9801727da3192122cc6b18da09143388c66853f31bc1228c67053e1b1c63480170efe319214fc2451102005c632829f1c262fc416e8c6b00c631b419683ff27ea0cac5ae832f077e09bc212432d853e384c5f8806318da1d141b2801718ca0cb430f93bb137a372c6cf93f304ea099c22f812b006d0cb614f8e1317e20b740318c6d0e8a005c6328245093222141df876112b609bc76b42dd853e384c5f882dd053e384c48e42dd80c631b214fc259002e45cc6324299879e113200bc29f18d209146338c6f0d8e005c5ae825d010631b41968bf11c26475c6144017853e005c614808318da0f3c1228c670cd611346354017853e31a41228c6718de1b1c4408613137626dc14c8bf108020d547099329277a096c12f88ab100e2234803811908aa005a14cc24518ce0b74122829918cd0cb61228c67010631b414cd38d05310a7e1228c67053e0b763368c6c853f31bc14f8c2905ba1a9c9c6877117e210041968b5d04ba384c0b49104865b15b47af839a85bb091414c8c66853f091463380dd053319ac6354245853e091442b8c28848b0a7c1228e7717e1091614c8c6b048a31bc63281350d7619144dd89b705ba0c9e03a8ba485bb4ca44598825115a204c45588070802384c1aa900723721084211825b04be3fc484781ed288e045419387c50f921df214fc245053231ac632867718d90a6609a86d305320a7c9118b0c853f09146378c65026a1aec5ae8075174a097414f8bf11c2630a4161885718d90a7e0318e7718d909163978d4116ba3ddc635824518da215c6148bf10c3a46b41958075174a09649d68c6e848b2fc409a86bb1d2a01d43528ba504b24d749bd88051f3631bc2fd8768826b04d414f8c6b1b0a3f441228ba10a2a181a122c24518da31942fc829f18d624f409a429f848a31b414f867718c90a7e9fd8075174a2fc41aa829f112e201c1b882590d490a7e09a82410c4a0914636837500ea2e945ae906917e231bc16783551d2a0af481183c71b3e4c9c12c829f0542230c13f83710226202c40287f9101e0b741c68391065a1bc4203807f1ae10dd609a86ad1a821bb41228c6d026a00143a4829706f5091609a824518ca31bc3a0862500ea2e9442b93090cc230a47e8829722c236145f886ad18d60dd45ae4135826a0a660418c6c826b31a403a8ba50c8a215c6148c6f0532319430a90e318d61afc2ba825f1cee2fc41aa8739080251d409a8b6f11564bdc4038873111a1f9480388e308aa04648d2457598de215c6148075174a384c2fe8bf0853331bc42b8c290e8231a403a8ba50c3a35049fd866116ba2fc413f835508023fc409a881118d6201c9bd825904ba519c63241358e7204d41c64245a5664c3a086d3ff181a15dc39387230e3e) (ReplayFast.packedGroup 6 0x14c0ca8d48825b06040068ee9099645a47758a2500a635241c98b49062a1534863407f80fe3522094cd490076163c2aa845b08b23bac77484cd22d104060288ee70002029c7408183001a060423e807380ba1bcc3a58201006e0de41898433045a01cc2c1922f224d03162c786e108b23bac8b48ee88187027c30340019dc2060c00680c3057221840628e3500a23b9c77784eb1dd2165429786f51b82000407340c59b82060c0538e8100a23b9c03a82b9001a21841598181018a382c02184eb1dd214bc77086f50186039e07789410149031627580530e1a3fac2c18df30b5212ca061c183001a12fc430405189ae37040288d491402039c3cb40519b82030c02880c48187030c6e082ab018b3afc31a8047018a1e948b240ff8a6614c47798a331de1031641684748187370423680ef1dc20acc37a80c31cda03142ac884501cf1e8c8b240c58aaa14cc297852d0a623bcc7748eeb1de227ac349852881871bd40c080ef014e3a0400680c313421eec2ac8eeb1de614ac2988d031de23b9468a831b057e3b7a061c04701de211c422882d0f46028c16982d71dbe2ddc3188474814f039c0538e0b03263bba053c18308823524006804f011a120c08f8183228e083482a817c80ff0654777400d88863bb42b2800d0bf63a0200cc5950f1d003603f80190e4a1c8406681051a9200340618ee70192034406789b51dc203344c38dc1020a35242498ea50f2e1e8c00c87210e4e032405390cd05a63afc02f84390902274a061c0d1019e03344c38dc1020a35242218eed210a03340828d4900fe00643928721001b060c0068b5480ff110c776858f00fe3b9c06185af1a9250b43ca905b20ca209c1438ee90b563bbc71a812d03e63b94736942f1c1618347408e590baa1f0c77540c38186041474080c51dd216ac073ceef031a38d2062c07f1dce03f46e0804708863bb42c7828710661e8c2ba40c38b1e01fc77384431dda35240618ee900821712061c5ab16a901fe2c784431dda03fc06280c30a5e3ba42d58eef1c6a01fc22c80190192014c4e9407f80321c9439087270926110c77680e701a2033406780c91a92175c7408987136a3704770803b0dea01fc199811b05ae39b49648ede81ff3bbc07f801902523524080819716aa0654740839d0fd2382a094c0190e421c9c0648053025216d422c89d2825303f46e080530b1e006439087270926110c77680c9073a04a42d58b9d1dd20684705804322d23bac22d89d2820303fc2218eed1a9204042cd412d8b1e04b400c41018b1e006424980d1019a033c4c38dc11d4a1e5483281011c6a04b60f983db1cd9040600c839d025244ec1158b6a81ff163c00c87250e421c9c24984431dda034406780c91dca03fc6e085fb1d0204144da8d491dc20c0408081f503f239b471a85ab1dd212a4752879520b6165c775812d04d512a60c183651c1104066a4803b0122124c07387ae80ef01dc77640ff88863bb407f8e8100ef18347774019803204046e040198b5e3524777856f08863bb406684a91dce16940c18b55032a01dc7058ee90b5600622d2c4a91dce0324068856f019e17ec74089b51dc216bc6a48eef0926110c7768ea5014e1e543cf82d305b60b5c41388491d7e3b7c45191771de61a1434c8a431dd512a606480d10ade033c2fd8e81136a3b842d78d491dde124c2218eed0b4a3a94053879f05a60b6c16b88491d7e3b7c45191771de61a64254852d1dd5169606480d10ade033c2fd8e81136a16bc6a48eef08863bb4066818316aa06547058019023e16b42d585a508be181e574826b1dd117ee77785d78886183477645af9dde110c77681050b371834740457581fa370407380a484d73b8475f826b213243322b7c4431dda159677886011ddd12a624984431dda039c68c8e648203040407e82b884d735241358ebe8927110c776844d89c23bba222c4e71ddd110e084810f057111060cb8eee88631cf420086c127e90dd60e582c906e910966ce9053006d10260e485812361101e21a81a687d7083c99a43cb8c4a18ba1d1c6bf1392497412c82bd1e462dbc7c7887486ff4da46ab861f1ab20b3c249837e873f09641e3439584b20e4619593ac8707346c1c1437b914a29921bcc9e9074504d6654813484d309a465e917e869b0d345a0437591ca3bfa1a6c34d086a33321a6c1a707e228dc05c8ccd039615cc4f294a307ce0b145c1434ba7d23d8219dc2c105e90ca635c89e10aca29a213cc9e11a89074e0e881d284cb126418f8f8d167d093e4aa8f7c844f0a341278c74837b1acc494416d803e3dea0a2c497028a0a945a441458c8e35c203dcb752401015e0d3803f807e0d941cf8de50aa201d48ee82cd059e4dd4206902900ae070c355807b039a089c0a288d914621a74420834d13b222d203dc6ab0c1622d44f084a91a12149202bc3b7081a01ec2228443007e0edc1b2839f1bca15448ee82cd0ade06f434e80571302149407f816c837b0d3462e816c80f740a403181bd00f62cc20dec56f06960fac1b2839f007e47741668ec512ca05b635583d680f700fc1db8de50aa20f2402bc7230e3a176419d403f876e37942a891dd0ade4dd42069029083a102c1ba871b00ae09940de844106f201ec01f8dcb1dae3b3c3b3827880f706f413283b706ca0e7c9ba840d02d900fe03a82a51b96)) (q (ReplayFast.packedGroup 6 0x62061ceef0dda3bb40018e0b00863ba4264852f01cd029e25f8fd100e7000c8db40718b563f42026c0f7108501062c88eee8077133c77740199d4a03a4445400f81f2000401d913e8013163c2c984b50a9e3bc2001c0031dd2003c22c858300823bb400c8d4901ea3bbc02680091c6a1384000800d0c1a18047408ef10a9e081491f84b51fbe163c0388e6d03e63f643cd8ea51abe370475f809903b6168c4d3822e80e3017404d81211395003e00c8d4900823bb477780031dd2002471a80011dce28d4a16879520ca18340538e810b1e003a00cc0411dda3bbc026801880133bbc0208eed009a000c77480090c023bc2004d10d146a3f8a001c04d1dde01047768001001a125c26481950b1e15c4001811f0c1a18047408ef11fba07d40cf87e90b5a35246e088cf00e200ec0928ee7018a3bac03980c28007000c0ca858f1dde0104776804d1c6a00246a480199fba166a004c001001200647ec8e81001f07cc72c8e6c800706542c78eef00823bb4264852f092e0134000800d248e04a471a85b10bda17ac07282fb001e3a047ee8d4901ea000c91481f91cda3b940ea840f242d04a651a805d248e06540268eef00823bb4006860d0c023a047788fdd040a07d40cf87e90bd6370411a812901ca104c1bc41959dde010477684c9009a005c2ca8e350e1a166a053c60d0c023a04778854f0b6d01c6143804710d1013602680410ded013688d9037000217bc9818ef08083010436c804d1dd2150c038848300ba160c28e848f0be63f7c3b283ef08720adc7db813d056607dc11540718a861b640068ee70b0a28d438f87230e4e15c43ac84f7144612f46a493190cd206040538fe321c23bc47d78070814f1c7c3ac85711c6a13640ca80a71d01065670b8ef100e3328c2fc8bd6809b1b647778001009a3a040388ee70b0a28d4261844f0ae2180c0ca8ef10ab617c40f482110416083c1448e6d1c6a046c2ca81610f8a1f34415885508de17e42e74071809a3a0477780010a3e14546e08eeb00e206dc6a481250c06163c1f58ef0836f06847db412589a206da038c5151dd63bbc71a84cf0249013677780410002013428f84830b06147428a8dc10eca3bac0388fdd033e352471a84d10b2a06de85a8ea480e33bbc000800d1f6e352426892a703fe08141008aa110e23bc47dc87d8809b3bbc0008ee70b0a28d42b88e171cb21c347788e6d1c6a164c7ed85e8808301340a48eef0db201c477391470b0a28d40ca84bf045a13b4020819f1fc63a043018ef0808335240208eef000238d426c81b71c2e39647788e6d0b2607cc3e287cd1056215418d8474845b3bbc36c80711dce01348a38a35032a156c25f858502920004774844f045a38d426c859504d63bc429d882910a611bc18dc1550b9d09ae70b924c845b067c740860310b63bc20cad1071dd2130c00b85950b2238d4778820f17b501c636c8eef009a04f40a6851f090614547758071034206542a18fb30be63f7c37d822b830222c20caceef1dd2133c71a8eef1dd204962ca90ae80e33704000800d1a9201c477484d11d4a01ee3ca88271d9101c63b08124809b1d843af800d009a3a0477780711f6e147c24185151a923704775803b00f63ba4092c543259a159a03dc00d09a2114c29a8c1b0c061e54778905b1f8212743b8920e80e33bbc0008ee72846161451a871f0e461c9c2b88125170a05f471a8071014e352402784ed00f61d6c77486650b2a2a9c3d68aaa814f12fc777804118361e543cb9065105611c4009886b0b2617bc77840719dde000445d84f71dd2131c549404d809a446c3868e3500023bbc81b8e171de2164c551404d8002013428a8eef00e2160c2ec8a950b8e16ec55b8aa31da248cc14a40718e621dd4872404d91761d843af804d259a4c42026c54118863f82000c00d0306029c74080011dda01346a48eef16aa06541008e0b0e1a1fa43a5822b046a4a9c2b8861900e108ae0538e81009a35245aa8eef032a382c88d870c825b0b4c16b82db1dbe251c75f4071a9124c42026c0011dda060c7db80711c1622ec02784ed00ea3ba40c08101014e3a040ea8e6d1dce113c0358eef009a3704023809100023bb44269147146a08e470b870d1de238d42f4811b0f6d04060ab81250b0901c60008eed03063edc954404d814e3a040c1804d03b601c46a4807fa39a4a02038c0a700e23a02026c0a71d02013408040719dde2d540ca81f51c1501360c19281009a01d440c400180fe01c4774806b0002029c7408183001a08bc11881e903fe0814101841d1cda3bc47728093025a1f8c89882d3118a3b8203fc001014e3a040ed8e0b00fe00040538e8103b6382c1158e3503123bba115c001014e3a040ed91b70002060c94080a71d0208040ed8099095605fa038c001014e3a040c1812d250213ac03a80710b19083640c928083eb01540ed879302be3faa096c001014e3a04080c07f1c16076c0c1800d02020804117405193220ae2000c00100a204065aa8d4880a301447738183001a014c83d40018002060c0538e81040205fc5c2837c8003040400080a71d0208040c18e0902f200cc00e800d025a0d1c5ca822c825b08040bc802b0866324c4c841018002029c740818322aa06046e080511dce00040808e0b00861bcc2c780a71d0208040c1889106ce04b422c83791dde) (q (ReplayFast.packedGroup 6 0x1e5483287990aaa060400780131d02003496381f303f639b4778854f0186223a004c03b1dda3bbc270800f014613ac777845900263a040068053011a069471a800900e6005a01dc00f0006028c8db8ef6801f004c74080030076003c02081a5220101067748d4900ca000c705803d009601c47758ee9000201f2007c00f00263a0401d84bf014a1332007c0031c1601040098e81001e37040eb8e6d022e012c77480711dd6165c41987d500b202f40df405980263a0401d80711dd6012c774859720fa211c419883f1dda080429a93ef0ab2039c7784041809600ec77480131d0201c477580031c16000402c8eed1f863524266803d01ea010202cc04b00263a0401d80711dd63ba422980031c1600047e18d49007a3bbc09284d11b8202fc28f882b08963b9a025c0131d023ba4001858f1dde1644778804b1dda40bc70b404b9dd23bbc01d80131d02012c7e18d4909a201c477580010006382c01e80f500f601e2025c0771a92163c7748eef0b223bc403580131d0200ec10080e9266a3704776805900963b9a035cee91dde164477880771a92163c7748eef09a203b401d812b0006382c01e80131d0208040388eeb1dd2114c0358097000203a46e0809903ae4cd47368eed022e03d402580791dce1e5422e8779047200da076c0030b0d03a60098e810076080499a800e80ef163c0098e810076080400181a5088e05fa01dcee91c6a26bc71a80711dd63ba403b803b0b2d01fe2a9924880ef000c705811500e23bac2298535000200344198837107e3f6428082ed03e650bc7788e6d1dca026c4bd83dd24b101962688eee809701c47758001008750b4490879480273bbc301821300e23bac0018e0b1de23bbc00985350a5a3ba4776804b0086352401e8c1b0f2a41940538ee709d2443422c8e350012511a021c2131de201c477580130a6a3ba42968eed000613b402180650b5603e2032c0031c16084c0008e350366045494092ef1b81012e7778003097e139c6a4804309b63b9a021c0e91f6d004e7778ef10426004c2738d4900863bb400780ed1b81010e777801309ce352425f8ef10426000c05381291dcd004e0218ef300263b940f78eef1de201c477580970006382c006804b1a9200f40788c1b00ca1e5c3cd83070f461f7c6f58113041637043068e6d1dda10dc28f8ee68097010c77980131dca3bbc778821300e23bac0018e0b001a01fc02580ef06020c1c7708deb0556082c1078ebf1cda06cc08b80771f6e3b9c31a84511f9a11cc41787c080973bc4109800300d63ba4093800f1b8203fc0258ee6824f01ac77480671c6a16ac00184a109da03e693f910680ff3bc4109800301f203ac07b8eed1b823b8404c8c49041e06cc03f40ef80863bcc0098ee51dde07bc0388eeb012e20f43ee9081105a0004026860d1dc23bb40fb84ef01de3b9a089c1ef0006382c000800f2266013410e82d31dc21074692404380263b940f78eef1de2084c0388eeb012e000c70580010d760c3c0538ee70226370402180eb001e04b40328d491f6e06cc2508ee900d6114c29e916d028a1f740268ee080cb0194093412d8006382c0898dc101d6029c77380131dca0c3c0f78eef1de201c47758097097e04b46a4806509a2420477485e5221a38d2096c4bf022637040078003014e3b9c7778ef1042604a60068053011a06cc25084cf1dd1049e8268c1a8227029c7738eef0c1a147c77640ff89d64434593404b80e23bac22880031c16012c2388829104e13fa077c0711dd611440018e0b009611c2009c0130147000c2c640139de2084400680770a8a26c476f8eef042601c47758003002635247db81b309423ba42298181099e25ec4ba8ef324b20c245a48ee123d61bc441c40139dde139c07880031c1600f47788211001a01dc2a289b11dde306c3cb87a30a3e3704051801305b103b67778003097e135426492811dce3ba4074d10d0365039e0c0800d0dea1bbc7708acd1de503160a585ee8187037c7768d4901ea019400680511dca07e415c80ff137228ac76f40a780064d02038c0711b82000c9ee40a58006003410081a5011a007402991bb02f501c6001800f0a2a1632020d0b500f1006616d83030de21372009c00f0006382c021805f0032352427782ab1dc2004c77983030de2137406d82d305ae0e940968edf16ee33dc9fb8afd16362c6403193cd15e1004e00780191a92004c2a384ef000646dc77b80171dd20104778820b0485004e0018e0b1cda00646a482ab1dc203b40218001014a1e943de91c2801f029c00980031c1601c408a8e35022e39b4089800f1dda00041558ee10dea030c22680da8187081c045812702f225a40318aca8027000c7058071022a38d408b8e6d00263bb405380c3011631fa061ce3b1dde06942cd40a79a92000c7058eed01de010c000910a80e33bb407780031c16010c000920480273bb4773801309aa3bba009ceed1dce00040018e0b22ca1e943de80ef23fa004c3d5400f9dda03bc0018e0b00860004777800f1dce13548b287ab0f4a004c828400f9dde1bb477680031c16010c0078eeb0a5a1384073400f81861bb477680031c16010c053800f1de214c4073400f8186029c7768003001a0314740800f1a92014c275808d00e206ca062c0c3014e003468a80191a9213ac9ed89328033000c70580430002) (ReplayFast.packedGroup 6 0x3a40318bf4818b03a45fa80c5205230b2074cb11018a30b41c2800519061dcc5dd40c5818a00146418bf5162201d45d48355190a10040748017026e179c7938159085e2a5c10981490c6503a664291b7201e04cc14f8a9681cf0f4c58440c5883a0d944e18c71162206d40e58e610ae6523c1f88bbb0b7a4cf428483e7245e2852061d49f11d102fe35d800c817b1d0439d863e81570fd419f90d7058a0bbc0b2407180e202c4282835c814f19c433a80da8147096412e8e3f198902660098a8880ff01d4035407d89120d12035c07f00d601f45378a790cf229d203fc8c10d9901f681b8a7280d729645be8a7b274e29d43a7806a80ef49942b991c5007646c2035cbd914f5019601f82c280b301d45d8404fa5fe18f2009c075009e0d94009924700d615cc46591c50ec20164358855700ca007c02a93210baa149a027c075002601ac8e287750ee2019402a814d009e4f0c80883d505750196923806b0ae6232c02c84070d6201946a5407385964f3a035c05900261d84923847d0ae62344035849113a6101c35880750aae019476280731dba1b0a039c5730026491c23e848f09062344248807500ca274c3b085571d8a0164203806b006e11b43b880730e06077c99a828d00ee0ad415987ff236d01de0418259014501ce02c84070d620f5c3d3807280d700c4333406580261dd43b080590052491c28685050a12138c035806480e71ac42b1938f0a4901ae2bc85ed0a1a142427189d324561d2c44140659efe274c1f140138d62460c0328059002601fc3e793c316ed004e04c807d00ca0164358928f00ee004c271850500d61d9403981b8814b0d749d8406b848e01aa03ec09900b201dc03286b1251e096403e855d0ae64f0c6a581b908da03143a180830147161c0998b4515da490c59d40998d624a3c2ab407780ee493c9b4861080ef1ac402c806504ce01ac2b9884100ca09d492586b1282e274c30881d10bbe0fa428282111a3633741c1406580b21ac403287cf257e42a49d087230e4a1c74311806b282e0e840e893690bbe0fa4282851504222be2032c06500ee01fe358850d0362430474586a103a6073c36b86d503be02aa03ec6b1241101de03b80590d6201940d3924700fa0d3c19e83d703be15740e7807f0bba206c7bf407d8d62019403b924721461c1c387807d00fe077c18f82b3056a1ffc817407f839e4e1446e407d8ac625ec19085dd039e077a03dc6d9082901de03286b1251e027c2828509005217543b2807300ee007c1b5935f17c201fc1088d1b0e1614548a3933480e700a404f86b10e420fa41088d1b00f601fc03940778d62019494780290baa1d948c185090a0a027c02c807700f608441f48be100fa12442f6809920224ed48e240998abe441c0fb819080fb3c04214407b8d620e0c68d930680ef11a4358928f00521744284809f0e52274c2488a3480e74d64385406580b2019428686b10a1201dc2e8806b0a0a13f4039870f0e0a427c35d902d064609541298059062e0af403d87f10bed01ee02c84070bc63b142f683ed27e2020c395874100f61da44558b4510e61a3203dcb8d17ca1f44675407380ca143435880770a2a01ca03bd28f005101ce2e8858480d70b44a06921880cb1ac43b283d922a5016603a83ef00e601ac9238065121e016403b898d21ae02e405b80710ba603140e88d3f01720fbc4c690d704c601e64d6916680ef0d0c35883ef248e01ac03280b700e2016403990d7289e074423e8d3e80e701ac9238065016e01c40e883ef121e1ac416282c1006e077c23e921280e30fbc2ef872723ea3672035c3ef0d621d941a1806b0a12027c3588d3f07de0be42d080b7058a00da035c06b0a1a01642e885090a0a175404f83ef0d6200c400e836d0b3e3b141f389b1131a0b04058856305f22a0489087751a6201c47bf8a1f0e9605d4088863906c60ab4150939a80e30db4762801d0eea34c4861823080d7016428485050baa027c1f7912b1ee608144c689c904923c0c4694059a49e01649b4924f0bb215fc03280b7075d01961f7890f0d62149452e833b03bd01661858075005101460e586bf1e46238c15e84fd087a0f9a025ca3f290227c2021c6b506ca4dd48ee840d03a2073c16280430b3a20ec23f846480871ad413d80b725d500f601e8aea8083123c1a2403d80c619642fc8bce8077015409081d902ad006e016809d0036027c13e86ad0d45004e01a802104f9003e7438d2c801b10049fa4009a6fa201c4108b970bfe496a000c0010012352400684bf0006382c01e800f014e3b9c2748eed01ea01e43cf884900e23bac2968eef00263a042ac86011de20814073400d8076000c00691ba8077003c01d84b508c60034001858a8077003477380091a92003c0388eeb0002150c0218eec801b003c22c800d0b1e3bdc25a8eed0a9e1592006c0091a9200ec776800d1c6a147c6e084450006382c08a8181001235240008ea50f2a41940b0942f03f63b9477889750571003600785f31dee150c0c084590006382c0048d49007a004c74080711dd6025c000800d0402443422290c71de225a417d853700823b940fe804b18923b84079905880973b947788ef3263a1d9c31280831931010600785430302002400980511d0100ee007803b1c6a44342b2403b800200246a484e50006382c01e80f500f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4f14761402387de008c0158459173a1c844fc83f9110501a605c80688163451c80791b7003615c43a190fb08b205048eb901b07de000c61082fd085602c45748e4c8007403c00d8571013638248db8151028207640018743228e16d422c82fd006e2ba43af81768007000c04d91b702a20504418801b0fe2026c0a88747201e0d844e940bb821e1ae4665400380060d2a034cccb2585000e1a191b702821acc0a981d902a20fbc07f80030e3602ec0144003a36e1acc0ec83ef01fe0bd445f801b1f56446c16982c9201e1dc407683dd02a2050404d803703aa076470483df1f46457c00180690f4e2182034c08301da1bb403481191ca23a8c1c480ea8233020c324834c81d72fbc10c8a8480d301a47218ddd1e5a3c5c74c8f3503da024407582ff0a721ff207fd09d05f100ae01b89d3250d006e88d8171005603fc08c836500361d2c2b892711fa60f0c234945882e300ac03a85b8805703fc136836502e200ac8db8175228d05c61f786b906ca3b748588a2d0e0248f207fc0ff02e215c488d86b9228e161c248817881ff446c8db86b91aca03fc8a3817987de0bdc1b2874b0ae216d49368459247e05d62b8927115de29dc00740ff87de0bdc1b2874b0ae205d48a3805d08be00dc917890700ea03fa0bbd22f1c81046675a8d6506ca15c488c92710c420fbc35b826f05ee1bf43b740b386ca1d2c2b8811902e202cc1e083a9208e354a08cc3bf06ca1d2c8a3845f24e246dc2b8808107de01d407f814123ae439c05894190ebe092c917825106f20bc47209479062600ec0bb912681ff003c0ab40a5a6ee3bf200dc075014a1c941b383690036359407f41078432202207fc6ad01761a8c04e8037135a376c23e94588177027c4af401b8ae20ecc052836706d20fbc356801b05ee33b200dc0a50e4a01d405d949f003502ee052836706d205e401b40a5814a46da058c0372832055a052c74b00ea49c4316862b01620294356834301fe15c488140a587de15c41e88d370672054405240b18ae205040078584814b1ab41e88ddb15d20dbc0ab400f8906003c0ba874b11f61bf405282a90459029637e80a5076e2dca052c00f014a05d41b4874b27e5029600781750e9623ec37e801d00ea00ac019857d006209c42a7812106d202ec88c843901620ba405240bb8e9600cc015801d006209c4108817511f6153c37e800f06d202ec08384b71aa9041e2be802b006225f41f786b905ea194418c8330817700c4247897d0bfa0f12007c22b0afa05d41b4801d00621d2c03a88fb094e2e4c5b983bf076e041c328800f1f6e0abc08c808d020a3f9c51d80cf05a208d405d85c91b7e066456d40bb81b6066474b818d05aa06f2007c36900ea129c0ba874b11f615f40198b73076e00ac00e803104e2153c14b83ad0422194408383bf1726191415a899106263a9c68d82d1276a018c11a82370176073c00792830fca1fbc11c85c9079908e66dc823d1d1908d655f80d8845b15f41b4865d0de508ae018802b006634da114cf191e56107c74d4223804e069a10ec5d30959086e50d83e2841b33ec4f984de840f11dc235420185fe2f320fec075177107e6335866f01b507d62e380c483e719dc1a641d38ae243ea007c00f1c3d073e69d8ebd1c5906f652b821915a506e602f8438836f4b542c341b3838e315c0f586ab0af6228434f411980aa0832076c07507a903767fc839f26f5036606c8a9b01ba1dfc06240dd82322a1c06c8a9b01da037406d411980ea04645ec8a9f154203b406d806b036e29ac00481b2836f03b406d8bd9153e1dc406c8a9b0d4e46020d9d38d14f9046607680db01b22a6c12c807500d609742b68a6a81db03b454f81190cee03120d8c259235903b607688571532036454d866b018a1aa48e940ed950e03b4550807500d606c406281b30cd62a620d9ca8700ea01ac0768aa1080206c4062935b14d606cc19180d91536061c7af843a8367036454d87390862003445c8a988363036454d832f14d606461ca8dca81db29f41b280d9153603a41df866b153218941e58abd2776169c07640bd8c3a02f206cc0d9023318c407440d9832203140d880d910ae0a640d78a9881b3031430a8aa100ea01ac0c888cd11922a1c06c825f04b606cc06d811914fa0efc0db87351f8a2a620dbca5b1192233403a806b1542031430a8a8701b2097c12d81b301b6046453e81b707fe06d454a41b780ea01ac55080c5150e06cc06d86bf03624fd419183a282331afca3a83550e7222ac4038873111a401c3448455023243e20d9c0d904b22a8454381b1018a06449c68343073629f435d84010e722dbc15e81bd14b5036654381b1154201d4035819101b2036c9c6839b24f629f206cc191150e01d40358aa10d7e384c53e83bf018a233c18880d883631a140d38a5a835f19ac06d419183222a7a0d2d12b080d067e399946a832b10d4041404d83de01320c8c685010504ee1f8813a82f708a424641798d72142a0a7c62d0a91052e32f8222828b18a40d7412d877a2982095c263029d00f601e8be282531b7467e412792d22582092c09d0945045e1c085868227508c1d841079a82041a088c62b094903fe312869081f3086c49c40f59e4e03ce38c878a81e31fd412082bd1f1503be1cf93ac81db1d2414b892a81d34674062c0c5002631c2062c0c51906) (ReplayFast.packedGroup 6 0xec0478005143a029c01e88df204e1a9430e89e704ce09d4021863a814f003c3548082807b003c05d803f000a263c08082c3143a00ec7d888e70806029a002c00f000a19c446f4005801e00f408080bb058600fc047812f0af21d1c00286a50c3a09d44208d60800b003c4c18a270e660d54041867d0c4a00147069383028651840ac85e30d7609fc4cb412f801e040405d82c300764f9c81389de807b040400780bb058600fc03a803b12ae00f446f86a504ce09d40979027129d04be703861d0c76023c021c47f07e500f6007874f0ce200f201fc03f0aa2040201fc101008600fc67b81bb001e1abc04183c7068a187c3fd89ed1992147c46f850d02a5010e0078101058600fc06280830cea1a9c7ac88de807f0c94080403b8202225c439803b007e47b402140ab93064dec4ab4043801e28740328aac807f01d444b8873100e1fd401f889b12ce281c4c7403f807e154451e80ab126e023c0218a048157025c04880950d1e0b8430b82590d4a237a01dc1010176225c097815f001e0b0c01d8a19011e0c2c4fa403b825e225c0af86ed011e01d401d813502b500ee01d812f112e057c44b880702ee02ac4c541778dda023c09a40ab83624dea01dc12f00ea225c0af83f5112a3e6c392861f0c3a291446f92a507fe0f8c321826f015600ec96d415f801e0b0c4398097012a469c51388b7123d04be00782c3112e21cc04b8095025e469c5138873012a50d446f86b502be1a1c40387f502e205dc492417181220254170412f801e0b0c44b88070fea024404a812f1316286449a807502b6401c45e82e0825f003c161812f126205c44964177a6f6248a0b8c8951f36003c64786bb032a0dfca32893e825f05c403a812e82e3003c16188970fea024404a82e104b205c444b87f5012a02441708259001e0b0c403808f1b96260c8038133069105c66e589f4825f003c16188970fea024404a895715ce372a080c00f00c605c44b9800f0106024404a8101124e01c44d2861f01ba1fdc0d882e08203003c041808f019e23a44d240cf8bf2003a05dc063001d02de041800e815301d44914071812202545c34027a1ba4dea007c027123e242405488fd001e23bc04b8091012a40dc4818013122a461c3f9881d234e19e4489890d0c3e4f9c1e4400f801e009c484400f801e009c48f406d80ea25ba007c0bb0ae604bc03680cf004e0fbc054808f01260244018801d00660db40e8859f1d8a220c61f8071149a369400783c1076a0402036c12f019e0bf41f78a2f0152023c04b80950db205dc05b802b0b3a17541ee90fd0b7a3c540bc806d11bd04be1f780cf145e4da42ec850902ee023c097872b0e6a237c0bcc0b713a62a420bbc027122904be2ec9369004e244c28480cf07de28bc04b8095258a0ffc2ce80b7816e1ae442793c309221bac66a40cf804e246205dc08f0615009e013808f017624ec50580b92256528c0e58151028200aa05dc2d3004e069c21a8a0a804f02a401380bb00ea033c097897f12a628440bb835507a62354793829f070e276a013c0bb019e04bc013892d12fe28447e2889311be2814195843082ef25fc2008a108177009c0d380bb059e0d943a2808f02ee2854019894c82ef05e40bb829282f305dc05d87db004e069c1f880970122079c0f283bf1bc21a543df936e82ef033c0bb83bf0126025c0488e731bc2070c3da4177804e069c05d82cf011e1a6c19393ba8177033c1df836507e20f9c04b8091012a3c3c6e38d1303ae3c4c04a80971e1e02446e385170175033e01381a702ee1d141df80ce82ef009c0d3808f0047072c66083f10ae6008c61081c51a6104be01381a7086a268a067c36507e2023c0498097012227fc0e58419082e39cc6d283e70a1e261c167869b1e1636ea05dc9bf1e2101b636086bd1489016e3278da8804f05dc05c83fd145e01b402d85f5004d016e1fe8a2f00da35340498091012a033407081c31b460b24289845b109e01a2013c0b902ee0ff4517806d1a9a024c0488095004e368c6d78f4303ca0b24160840b1fda127c6d88da90196016c20d88830fd2369c76c8d950ece16644f7405b812602449dd8da5263e06ac75440278172024404a802707ba49746e8920b02f2443c6d986031b9d009e01381c7017205dc1fe8a2f00da22dc6a6805b019e038c3ed80f9120e49744618d3d062a01a411f82ea80b7071c05c817707fa28bc0368d4d011e0ca402d92c314d225ac02e8053120e2724724840b11523fb41e9809127fe231c57f8de680b7023c0e3832907fa28bc0368bbb1a9a14542a08d05122e1b6c05d89c924ba417c02d83df231e4c7c097927927761d043a989aa80db22dc6a6808f012e024404a85251b9a1c5403682c103860f744b682791bd237dc7dd8df50ece293c4ea8679144d05e604880950782371a0bbc0b903960ff4058817583c621c41028af682e301d44a240a98152475c50540a9a3ae02a20a9c097012244246e240a982a6290448c83f714a6069ca3d89930e7202a445f8a488153072c5298093012e024404a86ed0d7e4b141ff80b901520f942058db082a710d448c411985921ab439f8b6911421a82075c7db03bd008e1f885731982072c6b98c2113a5006e45d8fb70b15000e1f7800311ea15c42c2814107de000c610900f0036008c3f584490db2273c01590cb0822)) (q (ReplayFast.packedGroup 6 0x278c134407380e6025c031834c812f17f4039c073196901f6994906d0a7e10041aa8825101a1e44210842326f63fc407b81f100f901ce60185f9069a02a461e80751772002404b8073196251d465992231641025e0548c3d001222ac4598807104a398c5904073815230f44768c9c801307f40048cb300e6329c33b834d012e17f46014097801232cc0398ca716da02a461e825d072232d2004ccb500e6329c04b807517722db412e938d180602a40048c3c812f01cc04e8ca680e7029c0558aa716da02dc0548c3d00ea2ee404b8073180502de03a8bb9015230f49c68097180502ae38b8b208153475c04e8ca7014f01041a6409d97b20d3204bc355012e0dc41b9937d04b204cc96d8ca6812f0864403882124b632d2039cb210db20b4c4f18b7f003e2eec3af8761034e0494039862d167d02563b0888481270fc4233407183de0c0402687df00e102467e981b915521622002c0050f05023e002811c80fb00144434071800a031a037c005107901b6002908080c33434242405b99263dfa02ad48316b5010e89b9454807f00fc63d804322363292021c04319b600fc63d869700aa304c509858f0bde016c66c806d16f601bc55c815d0b7e2ccc1fe806100962134733812b17bd01be0218cdb007e31ec02d8cd90d2e331c9ff866b199d01b60218cdb23ae313c01f8c7b0d2e331c03a8bc900aa304c335832b04ba4df49ad8ccf1016201c1ff90e90ff220843b08f8b28be0af455c83e117162cca02dc04319b600fc4b18c7a80ab010c2fe8cda808700fc63d8bd900fa331a01fc04319b601d45e4803f1666015412c935d00b5015602a867b198d016e0318c1280ab051c37291ac8087010c02a877119b101560218cd9193e2cca021d19d0cf2331a01fc043007e336c87785bb194900fe01f8cc71426170465291731aca099c09f403f807e010e2e48ab8807f010c01f83d31f8a396c667866b19b1010e021802719b5010e50985c1194a04b46a9403f8bf2336a01ec10b137100ee18c809d138204e2013c7451b59003e0078a8f004e3db45334027804e2b1c01d8ac10c2a2b2c567800f151e01d403588eb046a446c8168aab0ad21dec0e688ad0a462a1201dc027042e299a013ca670d56009c03a88eb156e143481b8077081215cc6a3847d177a172c57d8edd084a094c6ac4027801e2a3c3ba86a71f52299a007cab714ce0fc4009841d0eee10d47d381a68017073c0c681971a4100160078063000a00fc01e80b7065e24fa002c00f000a00ec005803f078e096401e8027115602dc20093290d761bc49039105015100fe01e8027001e001401d800b0ce2237c33b88ab016e24c40c3937f144d00f6013800f000a00ec005867710420cac3648a27001e001401d802700ea024404a91870fee19f405b80dd133e252a01dc0270016208405b800f000a023c06789830d520cbc492832b08420ffc1a2867d120225dc23d88f6804f009c01f80270016225c05b800f1332422c4cf8976804f002c45588971042003c0028f95004e41b4301925a804f003c01d88df0cda289c00280b7083a030c036893f001e0f1c12c80268077293c05b8e05127e01b40388a27274e247a005c075001e018c01d8259001602dc002841d05cd00ee01d80bb0016201c05b8005083a003c04788e902aa02aa01dc0bb016e002c4038ca90079002e03a804300161fd4007803b00aa24dc33b893080ab00140488095230e259c12e8a1c80771fd401d40438fea02dc30f91ad04b201d401dc171100e003c491937b00c62492005c0b7001601d40078bd9121a187c8d68259100e1fd4021937b00c600ea005d3a70016003c02a902713be289c807909711b501565ec800e807b003c2fc80aa801701d401e800b0fea001404880951246461c4b38043801e2f6447993a712ad00f600580b7000a107403a88f306ea254a01dc1711249002e0078807001609649bd803b091e010a01dc807001609649548376801702dc01d800b0922344402a850d0fea024404a803c80ab124405b87f5012202545858055238a00f64fa8eab1259002e36c8807007600f4005808f016e029c1678eb28017023c05b80a7059e00dc1aa800b0182024c04b81330282048408f837700b6412c3f193b5020239ac0b18d291ce2062c0374101816e003c34d91ad0085016e04780b7059e00dc0908d37000a1074007874f0126024438a8da50d321a6c0768db10772048c9ef88df0732370c02d8da0814f0d5405b808f014e04bc08c8d7d024207ac8d68100825f02dc0478093012e02547379139024207aa08cc0b70a363444080c0bb007f00fc00740a786aa003c96d8043817600fe2fc8982807b22547cd8807016e023c1b9813325b61e24391857712b2241435d814f000a003c2fc89832652289a01dc005113e209440380b7011e0b2462b887d016e0fbc002800f0592107412c837706e204cc1a991a922f208241ff84230842084c19191db20be4b542c5851b00c60462002c10123da001400781010076287403182c28077001401d807512ce003c03183c7131e09641378027126d00ee080800f037633dc01d808300c60d143fd85150be6147c46f89ed02a500ee1e3800e800b003c08080630586001401d89f4804f024404a8026807704040078063058619f4074800f0ce24c6446f4005801e040405d82c3007e) (q (ReplayFast.packedGroup 6 0x2eec00e40bb8cf2005a059c159018500ae0b28031003e1b6456482c50056246c0db4095a33a302200ec07515c6010400e938d0166025401f8af314be0d54200829f1e4e0362059c0411cb6007204ac0bb16010106598804100c6031a00ec01d15e601d457180bb16022cbc4858095165a00fc2008b5328ea1afc191832b1166384c56b882504b20fbc35c901d05e2297c1628164812b0074597803f00ea2b8c57980bb1602242c200809516524d6c56b8405019d025605d8b0100ea2b8c197819115ad00761b2806316621d1400e80c5074e4c5404a83e2803b018c59783ff003a2cb401f80bb16621afc06d8ad7160202cc2f78b1d11121dec4598825084603143048f4e81b701d457180bb16020cac21093f510421c4c39b880706e603661c38b1c803b0ffc05d8b01165e00fc1b2801d15ae0cac210881f1f3642349528b1d17262caa00ec419082e02ec4858365235204d46058f97165200740198835019f19ac59540c5877e2cc205dd1d71662018c05d80c5018f055459440c5a3ae2cc205dd1d700822cc2008d19d19350016002838502aa2c0a002c38502aa2cf41c28075018a020c3a7800500220c8c06780c704fe036435d86d31c26096405d8653002d03661c281550e122cd43128668819f0e140aa807515c9004637684010d0a0e140aa8733253e003436488231132204c7ca8011061a0e341c5945506a6164c5e58b93176d004629f84010e661b4443d87c70fce217433f85cd0b82033c0fd816100220d6c1428ff0819f0e2c1c78359050900161c2815500ea03142008733019e4a7c00686c91042208c40f88071132204c7ca80d90d8a2b940cf81fb08021ccc1aa93ad200e51540cf878110fe08ec0c48049022a1f2400240cf870a055406780d906562b6206cc38502aa2ce2067c0830d5a1d3c3bb9180818b0e1432281550189031e1aa84010e66406416e94550c061e4428140c58cea005c33880c5148e2ce2062d11b09061b64470808b21d502ee1e38155033902c61738082815720144038f9b10423be43b540a98c8e0022034c4d5002d014633581f2802f005c05d806906ca01446398b130ae6101c0598d7280d3005c73b8050802f0144054885700d22bf400b86590189005e0348be7186e1ce4055805107e2285c06d80b11862069c30a86bf0006005c2f3926709fa523c61540b180d226740118c2a80d301d40588b1b00d2036c5be805080d302c45d98bfd163601a49bd8807104200fc2b9900d01b240741ff8a6280d302c40548b1b018e031437689d70156096459b89c9068201a40958426818f4f9c05440b1818e014406780d9043210bc2f3801701d202c407480c7019e036410c84010152108c40f8f9b01d6036ca3a8b150802108c40f8f9b11724ca2074c0c7019e036410c84010152108c40f8f9b01d6036ca3a93290d7602ac0748b1522c2143458740e981d2069a075d0e300a103a606380cf01b2086420080a90846207c7cd93290d7610bc2f380170bc61ce43128075174609fc80c921506aa2e9a063c0e915e20ff400180c717e503a64bc841d15e2069c0118bf2819f02a49ff80508183086421740a9817632345fb80cf018a02a461780e91626000c00b9363115622cc4038825018202ec7318b1281d3100405d8b63162631cc03a8573175640341aa825d020e0362067c05123ae02ec64693e9002e2fdc6179363116620940288b130802033c80e8e2701b1033e05d8c8d27d2005c2f3805117ee1dcc617840126c622ac45688b3100e204c41280751756401c8dc901d085e04cc0ac80d90187084c31940c180ea2eaa05dc0bb0186014458d88b724460302061c0bb1636101c01f40c183f2031205dc0bb01860302063c0b9039605d2061c0ab00a21dc49e88a1707e22b5205dc0bb0183036c33580e8817702ec0558051271a285c1f88af0817702ec8ce80c5035e184c03a873523da2e6c9be8355101620143c388670ad2420c59240bba33a0314028866b01b6396c06c80bb0432087a05dc07500a24674062866b01b61dc420080ab0d761b1c383832308422084403937d02b6271c1f88ade816f1c7482440ab80a202ac06d8763145d02ae03a80ab0ebe02da055c0ab017602ac5c780a901562e6c5d98b5306561ae45a740bb8d56056a055c0ab01761d7c5dd8b1a817702a43af80bb018202dc5f340c1815202ec35880db0d5630c435f86150d722d641aa873926fa202c402886f1f361e1c34494730ad213f42f185d9185502ee0288763017628bc06d40bb8d7202ec6a68ad481771d7c12e8391016e2eec57840b7910a0142055c6b5018902a68eb8051a33a031402885f900c6014202cc3f107c60f844ee81c301d5014602c8b1907e202ac61a80a901b6326405b80c5017631e40e5837522563d0c64881330426014443a88791ff220948038423044a2fea05dc0b71632069c5b380ab186a326405480db018a09741c88bfb06ca22d43a486251c561ca205bc659163102ae58c80a901b602ac0628c99016e32440d386151a9a02e4645833f25d6497413682bd019602ec6f28f8717f502ee2f1919f18f102ae0558c91016f10d463c40ab8d0a085a054c01318f1029e1b592f8813b026c0e381eb07e21aa432081b308fe0b3c1ee8a30812f004c689802880e70fbc70e816b111e08cc25c841907c500260398ca70012) (ReplayFast.packedGroup 6 0x840068011002a01646254015801a00446228015017500368eb800c802b00342fe800d002a475c0088051188a4e5c625801d0d1619ac6234015801a475c00a803f0bde004400e8c3917d2179c0218a8b0b7e05741f8804b1ccd010e00680e70039004603a80110086013a028c6970019013e8ce8bbe808701d40088043002a2e42021c04f003a069c03a801100862f1401f804f16a20cac39c80bf0022010c5e2800d0cd62f0420e86ab003a1b8c97a83f1024a02d499e8151021a0eea027c011008601d45e2800d009e0f4c006866b1f8a2f02027c075002201ac027803f080200445da94311e4e16fc079404f80060072021c043030600349cb804e80870044021807e809f00fc008807500d650c406040439cb60032008c00d00860044713801c80870034021803f009e100439c83550022007402f805100a9017e006803f009e10041aa8011253e2e5c16e832304b209fc1e982b280ab0074807800d27fe2f52028c6130c8a18c43b8900f201a15a45ef8942809f0044027800d07822c2400e404f8086004400683d31cb63f1402f4043803a00444fd8043091e0142021c03f08020d5400e801102920034807804319362f5c09b80b3085d010e00e87170023019402780110086086401f800d06aa1ce4200829f00aa4064793813304b209fc8db8c9b0d2e02f2032c04f00224f9c028404f80860864027803f04ba015402c8015181e115c33c8821002e201c1fd83768023013c0218011043200fc12e8055001a01642fe805e8023010c01f806506aa100414f8f270021019600a8094802304cc8db801080bf18c43d94059801a2df400e4051802a3022027c04f003a000c028405586aa10044044051807e17bc20e801d009e0ff4a0c8043043200540288bff06aa100414f88090266096405c88a91391014600e821907fa10742df85e71d764d945bf836b058a31d2027c03f083a003402a804f21a210bc2fe8b56809f00343a1892f007e010c00e91b70ae2451c099805d02820a7c5ab81a706ca0ce2021c03f008600740278685034d013e559804f0efe2aba027c04314da0974006801d07e228bc55a83910cd619e453f8ab1002e1d141b283bf052e189440a88fe8087235c006801d007e02e491180431566417c724832304b24eb40568a7e8087003400e9223156a1ae445b8aaf01721a1433c884f002d009633980168043196400e40158bfa003601f801d001a00540108025274e010c62293cd1811010e00a85f9004b018c00a400d802a020c00a8025001a2f64661400d802a009403a802100c619dc3388c4518122efc01f8cbf0e660d542008625009e2dc4195940f00860034411881f04fe1aec44c88131f362e8c3a8856b1935013e00a8063004202c401280750042005412c8677188a00fc00a872d00c619dc6048bbf080202ac9bd402580420054012804f1895009600a802500a2018c6074051802a013e33e899f002d009601f8385002a1aa430f804f003a01d40108401004a2f1406e8823115a108c994906d04261aec83483f100a20964688809d0a36078a028c60326b9009620080150e66007445b80750ce200940778b511782503c00686a510421aec12c80f0804b005400e88b700ea0cac5a880dd115a1bc49944021804200741fb8015004a27dc14585f8804b00945bf801c804b008403a8015007e007400f8031006a00946f28291058630245df835501060b3c0498f070e9a0ffc661825926ba4dec33e8805002e21fc2578c9a804b008401280830029009600a801d00ca32fc3388f6d1985008600e80210d52187c027949f12021b2a010c01d02ce069a00ac03f003a014466b86b11eda28349d38cc5002a19545bc8075178e0974010836500b2106420b81df13664dbc50a81250c5a3c1c0a5834d015e19bc0cd801680432f1c0508c4c802b00740288cd7018628340d38021231e005402f805d0049005605c86b107e2274c50a8015012e297407f4021834e00d4019802114d21c0c92e80cb1699028660893d906aa2e5c2ff880880a30144662848f003a01446628a0d0a3201449008cc480af0fc41b2835d07c227e416681c301c9014605d805101861d7c00e80c5100e1fd43768a0d09060c1406c80a3018e2de402b80a1016a1ddc506801d1436024c07c8c57092a2f1a02bc01d141a030c0638b790ebe036418285270eee015c34c8a1b18221ec49be8bc6818f02e4961905f18921ddc0e18c0081470074061875f00a2120c06c83050dda28340518b79018e08fa051c051003a030c3af848301b20c1406288070dda0b4c067877700ae03e46088bc701464dea06cc55b2931033e061875f003a120c18286ed141a031e50d877680a3030c3af801d07e20314439803f0dda334c0d386150d7e43fc05c80510cf21a2415e801709fa0bd44838d4528b20cdc14e84e9163d03160638679002e1bb4028801d141a0fc40d386250252033c0bd8a1b0f52070c06280a7043634243938206819f030c3768776818f01d45e38051104200fc00e83fd01721ae406382f5120e0c8c19f82a904b231349d6842127ca3042063c6b9003a02e433c80170dda0144410803f057a030c16482c10256334c30a90ff10ea21940638113018a1dda063c6b9003a02e4506846d090e11dc31b803704b2071c4e492eb1e860c8c9c38c4c818b0fc411093248187)))) (q (q (ReplayFast.packedGroup 6 0x1de005849100c2001c0c08b61000a002c2488061000e1d040c08665208e02aa030c007000a1d040c0857112b23bdc4a8400b8046002c2a28491000a001c3a0818121c648dc28a85f708fa434c2b880608017124400280070e82060400584591dee25a42b890e3236e09c47dc9237175a068c179400b800a338c005804880e30b8c7db400b801648dc96a8515266a0152030c0af1395017625880bb06f5002e00290e3000d001602e80830046124428a847d091e002c00385670212487400280bb0e8e15c40c080b900c20a447e982b480c300dc047807c80bb002c04180230ace124428a80071dee280c27a805480831004127400b800e150c2a38663052e150c0708083091e001400380e5001e3edc073858305e6451400580bb00e2030403f400b88f2038407280e705e601747db800f000e150c2a3866301a219140c08291142a147c11780410016265420e82a300c21bc467c833500ee21b440140e7800e150c2a386630106001c28e82910922045a072c0070a86151c331818105220592020c00f04620102041c013092206040038083052202ae23e8a148107020c00380ab0e3e1c8c2b88ca0815706048ce8083000e02ac2a184591dee3f7c001900f1f6e008415a81f71a364c748e488b10c5229dc0b981c1026102ae04180070cc61bec37c87651f52001c2f0818118be095c80693890fe205040ee800f1f6e05f40204083800e0604277848b09d2280c009884d201a0a440a286630dfe1bec37c82b91f5203b2020c0ed1329001e00380230081001e041855f000d01ae2df85e7080203d2003c0830ee243548ce8007070a155403a8e5b1f6e039c05580e501d62a9456189d100d62a341aa85e705ba2e5c94f827f252503ae0758b9f17a629c45db840126c602fc0ae861b115903ae39e835501d600ec657840104324064324821e81d703ac64f8b3c81d705741aa81370802327c58140e5801233845e58abb18a2179c1aa815d261902ae03680090156327c5a140ab817a179c64f8e390c1e21647cd906d1609020e8eb8023246e123c0038385010617cc075802b01ca4cd4744824f015503ae041848f004603a40038401266503a662c806d18a502ae004806d195500ae5b58c930acd001e04180ab0bfa123c60b802b000d02ae9c680aa81cf0f3c18e40ab8ee246740558c9f15e902ae003855f00d9001e04185fd183a307c3b890d50012179c2aa8e5b150647b42df8bed000e216442f8f9b104a3c84a2f851d02d1020e04180aa81cb43bc8db874303a502ae01180ab004a123c2fe8c148157008c24780bb004a01d45e591d719c2314439c84010156401c099804e8017002c0e78e690316364a060c0c102ba397c0638d1c8083123c02040dd87b202e206dc05f00a901de25f8076802f130400b40d98996005a067c4c9002d032e2728016818f134c00b40c589c2005a061c4cf002d03062e18016817f126c00b40bd8b76005a006c5dd001902e62ef800c816b143400640b38a1e0032058c511001902be0e8800c815b072c00640a38afe003204ec581001901e6126809c8033011400c402f805e01e2050c4332419009e0138126813b0a3c113409987de12e2041c0230175010600b80830cde0012009c01315ba0102009c041000a004c01180170cf201f204bc4f1098a005a04ac20d002d00ae337802a8053025403a8028812b004c32a8040805300a4009804080f300d403c4029a33a1acc1fe8003075602e400985ef0052516452e80ff084d023e0e4800c808739840064005800a010a007c005001d020e002834c80ff001465c407d800a2d1a03bc0050d0101c60028c2480db19bc00b40658bb60032031ccd10019017e2b9800c80b303dc03840579732005a02ac5d90019013e817800c809321c40064043801a2cec0278ceb195a015462a807517a20124021908d0bce3064455842f100e084c8038133252d015620386b9017210b2028cb7f058a098c483404f8006069c21a8cc480873314021841903962bda024c3ff08023064021c1b5198900fe21f84f3002d00ee006803b0026310201dc023002e467433c8c3a800b008c03180048057005c011d03700190076031802b09060074011942301b20c1402b401d805601d4241801d00ee00fa00ec4830046508c04583bd239a35a40a681650b0a007414782c71f5e13649788d4b1b36141c870803b0d3d00fe2fe8b308057120c01194230bfa01d488d83650086460401581cd007e02e40cd8776807f01d488d84830046508c1b28043005607342fe918122ce00fc3bb402b890627ec51a802a808717f481b81a7166100fe04c8c62804740dc01185fd0ebe2eec59840238ebe2f6435a903717762ca200ec4830112158427d40158f96150ca084005a33a17e400a801700ea00745f58b9f000a1ccc1aa85c7207a04cc0d2800c80434f0421c401d802a00fc00e8a29000a008c041401d807e005403a840100860d540249349003a462c9679241112a227c0c280208093005403a803f0086060c0fa801d112a227c010cf9b101e0082021c401000a118410a918b176e403c63e403f802a020c57a89850047008c0064021a59e4d7402483550e661e04412918b1e4a1004388917100fa1b247f8853f060607c4326828101ee01b40478f28802b0054006401da046262200ac103010500463a28756801b) (ReplayFast.packedGroup 6 0x20c0334039802e02b401b8555003a006400980391e823d4432386ef002100e601b8555002e007473c80ad0032004c014860d1d363a8c7118595015100d6488804c8027004c4d44017818a006400b89f301b23d0200bc029003200d479d8e9f002e3d048f286051e9d00d600c8069019e3cdc25d80cf1e6e153c3008f3c804f027c0134031a46e4cd42b3854100a900a601b80930ebe1d840268721005200c438f801925120f840ff8f8d05ca06a40514031813e02c44e080a10132308c0394029809a1c74049875f006e00d4014809f016227044b880c8805300c4026872101261d8401b8029005a006405683e107c63e348f381ff009e0acc01c803c809f37ec5bb40358062013438e871f01261d7c01b8019015a02cc13281a9057100c604e8019017600dc05680a7009a1c8402c89ab020a009c44789f8805b024c3af80b7009900460088ac4803f00d4016801f0061010e03d8075009e021c00180d1019a17dc0214087810e05b203dc07b006a015c00180cb800a025203dc00301a200d425a808d12a1004603d8010819301ec92a402b80f600aa02ec07b00b9031e03d80e880e701ec03940c180f638e202dc07b00b502ee03d9364814b01ec052407980f601e205cc07b052900a64b48028813301ec04c40b580f61ee2059c07b160d02c603d8c92815b224c01440ab80f612c2053c07b1f79028e03d8dd4813f01ec5b5409d80f63aa204dc07b1105024e3ae802881231d54014408f8ea600a2046c7410051022e3b88028807701ec01d406780f60d4202cc07b046101363ad8028809301ec62d4045808a0b6c3f287e70fc2200413080bb170100e603d885080670f4c01440318126088a013c07b21bd0076014889312d201ec0148fc5011640144ae8dc301c6034407089ab004e35141a8400b805201ec01c8969011a023c044800b1d524d944478cf30091002e0058039011e02140468075015a4ce4027400b809200a474e801d011e25a40058f7f0bee3cbc0f4820b041e39d4725811b037e1f5c3e982830fba0004152804d1e35007601485fd00f600a401c808f010a25a40468181192600c400e8e75015a342c6bc8f4b0a9e154c79f8f4d0c8e38e44189308803b01ec014808d0016324c797801d1c1e25a4070817f1c96045403381ef0a56023c0df87d700b20a0c78d82a50001007603d8039011e0214046818100ea0074649803102ae02b402f8091008500c60718031006602bc04e836d139e2f8451c80b301b902462a580b8811f00e4037c02912d23f143ad806f09f10236014803912d20b8c0458fc5200a01be38f82771b860152023c75f0f9500e67a4803901863cfa01cc08100333f14014400b8052002c6b5818312d2006401c8e4b031e3d2201cc0290bfa34aa00cc00b1ad6023c74e400b8052002c74e81831e9206340c98e4b1c1e000c2fe8a3e801700a42fe807b030608c47198e4b0016076c70781891e91002e03d8029030637541028f4b1c66392c0828de3001600e40238045011a3ce4769896909d60a847a48fc51e7e00042c9864b0011002e03d8de31c66392c03381831baa080c79782051e963aa40829365111e39d40f4809100020a841528ed31e3603ec00590cd00320c0415f84dd0f423d3478886ed00de1ba432d840b0cad024603d8029030637541018f2f040a3d2c7198e4b0712224c7a48fc50b261ba48228969180d023e0cb8f488107274c162907e8043000c52a8020805f000c002802e8103000c4f9889c80ff0efc014407d9f6e0424665407ba3ae00a203bd4430b1501ae05689f8802300a46778c590012179c0358737183a1d14008876112920ffc88b901c80e339447a985931ea1018e7a886031ea5014624c8111149500be01487550e820252007c09b001d00867e880da8027037c80b400d9fa2005429040038006004c0068003a36e15c404086d90b0a00dc3a1802f03a601d4812802327d2475c02885b31bde0bcc0ab80d301be03340708003142a0d4404690f100423182028c6d90ae2020401b8743005e074c812802327d2153c91f80510eaa1d7c0318003142a29dc0108291245e4c74313911f016a1b9a031c7430eaa1d8436c8037005e074c2a780510ae2020403a91d7043a018c1088d3080c71d844e7402f8e8640949ff806307de04f40a68571201a008c03a874323ae00dc01786b9281248f40b7807b04c648bc178920b0af5018e031857100ea4fa43a1924501221d7c9ff902507a604f48068023005e48f4a04807b03420ac2031d2450e861d848128571201a01d48eb813d029a00dc6438ae1241600bc03d922f0af5014604d809f01a6434a01bc5fd0053004c006cd4d0019003e04f80b8801b02b4007809f0192034c06a80d711f20032007c3f10eca00a40d38037001e02cc00680b90aa60d7a01bc3f10fb60f9c1f28725292d003e01481a700e20fc4053805103c607847858a3113a600dc1f38063013a047c09d8245042202e400780fd0d36048c1cb899480a300a40d3805104420cb2038c0a3016202e2028c3f126ee02b402f80b9014e30840588a14805300a4028400d815a0032014cfad0ee200a2028c0230d7248f4028406180c23ab40638d3480c303640658d328017378c78d82db1da500162478077000a002c2488061000e1d0403881811dee13a4871901b00062dfc591809118c1)) (q (ReplayFast.packedGroup 4 0x76047800080330abc0004017855a0002009c00300223f740654011800201fc0468091001e009c02c8761014a007c5bf400f80660002005c05925023f7405a40098ebe498a000c023006e000c007800100160064056803b246e4cd40048049017a21da004c0250011003e056800f000200ac005400f8006000400580191ffe00a4007822901863c72007c0010016043c05680010016013438f80308013000400580ad246e00ac0078019000602047448009183a004c60240098002002c0569237266a004400c8009080232ec009c0bd017e3d02008c0291e623a643018f32801300240208cee801f00b400c80ad018d000600180ad006e155400780110026024c3b080290032386405890ed002e000432480631d45005e03c829a802700dc2aa805b001e00a48434011801e005c0498761015a00dc2aa801d005200640088039006a016c00986ef1e6900e60258a0f01823a6201ac0ad0032005c01b8555003a0044004800f01261d7c377807100a2093c05890ec801f00d41ff8017009a1c8438f80930ec200dc2aa8019015a01bc275803900aa003c1f08f8d08162d22007c0370aaa005c00e8093009a1c7c01a806f09d600e40328e0900aa116c0448085001e0ffc3908761015a00a400c800900220f8403580af0dea030451283570596) (q (ReplayFast.packedGroup 3 0x3a0a008ce8505fe08ec02289fc801f01b48ce80aa801b008c005805f01a2003c66f80768017008c02f8005005e1612004c05f0b0a161c0118012800f2eec002c02301161d7c00780052502002403e80068013003c00292810006011a003c005001e4a041398037012e337c029809f008625643b0875f0db2149416f89ce800b0014001800d00420014045875f247a001c004800f00160074030895116fe0172006c08b0ebe003401f4005806e001c0018761003a022c3af9237002a48f44a88b7f000a161439392d50135001e00180950db2001c02b400b8116000c008800f0172002c04a4001854e000200fc1ad0001) (ReplayFast.packedGroup 2 0xa000404680908003017c0058001003e161a000c0230016000c00c80008007017c00d40018046001c000800f018100060058023002e4a04001800d097600240098e7d1d223ab46db80010021004e0058023002e4a04001800d0976002406c8db51cf63a3c37a80010402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33276 : (runProg 6 (evenMask 217) (s33276,get4 s33276 0) p33276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h84 h93 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33276 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R Z4636 u45 45),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,Z5475,Z1560,Z1560⟩,⟨(R u48 Z2459 48),Z7050,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u84 Z179 84),Z3826,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z932,Z4807,Z932,Z932⟩,⟨(R u106 Z1746 106),Z5695,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7413 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4074 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R Z4983 u14 14) u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1894 u38 38),(R Z6727 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2920,Z7615,Z2920,Z2920⟩⟩,⟨⟨Z545,Z4346,Z545,Z545⟩,⟨(R Z1338 u122 122),Z5304,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2128 121),(R Z6859 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z7837 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3615,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z4687,Z787,Z787⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5504,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7191,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u84 Z999 84),(R Z4848 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1790,(R Z5793 u45 45),Z1790,Z1790⟩,⟨(R Z2769 u125 125),(R Z7450 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4120 u14 14) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5024 u14 14),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6763,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2957 121),(R Z7714 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z574,(R Z4438 u45 45),Z574,Z574⟩,⟨Z1386,Z5348,Z1386,Z1386⟩,⟨Z2214,Z6919,Z2214,Z2214⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z825 1),Z4715,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1652,Z5622,Z1652,Z1652⟩,⟨(R Z2611 u122 122),(R Z7244 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z3988,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1051 93),Z4892,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1819,(R Z5824 u45 45),Z1819,Z1819⟩,⟨Z2830,(R Z7502 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u106 Z473 106),Z4254,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1220 84),(R Z5049 u14 14),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2007 71),Z6799,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R (R Z7750 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z626,Z4490,Z626,Z626⟩,⟨Z1430,(R Z5392 u45 45),Z1430,Z1430⟩,⟨Z2250,(R Z6961 u28 28),Z2250,Z2250⟩,Z3420⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,⟨(R Z887 u20 20),(R Z4745 u14 14),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5652 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z7275,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4034,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4943 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u52 Z1835 52),(R Z5856 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2872 u127 127),(R Z7578 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z515,Z4299,Z515,Z515⟩,⟨(R u121 Z1270 121),Z5252,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u102 Z2069 102),Z6838,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3203 126),(R Z7793 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z701 u110 110),Z4602,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5414 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6995 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),(R Z4642 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u29 29),(R Z5482 u45 45),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u48 (R u46 Z2467 46) 48),(R Z7078 u108 108),(R u48 (R u46 Z2467 46) 48),(R u48 (R u46 Z2467 46) 48)⟩⟩,⟨⟨(R u84 Z186 84),Z3832,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z942 u20 20),Z4829,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 Z1752 106),Z5699,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7420,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4091 u14 14) u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z4989 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1902 102),(R Z6744 u108 108),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2927 u116 116),(R Z7639 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z550,Z4352,Z550,Z550⟩,⟨Z1358,Z5310,Z1358,Z1358⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6866,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3331,(R Z7850 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,(R Z4692 u127 127),Z798,Z798⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5589,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7198 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3881,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z1007 84),Z4873,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1794,Z5803,Z1794,Z1794⟩,⟨(R u126 Z2803 126),Z7458,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1196,(R (R Z5030 u14 14) u45 45),Z1196,Z1196⟩,⟨(R (R u102 Z1976 102) u110 110),Z6773,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7731,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z583,Z4451,Z583,Z583⟩,⟨Z1391,Z5357,Z1391,Z1391⟩,⟨Z2232,Z6925,Z2232,Z2232⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z4723,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1656,(R Z5628 u45 45),Z1656,Z1656⟩,⟨(R u52 Z2620 52),(R Z7251 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4001,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1058 93),(R Z4900 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1823,(R Z5828 u45 45),Z1823,Z1823⟩,⟨Z2839,Z7513,Z2839,Z2839⟩⟩,⟨⟨(R u106 Z479 106),Z4266,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1224,(R (R Z5055 u14 14) u127 127),Z1224,Z1224⟩,⟨(R u71 Z2016 71),(R Z6808 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R (R Z7759 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,Z4498,Z632,Z632⟩,⟨(R u84 Z1435 84),(R (R Z5396 u45 45) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2260 48),Z6973,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R (R Z4750 u14 14) u127 127),Z897,Z897⟩,⟨(R u65 Z1704 65),Z5676,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z7289 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z4948 u14 14),Z1108,Z1108⟩,⟨Z1845,(R Z5861 u127 127),Z1845,Z1845⟩,⟨(R Z2876 u127 127),(R Z7590 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z522,Z4306,Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5257 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z6842 u28 28),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z7802,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,Z4614,Z705,Z705⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5435 u45 45),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u48 Z2409 48),Z7003,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),(R (R Z4647 u45 45) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1582 93),(R Z5486 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2507,(R (R Z7133 u28 28) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),(R Z4837 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5703,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2746,Z7439,Z2746,Z2746⟩⟩,⟨⟨Z386,(R Z4103 u14 14),Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z4996 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1914,Z6752,Z1914,Z1914⟩,⟨(R u57 Z2939 57),(R Z7647 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,Z4362,Z557,Z557⟩,⟨(R Z1365 u28 28),(R Z5319 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,(R Z6878 u108 108),Z2194,Z2194⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z807 u112 112),Z4700,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1639,Z5594,Z1639,Z1639⟩,⟨Z2560,Z7204,Z2560,Z2560⟩⟩,⟨⟨(R u102 Z289 102),Z3885,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1017 84),(R Z4878 u45 45),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1805,Z5807,Z1805,Z1805⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7471,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z436,Z4231,Z436,Z436⟩,⟨(R Z1203 u20 20),(R (R Z5034 u14 14) u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R Z6783 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R (R Z7737 u28 28) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4462,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1422 84),Z5361,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2237 u108 108),Z6931,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z4730 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z5638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R Z7256 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z4014,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1072,(R Z4922 u14 14),Z1072,Z1072⟩,⟨Z1827,(R Z5832 u45 45),Z1827,Z1827⟩,⟨Z2848,(R Z7524 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u106 Z484 106),(R Z4282 u45 45),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1232,(R Z5200 u45 45),Z1232,Z1232⟩,⟨(R u71 Z2022 71),Z6815,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7765 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),Z4508,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1439,Z5406,Z1439,Z1439⟩,⟨Z2332,Z6979,Z2332,Z2332⟩,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4790,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5681 u45 45),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2671 52),Z7347,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4058 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1124,(R Z4954 u14 14),Z1124,Z1124⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5868 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u52 Z2885 52),(R Z7594 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z529,Z4318,Z529,Z529⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5286 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6847 u28 28),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3301 126),(R Z7819 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4625 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5445,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2449 u112 112),(R Z7018 u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 Z777 48),Z4679,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u93 Z1591 93),Z5497,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2524 57),(R Z7167 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,Z4844,Z958,Z958⟩,⟨Z1770,(R Z5707 u127 127),Z1770,Z1770⟩,⟨Z2761,(R Z7444 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z396 1),(R Z4115 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1169 71),(R Z5000 u14 14),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1956 102),Z6757,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2947 57),(R Z7690 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4367 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1376,Z5325,Z1376,Z1376⟩,⟨Z2207,Z6905,Z2207,Z2207⟩,Z3353⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z811,(R Z4706 u127 127),Z811,Z811⟩,⟨Z1643,(R Z5617 u45 45),Z1643,Z1643⟩,⟨Z2596,Z7220,Z2596,Z2596⟩⟩,⟨⟨(R u102 Z293 102),(R Z3974 u14 14),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4882 u45 45) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1815,Z5814,Z1815,Z1815⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7482,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4246,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1212,(R Z5044 u14 14),Z1212,Z1212⟩,⟨(R u7 Z1993 7),Z6790,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),(R Z7743 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4478,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1426,Z5385,Z1426,Z1426⟩,⟨Z2241,(R Z6942 u108 108),Z2241,Z2241⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z4735 u14 14),Z864,Z864⟩,⟨(R u65 Z1689 65),Z5644,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,Z7264,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z4931 u14 14),Z1082,Z1082⟩,⟨Z1831,(R (R Z5836 u45 45) u127 127),Z1831,Z1831⟩,⟨Z2857,(R Z7548 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z493,Z4294,Z493,Z493⟩,⟨(R u57 Z1250 57),Z5235,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2053 u38 38),Z6822,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7781,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z683,(R Z4590 u45 45),Z683,Z683⟩,⟨(R u93 Z1481 93),Z5410,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6988 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3446⟩⟩,⟨⟨⟨Z163,Z3809,Z163,Z163⟩,⟨Z908,Z4796,Z908,Z908⟩,⟨(R u106 Z1740 106),(R Z5685 u45 45),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2678 52),(R Z7392 u108 108),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4064 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1128,(R Z4963 u14 14),Z1128,Z1128⟩,⟨(R (R Z1869 u108 108) u116 116),Z6716,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2907,Z7604,Z2907,Z2907⟩⟩,⟨⟨Z540,Z4324,Z540,Z540⟩,⟨Z1326,(R Z5290 u45 45),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z6853,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3317,Z7826,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),(R Z4630 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5451,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2453 u127 127),(R Z7027 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z4638 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1562,Z5476,Z1562,Z1562⟩,⟨(R u48 Z2461 48),(R Z7072 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),Z4808,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5696,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7416,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4075 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z4985 u14 14),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1898 102),(R Z6738 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2924,Z7622,Z2924,Z2924⟩⟩,⟨⟨Z546,Z4347,Z546,Z546⟩,⟨(R Z1339 u122 122),Z5305,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2171 106),Z6863,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3323,(R Z7843 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,Z4688,Z790,Z790⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5505 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z7192 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z268 u14 14),Z3868,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1001 84),(R Z4868 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,(R Z5794 u45 45),Z1791,Z1791⟩,⟨(R Z2770 u125 125),(R Z7452 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4191,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5026 u14 14),Z1182,Z1182⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6769 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2961 121),Z7717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,(R Z4439 u45 45),Z575,Z575⟩,⟨Z1388,Z5349,Z1388,Z1388⟩,⟨Z2226,Z6920,Z2226,Z2226⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z827 1),Z4716,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1653,(R Z5624 u127 127),Z1653,Z1653⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7248 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3990,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R Z4893 u127 127),Z1053,Z1053⟩,⟨Z1820,(R Z5825 u45 45),Z1820,Z1820⟩,⟨Z2833,Z7503,Z2833,Z2833⟩⟩,⟨⟨(R u106 Z476 106),Z4262,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1221 84),(R (R Z5050 u14 14) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2010 71),(R Z6802 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),(R Z7751 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z628 93),Z4492,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1431 84),(R Z5393 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2251,Z6964,Z2251,Z2251⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R u84 Z891 84),(R Z4746 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1700 65),(R Z5672 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z7277,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4036,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4944 u14 14) u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1836,Z5857,Z1836,Z1836⟩,⟨(R Z2873 u127 127),Z7587,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z517,Z4300,Z517,Z517⟩,⟨(R u121 Z1271 121),Z5253,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2072 102),(R Z6839 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3208 126),Z7797,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z702 u110 110),Z4604,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5415,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2401,(R Z6996 u28 28),Z2401,Z2401⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),(R Z4643 u45 45),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u29 29),(R Z5483 u45 45),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u48 (R u46 Z2469 46) 48),(R Z7097 u28 28),(R u48 (R u46 Z2469 46) 48),(R u48 (R u46 Z2469 46) 48)⟩⟩,⟨⟨(R u84 Z187 84),Z3833,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z943,(R Z4830 u45 45),Z943,Z943⟩,⟨(R u106 Z1753 106),Z5700,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7424 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4092 u14 14) u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R Z4990 u14 14) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1903 102),Z6749,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2928,Z7642,Z2928,Z2928⟩⟩,⟨⟨Z551,Z4355,Z551,Z551⟩,⟨(R Z1362 u28 28),(R Z5311 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6868,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z801,Z4696,Z801,Z801⟩,⟨Z1634,(R Z5590 u45 45),Z1634,Z1634⟩,⟨(R u121 Z2550 121),Z7199,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u102 Z286 102),Z3882,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 Z1008 84),Z4874,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1796,Z5804,Z1796,Z1796⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7461,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4222 u45 45),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,(R (R Z5031 u14 14) u45 45),Z1197,Z1197⟩,⟨Z1977,Z6779,Z1977,Z1977⟩,⟨Z3018,(R Z7734 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z584,Z4452,Z584,Z584⟩,⟨Z1392,Z5358,Z1392,Z1392⟩,⟨Z2233,Z6926,Z2233,Z2233⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z4724,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R Z5629 u45 45),Z1657,Z1657⟩,⟨(R u52 Z2623 52),(R Z7252 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1060 93),Z4901,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u52 Z1824 52),(R Z5829 u45 45),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2840,(R Z7518 u108 108),Z2840,Z2840⟩⟩,⟨⟨Z480,Z4267,Z480,Z480⟩,⟨(R u84 Z1225 84),(R (R Z5056 u14 14) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),Z6811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),(R Z7760 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4502,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1436,Z5403,Z1436,Z1436⟩,⟨(R u48 Z2261 48),Z6975,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3795,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),Z4772,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1706,Z5677,Z1706,Z1706⟩,⟨(R u52 Z2667 52),Z7301,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4044,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R Z4949 u14 14),Z1114,Z1114⟩,⟨Z1848,(R Z5862 u127 127),Z1848,Z1848⟩,⟨(R Z2877 u127 127),(R Z7591 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z523,Z4308,Z523,Z523⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5277 u45 45),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2097 57),(R Z6843 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7808 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4616,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5437,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2438,(R Z7005 u108 108),Z2438,Z2438⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,(R (R Z4648 u45 45) u127 127),Z758,Z758⟩,⟨Z1584,(R (R Z5487 u45 45) u127 127),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z7141 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),Z4840,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1757 102),(R Z5704 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2748,(R Z7440 u108 108),Z2748,Z2748⟩⟩,⟨⟨Z387,(R Z4107 u14 14),Z387,Z387⟩,⟨(R u71 Z1163 71),(R Z4997 u14 14),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1923,Z6753,Z1923,Z1923⟩,⟨(R u57 Z2941 57),(R Z7649 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z559,Z4363,Z559,Z559⟩,⟨(R Z1366 u28 28),Z5321,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2196,(R Z6880 u108 108),Z2196,Z2196⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z808 u112 112),Z4702,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1640,Z5595,Z1640,Z1640⟩,⟨(R u52 Z2564 52),(R Z7211 u108 108),(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z290,Z3886,Z290,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4879 u45 45),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1808,Z5808,Z1808,Z1808⟩,⟨(R u126 Z2813 126),(R Z7475 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨(R Z1205 u20 20),(R (R (R Z5035 u14 14) u45 45) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1987 7),Z6786,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z7738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4464,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1423,(R Z5362 u127 127),Z1423,Z1423⟩,⟨(R Z2238 u108 108),Z6934,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z4731 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5640,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z7258,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),(R Z4018 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,(R Z4924 u14 14),Z1076,Z1076⟩,⟨(R u52 Z1828 52),(R Z5833 u45 45),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2852,(R Z7526 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u106 Z485 106),(R Z4283 u45 45),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1235,Z5202,Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z6817,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3104,(R Z7767 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z647,(R Z4510 u127 127),Z647,Z647⟩,⟨(R u84 Z1440 84),(R Z5407 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2334,(R Z6982 u28 28),Z2334,Z2334⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),(R Z4791 u45 45),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1736 u42 42),(R Z5682 u45 45),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u52 Z2672 52),(R Z7356 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4059 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,(R (R Z4958 u14 14) u45 45),Z1125,Z1125⟩,⟨(R Z1866 u108 108),Z5869,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2888,(R Z7596 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z532,Z4319,Z532,Z532⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5287 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6849,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3303 126),Z7820,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4626 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),(R Z5446 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2450 u112 112) u127 127),Z7021,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 Z778 48),Z4682,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1604 u127 127),(R Z5498 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2525 57),Z7182,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z4845,Z969,Z969⟩,⟨Z1773,(R Z5790 u45 45),Z1773,Z1773⟩,⟨Z2764,(R Z7446 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R Z4116 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R (R Z5001 u14 14) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1957 102),Z6758,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7692 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z570 u28 28),Z4422,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1378,Z5340,Z1378,Z1378⟩,⟨Z2210,Z6906,Z2210,Z2210⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z4708 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1644,Z5619,Z1644,Z1644⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7223 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z294,(R Z3976 u14 14),Z294,Z294⟩,⟨(R (R u84 Z1022 84) u116 116),Z4889,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1816,(R Z5815 u127 127),Z1816,Z1816⟩,⟨Z2825,(R Z7483 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z467,Z4247,Z467,Z467⟩,⟨(R u84 Z1213 84),(R Z5045 u14 14),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),Z6792,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R (R Z7744 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4479,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1427,Z5386,Z1427,Z1427⟩,⟨(R u48 Z2247 48),(R Z6949 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,(R Z4739 u14 14),Z873,Z873⟩,⟨(R u65 Z1692 65),(R Z5646 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7265,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z4934 u14 14),Z1088,Z1088⟩,⟨(R u52 Z1832 52),(R (R Z5837 u45 45) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2858,(R Z7561 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z497,Z4295,Z497,Z497⟩,⟨(R u57 Z1251 57),(R Z5239 u45 45),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u102 Z2057 102),(R Z6829 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7787 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z689,(R Z4591 u45 45),Z689,Z689⟩,⟨(R u93 Z1485 93),(R Z5411 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6991,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z4797,Z909,Z909⟩,⟨Z1741,(R (R Z5686 u45 45) u127 127),Z1741,Z1741⟩,⟨(R u52 Z2680 52),Z7404,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4070 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z4964 u14 14),Z1129,Z1129⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6721 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2912,Z7605,Z2912,Z2912⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨Z1328,(R (R Z5291 u45 45) u127 127),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z7827 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),(R Z4631 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),Z5452,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u48 (R u46 Z2455 46) 48),(R Z7043 u28 28),(R u48 (R u46 Z2455 46) 48),(R u48 (R u46 Z2455 46) 48)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R Z4639 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1563,Z5478,Z1563,Z1563⟩,⟨(R u48 Z2463 48),Z7073,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u84 Z183 84),Z3829,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),Z4811,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1750 102),(R Z5697 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,Z7418,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z365 71),(R Z4086 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z4986 u14 14),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1899 102),Z6739,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2925 u116 116),(R Z7627 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z547,Z4348,Z547,Z547⟩,⟨Z1341,(R Z5306 u127 127),Z1341,Z1341⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6864,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3326,(R Z7845 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,(R Z4690 u127 127),Z795,Z795⟩,⟨(R (R Z1630 u30 30) u64 64),Z5506,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z7193,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3875,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1002 84),Z4870,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1792,(R (R Z5795 u45 45) u127 127),Z1792,Z1792⟩,⟨(R Z2771 u125 125),Z7456,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,(R Z5027 u14 14),Z1184,Z1184⟩,⟨(R (R u102 Z1974 102) u110 110),Z6770,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2962 121),(R Z7723 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,Z4447,Z577,Z577⟩,⟨Z1389,Z5354,Z1389,Z1389⟩,⟨Z2228,(R Z6922 u28 28),Z2228,Z2228⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z4719 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,(R Z5626 u45 45),Z1654,Z1654⟩,⟨Z2613,(R Z7249 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z3998,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1054 93),Z4895,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u52 Z1821 52),(R Z5826 u45 45),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2834,(R Z7508 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z477,Z4263,Z477,Z477⟩,⟨Z1222,(R Z5052 u14 14),Z1222,Z1222⟩,⟨(R u71 Z2012 71),Z6803,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z7753 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z629,Z4494,Z629,Z629⟩,⟨Z1433,(R Z5394 u45 45),Z1433,Z1433⟩,⟨Z2252,Z6965,Z2252,Z2252⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),(R Z4748 u14 14),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1701 65),Z5674,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z7283 u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4038,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R Z4946 u14 14),Z1103,Z1103⟩,⟨(R u52 Z1837 52),Z5858,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2874,(R Z7588 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z519,Z4302,Z519,Z519⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5255,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2075,(R Z6840 u28 28),Z2075,Z2075⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7798,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4610,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5417 u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u48 Z2406 48),(R (R Z6997 u28 28) u108 108),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z4644 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1580 93),(R Z5484 u45 45),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u48 Z2472 48),(R Z7103 u108 108),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z189,Z3835,Z189,Z189⟩,⟨(R u84 Z944 84),Z4832,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1754,(R Z5701 u127 127),Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7430 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4099 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z4993 u14 14),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1905 102),Z6750,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2929 u116 116),(R Z7645 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z553,Z4358,Z553,Z553⟩,⟨(R Z1363 u28 28),(R Z5312 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6870 u108 108),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z805,Z4698,Z805,Z805⟩,⟨Z1635,Z5592,Z1635,Z1635⟩,⟨(R u121 Z2551 121),Z7201,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R u84 Z1010 84),(R Z4875 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1797,Z5805,Z1797,Z1797⟩,⟨(R u126 Z2807 126),Z7469,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4223 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1198,(R (R Z5032 u14 14) u45 45),Z1198,Z1198⟩,⟨(R u7 Z1981 7),Z6780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z7735 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z586,Z4454,Z586,Z586⟩,⟨Z1393,Z5359,Z1393,Z1393⟩,⟨Z2234,(R Z6928 u108 108),Z2234,Z2234⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z4726 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,(R Z5630 u45 45),Z1658,Z1658⟩,⟨Z2626,(R (R Z7253 u28 28) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1064 93),(R Z4902 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1825,(R Z5830 u45 45),Z1825,Z1825⟩,⟨Z2842,Z7521,Z2842,Z2842⟩⟩,⟨⟨(R u106 Z481 106),Z4278,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1226 84),Z5193,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2019 71),Z6812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u127 127),(R Z7762 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u93 Z637 93),Z4504,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1437 84),Z5404,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2262,Z6976,Z2262,Z2262⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3799,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4776 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨(R u52 Z2668 52),(R Z7322 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4046 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1119,(R Z4950 u14 14),Z1119,Z1119⟩,⟨Z1851,Z5866,Z1851,Z1851⟩,⟨Z2878,(R Z7592 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z525,(R Z4310 u127 127),Z525,Z525⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5280,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2099 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7816,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4618 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5438,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2440,Z7009,Z2440,Z2440⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z768 48),Z4674,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1585,Z5494,Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R Z7154 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),(R Z4841 u45 45),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z1758 106),Z5705,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,Z7441,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z389 1),(R Z4111 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z4998 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1951 102),(R Z6754 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2945 57),Z7677,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z561,Z4364,Z561,Z561⟩,⟨Z1373,Z5323,Z1373,Z1373⟩,⟨Z2198,Z6901,Z2198,Z2198⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z809 u112 112),Z4703,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1641,Z5596,Z1641,Z1641⟩,⟨(R u52 Z2576 52),(R Z7217 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u102 Z291 102),Z3895,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4880 u45 45),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1813,(R Z5810 u127 127),Z1813,Z1813⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7479 u108 108),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z443,Z4239,Z443,Z443⟩,⟨(R Z1207 u20 20),(R Z5042 u14 14),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),Z6788,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z7740 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4466 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1424,(R Z5382 u45 45),Z1424,Z1424⟩,⟨(R Z2239 u108 108),Z6939,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4732 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1677 1),Z5641,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2655,(R Z7261 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),(R Z4019 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z4925 u14 14),Z1077,Z1077⟩,⟨Z1829,(R (R Z5834 u45 45) u127 127),Z1829,Z1829⟩,⟨Z2854,(R Z7528 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u106 Z486 106),Z4290,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1239 57),Z5205,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,(R Z6819 u28 28),Z2030,Z2030⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7778 u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z679,(R Z4511 u127 127),Z679,Z679⟩,⟨Z1443,Z5408,Z1443,Z1443⟩,⟨Z2336,Z6983,Z2336,Z2336⟩,Z3443⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,⟨(R u84 Z906 84),Z4793,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5683 u45 45),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u52 Z2674 52),(R Z7357 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4062 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1126,(R Z4960 u14 14),Z1126,Z1126⟩,⟨(R Z1867 u116 116),(R Z5872 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2897 52),(R Z7601 u108 108),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z535,Z4322,Z535,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5288 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6850,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3305 126),Z7822,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4627 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),Z5448,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7024,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u14 14),Z4683,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1606,Z5500,Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z7188,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),Z4846,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,(R Z5791 u45 45),Z1787,Z1787⟩,⟨(R Z2766 u125 125),(R Z7448 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4118 u14 14) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1172 71),(R (R Z5021 u14 14) u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z1962 102),(R Z6760 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2955 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4424,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1379,(R Z5344 u45 45),Z1379,Z1379⟩,⟨Z2212,(R Z6907 u28 28),Z2212,Z2212⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z4711,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z5620,Z1649,Z1649⟩,⟨(R (R Z2608 u116 116) u122 122),Z7224,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3984,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,Z4890,Z1023,Z1023⟩,⟨Z1817,(R Z5816 u127 127),Z1817,Z1817⟩,⟨Z2826,(R Z7485 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u106 Z470 106),Z4248,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1215 84),(R (R Z5046 u14 14) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),(R Z6796 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),(R Z7745 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4480,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u84 Z1428 84),Z5387,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u48 Z2248 48),Z6950,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z4742 u14 14),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5649 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7273,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4935 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨Z2863,Z7565,Z2863,Z2863⟩⟩,⟨⟨Z503,Z4297,Z503,Z503⟩,⟨(R u121 Z1265 121),Z5249,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2059 102),Z6832,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z7788,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z690,Z4598,Z690,Z690⟩,⟨(R u93 Z1487 93),Z5412,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z915,Z4801,Z915,Z915⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5693,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 Z2683 52),Z7406,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4071 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z4979 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,Z6722,Z1871,Z1871⟩,⟨Z2913,Z7612,Z2913,Z2913⟩⟩,⟨⟨Z543,(R Z4338 u45 45),Z543,Z543⟩,⟨(R Z1336 u122 122),Z5300,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2125 121),Z6856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z7829 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z4632 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),(R Z5453 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z7044,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R Z4640 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1572,(R Z5480 u127 127),Z1572,Z1572⟩,⟨(R u48 (R u46 Z2465 46) 48),Z7075,(R u48 (R u46 Z2465 46) 48),(R u48 (R u46 Z2465 46) 48)⟩⟩,⟨⟨(R u84 Z184 84),Z3830,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),Z4826,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1751 102),Z5698,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2735,(R Z7419 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4090 u14 14) u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z4988 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1900 102),Z6741,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2926 u116 116),Z7634,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z548,Z4350,Z548,Z548⟩,⟨Z1355,(R Z5309 u127 127),Z1355,Z1355⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z6865 u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3327,Z7847,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z796,(R Z4691 u127 127),Z796,Z796⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5508 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z7195,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3880,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1004 84),Z4871,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1793,Z5802,Z1793,Z1793⟩,⟨(R u126 Z2800 126),(R Z7457 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1191,(R (R Z5028 u14 14) u127 127),Z1191,Z1191⟩,⟨(R (R u102 Z1975 102) u110 110),Z6772,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2963 121),(R Z7729 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z578,Z4450,Z578,Z578⟩,⟨Z1390,(R Z5355 u45 45),Z1390,Z1390⟩,⟨Z2230,Z6923,Z2230,Z2230⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4722,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,(R Z5627 u45 45),Z1655,Z1655⟩,⟨(R u52 Z2619 52),(R Z7250 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4000,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,Z4899,Z1056,Z1056⟩,⟨Z1822,(R (R Z5827 u45 45) u127 127),Z1822,Z1822⟩,⟨Z2836,(R Z7512 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z478,Z4265,Z478,Z478⟩,⟨Z1223,(R Z5054 u14 14),Z1223,Z1223⟩,⟨(R u71 Z2013 71),Z6806,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),(R (R Z7755 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u93 Z631 93),Z4495,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1434 84),(R Z5395 u45 45),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u48 Z2259 48),(R Z6972 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),(R Z4749 u14 14),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),Z5675,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z7287 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,⟨Z1105,(R Z4947 u14 14),Z1105,Z1105⟩,⟨(R u52 Z1838 52),Z5860,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2875 u127 127),(R Z7589 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z520,Z4303,Z520,Z520⟩,⟨(R u121 Z1276 121),Z5256,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u112 112),(R Z6841 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3231,(R Z7799 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z704 u110 110),Z4611,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5431,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u48 Z2407 48),(R Z7000 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z4646 u45 45) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1581 93),(R Z5485 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7132 u28 28),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R u84 Z945 84),Z4836,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5702,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7437,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4102 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R (R Z4994 u14 14) u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1911,Z6751,Z1911,Z1911⟩,⟨(R Z2930 u116 116),(R Z7646 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z555,Z4359,Z555,Z555⟩,⟨(R Z1364 u28 28),Z5315,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2189,(R Z6874 u108 108),Z2189,Z2189⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z806 u112 112),Z4699,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1638,Z5593,Z1638,Z1638⟩,⟨Z2556,Z7203,Z2556,Z2556⟩⟩,⟨⟨(R u102 Z288 102),Z3884,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1013 84),(R Z4877 u45 45),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1799,(R Z5806 u127 127),Z1799,Z1799⟩,⟨(R u126 Z2809 126),(R Z7470 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4224 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,(R (R Z5033 u14 14) u45 45),Z1202,Z1202⟩,⟨(R u7 Z1984 7),Z6782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z7736 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z593,Z4458,Z593,Z593⟩,⟨Z1421,Z5360,Z1421,Z1421⟩,⟨(R Z2236 u108 108),Z6929,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z4727 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R Z5631 u45 45) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7254 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1067 93),(R Z4903 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u52 Z1826 52),(R (R Z5831 u45 45) u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2843,(R Z7522 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u106 Z482 106),Z4279,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1227 84),Z5196,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2021 71),(R Z6814 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,(R (R Z7763 u28 28) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u93 Z641 93),Z4506,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1438 84),Z5405,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2266 u42 42),(R Z6978 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3800,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4787,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5679 u127 127),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u52 Z2669 52),Z7337,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4055 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1123,(R (R Z4951 u14 14) u127 127),Z1123,Z1123⟩,⟨Z1857,(R Z5867 u127 127),Z1857,Z1857⟩,⟨(R u52 Z2884 52),(R (R Z7593 u28 28) u108 108),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z526,(R Z4311 u127 127),Z526,Z526⟩,⟨Z1288,Z5282,Z1288,Z1288⟩,⟨(R (R Z2105 u42 42) u45 45),(R Z6845 u28 28),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7818,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4619 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5441,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7016,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z776 48),Z4675,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u93 Z1590 93),Z5496,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2518 57),Z7155,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),Z4843,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1765,(R Z5706 u127 127),Z1765,Z1765⟩,⟨Z2758,Z7443,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z392 1),(R Z4114 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z4999 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1954 102),Z6755,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2946 57),(R Z7688 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z564,(R Z4366 u127 127),Z564,Z564⟩,⟨Z1374,Z5324,Z1374,Z1374⟩,⟨Z2204,Z6903,Z2204,Z2204⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z810 u112 112),Z4704,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1642,(R Z5597 u127 127),Z1642,Z1642⟩,⟨(R (R Z2585 u54 54) u58 58),Z7218,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3899 u14 14),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4881 u45 45),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,Z5812,Z1814,Z1814⟩,⟨(R u126 Z2816 126),Z7480,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z454,Z4243,Z454,Z454⟩,⟨(R u84 Z1209 84),(R Z5043 u14 14),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),(R Z6789 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),(R Z7741 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4477,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1425 84),Z5384,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2240 u108 108),Z6941,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z4734 u14 14),Z859,Z859⟩,⟨(R u1 Z1678 1),(R Z5642 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2656,Z7262,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),(R Z4020 u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,(R (R Z4929 u14 14) u45 45),Z1079,Z1079⟩,⟨(R u52 Z1830 52),(R Z5835 u45 45),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2855,(R Z7530 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z487,Z4291,Z487,Z487⟩,⟨(R u57 Z1245 57),(R Z5214 u45 45),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2047 48),Z6820,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7779,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z680,(R Z4512 u127 127),Z680,Z680⟩,⟨(R u93 Z1476 93),Z5409,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2339,Z6985,Z2339,Z2339⟩,Z3445⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3806,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,Z4795,Z907,Z907⟩,⟨(R u102 Z1739 102),(R Z5684 u45 45),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2677 52),(R Z7388 u108 108),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4063 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,(R Z4961 u14 14),Z1127,Z1127⟩,⟨(R (R Z1868 u108 108) u116 116),Z6714,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7602,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z538,Z4323,Z538,Z538⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5289 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6852 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7823 u108 108),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4628 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),Z5449,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2452 u112 112) u127 127),Z7026,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z785,Z4686,Z785,Z785⟩,⟨Z1614,(R Z5502 u127 127),Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z7189,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),Z4847,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,(R Z5792 u45 45),Z1788,Z1788⟩,⟨(R Z2767 u125 125),(R (R Z7449 u28 28) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4119 u14 14) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R Z5023 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1963 102),Z6761,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2956 121),(R Z7694 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z573,Z4434,Z573,Z573⟩,⟨Z1384,Z5346,Z1384,Z1384⟩,⟨Z2213,Z6910,Z2213,Z2213⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z4714,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,Z5621,Z1650,Z1650⟩,⟨(R (R Z2610 u116 116) u122 122),Z7227,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3986,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1044 u29 29),Z4891,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1818,(R Z5823 u45 45),Z1818,Z1818⟩,⟨Z2827,(R Z7491 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z472,(R Z4251 u127 127),Z472,Z472⟩,⟨(R u84 Z1219 84),(R Z5048 u14 14),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),Z6797,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),(R Z7749 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4484 u45 45),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1429 84),(R Z5391 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u48 Z2249 48),(R Z6955 u108 108),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R (R Z4743 u14 14) u45 45),Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z5651 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z7274 u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4031,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4940 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1834 52),Z5855,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2864,(R Z7568 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z514,Z4298,Z514,Z514⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5250 u45 45),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u102 Z2068 102),(R Z6835 u108 108),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3201 126),(R Z7791 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z700 u110 110),Z4599,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u93 Z1490 93),Z5413,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3472⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3824,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z917,(R Z4805 u45 45),Z917,Z917⟩,⟨(R u102 Z1744 102),Z5694,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7407 u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4072 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z4982 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6724,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2914,(R Z7614 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z544,(R Z4339 u45 45),Z544,Z544⟩,⟨(R Z1337 u122 122),Z5301,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 Z2126 121),Z6858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z7834,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z733 71),(R Z4634 u45 45),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,(R Z5473 u45 45),Z1553,Z1553⟩,⟨(R u48 (R u46 Z2458 46) 48),(R Z7049 u108 108),(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33276 ok33276)
