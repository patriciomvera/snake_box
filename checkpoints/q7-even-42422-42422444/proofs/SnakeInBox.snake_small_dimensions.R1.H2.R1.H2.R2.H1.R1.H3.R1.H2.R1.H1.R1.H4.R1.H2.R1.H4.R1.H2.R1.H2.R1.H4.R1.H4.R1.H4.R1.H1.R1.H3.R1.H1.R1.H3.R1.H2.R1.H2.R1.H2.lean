import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s29361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 8191210153817619808312) (lf 57349)) (node (lf 6912663591) (lf 117661435084876) (lf 6912663591) (lf 6912663591)) (node (lf 97926090784102505085681668) (lf 6051162634893771505672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 7453232284685629177876) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 109960357789828) (lf 900805696709787676) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292621) (lf 9150485866255372320796) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829174317131) (lf 6125057697579801018376) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411994831) (lf 7305739397988488773654) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1035933476740448320) (lf 1812111379) (lf 1812111379)) (node (lf 11363446580124630417428) (lf 9150666023434607001652) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14295916739) (lf 909801898499457032) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 972867685371379744) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325083) (lf 9150666030031676768320) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 765688909446594572) (lf 14564368585) (lf 14564368585)) (node (lf 3359031) (lf 972867686445547556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335429) (lf 3252619) (lf 7969876249829001691198) (lf 1335429)) (node (lf 3288653833) (lf 126458199326806) (lf 3288653833) (lf 3288653833)) (node (lf 8412634141899923931268) (lf 6124985639985762959368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 7305766418486741418004) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 1026915282100977708) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 9150395803058917769260) (lf 4228243495) (lf 4228243495)) (node (lf 1495237412451287052) (lf 7305658325498614562824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1666396739890462770) (lf 855768595756744730) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 29139004465171) (lf 1026932874555457612) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 864791192469504054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 909828284765110304) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 9150639012831959007304) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 7305793435686459179020) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162439) (lf 7305739406784581795878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 11543863340) (lf 1071965570348154950) (lf 4630585349)) (node (lf 10920940896786177097736) (lf 131957099724906) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 127008023044291) (lf 6272568599774962565128) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047258185) (lf 999880488116797460) (lf 7047258185) (lf 7047258185))) (node (node (lf 647199) (lf 1116991672963498036) (lf 647199) (lf 647199)) (node (lf 7583703085) (lf 954857687458938924) (lf 7583703085) (lf 7583703085)) (node (lf 1827023) (lf 7305703361494888349704) (lf 1827023) (lf 1827023)) (node (lf 7986798679) (lf 7453232287984164061210) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632915856606773254) (lf 1053968765970890854) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 9150485882748046737466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 7010456379322219577356) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195163) (lf 6789149506826970382372) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 136351656640566) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299262110) (lf 9150566961834990714964) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1004422578034032798) (lf 675621314945531924) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490125) (lf 891803992664358950) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 14362001419) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 8043591149838238384156) (lf 129205167022243) (lf 129205167022243)) (node (lf 57729259970569) (lf 6789095448238279049224) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857655943338) (lf 82470351667222) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7600842271574581133446) (lf 900822189384204346) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 8855301945472603127860) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 7969849198544423469064) (lf 13758963857) (lf 13758963857)) (node (lf 16712122552) (lf 828747000811290650) (lf 16712122552) (lf 16712122552))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 9150503900445091135552) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 76972793528332) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 7453277329477995986980) (lf 3162411) (lf 3162411))) (node (node (lf 6778429477) (lf 126456722931776) (lf 6778429477) (lf 6778429477)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 882786895388737556) (lf 15772442787) (lf 15772442787)) (node (lf 3490139) (lf 909820590197129258) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548869) (lf 3457387) (lf 882806689014251576) (lf 548869)) (node (lf 127005875298467) (lf 131955086458956) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907571876035) (lf 6789032397843495747592) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214755541699262988326) (lf 7305676346494193844244) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 106507) (lf 1035913685262712860) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 8043744272225569259548) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291179273090748661770) (lf 7010501413119470108680) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317645164718) (lf 7305766419586253045782) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3422740499) (lf 1080969473014235200) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 7822257256844736544822) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 8781623031379431981064) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 891803990382395424) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 126455380754476) (lf 10537361549) (lf 10537361549)) (node (lf 1581243) (lf 918844283602698312) (lf 1581243) (lf 1581243)) (node (lf 1117012018962530504) (lf 7969786150348663422988) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3473723) (lf 7010528451209908797478) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3539321) (lf 972881980096708670) (lf 1335431)) (node (lf 7046750217) (lf 14362329174) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 7010429355525432049672) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 7969876226739257507860) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 1080958477629521964) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 9150422824656682041388) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 747672311913824264) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 972862187813208090) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 981902375839809622) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 1026920779055136822) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112082825364) (lf 8191020978444014092300) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326223) (lf 972881979022753824) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 1117002667207360584) (lf 69823216705591) (lf 69823216705591)) (node (lf 52232909938767) (lf 8191264172823892541452) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293511) (lf 828753597881057318) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 12214951990) (lf 999917871512141912) (lf 2483200005)) (node (lf 58826892337187) (lf 16107159664) (lf 58826892337187) (lf 58826892337187)) (node (lf 8486466154191170060422) (lf 7231799291609604079624) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 6272586621870053474326) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 918834388870463542) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 9150638997438796218412) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 792708308187611144) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7969759136447480545306) (lf 16712130743) (lf 16712130743))) (node (node (lf 118209782145171) (lf 1080992562489983082) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 954865384040333370) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 7969687071156861091852) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326235) (lf 747687705076613156) (lf 3326235) (lf 3326235))) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228145) (lf 1035944470984310868) (lf 35738356228145) (lf 35738356228145)) (node (lf 6913040483) (lf 6789095454835348815892) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 999890383721447462) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 8633913990596238000266) (lf 810733703289798684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512069) (lf 7969687068957837836296) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574827) (lf 7453223278585886048278) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 1053944576715079738) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 900818889976905780) (lf 12550840499) (lf 12550840499)) (node (lf 1974473) (lf 7305793433487435923464) (lf 1974473) (lf 1974473)) (node (lf 8523800639) (lf 855768598575562778) (lf 8523800639) (lf 8523800639))) (node (node (lf 120407060603027) (lf 117658213859356) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565532897460) (lf 954868682575216704) (lf 105565532897460) (lf 105565532897460)) (node (lf 66526426865737) (lf 7453223273088327909388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 7010591500505180471332) (lf 3309867) (lf 3309867))) (node (node (lf 125906229502117) (lf 12885934144) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235326147) (lf 1080989263351119972) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 81370840039444) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3318163) (lf 7305739412282139934768) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 891813888269008952) (lf 548875)) (node (lf 1035927981061849222) (lf 119860995244116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840344261) (lf 7453115184498247565320) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 7969786154746709934100) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155211) (lf 85771236130844) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 981870489130188828) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 7969732104954111623176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913457) (lf 891795196571336726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161191059) (lf 105562445430848) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 9150422830154240180278) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 909820588183601184) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (node (lf 1581237) (lf 954873080621727816) (lf 1581237) (lf 1581237)) (node (lf 1558297154224275482) (lf 7305739392490930634764) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 6789194543922755797030) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597579) (lf 3383707) (lf 972885278631592004) (lf 1597579)) (node (lf 3825508361) (lf 14630764634) (lf 3825508361) (lf 3825508361)) (node (lf 56630687899719) (lf 7969660047360073564168) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584161895) (lf 8191246162823429537812) (lf 7584161895) (lf 7584161895))) (node (node (lf 7527046280383705464964) (lf 864790093830291508) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 7010528434717234380808) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7305649328194964455450) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 117656200593419) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 7527136375461634375738) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 6272568601973985820684) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326229) (lf 108858631045152) (lf 3326229) (lf 3326229))) (node (node (lf 35736342749213) (lf 109963377180726) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251522628260181950494) (lf 9150611993433217990732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 8781623033578455236620) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162443) (lf 8191210143922015158310) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 8043555121041219354652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964805) (lf 8191029983444245594120) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545428901930) (lf 7305604289999667413014) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 1116987274044571692) (lf 132504104607889) (lf 132504104607889)) (node (lf 13893214409) (lf 7305739390291907379208) (lf 13893214409) (lf 13893214409)) (node (lf 1117028512710705334) (lf 7969786158045244817434) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963870385950048390) (lf 131950456062064) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136309) (lf 1026922978078392378) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804653068487) (lf 747674506507845644) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244321) (lf 7010528450110397169700) (lf 3244321) (lf 3244321))) (node (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (node (lf 12953575609) (lf 1117009264277127252) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 7453178241490100633620) (lf 15504023779) (lf 15504023779)) (node (lf 3424599) (lf 7969786166841337839658) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 16107233392) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 9150422815860589019164) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512009) (lf 747672307484590088) (lf 13490512009) (lf 13490512009)) (node (lf 110620845065368920025317422) (lf 7010510428015306260502) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 954862085505450036) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 882780300735184904) (lf 1728595) (lf 1728595)) (node (lf 1040497) (lf 8191264180520473935898) (lf 1040497) (lf 1040497))) (node (node (lf 6862900449933387776138) (lf 128653330300956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 8855464081656258527296) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900403601495457864) (lf 6789149493632830849036) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522861) (lf 8781478931584518651940) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682631049378) (lf 119860189937736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161633475) (lf 1117019159881777254) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7305649324896429572116) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 882802290967740464) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 909828286778523704) (lf 77978150488493595035746308)) (node (lf 3825524773) (lf 131955623329876) (lf 3825524773) (lf 3825524773)) (node (lf 125907840311429) (lf 5534689829625983565832) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 7305739396888977145876) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155085) (lf 864785695515344940) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1116978477951549468) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 6272640657369000624136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 738675003700281370) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 1035937874786959432) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 8412580088802280210486) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 6272559594774731063308) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244301) (lf 96764002959392) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 112162266251316) (lf 2080595991) (lf 2080595991)) (node (lf 1482909) (lf 9150611991234194735176) (lf 1482909) (lf 1482909)) (node (lf 122610245001371) (lf 8781478918390379118604) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178821) (lf 7969786164642314584102) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959367) (lf 8781560015069509140550) (lf 7158066364012550996100)) (node (lf 7046897713) (lf 128658296356966) (lf 7046897713) (lf 7046897713)) (node (lf 98531217821735768226848774) (lf 5682272789415183171592) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 909808495569223700) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253969) (lf 1026919680415924276) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 765686710423339016) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087049461892) (lf 1035953267949748324) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 8486367067296275890234) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 6051225687487578062860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 118754235842592) (lf 3277079) (lf 3277079))) (node (node (lf 10625612834976808796176) (lf 119858981978166) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 105015911309471) (lf 1053954471447314508) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070927) (lf 6789077440436839301140) (lf 14967070927) (lf 14967070927)) (node (lf 3293515) (lf 882796793409601574) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 13691347020) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 9150359765465805717532) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964745) (lf 6051225685288554807304) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411765419) (lf 693636812966674454) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 1116992772475125814) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 7084387492795500675124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174932169) (lf 828737105206640648) (lf 16174932169) (lf 16174932169)) (node (lf 66527500640313) (lf 7305739400187512029210) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 32437673631771) (lf 94568469331996) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 1116994970625966138) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 882782497342226444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260711) (lf 6789194542823244169252) (lf 3260711) (lf 3260711))) (node (node (lf 8338730055520019054755) (lf 109964048269376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115624272048) (lf 1053959969005453398) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 747678904554356756) (lf 15772475619) (lf 15772475619)) (node (lf 3342681) (lf 828755796904312874) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 1138814) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 864776898818342940) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14564270217) (lf 891787497707929608) (lf 14564270217) (lf 14564270217)) (node (lf 132507192090831) (lf 7453250300183650320406) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187977) (lf 963875882702389312) (lf 1187977) (lf 1187977)) (node (lf 6863008549520194945170) (lf 1026919679543509044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933395) (lf 891787499989942280) (lf 5704933395) (lf 5704933395)) (node (lf 925761) (lf 972862188887408666) (lf 925761) (lf 925761))) (node (node (lf 8043618172539877081226) (lf 98967589650476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 1035933475868033088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762043093) (lf 6789167508031340363788) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424565) (lf 882795693897973796) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682631049348) (lf 131954818023496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 5460866824533992112136) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909249589412) (lf 6272640663966070390804) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506533) (lf 1071953475720249392) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 90117) (lf 3539303) (lf 855785091249979448) (lf 90117)) (node (lf 56628003266595) (lf 119860458373196) (lf 56628003266595) (lf 56628003266595)) (node (lf 97926681079912863791333380) (lf 6124949611188743929864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 7969741118750436147220) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 109960827576454) (lf 954848892238331932) (lf 109960827576454) (lf 109960827576454)) (node (lf 11611234469) (lf 900805695837372444) (lf 11611234469) (lf 11611234469)) (node (lf 50032947060803) (lf 6272631650169745866760) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080995317913796814) (lf 7453313350578433622038) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3422724115) (lf 1053947874981527616) (lf 3422724115) (lf 3422724115)) (node (lf 1387137825643986964) (lf 1080962875072053300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 8781559980984648679432) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 90166933094432) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 117659287601196) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550758555) (lf 1080969472141819968) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 7010555458514021908492) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 999889284209819684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597573) (lf 3408249) (lf 882809987549134910) (lf 1597573)) (node (lf 7046832167) (lf 128657222615126) (lf 7046832167) (lf 7046832167)) (node (lf 8412670170696942895236) (lf 6272559592575707807752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 7453340371076686266388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 1026915282369413164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 810742499382820908) (lf 7449468967) (lf 7449468967)) (node (lf 182524098150412) (lf 7453232278088559411208) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023651) (lf 882790193923620890) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509587) (lf 1117004867103031372) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 900819989488533558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118761551708356) (lf 7305577262904345001996) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244303) (lf 972878680487821344) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 126455917625396) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 1053952272424058952) (lf 69823350956091) (lf 69823350956091)) (node (lf 120410617757850) (lf 882782499758440460) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211591) (lf 7453313359374526644262) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 972888577166475338) (lf 1409392645)) (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 6493929528659879837704) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 693636808134836246) (lf 8121098345) (lf 8121098345))) (node (node (lf 81605370723245044590002182) (lf 98965375664180) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 9150566939844758159404) (lf 62126769446957) (lf 62126769446957)) (node (lf 1958095) (lf 7453277314084833198088) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 7969741122048971030554) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777031044682629126) (lf 1080990363735162982) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 900822188511789114) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 7231817308207136849932) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 12214845494) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 8855464092651374805076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1827033) (lf 6051225691885624573972) (lf 1827033) (lf 1827033)) (node (lf 3375445) (lf 909818391173873702) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 14630838362) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8412526031313100505116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745161) (lf 7010456377123196321800) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207784521898) (lf 6125057705276382412822) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 981886982677020730) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 9150449850652492824628) (lf 3959857203) (lf 3959857203)) (node (lf 1974477) (lf 8191210127429340741640) (lf 1974477) (lf 1974477)) (node (lf 136905708208312) (lf 7305766421785276301338) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85232590957989897477251082) (lf 109961632350236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297269) (lf 918839885556187200) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106603593) (lf 6125057699778824273932) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195179) (lf 7969786163542802956324) (lf 3195179) (lf 3195179))) (node (node (lf 55528894341157) (lf 128655746220096) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 1035953267077333092) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 891794094777696276) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162463) (lf 972870984980430890) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 155655) (lf 3506539) (lf 7453376419664914595896) (lf 155655)) (node (lf 127005875364007) (lf 136353133035596) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289283) (lf 7010393326728413020168) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 7969759133148945661972) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 1035913685531148316) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 9150548916650155622428) (lf 11879686285) (lf 11879686285)) (node (lf 99740291233317385788735498) (lf 7231862342004387381256) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 8191210135125922136086) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 10134659219) (lf 10134659219)) (node (lf 12148170917) (lf 7896044233139708969014) (lf 12148170917) (lf 12148170917)) (node (lf 14698569923) (lf 999873891047030792) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 909818389160312864) (lf 3178761) (lf 3178761))) (node (node (lf 10537312397) (lf 131952938975276) (lf 10537312397) (lf 10537312397)) (node (lf 1532085) (lf 8412670170690432434248) (lf 1532085) (lf 1532085)) (node (lf 1794139) (lf 792710507210866700) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 7453250308979743342630) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7969885260326791331908) (lf 1597575)) (node (lf 3825606693) (lf 126458467762266) (lf 3825606693) (lf 3825606693)) (node (lf 56629748359235) (lf 7231790284410349322248) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047274597) (lf 882786897804951572) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017453136196747268) (lf 1116987274916986924) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 837764097147093036) (lf 12819243183) (lf 12819243183)) (node (lf 13758931085) (lf 8781397851398063046664) (lf 13758931085) (lf 13758931085)) (node (lf 1859763) (lf 6125057707475405668378) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645553156100) (lf 1026938371845161046) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107957911) (lf 1035927978309894198) (lf 101717107957911) (lf 101717107957911)) (node (lf 118761551593620) (lf 666609717644263436) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178773) (lf 909834881834975264) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 12080627764) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705583) (lf 9150539935839179931724) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 909804097522712588) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 8781478932684030279718) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 1071975465952804952) (lf 4630683653)) (node (lf 58827831877675) (lf 16644030584) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489772093574) (lf 7305586267904576503816) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076604459) (lf 6493947550754970746902) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 963870384875814966) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 1053936879261270060) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972615) (lf 8781442887394336833544) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 8191120065332397817882) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 1117021359777448042) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 963872583295090746) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 8191048000041778364428) (lf 122609976631495) (lf 122609976631495)) (node (lf 3473693) (lf 8781397866791225835556) (lf 3473693) (lf 3473693))) (node (node (lf 12013838499) (lf 117660227125306) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228129) (lf 1053958869493825620) (lf 35738356228129) (lf 35738356228129)) (node (lf 7181475939) (lf 7010456383720266088468) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 1071947978162110502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 8633913991695749628042) (lf 7896026204447548293148) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502125765) (lf 8191047997842755108872) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574823) (lf 738672809240461334) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1080966174210916410) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 9150503893848021368884) (lf 12148170915) (lf 12148170915)) (node (lf 1646737) (lf 7453367386077380771848) (lf 1646737) (lf 1646737)) (node (lf 8523604031) (lf 7969885237237047148570) (lf 8523604031) (lf 8523604031))) (node (node (lf 120407194820755) (lf 119857237147676) (lf 120407194820755) (lf 120407194820755)) (node (lf 1116998273120780468) (lf 963875881829974080) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691900403601495457864) (lf 7969732107153134878732) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326251) (lf 7305739405685070168100) (lf 3326251) (lf 3326251))) (node (node (lf 125905692565637) (lf 112163608428616) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624729795) (lf 1117018060370149476) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339044) (lf 6125057704176870785044) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342687) (lf 7969822198936891752496) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 8781541992974418231352) (lf 286739)) (node (lf 1035927981531652230) (lf 125358553464916) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377215173) (lf 7969624018563054534664) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 792714905257377812) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 819749699509993516) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1035913684658733084) (lf 3288719403) (lf 3288719403)) (node (lf 8634004080183119200394) (lf 8191093033839028895752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194289) (lf 909809595080851478) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403111059) (lf 918844284475113544) (lf 10403111059) (lf 10403111059)) (node (lf 12148056213) (lf 7379562420672666271798) (lf 12148056213) (lf 12148056213)) (node (lf 48933972254741) (lf 666609712812425228) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 972870983906312224) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (node (lf 1581229) (lf 981894678385999944) (lf 1581229) (lf 1581229)) (node (lf 1558297154224209946) (lf 7453313345080875483148) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309887) (lf 7010555472807673069606) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335443) (lf 1105931) (lf 999906876395864132) (lf 1335443)) (node (lf 7046897701) (lf 131956697071716) (lf 7046897701) (lf 7046897701)) (node (lf 98530627489893313900199942) (lf 8191020976244990836744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032807) (lf 891794097059708948) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980976582794) (lf 918833289358835764) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 864785694911365164) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 7305676339897124077576) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7453223280784909303834) (lf 8523817079) (lf 8523817079))) (node (node (lf 810733704834072708) (lf 117657073336406) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 7822284280641524072506) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 7453160222693544607756) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 972888576092618784) (lf 3162391) (lf 3162391))) (node (node (lf 10625612834976808796176) (lf 112162400469046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372719) (lf 8855473095452583051340) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357382309134366) (lf 5682272796012252938260) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3195211) (lf 855775195645329446) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 13422362635) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8412490002516081475612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630361895557480490) (lf 7453178242589612261398) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 1026920779927552054) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 7084369478396991160372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695949) (lf 7453313342881852227592) (lf 1695949) (lf 1695949)) (node (lf 2039929) (lf 792718203792261146) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419851398) (lf 131950724497520) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 1035930177333149754) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 765688905285763084) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277089) (lf 7453250307880231714852) (lf 3277089) (lf 3277089))) (node (node (lf 15235080355) (lf 131953878499386) (lf 15235080355) (lf 15235080355)) (node (lf 12953575601) (lf 8486484176279750525014) (lf 12953575601) (lf 12953575601)) (node (lf 15772459235) (lf 7969687075554907602964) (lf 15772459235) (lf 15772459235)) (node (lf 3178841) (lf 792726999885283370) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 837755301054070812) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 792708304429383688) (lf 14564270277) (lf 14564270277)) (node (lf 110621361578709332299202606) (lf 7305658333195195957270) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456909) (lf 900825487919087680) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8043744285419708792884) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 7453376393276635529224) (lf 5839167571) (lf 5839167571)) (node (lf 1040449) (lf 909811794104107034) (lf 1040449) (lf 1040449))) (node (node (lf 8043492070650799079562) (lf 131951865233436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136352328261812) (lf 9150611986836148224064) (lf 136352328261812) (lf 136352328261812)) (node (lf 1549304248486510664) (lf 7305658327697637818380) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3309873) (lf 7453340379872779288612) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235375299) (lf 9150666053121420951658) (lf 15235375299) (lf 15235375299)) (node (lf 15369781444) (lf 7453223277486374420500) (lf 15369781444) (lf 15369781444)) (node (lf 3391845) (lf 891809490222497840) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 972878681561825336) (lf 1106053)) (node (lf 2617548809) (lf 136353669906516) (lf 2617548809) (lf 2617548809)) (node (lf 125908377182341) (lf 5682263782215928414216) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 7969822183543728963604) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 24740957921293) (lf 864785695783780396) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154468903) (lf 6715425585324827770924) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 6494001586253917896712) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 747682203089240090) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1053952273296474184) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 8486367065097252634678) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 6493920523659648335884) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260685) (lf 855785088431357984) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 116560312827956) (lf 4228112411) (lf 4228112411)) (node (lf 1417373) (lf 1026930674659786824) (lf 1417373) (lf 1417373)) (node (lf 120410684874907) (lf 7231979437793722482700) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195205) (lf 792724800862027814) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 8191327255104513048646) (lf 1089541)) (node (lf 7046832137) (lf 131956831289446) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821735768159698950) (lf 675614713043927048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 8781559987581718446100) (lf 7584161893) (lf 7584161893))) (node (node (lf 385041) (lf 1035926879670681652) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 9150503889449974857772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 8781415865796572561416) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 6789149501329412243482) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230220957683957892) (lf 1053967666459263076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 8855301948771138011194) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038389123694614) (lf 6125012663782550487052) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293463) (lf 1071975465952673824) (lf 3293463) (lf 3293463))) (node (node (lf 1297071879269629968) (lf 125356540198966) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7084410014100092207262) (lf 9150666036628746534988) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070879) (lf 7305586274501646270484) (lf 14967070879) (lf 14967070879)) (node (lf 3342667) (lf 7453376409769309945894) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 6715425576528734748700) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259986953) (lf 6125012661583527231496) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 855766396733489174) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 100064887291958) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 9150422829054728552500) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1974479) (lf 7231979435594699227144) (lf 1974479) (lf 1974479)) (node (lf 13872496543862660726840) (lf 7453313352777456877594) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 32437539397651) (lf 98966515908636) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524816023605) (lf 9150485886046581620800) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076770979996205891734) (lf 891789696731185164) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309863) (lf 7010555471708161441828) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 9150639022727563657306) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 765693303332274196) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 7453340383171314171946) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 810733704162213916) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351104630041640972) (lf 7896107269240841109532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972888033719779464) (lf 909801896485847048) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 7305703369191469744150) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1450129) (lf 981890281211904064) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 9150620987438333214772) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 8781541966586139164680) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 8781623041275036631066) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 8855491103254022799424) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564384969) (lf 7010528436916257636364) (lf 14564384969) (lf 14564384969)) (node (lf 3473717) (lf 8191246171619522560036) (lf 3473717) (lf 3473717))) (node (node (lf 3154436131) (lf 136352864600136) (lf 3154436131) (lf 3154436131)) (node (lf 55530505183301) (lf 5534653800828964536328) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369535652) (lf 6494001592850987663380) (lf 15369535652) (lf 15369535652)) (node (lf 3539301) (lf 7231979461982978293816) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 155653) (lf 3359083) (lf 7305793459875714990136) (lf 155653)) (node (lf 88859811120685952352403462) (lf 125358016593996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 6272523563778688778248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 747678908983590932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 109960827576452) (lf 963856091224653852) (lf 109960827576452) (lf 109960827576452)) (node (lf 11611234445) (lf 9150503880653881835548) (lf 11611234445) (lf 11611234445)) (node (lf 58829979623499) (lf 6493992579054663139336) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913796782) (lf 7969822184643240591382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570207763) (lf 1053947875249963072) (lf 5570207763) (lf 5570207763)) (node (lf 1387139475112755220) (lf 1116991672091082804) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698602707) (lf 8191327221019652587528) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 792724797103849504) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 119858310889516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911211163) (lf 1116998269160849472) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026697) (lf 7305703363693911605260) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522871) (lf 1071946878650482724) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138823) (lf 3449251) (lf 891817186803892286) (lf 1138823)) (node (lf 3825524745) (lf 131955757547606) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172895966150788) (lf 6493920521460625080328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 7969849205141493235732) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 1035922481624170540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 8412535047308448284716) (lf 7449600047) (lf 7449600047)) (node (lf 13758980293) (lf 7969741112153366380552) (lf 13758980293) (lf 13758980293)) (node (lf 2023635) (lf 891797393312579610) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 1035944471856726100) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 954863185017077814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118761551708308) (lf 7453151215494289850380) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260687) (lf 101162049536032) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 9150666034429723279432) (lf 69823350956087) (lf 69823350956087)) (node (lf 999919527894007962) (lf 891789699013197836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227975) (lf 7969822193439333613606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 12080734260) (lf 999910174930747466) (lf 2483134469)) (node (lf 25841543503907) (lf 15704506474) (lf 25841543503907) (lf 25841543503907)) (node (lf 7896134315035445444742) (lf 6789077433839769534472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161865) (lf 6051225692985136201750) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187979) (lf 837769595577647158) (lf 1187979) (lf 1187979)) (node (lf 7583834161) (lf 8855464070661142249516) (lf 7583834161) (lf 7583834161)) (node (lf 13893198023) (lf 7969786148149640167432) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 8191102050933888303130) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044239291965446) (lf 1117019160754192486) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 9150503897146556252218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 7305604284502109274124) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277083) (lf 7453232293481722200100) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 860289795624386718) (lf 9150611997831264501844) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1818840) (lf 6125012668180596998164) (lf 1818840) (lf 1818840)) (node (lf 3391829) (lf 8781559997477323096102) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 8486313007608072929308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532535098123534404) (lf 7305604282303086018568) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1957999) (lf 6272631657866327261206) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 1026922978950807610) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 864790092957876276) (lf 3959873587) (lf 3959873587)) (node (lf 1679505) (lf 855758702970912776) (lf 1679505) (lf 1679505)) (node (lf 136905708208312) (lf 7969849208440028119066) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85232590957989897410068490) (lf 112160655638556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 8855392024062220468288) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 6493992581253686394892) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 792723701350400036) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565667) (lf 131954281152576) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1053967665586847844) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 909808493555613716) (lf 1876069) (lf 1876069)) (node (lf 3211615) (lf 7010591507102250238000) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 7969885253729721565240) (lf 155659)) (node (lf 819750800901554310) (lf 13691240524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840311491) (lf 7231754255613330292744) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 765693307493105684) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 1053928084040663068) (lf 352267) (lf 352267)) (node (lf 11611185293) (lf 8486484144393913319452) (lf 11611185293) (lf 11611185293)) (node (lf 129207314784459) (lf 7305649318299359805448) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 855766399552307222) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 10403094675) (lf 10403094675)) (node (lf 12416622757) (lf 8412553067204515938358) (lf 12416622757) (lf 12416622757)) (node (lf 14698569875) (lf 1071931485487693832) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 972868784883023904) (lf 3211529) (lf 3211529))) (node (node (lf 86321998758028) (lf 136350985551916) (lf 86321998758028) (lf 86321998758028)) (node (lf 1532077) (lf 8634031099575349706824) (lf 1532077) (lf 1532077)) (node (lf 52232909840411) (lf 7010591487311040937996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 8191120071929467584550) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8191246189211708604484) (lf 1204363)) (node (lf 3288637449) (lf 128657491050586) (lf 3288637449) (lf 3288637449)) (node (lf 47834058006599) (lf 7305577260705321746440) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 7453376399873705295892) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 94567060717612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 8412580083304722071596) (lf 16040468655) (lf 16040468655)) (node (lf 112713499443340) (lf 6494019600652427411464) (lf 112713499443340) (lf 112713499443340)) (node (lf 1728691) (lf 6272631660065350516762) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 1117010364392734806) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 1116992771602710582) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 107759119400992) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 954875279644983372) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451407) (lf 8781559983183671934988) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408201) (lf 7305766428382346068006) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630814725) (lf 12483387450) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 6641602571436743295004) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486466157489704943750) (lf 7453160220494521352200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 6789095455934860443670) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 963870385144250422) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 9150666019036560490540) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714439) (lf 7010591485112017682440) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7305703371390492999706) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 128652189614186) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 9150566947541339553850) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976631447) (lf 693631315408535564) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178785) (lf 6494019616045590200356) (lf 3178785) (lf 3178785))) (node (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 9150666041026793046100) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7231817312605183361044) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 7010555475006696325162) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 15436177510) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8043600157037493141532) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 693629116385280008) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 6494001593950499291158) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 1116994971498381370) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 918833288486420532) (lf 12148170899) (lf 12148170899)) (node (lf 1974417) (lf 7969876220142187741192) (lf 1974417) (lf 1974417)) (node (lf 69826438225983) (lf 8191246166121964421146) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116998273120780468) (lf 9150566950839874437184) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1549287205854937160) (lf 738667311682322444) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3440941) (lf 7453313358275015016484) (lf 3440941) (lf 3440941))) (node (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161600707) (lf 9150639029324633423974) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 6493992585651732906004) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 828759095439196208) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 7969903268128231079992) (lf 548883)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907571875973) (lf 8190984947447971807240) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 7010591491709087449108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 837764097751072812) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 9150638988642703196188) (lf 3288719399) (lf 3288719399)) (node (lf 8634058124478226456714) (lf 738665112659066888) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175186096) (lf 972859989864153110) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013723795) (lf 954873077803057159) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 7822284278442500816950) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531272257522516036) (lf 6051198665889813790732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 909823886718533664) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (node (lf 1581213) (lf 8486529204579442917448) (lf 1581213) (lf 1581213)) (node (lf 1558295504352788506) (lf 7969822179145682452492) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 85771235328007) (lf 1071964470836527172) (lf 1597587)) (node (lf 7046733833) (lf 136354743648356) (lf 7046733833) (lf 7046733833)) (node (lf 98531217785703672605851654) (lf 666607518621007880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274569) (lf 7969903248337021779988) (lf 7047274569) (lf 7047274569))) (node (node (lf 7527046286980775231620) (lf 963869285364187188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 9150485875051465343020) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 7453250292487068925960) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7969732114849716273178) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1026940571136852058) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 7896071256936496496698) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 7969669056758351577100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 999910174259494944) (lf 3211543) (lf 3211543))) (node (node (lf 1297054836638056464) (lf 116560447045686) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 106115691372703) (lf 9150621000632472748108) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658223678075989245982) (lf 675621310113693716) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244363) (lf 7305793449980110340134) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 8486276978811053899804) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 40136939708425) (lf 8781325793804024987656) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 7969687076654419230742) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 1035927979182309430) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880044) (lf 8412535051706494795828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174932173) (lf 7969822176946659196936) (lf 16174932173) (lf 16174932173)) (node (lf 8121032793) (lf 7010591495007622332442) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026205551422750854) (lf 136348502573176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524816023607) (lf 9150639005135377612858) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571270) (lf 828739301008474124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293473) (lf 7969759141945038684196) (lf 3293473) (lf 3293473))) (node (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 9150566962934502342742) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 693635713455046676) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 7010591503803715354666) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 16644137080) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 8043645193033766928412) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 828737101985218568) (lf 13490495625) (lf 13490495625)) (node (lf 110621361574202983892762670) (lf 747680008495218710) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187981) (lf 918839886428602432) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 9150548929844295155764) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 7969885227341442498568) (lf 6107603027) (lf 6107603027)) (node (lf 991345) (lf 8781559990880253329434) (lf 991345) (lf 991345))) (node (node (lf 8043618172539944263818) (lf 136349911810076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1531963) (lf 1026926276613275712) (lf 1531963) (lf 1531963)) (node (lf 1549304248486494280) (lf 7453232280287582666764) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3375413) (lf 7969849213937586257956) (lf 3375413) (lf 3375413))) (node (node (lf 1026919682161262724) (lf 126457259802696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 1117021358905032810) (lf 1613893) (lf 1613893)) (node (lf 15369781412) (lf 7969732111551181389844) (lf 15369781412) (lf 15369781412)) (node (lf 3424613) (lf 909823888732012592) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1071957873766760504) (lf 1138821)) (node (lf 7046750245) (lf 14228111444) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172896167502018) (lf 666607513789169672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 8191183112428646236180) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 24740957888517) (lf 954857688062918700) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228243499) (lf 7084360466799689891884) (lf 4228243499) (lf 4228243499)) (node (lf 42336231399437) (lf 6789149491433807593480) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 765696601867157530) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 8855301946572114755638) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530437) (lf 6789068428839538032652) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293453) (lf 882806686598234144) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 117659824472116) (lf 6375596059) (lf 6375596059)) (node (lf 864793395117523100) (lf 9150620998433449492552) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 122060489244874) (lf 7305766414088694906892) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227973) (lf 7010591501604692099110) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 10470121500) (lf 972886378143219782) (lf 872488965)) (node (lf 7046897673) (lf 136354877866086) (lf 7046897673) (lf 7046897673)) (node (lf 127007083520195) (lf 6051207670890045292552) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 972858890352525332) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647185) (lf 1053941278180196404) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8412670155297269645356) (lf 1450033) (lf 1450033)) (node (lf 1695947) (lf 6789194527430081380360) (lf 1695947) (lf 1695947)) (node (lf 8523800663) (lf 7010510430214329516058) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087519248516) (lf 1117018061242564708) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 9150449853951027707962) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 6272586616372495335436) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 6272640672762163413028) (lf 3326231) (lf 3326231))) (node (node (lf 1297071879269613584) (lf 126456051843126) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 864796144299327662) (lf 1117004866230616140) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967038159) (lf 7969669061156398088212) (lf 14967038159) (lf 14967038159)) (node (lf 3440973) (lf 7969885243834116915238) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074183301) (lf 14228217940) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 7822230220953321111580) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333745221) (lf 6272586614173472079880) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857656139978) (lf 909809593067241494) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 864793392096739386) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 8412580087702768582708) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1679561) (lf 7305766411889671651336) (lf 1679561) (lf 1679561)) (node (lf 136905775325369) (lf 7969822186842263846938) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738724379) (lf 100066027552796) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 900825487046672448) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061472918) (lf 909804095509102604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408169) (lf 7231916400593078714404) (lf 3408169) (lf 3408169))) (node (node (lf 3557138469) (lf 117660629778496) (lf 3557138469) (lf 3557138469)) (node (lf 4765294659) (lf 1117012562812010586) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 828743699054985236) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 8781505956480817807402) (lf 3440987) (lf 3440987)))) (node (node (node (lf 900799099506311300) (lf 819740903416971292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 8043681221830785957916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 972852292208558088) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 792716004769005590) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 1026926277485690944) (lf 1204243) (lf 1204243)) (node (lf 1387139475112869924) (lf 1035926878798266420) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430150867) (lf 7969903241739952013320) (lf 14430150867) (lf 14430150867)) (node (lf 3195139) (lf 747687700647411744) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 9150639008433912496192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885015) (lf 7453250294686092181516) (lf 16711885015) (lf 16711885015)) (node (lf 3506485) (lf 891802893152731172) (lf 3506485) (lf 3506485))) (node (node (lf 3691307043) (lf 13422805064) (lf 3691307043) (lf 3691307043)) (node (lf 55531042054213) (lf 5682227753418909384712) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 6789149498030877360148) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 7305766438277950718008) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7969876246530466807864) (lf 286725)) (node (lf 100617059360931) (lf 126457528238156) (lf 100617059360931) (lf 100617059360931)) (node (lf 117111478853827) (lf 6493884492663606050824) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798886) (lf 8781397857995132813332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1138699) (lf 1026906486276390940) (lf 1138699) (lf 1138699)) (node (lf 11879686309) (lf 954848891365916700) (lf 11879686309) (lf 11879686309)) (node (lf 99739700883462732043010058) (lf 6789140484234552836104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913600174) (lf 828744801788035094) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1812127763) (lf 1080969472745799744) (lf 1812127763) (lf 1812127763)) (node (lf 12416622771) (lf 7379535399074901999670) (lf 12416622771) (lf 12416622771)) (node (lf 14430134467) (lf 972852293282758664) (lf 14430134467) (lf 14430134467)) (node (lf 3350935) (lf 828753594659684384) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 125355869110316) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 9150503904843137646664) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885001) (lf 7453277316283856453644) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 6789167522324991524902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3473785) (lf 909831585313407038) (lf 1204359)) (node (lf 7046897703) (lf 136353804124246) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172896167501956) (lf 6789068426640514777096) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 855765300040679444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 1053936879865249836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 8855256905078282829868) (lf 11879702699) (lf 11879702699)) (node (lf 13758980237) (lf 8191102041038283653128) (lf 13758980237) (lf 13758980237)) (node (lf 2023603) (lf 909811792090497050) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 1117009265149542484) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091763) (lf 963870384271835190) (lf 105015777091763) (lf 105015777091763)) (node (lf 972894631594852500) (lf 7969660049559096819724) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293455) (lf 909831583300042784) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 1080973870188331080) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 7969903243938975268876) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 8191183122324250886182) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 12214919222) (lf 1071967769371410506) (lf 4630618117)) (node (lf 32438747504683) (lf 136355548954736) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 7010438362724686807048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032777) (lf 6125012669280108625942) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 864791193073483830) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 1026915281496997932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972619) (lf 8191147077034557440008) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 6789167515727921758234) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 126453166358630) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 918836587021303866) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 7453178237092054122508) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293467) (lf 7969741127546529169444) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 1026937271729553492) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 6272586620770541846548) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 972868785957175334) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 15301959780) (lf 188423) (lf 188423)) (node (lf 8633913991695816810634) (lf 9150395794262824747036) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12101532535098123517960) (lf 7453178234893030866952) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129856929895) (lf 6493992586751244533782) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 1035930178205564986) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 9150485879449511854132) (lf 12282405043) (lf 12282405043)) (node (lf 16174915729) (lf 8781505937789120135176) (lf 16174915729) (lf 16174915729)) (node (lf 16711876792) (lf 8191210137324945391642) (lf 16711876792) (lf 16711876792))) (node (node (lf 120407194837147) (lf 116558702215196) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184565) (lf 9150539929242110165056) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882121) (lf 7010501415318493364236) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260715) (lf 8781442902787499622436) (lf 3260715) (lf 3260715))) (node (node (lf 125906229436579) (lf 136352327729216) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 972858889278324756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 7231952435987167510576) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3260783) (lf 8191246182614638837816) (lf 286731)) (node (lf 1035923583015338118) (lf 117661971955796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377182403) (lf 7305541231908302716936) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 7305703368091958116372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 1116978478823964700) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314768067) (lf 7453223270889304653832) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584211049) (lf 882787997316579350) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013707411) (lf 105562176995392) (lf 12013707411) (lf 12013707411)) (node (lf 12416622741) (lf 8486340043499488362550) (lf 12416622741) (lf 12416622741)) (node (lf 8043744303020015894674) (lf 5534689831825006821388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227913) (lf 91266444738592) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 11543756844) (lf 1302559) (lf 1302559)) (node (lf 1532061) (lf 9150539933640156676168) (lf 1532061) (lf 1532061)) (node (lf 1558297154224275530) (lf 7231952416195958210572) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162431) (lf 765703203097755686) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335435) (lf 3416479) (lf 891820485338775620) (lf 1335435)) (node (lf 7046832165) (lf 136354072559706) (lf 7046832165) (lf 7046832165)) (node (lf 56630151028807) (lf 7453151213295266594824) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 7969885233938512265236) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7526974222789667537028) (lf 819754097288069172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 8855301941074556616748) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 6789167505832317108232) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 6493992588950267789338) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117110136283283) (lf 1117010364661170262) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 7379562422871689527354) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 5682272791614206427148) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 972886377069330464) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608856825886) (lf 8486466156383682871372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913148743045081579550) (lf 972854492306014220) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457353) (lf 7453340380972290916390) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 12886007872) (lf 9463472261) (lf 9463472261)) (node (lf 58827831861283) (lf 6715389547731715719196) (lf 58827831861283) (lf 58827831861283)) (node (lf 1646665) (lf 7969669054559328321544) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098538) (lf 7010456384819777716246) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 981884783653765174) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 1080958477025542188) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 7231952413996934955016) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 7453277323980437848090) (lf 16577650871) (lf 16577650871))) (node (node (lf 963857191810515078) (lf 1117024658312331376) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 9150611983537613340730) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 738667307118886924) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211553) (lf 6789167521225479897124) (lf 3211553) (lf 3211553))) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 1080980467258097748) (lf 4362592289) (lf 4362592289)) (node (lf 106993846205060452603936802) (lf 7305604288900155785236) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3359063) (lf 7453277332776530870314) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 15704612970) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8486322014807327686684) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270279) (lf 738665108095631368) (lf 14564270279) (lf 14564270279)) (node (lf 61030076833871) (lf 6789149499130388987926) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288604689) (lf 102263910547514) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 8412670159695316156468) (lf 12550856883) (lf 12550856883)) (node (lf 1080977173958426768) (lf 8191237149027105013768) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1040505) (lf 7969903251635556663322) (lf 1040505) (lf 1040505))) (node (node (lf 120409073868947) (lf 126454307012636) (lf 120409073868947) (lf 120409073868947)) (node (lf 136351858475188) (lf 981890280339488832) (lf 136351858475188) (lf 136351858475188)) (node (lf 1549304248486510676) (lf 6494001588452941152268) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3457325) (lf 828752498369429540) (lf 3457325) (lf 3457325))) (node (node (lf 810742502000967812) (lf 117661166649416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727093284) (lf 7231862348601457147924) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162467) (lf 855780693203468336) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548899) (lf 3482023) (lf 8191264197013148352568) (lf 548899)) (node (lf 3288653861) (lf 128657088397396) (lf 3288653861) (lf 3288653861)) (node (lf 125908377247941) (lf 630578721601978376) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805189808295) (lf 7231952420594004721684) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 837764098019508268) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1053928083168247836) (lf 4228259887) (lf 4228259887)) (node (lf 8634058123378647646346) (lf 8781388844198808289288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974947) (lf 999881587628425238) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 981894679258415176) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7896071254737473241142) (lf 1499191) (lf 1499191)) (node (lf 1531272257522515988) (lf 6124985642184786214924) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 972874282441244704) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 109963242962996) (lf 6375612447) (lf 6375612447)) (node (lf 1482925) (lf 8855464086054305038408) (lf 1482925) (lf 1482925)) (node (lf 122610245066907) (lf 828739304229896204) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7453277330577507614758) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 94567060045835) (lf 909835983359918150) (lf 1597603)) (node (lf 3825606665) (lf 15301853284) (lf 3825606665) (lf 3825606665)) (node (lf 98531217821732469624815622) (lf 8781316786604770230280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 8191264177221939052564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139275) (lf 981883684142137396) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 900814491930394668) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8191120055436793167880) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 738675008263716890) (lf 8121147479) (lf 8121147479))) (node (node (lf 954862087519248530) (lf 1117012563684425818) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 8412580091001303466042) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 675616916899020812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 111057654333472) (lf 3227927) (lf 3227927))) (node (node (lf 1297071879269629980) (lf 117659958689846) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 105015911309487) (lf 9150639015030982262860) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070935) (lf 6051207677487115059220) (lf 14967070935) (lf 14967070935)) (node (lf 3260747) (lf 8191237165519779430438) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 13691314252) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8633850931400998748188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745223) (lf 693629111553441800) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962027) (lf 8191048005539336503318) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 1053942377691824182) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 819754096684089396) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1695945) (lf 8191183105831576469512) (lf 1695945) (lf 1695945)) (node (lf 8120901689) (lf 7231952423892539605018) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 136348771008632) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 1053944575842664506) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 855760899175350284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227943) (lf 765702103586127908) (lf 3227943) (lf 3227943))) (node (node (lf 15235113123) (lf 12483280954) (lf 15235113123) (lf 15235113123)) (node (lf 12953526449) (lf 8634112172065223917654) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 738671705165398036) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 7969822195638356869162) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4899086345) (lf 1106046) (lf 4899086345) (lf 4899086345)) (node (lf 1351106279510458404) (lf 9150449837458353291292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119310502109321) (lf 855758700152094728) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 7010528442413815775254) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 963875882433953856) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 9150566944242804670516) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 8191246156226359771144) (lf 5704933443) (lf 5704933443)) (node (lf 991297) (lf 8191327230915257237530) (lf 991297) (lf 991297))) (node (node (lf 8043618171440365453450) (lf 10470015004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 9150620994035402981440) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 747674510937079820) (lf 14564384981) (lf 14564384981)) (node (lf 3391797) (lf 855774096133701668) (lf 3391797) (lf 3391797))) (node (node (lf 8412526040113556504708) (lf 128656283091016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128323) (lf 1117024657439916144) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909249589412) (lf 738671709728833556) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457381) (lf 972874283515314224) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 7305793463174249873470) (lf 1204357)) (node (lf 3825606695) (lf 119861129461846) (lf 3825606695) (lf 3825606695)) (node (lf 7822338331541218279556) (lf 6051198663690790535176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 828743702276407316) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42333143932933) (lf 963864887317676076) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468971) (lf 7379508371979579588652) (lf 7449468971) (lf 7449468971)) (node (lf 182524098199620) (lf 7010510420318724866056) (lf 182524098199620) (lf 182524098199620)) (node (lf 679987) (lf 828746997589868570) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 891813885987192864) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 119858847760436) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 1035937873914544200) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 7453340366678639755276) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342661) (lf 7231952430489609371686) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 999907975907491910) (lf 1409359877)) (node (lf 10920940896786848202788) (lf 15436071014) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 127008023060679) (lf 6124994647185017716744) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032805) (lf 8781623037976501747732) (lf 8121032805) (lf 8121032805))) (node (node (lf 385031) (lf 1080962875944468532) (lf 385031) (lf 385031)) (node (lf 4362477613) (lf 9150539918246993887276) (lf 4362477613) (lf 4362477613)) (node (lf 1695943) (lf 7010555456314998652936) (lf 1695943) (lf 1695943)) (node (lf 8523800631) (lf 7305658335394219212826) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 125353654730852) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 864793391492759610) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 6789095450437302304780) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162395) (lf 6494001601647080685604) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (node (lf 864796144299327646) (lf 9150548947436481200212) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967038111) (lf 8191029990041315360788) (lf 14967038111) (lf 14967038111)) (node (lf 3457357) (lf 8191246172719034187814) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (node (lf 129204361715875) (lf 7896017197248293535772) (lf 129204361715875) (lf 129204361715875)) (node (lf 48933166948361) (lf 6493947543058389352456) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139946) (lf 972859988789952534) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 864793392365174842) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8486367063997741006900) (lf 1466419) (lf 1466419)) (node (lf 16174915785) (lf 7453340364479616499720) (lf 16174915785) (lf 16174915785)) (node (lf 16712122584) (lf 8191183115727181119514) (lf 16712122584) (lf 16712122584))) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120705081) (lf 8412634137495366893632) (lf 8120705081) (lf 8120705081)) (node (lf 9076798001593970114710) (lf 972854491231813644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522857) (lf 7305703376888051138596) (lf 3522857) (lf 3522857))) (node (node (lf 6778363941) (lf 125357211287616) (lf 6778363941) (lf 6778363941)) (node (lf 5033730115) (lf 8855473108646722584676) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 855765297221861396) (lf 15772442819) (lf 15772442819)) (node (lf 3473755) (lf 891806191687614506) (lf 3473755) (lf 3473755)))) (node (node (node (lf 900799099506311300) (lf 864776899690758172) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 8486403079600620503068) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 74773770272776) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192058031) (lf 7010591492808599076886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112869908) (lf 9150639001836842729524) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698586323) (lf 8191264170624869285896) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 909817289648668704) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 109962706092076) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325099) (lf 1053947874377547840) (lf 12819325099) (lf 12819325099)) (node (lf 136903762043081) (lf 7969759128750899150860) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522869) (lf 909817291662245924) (lf 3522869) (lf 3522869))) (node (node (lf 3691372583) (lf 116561923440716) (lf 3691372583) (lf 3691372583)) (node (lf 55531042086981) (lf 630578716770140168) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 7305658332095684329492) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424615) (lf 7969849224932702535736) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p29361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5420a7c06f029d01fe036807ea09b024c8264173812605ca0b8c09302e105de0498176889301cc224444b80e6112a222c0730889462636286dea0eb0fac83a506380a6418a8c3c2b921fd46160bf81b4a30730bc0c08c10a303022c080817d02bd16a62d48f8aa2ff177c01c517d8ef61dbe40b876ea2f71d040d9517984463f828bbc57f22eb1b1c36f517384463bca8a0d14102fe05f469251419aba06046f25111811a066c1bb911102bd1d0604687530e9e204441687670e82450239bc76510421cdc3b1513583361d8c88cd11303651d8e0cd8069063e4462390d1350ec5030e3b28763104220b439b87210186050a8b8c2fb03dd45be0bf8f0a889b01cc22645a9844232d2061c5a90185444612b8745a2221d123c9c7e90f251eee3ca87ba8e7f20ac39f516d81fe05028b5c093035245628b4c0370849459e0e381f2a2cb0acc345516380da014c03f516190221f9c2d8407d80da01f2392c72501851d66027806d0eb101f62bd807ca2bf014c840515d809e4202896c0692259456e07d84bf01c1456607d91398982038203dc029004201ea875d0eb014d021602a80848e47019406180650e46208439b91390281455e1e681b2a2ab023487a51538f421c2a8a8d0cb0f45453e1f0913aa29b1e8c3d9c82d0f65452e04a82a701c1125604b8494859f0b3c07050db8dda16d23d2c0c321b6050a38fc0c30e3e1c8c41588210e161e9403c80090865126604b8498a29301c415480e0a287066c0459142a28f0c7c4625145898217028a1c107063e43d28a0c2570026057a89fc03d014d1ca639480c287631bb41d8513d80ca050a89dc64b091544e618b820ca26f1c7c06147338e6620ac3a681baa0e301748385135905a1d3c0da513390221d4c0da513180ca010423080788f2320443c850c1818643040dd512f878e09b4169512d820e06640468377063e057c88c912ba1ba1d0a864c0190186432437e47698fd21da2894c06f035a150c0a751258336022c892479d90421e72893c10b21651eae3ca87aaa24b0eb40af87930fd21d1a875d0eb0185448e0e481eea2431c84061511f81e60b4a88ec06501ca028c03c911b8e1e1c6288cc107028109461bb8250a15b01c48565117811a094288ac1a70691444e86e8750a22320443b3510580da4412887c7690fd21c72886c0f305120b4a878c09101e60a248784a17934a285c0928970a2170aa410650ad855242b2879c2e303ba43ca417d0dd0ec91c9e39380c28f8b20bc3e2510985c60bfa883c2e306f5441607b90e2a2070b8c17e51018dee2fd2396c72d105a1c3287fc4c301c143a607890e8a16701bc0d590b2a1fb0c440f750fb85c643ca3b0c82b0ec143e62e1855a8eaf20843ab50f78ea21c3e410870ea1eb019c06190db028d43ce17e909906f51e1e418878696ff03741e24b7d96fa1bbc5bf4717905a1c5a85ac6a1216a1fc2878c059015943be4168762a1db06440bf80c3014a43ae38f882b0e2943a6048804f01591c1e3d580c30e0e1ca2873c7230185439641087a494830f8429a843a947728ec524866d1481438e028807aa1c3025c25e80e0a1bf436c06147738ee6030a86ec8210e6d436e39b88210e451dce392907902811c163828772a1b320ac39950b1818642c438550d790221d1286ac4690841434e1e381b2a1a30c5c1de50cf83320502866c2b506891bee37d8732a19720b43a047a190561e82864c82d0e41431e3a288110f6d43161e384af0366430e06190c1a1621d320bac09302e942fe06482d2a17b030c38f86fb8df61d340da475981e201ea39cc73910221d6285dc73310561c2a85cc74f216f20b439650b5906220620fcc09503f141ce04b90728eb71c143ad50b3865e05320fcc2b104cd07c60f8802103f111de23b808082f3024c0898178a16320ac38f50af80e20ad4856c1c7041902060368080a15701c415a81c7041d42a601190a7806e07ba82cc05520b10efe0498178877b0efc06d83bc8f0b03741e047098e121e1284cd0990f0d42962bc86e2a14707440e986aea143161436f509f90461dde4178776a13b1b241b286e2a13741dc01c478190621e0284cc8310ee9206e27a85168fc3206c35047c7904a1f1a3c5c7e10fda1e2a3edc8310fb51f3e29b87c310621f3a3bcc8250ef1425e16882cb01c142560eb82b304c9424e1588262a1230abc132508f8d4642362c186de8d7f1afc1d28320a117158c844c4f30a29421e00f8035083d42160e4828304c5420e2a9854b0239420603680f700f541861f590609777025c26283eb09312ed6085813297672ecc312863717692ece5dd8627176541fe099803303e91e3e415878ea0fb01cc22386cb088941ee3d3907990221ce283bc1cb039a1aba2abc6cb0aae01cc2628446a0eb01cc2628444a0e7131c24c5071862204ca837c4cf01c141b635186a90ab11b9636286e4a0d701b403d47e390561f8a834c10b0269419e558838d167941962c386e6a0c701b407b807ea0c3025c26284908abb15743528556a0bf15642ab86cb20b9415e04b83e520ad417625f807308d20f8c223505b80da12fc2388446a0b301b407c847500f9415e25284bd0921415625f84710889414e0f681e7007141460e782628ca3121432847f3905e1fca827c4d709d60382826c11b02e514062808503007108fe1008353047d) (ReplayFast.packedGroup 6 0xdd48e68da8a18b0a6c046806901c212bc87390dd219e3fd418b8f2101c243141dd40c38ece435c08380c302c13dce0c881991cb93ace1c783c08e6f09b412943cf9aea0a6c2d483cf01ee03cc6338cdf18f63044785837702fe47121e7cd750b520f3c6338737043a3bca734c29b038a01a440c804901fe1cd485b90ef024e07741294737a2be3aca1e7cd75053616a439b91d31cd2337c63d8377079e45ea734c29b227e39a48af8f729cd30a6c89f81c521fa44b473487ff22be37ca734d15f1cd1474e04c829b038a05fc8a08c7b1e4e0ddc12b876521ba1d8c3ff8e5ca2e30ab416947379aea0a6c39b8f0b22e2337c63d8377238b1d040da51c1855a44328b8cd75038a1d646cf8a41225a040469987ff1a491cde2d48d7522e20a6c0e2915d0e6e367a8b8cc111c030a2c700516f88e201fa785c19b03223c9a39bd14106ee1ffc12b87371a6538060bd90e9015a31ec02b817d185d35d62d480fb0b523b048e28ca31c0235d48e08f0b22e206448b782ab01ca00f416991d184da44ca8b8c3d522e1472e14f90e6a38347146518e011aea03947c58ec11f5e0a741bb819b23821d040da8f0aa3833b04700916f1ae945c67d1823d1f8538068e28ca30b52380415591d123823d12700d1d31f163b047d791cb1d823e2c7d791d3238a328c2d491711c0247448e78f44a2e304048b851d38b524714651817b21e23d148e8c2351f85473e0c590f0a39b06bc1dd51cb800a001c52051c980ae0a2c05651719482471c0df81c30e863d14397805922e1471e1bb819b02bd471676085a90eb23c2c8e48fa3238a471a8e4cd7501ce05fc0c880f71f1647247d783d505560b4c8e3826d1aea039c0229132a3930a7489f91c7a2be3d128e2c2331f85470e15581af22b147061e9910ca37f06bc7e751bd8d121a1c8ddc5d90cc545ee0c8917aa3730f74219519b8cf203828c6c52d029d45c6093828922e1461e030841ea2f306ac0379186a2e706d405287170e9d450e89d8422a0df1efc24f4ff5863a433a7e7c2b920dd3e5e265855308953c562e986629d9f1cbc38c4d878bb2187a390c4cb088916a62d487211f2e3f3c7fa8d871f2e0a6c7678f1502fe039c89f918d1ec144fe1399142a27b1c3c39790dd227a01e289bc03d01ca44fa390c5a9226e466c8b99179052a0714111819101de36ac138817f0e42094a8cdcea723363c4289bcec1226e3e2a2d4c7590b523fd47cb51b7897e11128d5c14320f21c022d4c759235616a28d8c0cb01920f028d5c759236246aa8dac3e3083d46ce01b8420a36308841118d00a35f41dc0f950fba1f6049a8d6c531036a444c0a151aba26e3b028d4c535028d469e2898128a34b0f141c483c2a3470ae434451a1828644ac0b0519f83221c828cec17d0369466e89b82231e6d46661ba83ba8e8b057c3a28256a32f12fc22651939aba45048c98de4a32b133407051938086028a8c7c1ef039a198a89bcf0b231e44da8c8c0a3000e094a8c7c29301de1d646ba827102fe450c7a2918d80a603e48355133814644cc38d516d81ea12ac058515b87c6108a8a7c0f50159450e02281c3227f028c8878252a26f44dc651513d8252158c0a1513b87d20f9c357513784763f0a88ec7810ee94446028906aa1fb06041a350e3a1c6053a876c05320d543ae08590709feb330c1148ff4a1c71b3c1a043478202290219fc33f0d4e0d1a391c0710e45030e0d080c2a1b70224875507f81ce43b22abc5570ab1290614e911084a302341284831811e44ea416c08f229d20ae25d90da904b0a848a148218966290240fc0892239207602e907e9033064c8b6481780e6456a40ac1932279204e044913e9023017487e407980ca01e20afc08b02bd029e04480a6815702240554253811a094a0b0c08b02c105960458164886f01ac21b443580d610d2051c089014512260478488886701ac219443b80d610ea21cc06b0871058e0458162840b01a4102414780ce051a0a1c0670285051603381448283019c0a04487811e121a052c089014902a604480a884af023412b448b811e122a12ac08d04a91ffe03790e28fc320943f047f5904a1ffa3e8c8250fa11fb641287f48dff208437f47d590421f52397c8210e5d173e41585ce8f6320ac89b479790561ec23c6c7970f191dfe3cb877e8ee31e5c3b8475f8f2e1d7a3e5c7ed0f951f063f687c09013205c4044801902e20023dfc8170f7d1ebe40b87ae8fef205c3fb470390621c0a402c83110091ff641887fc8f2b1e5440a47eb8f2a1faa3ecc7950fb11e7e3ca879e8fd31fa440947e790221f9a3ebc8110fad1d4e40887528dfb20b437e479b905a1e6a350c81f0d411fbe40e86a08e07206435045cf8fde173a00cc70300311c0638080188dff1bfc00c46fd8dfa00628c5c37703360a741d650cf820e019c867518183224602885c0712215429636390a4a12b025484a5091812a4242849c0952125421604a9084a0ab01cc82a4491812e124205ac091016902c604880b0841b01c41064493812e124a24bc097092d08560388214842301c4108420f80e2083a109c071042509ae04a826a84c702541314265812a0992133c09504cd414604a905084d30254134444780e6111a0a6c06f0299054e037815282ab01bc0aa408380da020a057c091015d02b604880ac81670244059415180de)) (q (ReplayFast.packedGroup 6 0x1aa42f951938b72124a8c8c4ff0a4542161599084a31f160c88d517f87d6111a213c5d703ca17d220ec41d0046109a8bdc0f5016145761f2841ea27f1b7c89bc6a30be944b63bf82fca24f16dc2e2511b89fe1492886c6cf0abd43ae3678342a1a3104c29550c58f8e1452826c6a90bea17cc03083e7083d409e27e8524a02f0b9c18a50158ba619727fac5d700713dfe15883c09e6b175c2ea8038859f13fc2ce42c985920b3a795c2b121093c9e2e985f49e431efc3ef4f1185c60df2785c4c109da03823a5c7bf0e953bfe04784b50f613bd600f81ee9dcf0f8c23584449d17016c0574e7b862201740fa4e579cae066473d4e579cae393c0d08ee69caf067c0cd81a31cad3a0e3b58e569cf706740cd8e8a9cd31c5c3d14e0180ce14d4410907b028d3796021806701ce36a440c90d90e2936b673e845b1cf536a60c180a29b3f176432e43ad852e0f3439387930759364e0208455086a361e8a980789aeb01246c94d5d9aea31ec0728d5c9aeb03ac0738c109a67013c0574d038a0a1672520c1a5022605c22cbc597209922362ec8686905f0c6c0a042e982320ba40b84795833e0c7c0a047918a0a16dc2ce472187c6154c390476b82e205d408d859c8ecb1c5c87791908ec711e404147458d261a246c386868e8317848bf46118c161844357471d8d260b6a2f1c5e30d5d16a61eb82d287ef0fbc1f686ae81870e6409a4019818600641fb8cb501d63c421fbc019018616a478880e722ba35f200cc0c3003203ac6ba82291e6d0d1e89d841e816f12fc2234019818616a400c8c6722ba351c0738ea68033030c6ba85a9068e00643c8915d111a0aac1ea910d191e087468040198e821d8c00c91c501ce36a2055c39b05a5006615581c5017a02ec071806907aa405416d82d3228220bc346826d0202094c3b2876b0ed21cbc86e87950032039c69990cf0d2608043388dac80331c7405b8d5d008602ac094801907ee416479547418eb230bc77a888d017602e463d8101038a1d141ba82ab07aa3a0c8868c4d191e43447344347818616a41a387410f2344143b1cc1101ce31ea3a0ca41068e35d406180bd017202ec2d4915d18f6071466f837704ae1d9c3f387910eca1d5c3a087630216367c102918b078e340410e8601191e47046814d9f862e05340a881ad0a5a33fc0db83a50b6529061a38d750186038c2d491d3148244146084a418b52030c0718e00868f35d40e280c30b523bfc1a3915d105e04045208d9f01ce3c9a417cde501ce34921a3ccdf068e30ba3b1c1c519be31341bb8763105e095a77fd14122ba3bd6617817d18f50ebe15582d28187030c6ba83af04523f82779c49f0f821df21d7c5a9018632d41d78d749ca745f413b43af875e08747f04d9383ba049a1d7d15f1ea5030e6ba85a901860ebc7298d929de3132c2264e53853607147298229044a406407d83d505560b4c1368dab226e05fc79b4edb805a053272ec06f03560382729c2ab04360f4c114910d1efd0ebe06183af1b2635d26f9c0330265364e1148ef2875f16a407d83ae8b5b01e41e7d11b01490ebe78580c31aea08a481385a91aea030c10d8229044a0f3c14d81c5011a01a41bb82570eca1d9c87790dd21ae1d4c3c891210ec616b46f9810b1b26058c1d783c71efe394c0da8f209ca70174188836906560e1c143918f13a1364e0bd8e5321d6364c0bf8f209ca735a40bf8efe9be734cc8c28e5c8b5b45048e38101036a37921e7d027053607141bb82570ece435c1e791c7020238e48e78f7e875f0ddc8bd83af231616b418b8f350e6f06b40a643cf82f643c477f817d239237ca061cd750b520f3c0618c6701ee1cdc72990151db51cde39b80f700da0aac14d81c5011a01a47fa82d305b609b412990ef224212bc77a8ef1035e434c0704ef589761a4c77a4ff587aa3b6e76d82271de51cde0c98ea681870a6c0e280c3019203dc0798c1118f605fc0c88737189a2234893912f185e0dd408087448e6f0644155829b038a041c3a28375078206441e383d50366334c3a890dd1fe9030e06187369d07449c8978c2f06ea095c3b390d7230231ea39bc737111b334c1138d008e6f0aac14d81c507aa22346088c7b02fe1cda446c3d505560a6c0e28c7b1c021cde8cf873705a5030e155829b0186026474181ab202a405c89f87ff031a22340c8915f1dfd223614d913f00da071403490c500a64714446874d03660f1c14382d2911b02343b087b104a612bc13680e1005e223478a81f2a18b3db41138f7ea02f02643ff9140a02b42cc7b9c01f20d53a0e155829b038a3dcc8c991cd227e43140d790151d06089c74950158536071408391d720c6471423c90151fea1cd486c912ca02b40548d69016a3af3bfc7b686fb1fe943160e2829b1ee6464c8e6806d218a434e00e906aa18b3dcc155829b038a023403480e1095e1ec4890874d21de095c129837504da431416990d31cb947562e985f2a25b1d34877912ca39b05fc8e2cf21044e3cda8c9c09905560f5488882d3228209b412987670ed21d4c38e81b52325030e14d81c5018645746ae81910ffe450469281010e8a0dd46d4912f83560aac1ea832f077544b60d9912f04a5030e14d81c500d23dcc8ae8d33018636a66c982271b55030e08382ab011a0f54169826d04a61d9486e90cf062e44448a087450186) (ReplayFast.packedGroup 6 0x180c610528984463212943cc71044631ca38ec0d7018e1c72782c22904763c12942ce13184a08a46fd5283a46a4422940c2cd03dd49fe43488510862217a93ec22104363d6293dc847069e210a93cc07300e249de2e8861e9ed701cc0368cd104363daa93ad06b00420832939c26b071a0992938c1a50a8e053a937c3dd08a210ca92ec04f24b911de02a84768a4f008c0158031006e1404293526d899a111a935cf1904423c3a934c4a924cf0f9424851ef820206040b04007a1460832002c37704e2001c0af8005002647ba003c74721ae1da438d8251000e028a932c58d02c90ec60d182a5076147be14991eea4c706640838146a4c3043c01082eb0265497e14d8204a4bb03c403f525b883601742fc5259830e04f2404c8090fbd495e4028774a4ab053c1a44a13934225b40928a12a4a720ec42d8125108536de6f88df50a6636da928c071041e00bc07051bb89fa465e36786aea2bb465c23d512d80a20202180c3fd0a361f243e687f70efe17b434e8300a1b70ff42e585e8a10b14142ce917f0abd3f762e98f15210a19727eac5d10be53bde2fa85f300c24572776c6cf0aa93b1e2048415007139de0ef82bf04f9372e02d80b49b37025c04a91ba9a8332747cf84551f4134c67c38fa30c963eaa697c631128921f62e585eb225a1fea43cc0e5007a436a371c393109a21f46978841072a20f442488c9072a21e4698824b10de35e437185831a8135e604b80950d46198a6a0c02d003a04d476d80d1019e0f146e54879875221e2698c8c91db603440678095078a3e2473b831d1fa934be1ca887d24a2212476d80d301a2033c04a88ab111e34bc271894f1a6224dc7ed9231078a255c3438fdd129534c64558395111e034404a802f01260574698894b04963b1c724831d041a3ae2698c8ab012e007404a802f01263c5449e866309ba176448f8945072218a446081f703c63ada697cedb01a2033c04b8091012a024c49180a11a62092c4a58f151af224dc0ae8d3f1a5e0c6c1e28d409af324f449180d1019e0244018801d1fb6249c21283c512ae0ffc1d48d9a9a633b6c06880cf012202546bc8d3106360f146bd4ecb83be17ba741c097012616826e3c6c50dc1236e1c88132919b0f8486448c981a2224e017820c90fb494446c889310923b6c06980cf012e00c4049839510fa371c2c5815d1a96233446485830dc61b1422688db0b8216ac7418ef70a663bb2464cd4b072a21f446488929a9715f491148c991b605742c580d3019e024404a8093119a17042d58ecb1a96092c05088d7246223226e3c39510fa025c016801d012a024c4678fdb0b461aa409a86631b8d49463778878a463025c04a8f15012200c400e92309fbb0ea47ee47ef8fde493e3e585149b9337746e4817f1a3948c625684dd0845372e6a98dcb06ee48c24a9c6ef12a549362f5924b8fee1dea924c2e105fd491e05084851ad149162bb90268ce719cc3f48726a487375c0bf8d14a1a7031486952418c6618fc49c52318122024c9188dca9b0709cc1378d829acf359c1388f5a909321241c8836ea47f07740ef88b89bbf077c6edc5cb0bd5371e6a9824b01a2033c1e28ddf1b95354e04a8dc71aa605fc0c08dda9aa7371c04880951a3205f46a94849872a212279ecf511cca0c7c79e523d890a163a919c57922e93f6e04b8093246521267ed8848a47720f4422812510b93f6e41e8fdb109936d66d98d0f02fe36d27edc02d003a0d9c09980d1019e0f1443c83a91b9539e612584851fb639e418f8f8aa473172c12584850ca548de17f92358efe1f32919c4ff0b4548c6918831f1b66390c0c18d2e9db7033c76d52318122024c74d8dc5030634ea917c24b06fa193c3c4c8090f11487e3fb85e89d3b077c8e24dc7812202540498d3d1d3a060c6e34ddf91ae0ea44a64dcb8122024c6abcdcb243e377c0c08d569b97372c750522d9d3e34fc0c18dc8a4571c2441452299d52060c6a452278dee21fa912c097012614142d143238d720b941a882ff223a0c8a911c6c70dc548866ca817f1e45372e6e581831a81487e0be817f1a3d48760c08d5ea4370abc0e7820ea17744c485d8140a4330aa4909521780b602c20eac1d503ae1aba90ac08d05261c9a909c1c7041d48468bd839b015d483e3028438a41b041c3d2520b847647fc7d4520981d203bc5ff520781e60a0405852058b3e415a901c2a704fe07241315201806a476c2808134a3ff47fc66482251f3547fe11c821f046e32a28fec6f50dde2e9a8fcd1f923f747ec37886f3170147ee5fb86f9170947e637a86ef0dee2e0a8fbc5cb0bd947d603091429b0f361c21947d98d8e15f436f47138ae61f6438951f38b1a121a8f7c27123dd47c602e8138a3df028c8879116a3db185410a51eb8332041c0af51a78096469a8f4c095056203828f3c65f1775479682b8d24a3c7144c2b6472d88be144c3968078a3c303fc0838d108e5b1cb409447a580ce1e928efc061007147760e18273222d476e2ed91d98d9a1aba8ebc293038609bc12951d3897217fc21a51cf834a044c0aa51cd8996112a8bfc4c522fd437e0c990df02891d2e1c29092830b0284251874b030947262bb857b083d0b7607980b085ab0b7406582d49fbb092c3348fdca38b17242f551c18d921b828d6c5050b3d04f60868170826f04f400f8136a33f))) (q (q (ReplayFast.packedGroup 6 0x30dc22d8e05094a12ac2718e391a5637a404780e51d9e088486f8dd51c26389c1c083d705b20e6c3b54c378342126c25b80d901ae01c4036806318424adc61a84a50956138c3018c2f17f2307441083e101ce1e8c87287b321ce122415186490d0e30da965c06d00de4b2660c92b988b6370295bc089011e2fe42548c2ea53701cc03786a90d46157a906d0051ef602ac2278fbf00e60354063802b004e006c6f1920d2422107c6918583259a215c93c883b02e202841c6883ea4f30e541cc8372a41b01b40398c2d00de36ec07581a100e237fc2d380d500c6126c25284ab09c638b4691808f096600f47678dcf241a1dac0bd9172a41b01b40398c2d01d601bc6dd80711bfe035c063806306ea0e241c6838105b23884707831f07593b3e0758ecea00b40140368073255e3342861c7cd0efe0c12802c06d1ef640147df8c26a00b4adc94a806d1ef601cc29092b9184d1fae39e87eb0b65254637786f512a1333e6678cd108be4012667c45908a2333a767c1071d9d40b622b845d19d140ae9658c309f7b116c22c8e3c9ef70b0c0554cf799ee40ac231902e99ef117c9674c6d88aa116c22c90308587169c2e240aba5923dec16180ab18da116422d807319ee4aca44cc02700360e5c44c4cf780e200a44538f8119eb086c7e34c6d9ef60b0c055845908b601c47e382211fed240e92585ee81573dec161807300e202ac7de82292079229e143881081573dec161807325660b0c23192c900e601c47e082211fe6035c063802700360c3c1eb80ab0265222615e8221253d0b0e7bd807300de01b41618cd1188a33549638d4b25752216302886885874b247bd8cf7089e0364063807300e201b416184ef1112221422b8ca1114e1a4c30e8cfb0c0221a246ecc65115b0e340b848a780da01cc0388ca10446229a442c88500da237460b488580e201b4654888900e601b467a8cf9089e031c06c84ef011201bc036806318a631fc299819301ce22143498d0d054612e430288ac910b01b463f80e70d2a33244428903197209c441f490381ae00a4131826507061964481488580da31fc073806f18a614cc06a838d07364964636890302fe415c2db888499eb01cc0368cbb99f2114467848ad8f4a4b1400a843a911301cc0368cf525a201b422788dd182600ac00d84211a0e0c3c0368c7d00e232940398cf501aa180c4568393071a0e6c92c8c6902fe222493c91890d9a0daa456c0d7018e32ec45682d3114d32ee038806d0446329246ec0c700364842161cf7b058601cc03688dd12934b4467a48dd80e601b44548ce908ba33e2454c06d08a2115c6784837804e006c09942c3a5920b0c1878027003600a44088e7b0736105c09d42c3a5923dec24d84a5095620dc27180d7018e0b0c16d88a780e601b445442c3a5920c3c013801b114e0af49648f7b19ee126c25284ab089e20dc18784e30586237494d8372920701c4037806d08ae314c6548c7f1a0231b429982950326023c258920c91bb035492c80d90586170428f85a2906f0e24456883700520e4c40848ad80e601b41eb88a99992330422b8cc4906f0f1c1c988a900da482406b807300de018c0148263106e22b446e8903191a30f46378c8f032623ac25890c2920701c4037806d008a029c38d8753042e31c461f88eb832606ea46ec07100da0a541498c98915b01b40388c01042e300a454c0d700da00a41368263112a30041378c04914f0e3c0994899873604ca44ac27104ea320a161c0d901ae01b40158027003600a4211813b0736098c8de8f15112a0b0c6038c8504e632b244ac0d701aa0f0403688a9112a229c4568899074619a467342c381ae03541e0806d058625244758951120e092c1d18cb0858701b416188dd121e240c1258669197533de036807319ee341422b8d0a9ef74b24039806d1ef6170c67b8d0b08a63efc6774f7b9ef6115423080730b8640fa7bdd2c90b863dea7dfc52125293dee0398071004e006c96a902d201e3efc29081390622086c7bd52d588b64a542909032a5a733642298ccea5a333b42298d06a59f118481e52c9a5924b3a966c0731b9e378c0c692cd1a454b3e0368073185a38c471984630b8638ba964d2c908b6116471e85c31c813b3e0bf8ecea59b05fc41d52c980da30cc03692c92597115c61a52c980da170c61852c78a66217a962c7a721ca41e4873800d02854b0e1c8839502654b062e885f4a51f4a3c654507f811641fa95fc39506e54af63659296a57721cc310c6ef10ed187631086a30c394ae670c92b788b6387a959d2b308c64ad622c9010a567403422d901aa5634ac4230845520214ac6802845b20114abe03980711f4208a48084ecf811200f405287190e2a43743d881ff02813a960c18ece9a8b351475281811ab535160c1817d1a89437e18f82a121bd45368a68486a55b0f8424352ab81aa009c0b9838f077d4aa60f0910298af2ffc60e8bf902fe306a5ffd2a917fe060462b52a9830605f45fe52a783c617ba767c0a51d9e04a2952c5c90bd14a8e36483650dc14a862998e629b270f746c9529f80e601c40368ca1253b3d0c1168f94a5371b1c94b5299842e086c66250b585c207842e491c50d8642d294bc07300de13f42ad488d8c3e22343105295804e006c949c135073204e2948c2050e72051a947c21719914a3693c8422a517) (ReplayFast.packedGroup 6 0x217e0e481f290b713fc2cf4857835204f2427c6af22761bf62ee80388d0b0f8c8db4683839e42422d4d29d044236120fec1930796446441741fb83f629340f08a5283f707740ef8a6281b3042c195814c8157187430c833d0d960552031c68301be1a12015c2a9041d006e03788890056006c031845908b63a52031c06f00da313c22b8c52803700ac06c88890156006c22d85c300de018c0fd81971d2d07ee0378e6080c7116c0378e6108b6115403780631d1e01bc0fd8d3680c703ac01f806f00e2060c899826d0b5235cc0318221045a398a031c07300de36b200dc5c300de01b40158889015630ec6288ecf0036018c5fd401b896e01bc03680c7003607ec90889511892126c2538c3907ba3134080817d0b1a121c863816080c701bc036802b0b8631447678c3b0156010c073818318a64744036802b00de01c461f8063043a30f2031cd7301b100ae055884f1112116c22a802b00c603fc03885c31e5a03ac42b8fb704421bf40fe48579112018c29a885f0afa4aea427c02b00c62224036862110e615f442f85c30a6a33bc2298d0a909713d428a402b80c60364444844f0056006c95d86dd0afa160c946927e9087010c44f483f8b3205ca419c19301de1e9240cc1ef0bf11c7688b8769242907f60c980ff03fa43743a881b50306368a37ec19301d6035c063801b03f607f486e8751036a06ec10d817b078e02bc05684e305b60a347ae41fd9ef640ca031c0631112116c22a845920622224055806308b2116c0fd81fd109e3ce408f86fd2556446c43b871d10960e3c1c592528e3b055c06a802706ea05c41cc839b108620fc1d190f28dfb047c0c6883b0703060c0be8d4883fb047c06a802707220e241ca8171109620ec929911b10c6057491440638156018c444853300e601bc42f855d0b6e22a40fd92ab023e01b45ff818d1075018e05580ff1112047c227806d18fa064c031842f085a12c4434885f028633f495e87351ed6216c38b8ced07f2012c42b88dd094e304a031c06d0156047c63e8071194a03644448063062e0c7c6708d0708a633b40fd8c13030620ec0c683d10701018e419819300da03fc03186fd0ee6039c0fe8c128dfb01c40368ca5052a0a841518cc519c234241ea871c83fb07ec96840d980da036444492d30dfa126c055806d01b207ec604804300de311407f8c7503fa064c46e852d0e3243740a146fd8156047c227802b0036107c92281fd80da01bc06c8c4511124b1c42f8cd50a6a170c66b41fb818e006c255921081b301dc03992b1089e222422d80d9018e01cc038802b00364acc7d482211fda07ec80c84a509de4724349861d24fd07ee444845b015601c47d4806f1d0e03fc01f8063011e12c41f081fb0e6a3c9440c8193125a07fc87341fb80de3a1c0388fa900c61bf40fe81fb0ee6064c7924f7b834214d40a14f6b8056006c784c4a520ae367688d841e914306840a04889914222246ce4ea58a22107a6cec07100e63c241148f3098571444094438181ae03541c083ba92a3035406380270036062445680ac9113035c06a807300de22240c98191032a3a047288e8907a20e041e0492da1ba03fc40c81fd0dfd222645080ab018e006c4a88c2b125a4844271883b01ae031c039801b00520e6c1cc82d703de2222615c8a1015603ac01f874f0e2e01cc6158da904da4abc2d48d731113222494f8d8584363d7a6b9c01b00520c340f745a981ae031c2d44c2b80e601c46b982291b49254645080ab01d6035c06a80c700e6009c0da81bb02f6060c1e3892d1a8a05c41c683811b3a0f341698d84925b031c0bd801b015a05f406a807300e2009c146838d02e23ac410d8ebe914301cc03680ab01ae031c00d8cd118f2228407380ef181e33041eb828b2422138c16c48dd83062372495c08d038a1bf246ec0e7014922d602181810251229e3978742914301b4039806f1896064c07f80711942035c06a8063114206d43a8874f21ba432c40c8795062e33741e883bb06ea0e048c08c64914301cc0368183181e0354063807300da009c00d817b02fa2374056489f830645ca44ec6a50a49221602180e71d4920de354852881572214496807300da02ac9698cd0815722147bd807300da02ac41b8c2c815702ac7bd892d110a01bc036889f113a314a44fc06d08a630ac41bc30f106e3ed494a489d8a6a035c0368029113a0c344508c35182e20dc94a88a711320e3c2bb8cc904c6227c1388cb891430c3400d8029051a07ba44ec5350b4e01b461a8cf1192a17ec1879295113215dc44e88b503c624aa44ec89f253615dc2fc889d07fa2282442c07300e222144a884611f82254423088851ef601cc8028e19206a20dc1898f6aa06b006c014839b073207bc7b5500580e6009c00d8e33061e4a540998fb58b064afa61bc275014d2546039892d110a01c47da8229125a2214039902e910b24b422a845b12a201cc0388fb904423fc4349861d110a40d24a8c92d08aa116c0558f7b186e14d442f857d12a221ca61bc06f1d1d24b67bd80ab089e01bc015801b241a30dc20f8521125a116c6e085352392217a496c06d089e00ac00d841f0a4201bc60c8c350a6a47242c1864712593efe1c88370986f3dec7df8c369d9f01bc0368197034230ea61bc49b0156483425b90050b4e035c06a80c700e2018c96581a10a6a)) (q (ReplayFast.packedGroup 6 0xd644f34b3393ce0d4c4e04b1596660ea458a5373874a0e8c588510d829644328ffd1ff047a08e41138c9aa6e3043c08886aea6df0bcc1a05369a6d23e441148cbca6db14342cf536b8b7e052c2af52fd86e64bf29b4c2230476327256ccad307522b629b3c7610e994d9650e89fd0ac628a29b1c9db13b2158c4ee5361a6c21be43798a48a6c3279437889e8a6af4d5c50d535f930215a44bf535d8ad2283a9adc6cb0c354d664fc86f113f94d5e4fd8563144d4d563ec91f8a6a7240c17e51938dde270a7b8d1930b453db63798b049e9f3d3c7b8864b1ed94d461f18448923b006c48e534587fe4d129a7c3690dc12ea65d486f117494d3655886f315a14cb65d486f316b5212e996884aa6970da46a553258d924a7a13ed32504f94d26362929ea68f03342e0534587fa2e1a5dfc4f509f62efa997c01b11e1134e27284d301c11a7e34f92e6a24b4cbc17e4809820244922c9c64d1012164a9a1c6cb0d5e1bf62ed86fca5a74b4c01c534180c2108499fc03703e54cf6365884ea6770d645c2533980c207ca99bc2bd04ed4cd628391da8e2b1e5c38a471d85261c72987d30f0ee94cce0f1932aa663485466244e189f61382997d24b23ed13862708590a65b48548fb4f219e42127a2f6c5c70bd94cae0f08aa2a6531b24993c3630dc14bee1ac92faa64b1dc43fd52df8402181a29cc021006604e2270d2df0a71134626884e0a6472024326519580e64652990c485093d4c7e0f192b2a63b0fdc226531ba42a17ba98cc2b7000d4c5e2f9806103dd1fbe36084f30fdd4c562839052892b131c24a53138a0e1aba988d0b70f454c3e3ed8590a5770b840ee92baa61b3b1c2f9530b898e124a984c3f921154c1e28292e4a2031744880426583920992982c5d10bed440621f9100a607008401b841ea3b317448ec52f385c21ae41904355a5e626444ca835513514c0600d8850a5f3111430e52f793fa1bbc4fd52f3a5e64be497b52ff8d661ae435a8b2aa5fb053c19f42f786be2b9217ac2f505ee00e297dc34f135d4be61ad834d13814bde1a78b1ea5eb288c2428a00a5e70d441ad89ae979f2f3c2564265854e0992978c12925df42e40da52ed882e4bae1f284928b0b161473152e98d4a147436f52e783ba0bf2972c61f0c36133422252e380720bd442752e187ca125a96fc7d10fb94b7602b80aca5b712f49078492a5b3492c8e252d785521a5296ac035004604ca969c6cd0bba1aba968cb6301422aca967c6cb0d5d1fd640387f50c0d4b3627f806100ba14a2965c4bd09294b1e353861ea57f0bbc1c3524f8fee361a86dc3fd21b6493c3fc4bd589e62f5295ec7e90f514aee1a782fca56f033406f82d2a46f48dc28d4ff583b60fd4861470385c21b0c38144198bf617d420c8ff4a5670b8417e52b18d9a0d12776c5051dd94abe07f8832a5572064932529f8b0e1b7a94ec34b0dc14a6e02c80b4a52b0b841a882fc903300dc0118818a51b1734336864c89430284250527f81f60b4a578c6ef15e149f63bf8302a18b4314132481987e60f9440c527180b202ba88ec321223a492253bca7722671bdc8994a7795321bcc53b4bbd96c21bcc5de526b83c24712932c4bd092544063658618a0a30fac2628492979f12f424c4b6f81ba0f0a5b6cb6f0de61bbc5b64b6f96de1bdc5ee478b8f160df25e6cbcf0de21bbc5e64bcf979e1bd45e84b67a0a21bcc5b3505196d21bdc5e84b7d96fa1bcc8804ae395c61bdc8284ae3960a1bcc571525f834e0f02914c035004604e290ec02303e9138627080e0a42b1f2c3fc521190121652907c3f307ca17ca906c1d7039217d2208c4111fa9482e0d2811302e548262e891ed8d8a18628e8c12512ed472628486aea2671bbc53c5119824a2582862c2a72189426637986f716b13c46788909922052d9688c8b690de22d9288cc6f30df22f3a329c7e1100e194a5a7c3a3169d43ce1fe908aa1bf0d349244b0196021bc437a8b04a187430c28d4b678dde2d9a863c6ef16e9431615986949607073c157826a96032c0c3778b00a12b13cc8628806a1231bbc4d550518dde2b92002c297000940d603a920aa067039c8994f0581ce210a6c1cf0524d5359e6c18d66a03b03ac0da4e01834238026d6c6ab1b5922a604888a8916b040445a4c37808a30da67bc22524f924ae034892a98db31b467b5005833a49926d4c4b9241d36160218da8905f067c4174251853a0942418c4b5106120b6258882c9057068c415482180d6208240fc03d103d07460e88d84907f06a441f48dd808623727e7c11324e13ede07692089f6b0adc8f64f6b81ea4842409c0e51025165e0d485969e730abc8284ecf899e0acc0704cc39986323c1108f609987085c10d8cc29d3b078c13d4e97838e0832731c5230d4a1b7a6c3c62b1d391d761548212848309048e287f30eb91c7e019801f03e9000e38f80030022361a6d6c387071a42526c2c329042135ce0e382109a6f1ab41a2443787ba10da699c0f5016534260e2925e99fb017409d4cd7a03240743258fd8998b0ffc8fb4c4592ce258c2b4897487030e0490e8ea8941328cc50483ff143130ee36786cd0891298e36685d10c31294e63f8c1718a6379461a49518d9e154c1a2492d8c8a190c5cc48a980da03c47e7489f88f249720fec10702fe039c0fe488981e234ca431c05120d1) (ReplayFast.packedGroup 6 0x5060c987330281029e61b80451c96029c8a582731c914fbe9f78fa1063e3ff29f7c31d06363eb23b1c0f90ec54fb60e782af04194fae10980db02a54f1e08993c6a7d313141f5844ca61708d461052bd87ca4c2a338d2bd0ce119d625d8674a7cf042c0a853e5856e084a70dcd951e46060c0bf8e1b10ae3b72924c125249145a6030916903ed4f8e03081f6a7c308240f747e58b5e058486587e4a7bf176430d53dd8a02148a9edc3b507b1123e247859ca6d301846bf533b80ea4da499d531d8b1a3aea88bc3e1096201ac04781990e5244843dd90ef0e2e121c88b815d01511c061ef804d0e013f4601f810102fa03ac0b08fd100f107460e8844d263a00dc1998210a7b3068429893b2a4df12dc93753d781f201b40d79138a7ab12c41f08432a7a711a439045ad820206440b0426788be12742d641d784ce098c0eb865ca7a3065c80e53cf822620fa396c03f0e5946a60d091a8a78b03d425e84a7015e008c24853c18ba6197a3d6c7c50f594efe3d3907902854eee32c8492a75f03ac0d993a5a1ee01e29cec389072a05c241bc8370bf14e6e30a9384915306bc4544c3781d230da6c2c0e71b09480601b92008ee7019c3b943ad832a0eb2962c06725894e5e0c993b2a71f017c8438134a703014403f537d80be107a9bdc05b00be0632311c65f1e72188a9b6c091012e12b2824c093012e168a4a4cc6d129140ee0a4855b273a1562682d0492076116c682533da2da4e32989c2b70d294bb635286a7023903c607880b0a557175420785f2a4af03a400251c9a75e17ea871c6f3121924463778910a1731aac351834292231bdc4884fd1a1961c32309c6130d5d3d461d189ac9ca706bc1e04d7b8d9a187a014c39b005133d617983be970b4e6c5c24b779f3a086c6664b058bae17d2414c6cf262519e67c08cf51a0d00a61cc8028825b0d5c4d74029872a4dd41cc812d1faa19e420792c100c217444148561072a3bd40f79123039600a401781c71eaa3d4458292e50d4a1b34292836b030e44b42d185c509b6170485f8ad1a6d24dea33cc12d1faa4b041cc8678923b0b9c8ed467989c64f12096c39909c60e5441485610cf2097c48e838f025a2ddc568467989c6097c1c783950cf24f045684679872a097c1c793c116ed097e1ca8b58825b174c33c8fdb2236464402f8187081e216c2dd812d1e16097c33d865e96fb092c13b4b618b6e46b2588cf6f1b2e09cc7ec482989c60e6441492c103b63f5403085d1071e35ec1ca92ab278a3bd40f781cb081e00a401781c7160a4b943528b110b46055c9df8b598dde1bdc4f44b11872a20a42e88fd525824f14207806103de071c77a81cb005200bc58292e50d9a0dac1c78d7b2556076c26d905925f21a4c5888ad116fa2db437b8b6326d2121480c4b1187ea1bbc5be8b6d15c61bcc5888b611fa21dea582c4fd26792b465c28ad1160a2d649c782bf03ba394c9ca4b77a7022df457186f316ee2cf42e6866d20df092c9ca92570c9d2ace85c8128905341bc525839520de20a437b937c90530e548378399071e1bdc5bc8ab30d6a1dfc41486da8cf30e641c785d30cf217d2837c39527493f46242906e9eab19dc32f4f51897a4bb26c4c6cb239135ee2e992c10cee438c32f8f3915c935a66b48f6104e23d4a6b3cd671f9a35ec13a8f509aff025c9dd4d6b9ad63f446c482731ec50aee15d80e09ad735ac13782751afd35ae6b582711ea94d6e06280d105a510362ea840d0be5031e06380d705a54c1e352930695cb18749ad907495672b9455981dd272d05a60b4936ca79b0a9c13351978a0a465a97cd35b25f1206640c8492a7970a9c156865ea7830e3c9e08f26a793015404053c7834a053a176c5d30bea4ef417650bf81b642fa9e2c061214f429c20f53c3a3620eba9d8c1c904d119e6871867927614c5e37793b683971aac0e593168cf319e425e9014a783174c77b90e2a77f275452189a9131a092c7884ef580663bd29dec0610be54eee1f28038a77312f424853b786ba26aa9dac00d0f614ece07f8142a763206424853af883e17542fa53ad8c96094a1f8c3f109214eae29492450d4a1ab428185012753071c9d3c345068206ac0a74b1185fa440c1708b10a62b2f549c69314a74b1bbc37989e6a7471aa42d1534781924d1a404c29d10114e8615a820e90130ddc404539f85721a2a9cec4cb088d4e3e9c78ad0a7372d641d08b2ca1c7174c80a866303924e225eac2e7232d2f06871833e977f2efc5ea8bc0a733059c2cf52af811e12d495753738d9a45b43574b1fa6e62c7a583c3a3160d4e5e5729103167d4dde3198b9e99ef4ddc6438cf71e814e560ee9102a7270d149c8c1170d5d2bfe56d824b15fd4e3e5fa824b16b14e3636791c8a713198c33d826285db174c33191230be90bae17582ed007145b617893888a93016c8b6453f8a9214fc357537585ee1bbc9ba53818de62ac29bbd38126ed4e2e82590290dda41229c4c2f300713fbe7f78ce504423eca9c3cc530a6a33e29c2c2b7041d4e0e7f1902906ee3be258fcb3d07522c7a9c0c22d042e32729bfc6cf0a120bcc357537d96f218d45ae537b99b24cee7f682211f5104b62808039025a14921adc6ad06810bde4f482f726762c1217bc35b05ed2c2e1d183a516154de61d089d6a6ef3e4467b8cbc800701ac00153759352)))) (q (q (q (ReplayFast.packedGroup 6 0xeac04e8395085a17142c189750dde25da216d2450b8613040d7911b0b810eae1e380e7013a416492280a7032206e43a790cb075610b2272cc31183214cc4b4442da592041c0b0858b20ae13942e18fbd20550eae03583c701ce027482c9245014e06440dc874f21961d342278685072a022415d885b20ae2a7c2728a8902c610b43d883ab15211396272845b186616c62c68c2e89cb39042c68e38857749142e181ad0a4a140c0a741098b1a2a3c37785b0814f113c342860a813b05ec0bf8183013a113c15d92450d0a1b6405387551ba611646e740a78db2027422782bb248a1a1482c80a702fe060c2b085830b8613940c193c7021220be0cb81931b7d04269e3844f0d0a060c084882f1b7e12dc6dd482f889e0f4c3428183105e289c3238e41096e38ca417c42d170e236a084d3c7089e1a14084882f11b6116c11d8e1307aa383a46dce410a6a38ca084d3c7089e1a141cf83c7021220be95c8dba8213019407380890376289c3a8874d21ba1ec40a181450c8e07fc08486b906ae1b6c91583208db3027422782bb248a1a140739059014e05ec0bf8183078e30b460d93c7034e30640c987550b8630cc25b853503761d443a690dd0fc6050c2d780fd0b1605ca15dc3890575123623184591d210aee04e905902f6029c29085c507a6017c1e3839107260f445da817b10ae017c0bf8099026603f415d848d1b6a386a246c44f08c6116472c80fd01ce064c475875121ba050c2968ef50d0a1b6215dc0e71872317c63081411e560d3c4bc40a7813a113c0bf817b20b20f1c15d83d907220e4c1c480fb091a017c29085c50982215c417852d0b7e236c0ca8133006600b401380fd0216425c27781ef0936039c0dd87510e9e437438b8143014e391246dc85718c63b942318ee8905f05ec290805f089e1a14099817b10ae05fc07380fd02161b5c0c981bb11b61d4476c8ee321ba20ba46dc19302fe05ec073809903761d4486e81430a66386c4178ee4891b0274227818302fe416492286850c1605ec24687558b8a165c292448d81ce4164922809d089e1a140c182bb07120e4c1ec817b01120f1c28e85c3091a236c5c4817102ee036c0c7859d037612941f292eb0e9a4fec210869300422a7c32f85d9041e37e4709806b0eaa1ec2709cc2d1c3208f47194b8981f6113c00f80350842138c252876b01b60b5a46dc17b013a113c15d83d907260e2428e85c3091a039c82c9245278e1a140c1839101120f1c20b88db0b3a1dac0bb80db031e00cc07e81bb0e9a2a7c77a92c1041e2e2403587550f6237e6150829d1bf12e266dd93ef0281236e07d84bd25d613bc2e986930cbd12361539203279a098c0108033006e05dc2ce848d1e4e108215dc3d7057617142bb9059013a1484227868503060f1c54f88db185a38cc5c3c23b1c1d236e0738089170e30cc61284b7052e236a5c3c06b032a039c044845b1c82384c25b829721812a7e6148e2108b6389a46dc06b032a43023aac42d085e2882305cc1b09cb373c22d8dd485770274227818302fe05ec82c85c30576491429286850b2e373c60d84591ba50aee0bd838910ae05ec04e905902fe0f5c1c8805f0726170c1e382bb09ca236c77a85f50c16174482e4705832a393a305c0fd02161c12272c05f089e102e210803502650aee28f805f013a41640bd817f07ae0e241c983910696006c1e3840b082e139409985c3089e00cc01680fd0216043c9f18705098241f482e91b70d5e17642df860b0c1e09a415d470581ce022436b8067032606ec3a8875321ba050c36c8533085a3b9476882970e491b666328eb1045a3b3236bcc391caa116472843238a6615b2163c4690d0902765c385210b8a017c0bf817b01ce41641e385110712215c1c8809d08d20c8c5c482c711d61d4438787d5175215b42998c64864705ec5da42c7878e05fc0bd80e7171230e472c8ba90e221d4c3eb81bb0aea065436c86d71c99027604e80e720b205fc5c385210b8a05ec1c4885707220e4c02f8183078e0b1c5d487110ea606ec0c7819503261b5c38283231daa1b64774470582fe05ec04c93a51c350c8e42a93f910a2271c4cb84d306460ecc4d846d787a22ed472742c7813a039c82c817f170e14842e2817b0712215c1c8839300be0f1c63493fd032a06ec3aa8705058e1b5c62f827104ea31748918c588daf0f5c36b42c7953e0b1c1eb835d18c10b1e1e38c5f052e1bd416353fd98d2318c1e886d78dae318204ed059170e14842e2817b0712215c1c88393078e0272795c27104ea31747958c58a74b039c1e38c69007a01e438887530376065477283d31b6b08dc7684ba9807a01e204ec52100be05fc0bd80e7026600cc0858b890a224fe44bf89970aea105c04e87d727c627cc38881e300f231625c4c0e718d2395401e8193274a06ea5c3cdb50a4a16042c18393170e138c8fe8ba8970f2e1c3778b88a7f7032406e84eea7f327ac050897e9b6b039c82c9245030605fc0bd8099078e147428185c50b2e306c01e80790e221d4c47581bb1b6a063c0a752eb897a4baa5c3cab501422e1a9fbca4b27eb1bc452353f3814226325c4cab701422e2261bc01f186d0dee172837aa7e306a40b84e4b835a054a724c5f127c52ace07f8ab2986f00d421042f9806e00d417c4ab38326060c0218733956606ea17cc2f92275) (ReplayFast.packedGroup 6 0x29d455287550dde25d23aad2450b06463c2e28755098217040d681af1c9d29d607f819325e1029e0c189751566060c4b38183023e446c29580a714e92ace2c18966954b060c07388b503224bba078c04f01e12a7e02c917a93a30ddc32589d0953713f4813852300be2ed2544d2450aee29f602f85228f9f422427987ce94f70ea4172837894af13ec91e40a9899e02a2475c5d91ea917b647585ed03023a7a4adc10d0222167a481c6771b3d23ae0c185ec91b7060c0be8d3a912b3ff43018f9c86b71a941ad489396f22ce41d48b1a912314cc9cb484f856609aa41dc4bf089520be41d884f105e3fb410b8fa8909f213c117821d1f21213e7ac82231e8120ee41d82390466089c79f483b905e08641158f9a905f3d947a4821f1edd17a61fd85e8903b1f8c7e190370c0a411a3f1c7e31f7617fc7e247e38c06180481c47658eca06040be8d588ecb350c0c18ea28c6318c4691460b8c16345a399d1b70dff008c03f46379a4e374c0bf8de68c63378c0bf8dce8c1737140bf8dd88bdb35540be8d3e885b37a4695817f1ba90efe21683be8907120c56a81dd1549120e0f081df153510b6319863f0c862f7a1dfc3bf17ce18c45f043bf8c5618ec5f743ab8c822f9a175c89301c10aee1108d7681530ae4343409d86222072000c5ed07260e440739059013a029c1e381bd0e9e1c5c15d842d09060bac1ca85210b8a1d341c488570c1618dc054829107560efc051803d0002064462c43ab80be1b62054c5ed07260e440739059013a029c08483c7037a1d4486e874f0e2e0aec216848305d60e5429085c50e9a0e2442b860b0c6e147c2d1805f01321bfc1d587330db202a2399c6630bb225ba054c0e701521ccc24d87648e67026439940a98152028c5288a57007a12146474765814a00f444a8c848e6725ac4ac897112ca12146b446ff80be06bc4b58133107a20ec4ac80351dea134c6b489650842121478a8970875717f402f83c707b21b5c1d586d99dea04ca36bc213041e0ccc85143ab8e2e039c1d586d704e20a4c0548a510eca1b642428cc28daf3ab47328f3d219d17b61c9839101ce027405383c7037a1d3c38b82bb085a120c1ca83890c1618dc02f83f50dae0d2c2f646d981ce02247558f43032201ac21787b080030224000803d0f6232342588c8e8bdb04cc4af895b0066440c13182690ef60acc80a865d0fee17b44b646d787b204cc01990928c6f0e2402f8637054e0e441c98df304c518de29080fb0b8a130402f86d70152126c27782cd0c6d1b5e29080fb07121714260805f023e0fd4136863709de105c1c8895f12e6256c4b682e3060618e448146378d2619841c883d70dce04cc4b8897512b63bd41ae8f4e8c170114051839103ba256a2d9c03108410efe04c8d6b077e325422c8f7c8b631bbc51b456f8dde1bd452443bf88ae118c44a8cc085d70e541df842d07c6029c29085c5098241f428f905d00be039c04e83c7037a1d3c38b803d014a126c21085d10d5e4dc40398133107a0baa1dfc0a70a4210b4342852d078e027407381bd0ea21f5486e810920b214441df8093072a22442d886ef0add0efe05385210b8a10b434285b70b7e14b482e83e3098241f40398483078e027407381bd0ea21f5486e81090a3e416428883bf072a16c42b785b301fa043c30581930285182e35785d118a618f44b645b3872a0f8c039805f00724174260907d24c2213a2d8cc4f18d2064c272c10702850efe02f810d25c60efa241c09d085a0e544b142bb878e027407381bd0ea21c3c08480a70a42171428f805f20b2025c252905707ca4bac2db85bb072a25a441d84e5057625b4210844f09d211a48328ba912e625d431b8c531a0e14cc67c42bb8982120c1c4839107261a9c099803305760f6484993c1237e0ae427691a523b2468a15dc5d305751396053809d072a12944b2847d023e0fd41a583890722257c4ad8ef3221110b604e8395085a25da241c5d307224dc4099442d89d21bc44b943ab9cce3d6c75791351e7d042608480a685774f2c8ac41098216017c96140a781ce416404e8395014e010c28883c715660eac216924512d206f44ba87510e9e1cbc38b8129116a04ac0518103057616040848962857717143aa82bb187110b692283c70a22160c84e85c50eaa392c61c819102021cca1d5c511078e039c0538ab3008641641ca9245013a25a40de87510e9e1c3c3978717175204a445a812b0146113c081810912ea160c84e85c50eaa1a1472586d68213159c35b864706ba1b6c84f92e6814f416404e8395014e042401e83ab0b8a16044b143ab878e06e42e182bb0eaa36cc0c893ae8373064c9d74109a48a04242e182bb09ca30b42348962821349142e28c330b0214743428a7b185a14d460c93c71836216c90285b114f9029e0739059072a491404e83c7014e4f1c3aa85830b86042441781b907561d3460c8c330fc612dc29a85b30dde2a2a1d5c10912d2116c9e3844f0d0a091646d8dc082134f1c22786851b7625a44ba864711b5029e922844f0d0a039c82c8395013a02241e380a7032206e43a8874f0e9a432c38b87e3075630b401e80a5014609142e2885b1c62160c82b8e2d09660422122c26d093601940c885c309820aec292911b1b760fc48f581071c5a25ac1ba848308fe1bfc3d881bf048a0a441318e088757)) (q (ReplayFast.packedGroup 6 0x26e06880cf0136027436691a4813b0274084809b11a602a2084c0d301a2223204ec56b0872027409f809b1092034406780c5003a00bc08486a90abe46942d2932725461b840fa83c111a60e3416987450a6a24cc37988f88e8b324c6538217198d16962ec8097126e252c497853519fe121427189228213187c04d88d3021115ae04d80970126168c35286a90c3e234c054810989d21b8449e8641123d02a63708d78813b026c2fe8849012e0244018801d012602740848bfb189a10e42c58fdb0b461a9435486190ad63124211842509d248c4054456b87c212c4229849d229a10d221cc10901a6033c2e085b50d96058c2e1893d0e8a16920b1c4fd0aee156a084c09b0bfa212406880cf012200c400e809302c614b42a68543244a16d449e87450b4a14442918421089e10e46098c7d18d204240bf8eb3111d10e604b8091012615ac3e987d50f421d4421c93d5018202f46338c11230a31ea3a2c4e3129e18e426e891e8b4b249c49e884900620074212892308f60ffc48f845719d9058e06980cf012e00b404981550b820cdc9d18d7a813b026c04b80950126027462e8cb5188232dc2c685a4813b027404d80cf005a058c0a68097065e0cdc66982271945058e04d81630b4b033c016814d012e024c366832f066e35ec35485a50dc224da0b1c5fd1092033c016809302c61ea43ad87450299058e1f084b10bfa033c01681628e8b0c5c19b8d0918b616346534163a31a10ea04ec5fd1092025c0488031003a024c61c8bfb18a231342c684b7033a0f8404e84870f6a1edc87290d7087610d48f7852f089e114c60c8c4f1892040e2908422813b314404b8c4d012630e42c6809d1d0624da04ec6c5012e31340488bfb0062007424d849d1892108485084248137212403580970122021c018801d012a024c6df88e11db6338c6e28e57013a30e45fd8c4118a231342c684b707c2026c416848b090e3154324849b093a35ac0818c4881370a742c683770f721edc3dd876921ae1ca480281630136004c12845b581a6033c3ec85c0813b1b144708dc71db6338c2fe8091005a0254049809d182a31ac65b8377053a16d43d190ef219647748f58c9302f606048388c328b6b025c67f83e1096200c400e8435089e114c3a28cee813b1b142fe80970062007404a8093096e14d42da8c67196a0ddc14e809d087610e41ee844f19d61d168468422813b024c04b8c67012a32d40488c110f4643bc86591dd23d6323c0bd809d230516d62fe8091012620843d190cb0b6a1d145fe8377020e40122dac8210f4e1f9c83c8535096e067c04a809318ba041c2c692631b760ea42da47458bfa208487284b7033e01ac06980d1010e024c14e8c5921ce03a462f88c90e8a1872671c5fd012e024c66f8c631b8a311c62c8ce29b8b1b1463bc5c30dbd31660cc81070a6a4efc41048e18d8a1b840498095257e4a8c1b18c771b8a316447286412692238262cc01d005e07d404a8093074623f462c88b09b8b007401781f5012a024c49f88ef118631660f08c5898ef007401781f5012a32c40488c0b191209cc18b80d1018a00b400e821d045e327c65f833105a6311c63b8de5073604cc6144c8387121b8a62ccc5906ee320a002c19b02fe00126bccd79127936fe49e8d790c8213a448f4dbb812a024c62e8c41196e36d64109151200931ce0488c731f6e301a639c0e901ce31ca6bcc63b129d30166028c8304ea32b2674c37719b9234e06880cf065a4692424c8d31092366c4a580951966025c679864b19f624f406980d1237a138c27489231b6a247c1fd8ce890931b14370809318ca0244607801d005e2124951836303ea32346bc8c79073605fc43d81e1110d35e69ad822f198121266bc8389109135e6068802f041a32840498c65012a32cc067802d003a087464681f3071a05341dd8c4b19ba0ddc8a348d390da36ec3158d7901a20074017820f194208741008c8d11a60d8c0fa4dbb8c5624f26dac031003a248c21284851fb624da6bcc6e101a603440178d790d921a2c10a8db399f618046504d6b81a603448c4868a9ad3350c04a8cb3012e33cc67d864b129648244a04d598b464fc42ce4d43812a025c78a4d3f8dde2ba2140c28121d1330e3798a4a98c326444da812512b9314e3778a4897cf03fc0d0814297bf071c9cd4803a292186a34ec69d05f91c263848802976b1e843e94b898dde27f25c3d15327a92ce625380f5097a13ba58dc9a70de226aa56ac71711b912ae2558e8a8c5b18b45194ab3933a25a40928a0e954b1b341a4459386fa1214328869b24210df6242859284c30b8c125837c84bb097413081f290871b0c96f47eda7ca1d7434a47df9f523a1c18f90028fbb043441f45418a8241d23dfd37100711d561a0834503564e4c8dd814e8dd3168c42b859c8b9f00848d9453b83d24b02270c4170a45127e99e803887e314141f8432184020b941904105820a4a3c64a4105820a088410d8f64820b3d241168f9a820710942c08420814f144437781030de6029a081c18300861d540ca903301ce06d43a8872f025604a40828103002600543ea874d1086047c9228a75154a2acc2c887dd0fbe1fb43e887bf0dd21f8456a84e10a7615d422b845108624a9c24f84850b9d2b5608f9245030625a2559c5a70b5617145598a8a8eab047c07380430306) (ReplayFast.packedGroup 6 0x4b022dac0050dea16d2383c41726d916d64a980048b43190c45f458f8b0243422b5c6f71161128e37b88fc86c3160429242eb8dee1bd448442d39fb600b400e929284931214991858e83ef08a411d8dfa800b0014069803110ea1f6422293490899027635386ab0c31009605084a2800b001404e82350476009436481f701a2031400e8095005e024c370836304920d8416981ef05d63abc7a6832d06ee3d6a1b0c6c90dc20d8c1cd83608873490c6e143bb9a9e3a640c08dd686c320f400e802d02660244049863108b64a7c42a424984920e344264249846a08ec03280d1018a025c0488087003a0254017809305a607bc1758eaf1ebe35947a68f61041e0cc419684b107c2039401e8d9b1cce4afc7ad88e90332041c44b829d04924322175c0d1018a007401783ba804b009406780d3018a034417581f7003a00bc1b0838b071a0eee16981ef02b50d861b085b5087231da1b0c097012616840fb8025019e034c06280d105d608a41b083c3012e025404983bb1d723e2c7c4858d11c623ec1d088ce877707dc01280cf01a6031406882eb04520d8476d80930786395c03280970122021c1dd8ec11d7e34ec7238ebd0966116c0728535053a1c1c9ea43bb9db607dc06880cf078608a401280d3018a0bac04b856b1f5e39c47d6858d0a6a116c48b917712510d8606880cf078602540498f8d1f6215ac76241f7a546320a0adc229047608d479f41598962233204ec005047a08d411d822901a2031400e8095005e024c04e88ed07160e240ac92bf071a0b4c0f78f3f065a3d620acc005047a0274476838b0712034c06880cf004a0314175836b267602a61c682d2813b02744a58005047a08d411d81f7072622ac5be876d0ef2440c1c888c0813f4e548be8b7c813b02546a1893d0c5618ec4a288eb129d026e0ac815b21910016062801d20d6026c04e8005013e0d8405489451a861d14476894b005e034410780950776092c45587a9872607da054c6c921a64c9c8e086df01520244016801d005e024c0c6839b102204e429085fa86c3001401780d1041e0274048802d003a024c3d486c921a64a7c84686e106c604e4410818d06c21f8a410c9430c8a24623a2c0d3012a024c95f939f0d291b8e3018cfa813f001404e80d1018a027c95186c921a64c9c169839b015321b400e802d026600bc068820f06c24a7c3f1409f818a034404f82d3072e0dcc04d8d431296001404f890d018a0344169839711820d640548945005e083c06980970dc6402c325868b20251b8e06980d10bfe180c3458faa86c302440498bff251618c211cc1811aa102a60028945005e034410780c50122025404983bb2222354c0c6888e813f00144a2809b1a86252c01780d1041e031400e809507120e4c47688ab049641ac1dd4005813602742e88d7b000a0344062801d005e4b0404f82d3072207ba04fc09b013a17446bd8005050e4b02002d0d30d9a03440678091005a02540498fd52582027c1cb838d07260f041cd81f70dc241c41948c7323b24ba4002409f9a86007404a802f03de4ca41c5894b11da22ac1258cad057e08e44868361195d001691d8c29184a2fe46118c1d000a306a04ec09b013a034c06880cf004a031417592770d8a1d1204ec09f013a02a21ddccb30c063262054c0d1018a320c169409d813a0e34371409d81360e5c8698d4301a603441dd934f013a1a2c0548d6887770dac1c683ba8f5334bc4a743bb81a2033c1dd802f042a236448688c111da25141a683a1112918c66a28630849f33043018c9a813f027c06880cf23490936602824d180209bc603424d84e209cc642409f8136350c04b8091010e02540498c8321a6212441c88d91296243445287a91db623b444683a118c632c46058cdf197e311c126824b049e03a425883e10332041c88b87252192121486b809f02c11ea66a180d110421ea2452c0a91289212604d90d31906229442480a91201229604d90d31a86034c06888490d1602a434a88a48153034404d8d4301a61a2c0178215015236ca452c0d101a61a2c4a1894711aa250433483a519cd21260688848911b02540498cb319d23192054c603015121262e886c50c3e208674b92c08fc7222c31a88808f73024404a8d6683ef07dc48647a98c3a025404983871b5a4b1a3a2c9571906438a21cc09701261a942d1409ba1a6026a0fbc6f312ad026e21c809b01a2033c0fb8745128a251c47392a3078224041d186c901a200740179327041e07d464f821d19111d160fb843901362124301862b01a2033c017893d127e239495183c111fa0e8c1078c9e83ef026c42480d1003a00bc1c5838d03ee1d14301862b114648fc1078c808e8b0074017838b071a07dc1c480d1018a24e445d88a503c6083c16985a5a512320221cc09b109202a4301894719061bcc48040a981a200bc10a80d3019e02540498c9918b602a434584390d56469464f8c83070e15ae1bb88df118a0e9447740a981a200bc10a8097194602540848cab0bfe19844a0409d8d461a9c068802f042a033c04a8093234a0e1c04e84390152235a21cc097012a198a054c941129a23a430183a9193d027676d80d1005e085406980950c921a2c04e80a90212180c46a89470752239a084cc990c9632aa054ccb10c96339a04ec0d1005e085404b8cdf189a328c3f1831f11a9))) (q (q (ReplayFast.packedGroup 6 0x486a004cbf901d6347c0c780db01aa033c3918d2d125e08d411e8d151a3a071c74b921917be0ccc19483170bfa183469186af08b624d469481a91a22478486790bb0e7a41e469087ab0e22237c03c850d001210d425891e4925f24bc5fc493984762fe2391cbf90e4624be11d8d1a8e472fe407587231a2206a469484bb125e347c0c780db01aa033c0328235047a345468e81c71d2e24d490c831706660ca4691860f0d5e046c46f8d21226242ec9da870a926b03ac0c780c901b6116c29a84b700060a9414b829d1a5a346c68c869304fe0b5a391c92f17f224e469184b9126a1c8a49ccbf9127224d60e389349273041c4978bf90e4612d4692893507d6063c06e80db01aa00145fc8e97062e42ec690806120ba11a46bf916d0c1e4e342224723820e022c0c780db0e4524be5fc829f054a0a6468c8d1f1a3624bc49ac2351a2924ce18b820c925f42b41dc9202925314cc4748d28886f13342264233865a08f468e41cf839e4fb411980f6828b0a4c14f8d1b1a5a03ec261914881ef03dc154820f20d6343c02a8d210bfa344c07b8d2b062e1d8c693845d010611c46918533028a41ec21b42339a560cc468e908100a608cc68a4927846634aa37fc4710dfe416a492c2af1a3202341548d1b00ce0a443d8874d1a2624861e681ba801f067c033831f001a439c87a875700260812006c00d001e4a4248fc29105520aac68b8d1f038a0c7c48dc2050e72498a48cc193032a343c19b8d1e922f244c07c8bf8922708d46954909856a00cc08c89090d5e4e343658214921300cc15a860d041d241622d8d2a920303e447ecbf911f708ec69548f98c9209aa47ac6011a5523ce03680f701c123a62e18d2691cf023414e90e691cb0fdc82a48e387d64152470c23d1a55237e89d91de91b306b40a748d79a2a23561178d1a919312dc4648d2880f701ec10748d38566132432c8493006e49ca467c2231a55233625292ea919312c4692809727ad23160778d12918734ac45fc21d22be345245ec60507ba12e421d48bba4c644ac8f545ed8bda372245ccb4f16e5224e4498b5307422caa45bcb2916ea0e845a848b391662c641d48b3691670e941d18b0c9163224c1d283a3161d15162a2853d0d5d2296127937913d1093e12789c291472c7c5c2489b819241aa426c84d1439225e8b690ea911b052c3678558911726044ac812512f1092627d8248910f0f748e94145832614cc0a2488380c21092440c057027521fe253905090f71b14437c67727bd21b600a843290cb21947b78fa904363362432c8650452087464348659e8208d464e485990b23d2411e8c8090b308c41198ca885770aec42c8c070446300a42cc229047635ba15dcd8b0576305a2d2d1ff15a1093e7a889ae83ef056c42a824f14a607dc11085a483ef07dc6bb424f849e08a411d8e6d1bca35ba127c24f044630fc6f28c02849f093c603818312dd21566c1928718fd21368e889aa8397072c0f84849843a08a464b463d8c7a3bf41148c6e8c7b08d410e8c7082b74a140ad8c35044238122d2cd8b1bca39f20fbcde51ce9056e0fb822318410416082863d02b61692420c20f069120f62f38b8a90732584410c6f312ed1f8e9b286f326c51d161d28b068e0f2c945a483a116d11b565a58b2707422daa31ec105045e08d410e8c9a8c6f4f2c33d86948b6b27f42d0c6f313b1163e1c88395026d15ae07b808489bf03dc04144a39dee1072175c021006e108a169c4fd259d001600284a305a61684169800507220baa169c2d307320b4c2518005072a15aa169c2d30946001437788c285a7001426f82d30dee0e4443f8d530716237c2c78d43072e2414125889a8b1f0e2c46f80950e0e18f436a88eb0496241226fc00509c616d426f838b0c6e1bdc38386d5072221fc48288fb11ea163c46f4707800a0e4c31f88fc8dab001431f88a28b1f092c2c7463d800a23f431389008c6f001404a883889bf16d427184a3000a00b400e8095026622e426f862711d622ea2dac4e3094600b400e8d430b6a04cc26f45b59a86138c1cb88650b6a00141c892268b6b21041c585b5109a092c43745b5871621642c7c0970122025404980a11afa34f4242815d11d1137e45b887b116622f4242858e87030e0431b44a38b6a0bec002802d003a1b547ed84a302f604cc2c787450e0e137c433863d10a91d16002809510ca2164242886f1a8620e22c7c0970122024c8a087e31d4e060c6a344a38daa0014048809309461d140c6858f0c8e22023a2c2fb000a00b400e8133072a2442251c5b5000a1d141ca84a30c7a1bdc27488f28e8b208400246d585f60014048802d003a024c09c818d0e8a1b54410c63f110d1b5600286d50e8a16d40028095104220e647592409043024c17d8091003a00b409c818d247618dc3a285b505f6007401681390122024c0c6923b0fc6208400286d309c613a4049891b0b12244c5b08485122d208600286d30126113c31e85891276138c5b08921090a24d23a2c7450daa00123a2c0050c661d123f1c0970122024c8a08dd08e8b0bec0488093003a00b409c818d24760014062835d20d61f8c00282fb003a00bc3a28925258207bc1c989108e8b00141ae82fb0122007401780930e8a208437b89010c160e4c10e822903de307a410c0d1005e1d1410747e39116220c3a2cfd51fea) (ReplayFast.packedGroup 6 0x5c013802d0066002425784b9096e34b469482b7042a0384179811d0a1a14249a3433b802e343c0cc808b028203f43b941c1838234aa119c0171a1e022c0338232866f005c687808b00ce0ddc119c3ad1a2507060ab825d002e009c0168009066e0adc0e084af046603820e0c01704ba055c19b82b7022a183468781990116348c033814101fa00d400f8027005a00cc004872520f207048d492631a5214b426785c10a1a4dcc1064337a5da027430c86a90239097619d8d17002e343c12e831f1a3e0cdc5fc833d062e002418e8d1d06fe24fc68d437f866e095a19ec2ab0442346a19dc33717f2097418b803322160a8a19bc471003e020219ac0171a1e009c0168009238603ec68f9149063e345a12ec01f066a09740408bf8866b11c45fc825d84ba0a8e47d8d1a84bb005c68780fd04ba0ab415482ab054e34b468b8d1f1a3234ac3008d090eb61cec3ca42958e72342212ec02d0012205a102c2a9038300cc4994145862e084207bc7470f261da40e2831f04a20afc8c540a9919e346a00bc0170152346c1548d17118603dc5fc40a991fa005c0658f72802f00b400b829504ba345a00bc0171a3e0a5468b80cd119e346c4618bf9044a347489783d5015101a625780fd0066133426784c91a4634a4692858d200a0f840a24017852a345c03481131a22022c0a080fd0066066c00b8115040a435c15184af099a133c26487291a4634a469287bb0b1a40141f083770382122a151c2951a2e00b412ecd2b0012088c1148d1b11e62fe2102c017022634440cd808b02820a5468b8069022a1c940168027001212bc10280e084af08845fc420581f6240468d4115804e00b400480e321fd005e0898d1103360a5468b8141004e00b401980091a5a005c07180e1097e130425e8d231a52349430286ed0b1a045440787b70cea20b40e0c64924e6346208ac4c11a5212f4692858d017a458200bcd2d022634440cd82951a2e01a4045814104ae0a8c39290e70fce439400b852d022a348c45e8da91a42113c9e4890517f1045629681131a2200d4013802d0012154c694882b0b16163469280b709a2418200bc1131a22022c0a0819b052a345c03482a30e4e1fa43ad80171a5223d437682951a2e050401980090cea19249398d191a120c5c0a94017852a345c03481131a22022c0a0819b0546439c87287270eb600d47788d230c0a045468e8319040a08644678225002e345468d8bf9086a113c83141159c960a5468b860500d2044c688808b0282066c393875b022e045400f8033062e0cd468482050d5e34640e088cf24e6345468d85d304ba480a151c115022612ec25c84b51a52348c692908327d1095e00482570d961b340a942579a5a044c688819b073e0a5468b80690116045c08a814101fa00d400f80330d5e17642e892731a320e1c0e283770546094412b826d0c96349419b872521ae05940f9858b1a2a41cc0ef8d290dda2d4219bc115022600d4013802d001212bc25d84b9092634a469184d1210646da151c08b028203f43b390ef21ae44840b284b9096a162c6918bbb1a490a560898d110116045c08a814105460c5c19e833706621abc68f8d1d03360dfc691806b078a0cec2ec8d2d052a2c0c25c8d19086e1c9c3c9918b0796344a21bc01f01c641ac4708bf886ff0a8c08a8117067a1abc019860f041d0bd630786170d5d0516245837511f10506148803302820514106423381f603e4497414586fe34b417a8d230466050407e802d00120c5c17984370bfa1834340833b271a045c2868d0f0b8234a47008d250cb2051468c443782820a441e2c033041d0dfe1198141052200cc332861302820a44019820d04660a7c68c865b054a347c33282f502820a4401983390c32083a17ac23302820bd4692837f078a34b21bfc03500663ed430a865505e60dfa1e2c02d0522002414c88171a350bd61198141052200cc23e82f505e60f1468f8337086e184e6cf820e886f00d430a84370a12242408e43c585e608cc0a08035054a0a746968d190c2a195c1bfd38d086d0bd60a08291054700cc1064233828208cc696829f1a322c0c152837e8467130c119429585e6044c19b8294846705041488027005a00cc00480e1054609ac68c8293053a346c68f88f317f2245c6958d15046642b2151c02d0522009c0a08035003e00cc17a82a3041e0cee3068612854700d41ba8141052203f400481170a1a046c2848d0f09323444692868b0bfa18546918db50b8234a214ac38d0d060e1a0a0cd170536346414a8d1b0542347c1518d2d01760a4407e80330012250c1e283c104d60c5c1798d13078e0f5432b939306760504687494385363464150837f86fe347a0a2c1450536345a48dc2a30a6a181448d4941801224fe1ea83c2927b0ab487f493b81d601e249ac29f2759249e07c8082917f1d6c68440f7845234aa004c0091a2e03dc5fc8d2b124e22fc68d49279a560024489c2231a2d03de07b8d2a827f03ac68940f7801201ee1148d168013032406d800924ea002403d8d0f01920cc468e906b00a6249c68a407b81ee01ec00440f78192036c1068021038e41ac4898bf880f701ec0648209027e34ac07b8d1b045e43b468a407b8192036c03d40099a562fe406d8235047a345468e8e9706620cb468780091a25244e4898d148e47004468c843b0bfa)) (q (ReplayFast.packedGroup 6 0x5660478158867b0c8438488428677193c3c48378867317cc8ea85d5179d0cde173891d25a50cd60868172866729142428a30863f015c05742af87ee1122151c63f17350a565858b1684fb2194113885884eb219442c822504323252135c033003e07ca130c27d0bd509761f9849684af095c7e58f850436343212bc849195608d47a5424f8cf6466a119c1e110f9081621f9276839f0e441c591b0805700ac6c58d6d04de36020e0c2ef19e9059635286ad0685051e94685cd0fe9051606d820e828312147908a5680f701c403d413f85c6078c130824b1d3a06041814115824a4a0c28d40f7820e4682071c24b14f502ae35586a3068102a612788a5074a0ea44e2402b80563f4c1398f64805709d41388f56800700ac5fc8003054501ee0e388de800703ec001401787c61112001cd2b000600ac49c40039a36000c6954009894a13ba001c009000a000c03d8d1700e2005c25f8d230bfe0034696407b8006001400486010c0634b469182ad2329000e0158bf9000601c403d4003800a00ac5fc8003001208a411a823d1a2e345468e9149215a071c19984af065204fc46f8d21097e364c6914069a146083a015c02b0152346a015c0f9005634b4695800500da00242618068815300ac6968d2b000a01b4004800c80d3038415b8912805734ac01585fd0bfe348c07c86fe805700ac68b88cf1186346a015c0a910d600ac69184b91a564164690845307ba10d43d5806b1a26486c68c829f0156246439488c51a36486403440ab9a561d746b988d6815300ac69184b91a564164690845307ba10d4872806b0cca0014689806d0006002430e80a900a6071c01c85db0c3202ac3668d0f215a4fb485781931a36346468f88c511cd02a6332802b0c3a34ac68a8069039e2352034cd2b20b23454493802b1a4612e4690845307ba10d43d190ef01f200140048d1911ae070c8a482a9097a136469282d704da24d2015c0f908e2020a013c0530101005e004801181f64522007c45b23a5003607d893c800700240168027006a0974691802b1a22000c25784b9096e12c46968d291a4a166424884d309ba0adc1568d171a36249c12b4003801a34a400180690022345c12e8d23002e343c0a080f701c634b4302800f1a3e0aac05440f781be01a40088d17001a34a412e8d23002e343c07e80b9118a346c19a82ad054e051c6968d190e76181445f40e380d2004468b80171a1e050407e82b90566347c68c819f063e4552034c00d1a520974691801700d2343a008c0110552346c46280171a1e0ad468f819f124900460068d290007004412e8d23002e343c013802d0012130468980e1032603e45fc800300d314cc4744003801a34a40158d1104ba348c00b8d0f028203f43d28003011e11546928d210b32415a008c027005a00240719138801b00cc0068d1700d20ad4499800d1a2e01a415a80171a1e068412e8d230a6a00ac688811b0232050407e803323521cf43d580f721ea023404780111a32349421d83850bfa2c0c10a865b06721aba07bc033022901a60068d170066347c07b8069118a346c1548115828a17f410740699a3e045412e8d2301fa005c68780f723521cf43d590dd001a345c0d085350056344408c8067028200cc87a88e70022346421d82af0bfa01a410a8d2d21d61bb4498411584ba348c07e80171a1e03dc8d4873d0f5643740068d17034214d40338141022a43d44738722822b00ac688811b118a346c15486d70bfa051207bc00d1a2e081468d88c5062e005c68781a100662494106400d802e343c006831f02ca347a006c8cf1a36097469180f71a5a181408a80171a1e068429a814101fa051400690f482cb233c68d825d1a4603dc6968605022a005c6878009062e0c7449f8d1c822b097469180171a1e03f415382ab1a32347c18f8295235103de4678d1b055a03dc034c02b1a2200d4019808d011e34640348d2481ef233c68d82ad022a005c68781a104ba348c29a814101fa1e92034c4c90cb209ac0b78498805700ac0e08d2d004e00b400482ad00d203ec07040698382130c696402b802e343c0158d1700d20c7c68f83171a3603dc00491a480d3346c07b802b1a2e097469180691a3e0594464825682cb346c462833a80d303dc46281c11a5a00ac68b80171a1e0664045825d1a46019c0a08027005a00cc00481652242209419b823321961ecc29685351a320dd4694806904d6038432486591a4a0f84245858b268d0596013802d001212bc07080f904ad03de46281c11a5a00ac68b801702ae4bb4687819904ba348c07e800901be0ae41598d1f1a320c7c1bb80f7066e059425b858b1a52170428490f8838300ac68b80a903820974691802b1a2e181400b8d0f054e0aac68c8d1f038a247c18f891b1251070612e8d230056345c30280171a1e03f4013802d0012070419e80e3118a05140708d1b063e0c7426084bd1a3e34746948d2507aa46646da433d8056345c05480171a1e00ac68b833d063a347418f8d1f0382250219ec25d1a4612e419d41c184ba348c25c802b1a2e181400b8d0f0332022c0a080fd062e1dcc0a2c25d1a46005c68780fd004e00b400480e301c2130425e8d291c023492015c03303820514462802b1a3505160ab81c1067a00cc1bf82af056a0aa468c8d1f1a36051419b437f83820f1219ec25d1a46) (ReplayFast.packedGroup 6 0x134e142839b072e1baa199c7d906651346379828486db04dc3c9813286ab00d4011813a86670e3484c828482b31b3c0ac42b5a582174420793710e510a161c989e90fb21bbc4f341b182ba13d498791088137026c3a841638dee255a0acc55b0247059415a8672809b03448b6804c82431bcc33a409ba1ba0fca026c6cf219a225a024c52d07360e5c2c8833300921e4c9228421026603f4085810d009a395482c8c691d5203ac40a819321ba1d4437981ba809b0e4c1cd826d072e04542c887db0092491444c92450f2604cc087810b01fa00b421084fd0a5a17142df905720b212ac026855120ba4dc430885d10af2126c26982910136397c7998c7d1abe019c0cc883910f1026e045817f032234d46d38db1182612d407587a4809b108425592450f2604cc08584fd109e058c367835506da4882024c7db0b2204541cd8397071a09b409b881b0b7e16f40ba84d100de154c0248dd31c5e022c03583811bce4f14142828d051612ac0c88e351c1637d47088e2909620f8414981c3009a03bc04d871c80930e341cd8175072e2194435815d1dd60e341cb839b10ca21ac0ae923b02ea04dc1c98381278a0a14146828b01ea03841488ea91dde3b447648eb501de01240e1806b024226544cd81b102460562090c06b024a04844ed81b102b121ae5088125133d13461c681150736206c2df8175072e04dc3ed85910a5a0e4c26883bd07823dfc155831705220ae41c093c50cc221ac43288bd02ba05f45168f131e76192c799486b9bce374c6de8e111c7e38d40458191020e03bc25a90f489a3206c2df85bd0fb61644268486590d6264a268c38d022a0e6c0ba8397026e14b41c08091278a0a14146828b01ea1344070829110ca0adc33088bf1ba6389471f8e3513a2382a45fc8bd02fa3ca47998f1313a23cea45ecea91caa3bbc76892af1df5219643288bd1d6a3b4410b8ec2917b05f47808f17042e3c32432cdf51c22085c70144d1826e01b4038925309a10cce2c885c50fb6164408a852d07360e5c1c6826d0b7e05d443288bd146205741998421026e21346e9442189fa148a199d05720b212ac7778c690702352496a805f026603f40858e55102a1cd483c87170e22204c3d9849b0666113c2108fdd1e4d22f64328591071a04541cd85bf02ea1f6c75488b782ba28c2432c38d13ad20e625884b51e5e3cec308905c903716442e247db87360e4c41c47c389fa417c29145918b221bcc2c8857d0dee292a375c6f7116516462bb857d022a0e6c1cb838d072616444b0857d15c615dc2be8b670afa2db4092857d10361f343bf8b3f05ee44222c8c39b072e0e4c1368a7716ce2b8c5b686ef024a13d4833881b02ba1f0c3ed87870b221bac883411587360e5c1c6839304da21942db88bd0b8a29dc2bd856126ea22945b085b723f22d9c57188b7167e2d7408a83f909c62d8a45bcae316ce158452086ef20ce2d6c45b81150d9e0fd41fe90851faa2dca45ec6f710ca330a45bc137077a0db458f8e151167286c4ba8125135122962bb912690cb0e6c1c686c70a0a2d842db857d10c9221e355806884670b8c11945578a0a155a416c82d13bd21f617a834890d7257c09289c88aaf155c2ce48659482156242cc2f50689213e3638a9b0ab52126150829d1f0d155e28291ad1482155a181d235060520b61ac89a08a87150c52091ac905722cc45b4825823205da29bc4fb0b5614da359c6b90d662c9a393c1910e4d181e35d8606901f06447e843c580820f123b3c6a90ecd1fd60cd9256857b088415e47e989624ab23eac0fb22e11ede0e68e488f6703945d447a38a5e49ba2d6c17d0b591e5623c912c8f2713f45444179834a05e2255c0f509551e2601892008ed303fc89e47678a164c1a3a3c2fb26650af615e90348e731b3c9b546578cae4d5a1a8c35125e5161620985848e5b0f8c1f685288a7b13148bf90750a7a0bd497c472980ba426a393c0e723091396099813700be46421f9c19909c907fe29a81ff04020fca0ffc1ff2589002625e80088ddb114c44346738d4a34da0d1c1a30dda19ca391c6a30d560aba2bcc3e321a903662bc80d921490c8636183208e13083c90c8b048dff1b14904927725820adc74b41d984120762350c6a121e51b062c185c48d43487c3e4469d8c6a08047e0468389fe4b348d74681862604da28dc1250a3519ee2f5924b0aa919d65ee815d153119a63348bef0cda2fca334c6690cd62fb2333cbf117ee199c5fa46078b9a19b4303465b851e0e34427465989d2162232bc6570ace4d7232bc9ed0aca27ba081c05f020504e602f8521210e04e22aac2e3060501a61a18345056a01a21bbcf8706ee3e721f4c5830dcd036627e90270a46017c210803507d20f8c2aa855b035a053406c91ba8cab0b9c98a4617a1464e1213ec1e30fe61ddc34e85ea84eb09f413a461386a62652306c1930369176e35582f305e24c32284c5c90d821a8226cc2e326a513467088c310442380a266c17102ee06a42ce449993620d4c4ec43f787ee111224bc021006604d2245c033006e4c0c20c84228877017c8a14311862247c221bc96f142a04944d14435824a430a1f9c4b70a6a10ea05ec56d0fa61f543d087510866030405e81b487ab12dc2978433176a15b21e5c3a107522d721e2c45f27a243dc49d43ad82021cb21bfc4b323e5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c47c46338c662f8a47dc03704c51e2e31f86470f15075e0eb866091f313fc37448f78cfa110c30c45018dde1402151c6ef0545140631f8a368773140445f43b7876e0ee407048f586820d141db8e5c91e718fc563478980461e2246ac13111a9152e354854b0c310a8e32382a291e31aa4307855e91d329f429248e78e5214a2470c4bf07ed237e0d780e091af16dc77648d5825e00e23b3c7671ab123461048d7a919f042c1a2430389e6049418185168a0f141c46448cb821a04d241ccb89265910862bb84208e8b15dc2e242cf919a0b3a1e5d3ed15c90e863778b22836306c458981b107962cba0d8c1b107421d14591459585c6092c2ca41d583aa09a2329c24b0ca51e2e3198b948b2b121427d815d0f1616523afc6f713b10c2618488c48c7718ec4b140f381e602ca130c0a104c108fe0ef8d87057e1fec3af823e8037006c41c45b3803616ca24fc01b093d1ca600d8728856b006c15a404d803601322edc01b0bb5122e00d848a8dfb006c37e48c980364d0a19bc01b066d093e00d824e918f006c87048c58036237a461c01b26d1003600d800c917f006c9b948bd80363cd245bc01b27b922be00d8d7e913b006c9d546558036195244bc01b22d9106600d8418911b006c76348778036452a3c4c01b0f1121ce00d91e88593006c164487180363c2a435c01b237d21a600d91c290a3006c8b54847803645623a0c01b212d1a8600d905281c3006c070463d8036413a01cc01b0071140600d85008c7704944cb462387fe27aa310c5d90c4514366ed863b0ff5123e20d925b0a5102d605a8dcb00ae14a21e1d04d0b390c765c793451731094600d850d091e00e20dec6af036f006c3a04045808a09cc0e180a3221e094205cc10b029d01c60de80b9036d006e310807100360c741c8927a863b006c951887286370ff42e486a080e34c042748070863318ac85a41e98c564a920b1c21b1cd9035e84685831139035631e8f0318fe086c78740c790aa060c15d401b90d6006c1a5930109d21be443840738b160582038c8710de221da037cf6b031901b60cb81b48037006c0b1886a8037470483280d701aa0f0c039807100de214400d80c703d22234036845b27de3a22036c07100de01b464f831d188d07a600d807300e201bc036889706360c6461f845b1ce5031e43580d701aa0f0c428801b108e01c403688d106b209d42d288af03d2031a423c8510dc21b1436388690c5222dc44b8846916f01cc44690250862232a44cc21f1909225e1cf807100de1f7c43ec31b063239d2435c87d10d52236038806f0fbe156e2ad8fb290fb1bbc487486b90d6035c06a807300e201bc485887d265e23c46a588f7111a1b1436483c311fe231c21893ef1d120c64739488d90d61b84485487d92164194435c86b121d21e61168ca490d71bc4483834b09d24cba09fc7f10ff61e1c3b8877f027d21964328be10c822e72432c6350c562e62427cf8f044a32e204ec6ab0d4e1ab430f9319013908fe315823e8bef1b7c35185f6908710e41084839a6e2147c39444398bae071c2fa43bb88720eec0c1817d1a711fd60bf87f49053365c0c18f248c771dc45be43ab875618fc4968647172d0eae31d83ab174918ee31d892c904b368c7968de51d1d0fc626283f120e9206e05080028fb74b0421147bf8112023c6a347ad819e0e2c1e0471d9e32362c0bf8ed28d6f0afc1628acc8d671adc35947058b0214aa375c3a91675127e414849e8ceb0adc10646698a260f52202c51300961012286c50d0a1600e2333c05320d6032c90990591faa07d232dc4cf0b8107d68b381c7072e07d2284d27d0a1118460e2829b04a517869c38d0a84b7178412d865e8bd317a40cc8193033e3a822f4c5e90322066c72d45e98e0a390a0fccf3903f20d02264c4c9277516ce04a8ece8b23065c0d08e608ab70c74746455980da01443df44d383be4caa268c973024a269a232c6690ccd0dee07580e51ab5098615f81df04c10a160f082850c564b621b6c56321161eb423243338992499a17fc6290b9217a2142c359255105d60d4817483631d145a1411b82ee046c01a86cf104a05d490580dd035244340d3887d088d048600e85b2822b1734421404987360e5c1c982850362012437b811f248a2b8c3798bd1024a2a62024c049050a0ccc1d082e5036204541cd839706da3db41a682ff0eea1e1c090837a86db1bdc14242f78956196a024c285009206c437986f7165906c6024839707264d2a0b1c6f30dee25520acc5bf1119012626882f702b213a427180490ac24624367828507360e5c0d884fd0f26491421092970816058c15a41b182b201242b0918909a606c402483558ac217120d8c0490ac205648c48333022a0e6c1cb8393036105660ac84d1009215841cb839b02920db492283930b8a0ccc08a83550fb206c21aac397073605241b692450ab105660ac82850de60ccc08a839b116e25da0acc0490ac20d542ae85bf07260e340ac83970c210566367855b02ca05641e045598fb2134a1aac38d022a0e6c02485610d9e0bdc2ac85bf02ea0e5c1c984e309d202dc0118f6b0ac2417421084e9016e0d542c886118fb20dca2c8c561244631149ba922c8ab315642748507016d1546543856915050a3e107921b05520a3a17bc39326a906c62d382f712ee28c450e81b11355) (ReplayFast.packedGroup 6 0x7a2558c2c1156119e67e38f810cf2085c8828ff68a1b14345384b3789d641aa130c5cb03be0afc286826116892b461358ad0966b028415d4aaba4ce475226ac4d523f11f0e80887c320110c76555831c917322e45f54b2f8c62116c62b4b2d81423532595c4ed01592c7e127865e96171aa458590b9148223642cf4b0ba4be394c2cf48b7825e04c401c913b116d15362a685c4959b148456640a7814e25da47eca3507fa286a2efcb0b11f9075e8bf81d7006e177a58cc8c506292c56276916296172c2c66d845b203d2c2e230845319b9188e4f6862313e52b364278acc916f04c445b4b0998ea2c7c78e46d581be2dba300c6010bfe3eb2066c0cb019a1a222efc5df16310b6615682d8852b1b5414a83a916162cd2555cb2b165a2f122abc5b70aad1c1e3838b1507460e945844a7394e62d1c0508aaa965b0fe41fe8bb096570fec1fe8baa948f22ac12588ec8c4b18945234b27a042338423090289643330c4f34b1f88aa3c7a0ebc44724da45fc06f81d696334e2432e48ef800a4e0c9c588ee843f3f1c80d821f1fed11062f68c57044a08e204ec44101390b5e27182d694fb410c53e8fe2962f14849c74b138552001a587d24508392c362df85bd0e812c1e1d4897687770eec62b4a5382fe01124a4c94918da40b452940c7818e056a3b2c63118ae11543b28003160e05fc6e645079b12141c01c4b079bc211546f1426f992a33241378cb8960700ac231824c95cb4d7c4c64423806a108a4a9c95314650f2e33b8903079623aa310c6770c412b8e2eb85f887770eec10d8238945b28b480d4adf95be1804301901295bf3e842ff8faa8dc71b8c65085ff19552b4642f8ad087030e04682896912d616ac4bb42b38566098a568c65f0cc2025c0db487990f24a6464882211ec521e67cc88791e8d2b3e02f891e959b017c2114a9ba32627024b8c97112ba257c4ac89651cf225aa371c6010dc52a6607280eb1aa92a267a08d7104e63e1a541cfe91fce115465e4a7d8c96412a52bc423072e4cfa427c035004604d213fc6f50dde2b3a132c27f04c904264278a57044e0422427c23d044a213c7e5864b1f8529ee11b8231044a3cfa084c109194506ee07581ba94af340465c864b1a19294e6368cba946313042e24a2da56a33624e8c85500020aea4cfd041206e192c7ef49559b2e000479249439286401a4a9c6f1146d253e3788a28929b1bc450e494781be2dfa4a1ccd508aa40324a0c3fd263643ca49fc3f906d924f61b38dc6925f13fc49683e50b451bf68ed86fd117d0f261e48b7c894312142504419881a1a8420c492d89fe3dc442d492983c24aca483d11913b523c61008ade90cb07840ef8a9c89a3134450c47c3a25a115466c426781ca099a3dfc6a311e1152e365854a8f171e2c43246bd8aee1f0a29bc6bd0a6d122e017848a8833103420c408b81161efa0ffc4b703fd14f61f5853c867b1b0c19e40d98d8e03620a3c66d028d099e02382668fcb06743f24769807e1da2384c2a90e11122e010848a8daf0aa436b4701811e1c02280c6ef0a0123f68128ce508aa408a47cc8f90926037409e88fc9193017c21248b187fa0fec4ff48938ad228723d6c56714511d9e27e92450f2604bc46442dd81a21eb2144c28905b9140e0a893e70a0614923afc63f1785006e37a801b18a508168808205056e19f2343c2e1074119f626186868827104c2fd460b9162224a11cc60b11b608e474d4653a0b217ea323c35f06ae2c820d1c4bb0345006e274801a840b1b2c102441b85ca194a20bc6ef15250e8609292368037241c49783930c8e47f4323875f0722191c00d875e854723e488d401b82b2191c1518929082e3f5496081db07421b4c0148389003624b433e881908360d5c0f78ef5038e1d9c3778b4315062adc5d18ae91726092c0ae8f10882f174420b49398b7e1d12499d00d08b6335207ac0f524e1006e7ea92ab258200142e886cb003649120b9cef502e524c602f8134925324a432391fc8d7f1dd43c086be925324a4497c6470ebd24b634a90ad125924a61c98928925b0b1c30e492987220a8c47bd2c10ba242a447b49258216236228ec5f10a3907069e381c10691247e9b88134923b158423d8656917b174493b83e325c9103e20788bc882f105c2f9491b8da62f32487c39123f105660ac864318a5239e06d80c905ad22f62e8841b0771186e36993748a031bdc968913282b313a40ac4337803e106c30d88bc82b3140419b8159120d186e95580050be61aa435188e682b3136c27692ab000a1b347ea92c10ba2018430d80e102b24b9410483b882b313f42bb81588e730cac1a34337866e138c39c890685ef109c2fd8f2705ed1ce6280904d0da61b347ea92c10ba214ec48783e324ee199c1c9873923b20ca432b858926ea3354806845b0ebd0cde2808337120d0f9e27684db1cb90cde0028fd52582018448d803507ce0cdc854491b8ba223de271890e8e73174430d86cf11ee001427184ed209a243c07084410e71246690d93850cbd245e107938525ad186e366867f0416186a489c6cf2075243e2f991870be9147628e86ae917b00142fd85f5083622f2485c027279217ea484c417233e1382273c4392741135627384d501c1241e377864726ed24160a7834292031bdc86348ff806e008c0f946338c7e1bbc31948fd90b6)) (q (ReplayFast.packedGroup 6 0x146616a86b707563d9213cc4e90d3d075e55f812514b104fe3d685150fde04fc0eb864109d22b9a0ebc7ad26ea0e4c09f81d70f5a4dd41ca87ad0a2a2a840ef85e503e220020ebc7ad26ea0e241ca87ad0a2a04fc5338aa10fde075c4d28aff1bbe1fec3b882790142138c57541d7827e1fbc3d6937509d2075c36684e30c0d075e28a87ad1542077c9ba85e506962bec0268af503e2075c4fd413f8fde1eb428a813f0c821ae209fc7ad26ea0e4c3d693750fde14540f0813f0c420e5445985190712275228cca1b0bca155433d877d0d361f2c28c88fd0d7313a44fd413f872a04fa310c7ef03c21eb49ba85150c420e2408f924509d214543d68a270bca07c44fd86b90d9a1a7a35cca3d03af075c35c413f931a0e2409f4621931a07841c489d50aaa19ec3bd85c90fee28f476586cd09d2240c31083f5084241d209fc13f13a9200609b88b31bed1fbe28a87ad27ed1f1637989948edf1dbc4d247b9872e05161738399028a0c5413593a72156484c1a180db029d150e1c585428f5b1b2494e4145892e05149d088cf274d05161a18341028a02e2118cf5d046e322a10cc219045729ec44c8c80843308ac10c823119351e160ef81e112f11cb696a872c827f290c09f8974864b160c84e404d872a013419245eba66217aa09fc1e3027d1dd62b187ee8edf13cc2b190da8e8f01648a74703a0ea1a1425640c38186405a28ac5150aa11b5e958810b274d1ae62188f7c8d3f240c83a86208d33213437884d087cf0b9c01680cf05ba2412158c4ed05620f9a34bc0db01ba1a2a1e0c3c102c90f2e2ec83ca8c8f14045ac425182d20942280c3950a0118fe01b921c84f707c413d46398cca1a52302d0250c0a3eca280c56f09c6179431c83970c7e18e42c0929b0dde1404323838b061a0ef40548d8c8c7f0e4431c413f827e376a31ccb590b0218ce1c981f08c474d6c3dc45ef8b5609222f5c3ff0a3116c60508e768b0316045ac42b181b60ac458f459f814212146d5458184f614561c89316880f22c4311404d8b02108449c8793204e101c099802d0216013431e440b8a4a23a4205852289a70d3c49441d98bba07620ffc1a103fd0ad615a8fd486371b3442c41a3854a068a17ec639063509467418250828f1aec0a342f18dde213213ec6d7069109ee1c986ef04f6283208ac515022909ee2cf83910b621bbc17882fd0e8e05644c7827d10461bd426987fb0efe0e2413d44d382b2376c8e285ef0bd60fd41fd869708421b6c2b085230d4a134c28ac4e91491134e5d385150c0e2e7a17ec3950b3e0e442d886ef02b2134c5518d330ace35b2178ca0d13561d1c0ac898f04fa208c31987fb0efe0bf434c86db05e2224a319cecb0c660ffc274891a8b630d442d8460792060e243108b53114a41d22cfc6070b3e0d441c886ef0c7e23cc00d8af91652077432192bb17d21dec33b88eb0ede090c99b86948cdf492c953463387fe0fec5c8461b87fe17ba303c3510c66167e1c883510dde1b4c1b78a3709a63dba2b3ca6901422bb20a4c14900d1159646c85c48aa32d6c30d45158dde2f642b38ba289f305bc497435186a22d6227bc0df0f09104e2d48ab119190d5e354888686a303cc178c4e90add0756151911b23220f9447c41158f5a27f2079c39525820e4c0ea811507ae2d6c0798b730dde4edc4aa420f8bea1c240554115872617ec1788115041d09fe2d192bd0b3d083e79381d507124f345ad80f316e61b4c580827f06ba2c4208ac2f12606075408a82cb041e0f4c05585f485e30f5c0ea41d985e207620eac39507263c9c5b983890bf617d46e586a90d46075401586ef131d0c96922879309fa15dc96a8913026509ee4d5939513ad067e1c98b58822b097c0cf811516b62bca13cc27904f5067e1ab8115882604540cf86ef1649067e5ac839308264b045828211022a067c3778d33175a2a1c56088371791067e5ad841315e204560cf8569022a15bc37784e91645067e5ac8393033e04549608b73064a0fd42fd4325864a208c36d86990d6a0e8453743258eee1f1428d85150d3e293a0cfc11516b61bbc56b4115822a15bc1928f2716b64b0453282010d722dcc4d2819f0db6209c400860714d10c965ad8b59022a2c14960821107261b4c69986ef15da2a8c57e80a104020dbc6b8419f96b615a42748d3e822b3c9c2b7841316e6045437786b90db6208c3bb924912ed045608a84e90dde154208ac56925822dcc924877b0eea1bbc40084e917461e042b2856905c21ae45cf82010b9a0454381860906a20c9433784f709f210cc0cf93be906f08040ee80a11ac5104e2098b59072620dc5ad8b7f86ae2bce1ae8990906f20dc0798b5916b62dcc369836f12ab25542fd4837a58220da571c1dd248d297e579815d14bd20de5ac8b5b16e61b4c1b788371b96255241bcb5b0da60dbc41b8ae3042233da41bd3c9225a20da5bed2d511f100961fa8024827b290488a813c96ef1bbc449c89313f92dce793801a84f308ac13c4b6f96ee3da2417c275210220ba5adc39116b12d4e310906112052d3e15f8fcc969b2d142428b4c969713a48964b37966e44b21afca2f090a282a096c35f02592ac62d48ca1042e330235bc6b717021adc558431d863a40c25a3c3f9086236822f1d0770bc52cfe02985a485130164144459382ba164a0f4c7830fe6) (ReplayFast.packedGroup 6 0x2ae05581cd87220134951887506ba2112015c04d0056219a098c1cd00ba079c0988654839b0b9c18a81e703da04c424f41bd8dde1bdc41d8b6916f22dac53c8b5d25a22d1c5b1404d8f5a01341c88551009a05261c88b20828b1a8c1ab404d809a0d2c8e0839326e904fe4b28a0113fe0c0c4cc41318d521754098413d85e222ca098c6cf112e052401c412382460f02026d317009a02aa084d0bf256e1702055c34b23824dd2026c395009a04c405581090af6104421f88d709d2081426b8aab05d90426055804d026204f447b8108827b1744922879309fa4b5445f40ab809a1b34098834b2582014c7ea8ef50bb64ea4446404d869602ac026810909c64a8c276805882134a8c9fb40aba5460d2c05593f709c60424168805882134f6c27483d90b120ecc43885c481570d2c09f814509c634cc1e9813125460d2c09e80ab0b76216c9e381bc815713a426f84e301ba0d2c1c4869325561c24107849101560cfc1ad8ef5240640549e3848f026604242208a94837b1c2419f413d82620d2c09e4145a7b60f641d984ed09b6038209fc34b026204fc1d983b50c7a0f4c48584e723fd04fe1ec88e7027b0f6410787091dea072c5e04131826200ac416413180564a8c51a412f95ee299c5508aeb15b6269457f8592818747349f4844907da167202cc98d141604dc45980b3103625d2029c6cd1faa4b0445e806127c100ae09f85e5005600bc00e85150f5a014c3d481f280a70e2c47689570722243416e83970746188c455402b827e0e6409f8397025e014c366813f05ce1eb428a85e5069604c41c58391266a263401581db018604f402c8061028a14142db8b6114820c6c2af41459436290c5e78a0b07fe33143fc8a7716da1f04250413d8d9a0b9c0fa91af036e4ac2061c13f069614543d68391071617645ea81b70ce63ce447591fa805714543d6813f06960b9c029812f02620e444c69335202e047c0a2802b00ae017c09e8bcf1486077c50d80c309ea2db209ec2e707161b3489385b7232e2d842a187bf027900ae1a580530d9a04fc173812f02620e2c0a281f9072200aa0a2c34b0bca04fc029812f0262405c24b85150f5a0b9c1c8898d266a0e2c36685d917aa156456781b703be286c87581bd2786282c1ff823082630b9c3b3412f827e0e6409740c38186286a097c13f072e19ec3d68515027e04bc02986cd05ce17941a5898d02620e2c52181df1436051413588ff274e01ec10591670cce01640e68b0b03a6282c66287fb14ee1dc42d889e683a7138c26e91b70cfa18620e6ca1b1486143c5e782f5141624741ff884b16d9051628a87ad027e179450d898d03be290c1a586cd05ce0e2c0fc9017023e181c427820b0056007c02b805f028a2c2c35784f1018606f627184dd0a31051650d8a43177e2f3c061c5eb141500ae09f834b202e0e2c28a87ad131a1b34061891f021642e40e793c320d64b74126823d005504c63d6867b0a2a263409780530d9a04fc17385e506960e2c0fc813103b60c4c13588ff0d064e9c03d91670e0a01645e78a431416051432089fa828b376c53b8b6d0fe209844029239167904c6173901703b21e2446a412f827e0e5c3d6813f00a61b341c8838b04f247e2029c13f07320d2c09f805307221b3c17385e5025e04c41cb814511fe178c0db8673215643aa0dbc6a905ce14fc2a641458bca14543d6813f036e0e2c3678144836f0efc0e64131827e0e5c1a5813f00a60e442bb8793248a1b3c173838b06262cdc8dd88b703a60d049e18218825f04fc17380530d9e04bc1a585e5072e04c41c58391028a09ac0db8021122e0d141a0814b23624f0c1278694836f07d40db834505620d020a2c5150f5a26340ef813f05ce0d2c80b8497122e07f41a08051278608aa097d245025e13f43c981bc82631eb4487813e80a704fc1cc867b0f5a145402981450c4204fc1cb85e50a2a1eb409f81cd06960e2c18981310f72213c24b86a5122e07f400f821e826326341c58a4303be0c4c0e6813116962cac2718c951ada282c11b80a10a19073635b82d508c905163d685150c4204fc1cb867b00a604fc2f2834b07160c4c0e68145092e1a8c48c81fd00a209d20fec5150f5a26340ef813f0696030c085833f23624f0c835822a839b14543d6813f0cf6014c18981cd06962d2c18e82750a2a1eb409f838b062607345a5898d03be081c64a82371eca42fc9e1911f24b202e47818f771ada3adc0fe8e6a863b04bc09881b7123209d20e6c98d0bca1adc16a81df0aa9014e33d813f05ce1eb428a85e506960e2c18a839704d623fc310805323f207340a286a5043f138c4c68a431bbe1fe43e08a0b24ca35645b38b6d14ee0ffc25041cd8d3600840e681c7113a1d543528361019b138c9a040538a2a1eb433d834b027e0e5c17383150bca014c0a286a3019a0c7401081c715a2196427487d50cae087a18ec1f300c2138c32c84e90cae0c72066c2d50d3e00840e38ad1019a169234fc1f312322cfa029c13f05ce0d2c18a85e5072e09ac1c580530d3600840e681c70eaa1a941b0808123fe42fc9e18bc08d3709ac0f980610a521a9448b93a680a70d2c16a80530042071c56891ff019b0334835405383e6018402985290b4a1aa448c467b872204fa310c62b1479119603184648c0f1b3436b446588ca3fe22aac3bf1ec9))) (q (q (ReplayFast.packedGroup 6 0x4b7409a8f41051608b47c8413581f2011c14692dc8173061c05c8f9f008e12ac6b8852100be170c7d38f07162e232c09a84a51d76256c7d1817f0b1a25aa05ccf070b863e9c0cb80f92222327407581b7030e3e840358455008201e438587110e1e1e841188753237239bc0dd852d0172214c7ce90e7074e27f20c3cfa101f2444464e858708e6170c2748f071f3e06dc7d480eb1b2617f42a68adf23aa018a023c047031635c2052d0591939011e02381871d75011e78384b9193a00f407280471f3e05ec39387510e9e0e6438787170f660294227849b027211047d244b9808e10ce82c8f9e808f011c0738f06808f011c7d284331cde1e540bd8c9d1e0e03dc3064433808e3e940bd80f9021644a47d387ff193a3c1c0cb81b501ef15dc3a8404781f2011c737818701ee0f0675d845f0f661c443a981b98e4e3c1a07bc7ff1939011e2b080f70a5a14cc7d0804702f606e424d83c08373011c0bd81b90783029425c871a8373011c1fa817b093a3e8c471906120a241d464e8f072322113c27481b90df20f0207bc395008e05ec2c987a70e3610cc0528fa1093612747d190610b16061c75d819901ed164e0bd84b98ea61834783443387ba1144023843327aa030425c8fa31f563c1c30690330e9e09b438b87d5014a3e4424d827111a63e1a1e7c7b301ca0f3a2bfcc9d0f66169413a90f11ae1155629685548af73274283c0510a0d15de3878571a2623ea22b3c3ab1f51157e17086bf21bd156e389893a8ab341a473744cb8a5a14c422284cb1f4d155629785331f4e24947374551a22232722a6c54d0c5a28d22a6c6270c49150e97a8a1e8a7f23647d34519976a15c2287c4590a1b2e1c3d9450781f241aa282c47901f2020a273c0051f5113264078eba894305fc2c583351d75125e0c186fb272d123e9e48f9e8917116c7d4446588c23ea2220c4631f510e1641f8eba857b170c7d340fb870a3e1a07cc0fb1f2203e415e8c9c887f10e433a44238d8a1b2c2c44411805626dc1df8353072227721ffc0eb21790f9e31d89ec82c7058c43c43c995d6077455d43c187ea475450443bf869e26721dac3df093a0dfc38a80a48767130446f43a38de2269a1c3c0211be5023604691ca86f31f7c43e855a86e316343f241d783ae2a8204ec031013a141a1b6c36d0722265c1b7c34f005626c21b6c02b09310d862e886c525ca3a5c06f82b7088a48221aec36303610d6e1d4832086770ea419d409f857e027a1abc6cd264d0c762ec890320ea47b204fc1dd013d0c6e3098990861f32147af84591ec50c1e574910316850bc67f58fff1fae365479187f51db90b5607f88a084fb0da43648372847b1a8c355827d2171089e113823d193d09466668f9d0452400a0f2ca87158202845d6416d8ace2a8a0b5c39d03960e1a0b3c097097a4b6c2e991d51e4e0b5493383e500c213a427684a30c6e094442d88c702ce05b40b585c505e21a8401c87632782071c0f2869313a20e72178c4c924061a52128c061242e49c40f2825085b70b6c1788cf904463282178c23b04423f0216dcff3198208a47ca41198d5e41dc08c88c285ab025c2e982d505b50bb65978c570472088438e42db8c6e21c216ac4bd23aa16ec93342d19fde0b4411d82291f250b4665f8223193d0b16035808f0962439a158cfbf06dd04b6015812d1665085e4328add03ba2ab20a6c2170afe020c04080c9003e0532157cabd03ba2bba05cc1ab01710a560f182e3049647dc89287f10ff61e1c3b883c906f108de2a991ce846343643d08535096e21b47bd421782a2054c00f889a841f083c118897c82c7058c11b8295042e2ac42998c3e852b32342998c3c846f16a411682212541086606d821884630b1415f898a841f0b0415f89e482c7083c2998e6702c6310a10cc0c905b506c618681b0841b0aec42a8f0502b506c611b82190ec60c1c1c88371036208641068231083a093e271936084630e441b881b1049e1b141c888e1071608c2106c6c50bf622f4245820d056e037c773920884330e441b89189036308dc493838b049e0e440d882191076138c20e83bd0bbe182c3838295105609e621883fd04c318a41b6424f872216d2126c01f084506c60d88219046e09340308a56849b4f241c8848b042204141cb82d4846f0e441b8830f01ad06c60d8876303624d641c8838b06e21b7418382af04630ef405485de8363086418781b1072e009c47f844912924d620d8c52b07160e4441d892712921f8c1de81b120523dd411a8ce0843f1a94846421987320e441b8821f043208c41878583061a0e5c3f693c90722122c79385f50716138c3548269095623342e190870b3a054426683bd077625c208ec76b023908c61c88371061a44fa115c0c712c5087e1cb830d07220dc410c830f01ae0b549e4848b0422041210cc30d0bf5083e5588f5e840b333c4a141fd9b22302422a8d8e83f3386461384551c2d07d64fe8a3f086228a20f6c4c30d11076601583d3067e4f1c2f641d381d6294a0e6c02b062e400c7ec8e1f10123b820dbcfa1096e3e9a091c19303223a149e38edc81571344426866b086d01369ad8095121a255c47688ab009a0e8c5a7404d948e252a015c04d019e00ac0e680ab03a60b9c1a586cd07ce47641c581b70245074e173804d01a6034406780c5005a0d2c92882dd1781) (ReplayFast.packedGroup 6 0x41d482b859916c102260c980411bfa039c24b4057808237f425381b91ae21c6438d87170112039c86e87530e4e3aec02b8fcf11c639bc296939680af170c7d0806b008237f407c8fa7036e065c02b912127660a4473781a5118d01b67d080f902fe01b464e85c31f4e04346b8804f01620e6c444406d82fe3e840208dfd00ea03ac0dd870b0e221d4c036817b030635c49e284ab1a6616646a08fa7046239bc1c68a4080db170c0368fa6837703ac0208dfd007e3e84245807882ff3e840208dfd1d7604040be81910376327401f80eb046e1d443a7870f219601e40b0817f1a8108de7d081bb193a03ac0208dfd1d7606448ce41bb9d76010407c85c31f4e03dc6b8804f00de02ba0c3c0411bfa05f40808fa5030e469c64e80551f3d06e60208dfd0936129c46e8d70834f03e446384bd008237f43a19181034e3e4443b82ab06ed069e0c880ef0369062e15682b91f2204ec7ce405587ca015423a8f08830f01046fe814301d64f441d68fa71f3e4f4c82b8fa10b1611644074143832201046fe81011cde050c64e80eb0ed20eb43a18f9f02c205fe2c59056828701047378dfd020241647cf91a70e56436444883f31f4214b4471413b81de455a09ac0ff0a6a1fac7bd410d9e0e022425b806b008237f407c819701ce060c85e81b505221d4446390dd034a39bc29a93b281ef01046fe8043011212dc0358101033a060478380e70e4e40cc85e874f04da0a4486581612302162c1ba8247277223ec7c340b9808237f408084b70a5e1f942c590571f3e02663d19311234d015e2968535278e39ba023c0411bfa06b40d48e6f1e0e3aec0be860c808302647d080f70172011c25f804100ae108429186a50d5a23941fb844f0afd015e02b8e6f021603dc7cf80b91f4a011c4318c9d08be04d2020c0991f4212fc02b8e6f021603dc0238041021a111483e84210a9e218c7d480050275043602380b901ee02647d083ed0a46008c02b855880831c343cd80991f4203dc7cf80b9008e03e4227847109ba13a464e831f1f521b9c0208d71021a0f6c1f5843d1f4612745d98402821b02647d08fa9000a11c402b8e6f0216043435686a702771ca413a410d81323e8407c804709ba0c7c6b88fa9000a1c443a984bf00ae39bc78387271d7629040868553046e3bc436688f4821b02e42e2405781323e8405c8fa5008e03e402b8035021a3aec09d85070afe1c2c38890d90ea60fcc26584dd063e3c1c3938d70827703dc7cf80b91f4a044622e8fa880af03dc7cf80b91f4a03e402b844f08be4e0464e405782223aec2bd8f0701ee3e7c02380f901361c443a987271ae2015c96e8397026504d602380f90f6635c409a92dc822304447d381a101723e9429880991f4203dc7cf80f91e0e04ec64e80410136156c388875303760f1c5ac413b80a245ba088c0f70172011c2cb88570a460e2c09b409b808224ea04cc0f71f3e02e47d2804708a2026428885230222026c737853306461f4c3d090d904624f541f98fa7070a3e8a04dc09901ee02e42918111084214447cf83dd1f4a11441ea853e8133011c07c80991ae24b7404d8e6f021604d61cb8880813704d405c8fa501ee3e7c2288533013613744f7409b81f2011c04c8d7100924b7204cc13501723e9407b8f9f08a210a402384dd013239bc29989ef0aba16dc2df83351e0e026c75d4099826a03dc04c813b095904d605c8fa501ee3e7c228804701f20c7c6b881351f4612740a18e6f10c6327413387b30a1e1c2c29787971f4e1fa478381ad0941050e09a8fa301f2011c18f8d7101ee3e7c05c8fa508a214cc2868550826b03e4023831f1ae210a405c8fa5027639bc2998135036e3c1c04d87dd1d75026e04d8726827702e47d280f71f3e11440238863193a1ecc38587a10f463e9c9e783c0826b011c05c8fa501ee3e7c228853323721e9c83c87d70fce0fcc2b98ebb0b02043441f8cfd1f4e06842d7858b071605da07bc0b91f4a011c07b8fa1095635c409a8fa320b232742aa850e826b03dc7d080b91f4a416464e84590172416464e83e5094a233404b8047095635c407b8fa100be3e943d9870b0e2243643a987d7026a14442128f270276042c0868e6f1d7614cc1f9413b8d4204ea09ac0b91f4a011c191856d1cde14bc08581351f4d03de07b80b9008e0b1c2348d4b1262147c0a184e309c2159a0a1c0f7008e24c428f905d058e1b2c02f857909ce0ad209ac83f03723aea07bc04701ee043e2558d7081ef0f8c234810b1cde043475d819901fa02e47d284cb028643743a881b88173011c05c8135031603dc7cf805f0a420f8c498915b26fa043c38180b70ba2362207bc18701f2444464e81351ae200f407285c31e0e3e9c0cb82d71f4612cc1ef849d02fe3aec07b81bb034e15dc3da41a7878e04347d18047090e12242c58177066a069c7ce83cd1f221f541c18d3081ef039407b417f82fe0ed216bc5c31f4e02e40c5818701f2011c8888c9d20ea151c35e813707220e9c7d584bb08ca170c7d38f07032e062c0c380f9008e444464e81351ae200f4072808900ca01e44b1897f13b21c2c05082bf0f6227ac7c8829105ad0e9e3ea85a4831711bc05c418784da03e40239111193a04d46b8803d0172170c2378f071f4e065c819838d02fe012475d9075236e04341f684cc826b03e40239111193a)) (q (ReplayFast.packedGroup 6 0x11c48318f410bf614ac41e404f80123e8c1ef80411bfa144c02584050802179c24d82891e81004e0048fa3011e0654152807d193a0f7c0208dfd0a26012c87391211dfe1cbc3ce90ef0e9a100424d849d1ae2013c44480f102f609b409d91a71f22004c90389351f0d01f6032845f01d642c404d400f857a3e947d380091f4601046fe80f9035e13044398f87001e3e7c025851307be01f464e806508be03ac04d870b0e1a1c3c3cb879b080212746b8809110d63eac04688310322064c2c58ebb1cde05e408983b70e6d01f60208dfd057a3e940078f9f0a263e9c0048fa301f201f47d588a910d635c4049849d110a040475d407d808237f40078f9f00963e9c0d780f9098221cc7c382bd00123e8c14f807d10d2024c0488ebb031a17b46b88835093a41fa03ecf911f0e0a7c0048fa30c9619940208dfd1f4a3e7c2898fa908ba1a4403e8fa108e214ac3308b8c80fb1bb42ff8670801f029415e8fa5088203ac0208dfd007e3e9c0d780f9098221cc49d870d0e2e01f46b8818301462a240078fa880fb1c3485b870b0ec21c3c07580411bfa00fc03281af01f213044398f87073e00247d180910a9212ac43583b310d209b40bd8fab1a620a447c88935011a09548eb8013032243ea036c44f24b9015e07380eb1ae2015692e8c9c808f011c2d9400980120154237807d0a823e9a02ac0b11ae23c1c0208dfd030601547cf804b001201b424d8057193a35041e7407d9e0e065c0588d71008237f4073800900fa14b42a384971cdd02c62538f07001212f403683eb10fe11bc086917e80fb002423e907500fa03da039cf7b0a6a1cf43d591b880ab002402a8d71016206ec0bf405580b603e425480af0736485a004c04100aa35c4004804f017201cc7cf84a908da091a039c0ed02f602e41f584c500e63aec05e8fa7033a01046fe810100aa35c47d291a70e561cfc0b0858b094e1242076c0551ae2002402780f901d902e602a8d710012013c07c80b901db129c05740b9817a3e9c7d28fa10a5e06dc0208dfd00e63aec08080551ae205ec04c8f9f034212a43f2858b1f520ccc56f861d1441002605e8fa700e63aec02a8d711f4a11f464e800901da3e44253818f05123e8422c814302f602e20a1c52f008237f425585811f3e144c28c87a2817b02f402a84a71ae102f60208dfd017a3e7c26380731d7601546b88fa50286008c0278491193a162c22f880f1e0d050e05e8f9f00aa35c407c80af02f63c1c0208dfd1f4a01cc75d8101234e1cbc0d381ad028502f602a8d7101f2485c1cd8e8a815b0e34056407380aa35c423e84a700e63e9c05e817b1112327400480eb1e0d02f60c3859b00aa35c40398fa7094e3e9405e9399111212ac7838c9d078a3e7a05ec0f900aa35c425388c7017a02bc699801f115902f60c380551ae201cc7d384a7097a3e9404b847d02d23c1c0cb80bd092606fc64e80eb001106fe3248291009e03c401c826d04b206fc12d8f8704a64d9c0c540bd808237f41ed83e507d63e7c7d0851308a214bc05e418780aa35c40398fa7094e12f47d280411bfa49a483084911f3e3e841ed851308a20f52039c59903124f1202acfa5008237f40218f0701ce060c02a8fa700e63aec2cc90571f3e144c0c38a751cdd061e2cc93cf071e05e2039cf0700aa3e9c0208dfd03063e940808191028606b40d3872f234e061c7cf874f20ae432c03941a78ea2069a02ac47d04ce01046fe80431f4a039c0cb818322e606d424d80550ea23e7c87287a31f4211c41214267993a03940044243a0ea449c830418f9e0e0fac26280eb01ce32746b8847120b621fc086cb3920fa21ba03ec0f908de41d478380eb01ce32746b8804f00f903de2378471001300247d14071808237f40d284c91e0d00267d280411bfa327400484dd094a14ac7cf845f0a2627b2004cc9d008203e40c79057223601c400485a504ea11a41448fa11ae2043407b8eba831f3e940208dfd007e3e7c295845f0a2601e438587110f421f5c3d1856d0aea3e84296905107d646dc2748fa923aa190c3af407189d2128c20e85f104e900565c38078801f029400280411bfa010c07c80e5079e1ecc40f849b0e161c34388826d0f1e1e8486c873f216e1d4c1338f91001e3aec08088b5024e144417d87b722d20054006869305b2063c1e381b31e0d00560208dfd020203e4134920304ca0a9c1ba865d118e063c0af400f9f2209b40308005008237f412180711f5609a42bc8fa1001e0f6c00a8c2b110509a67d585f1278223347d182691f4211a41f184bf25f24172134c3e1001d01c607c869305b20f1c0388f0684873e44136806103b601046fe824310be480c13281c90e960a9c2f883751f3a21447d38271024e09dc3b6877925660b541d88e6f04d23eaa138c0411bfa03f407f88af1cde1974134c1a50019099e1368061008237f402182711f0e448c42f81c905f60e2c2f88127056609a407e88af0cb9091e1f28d9d20c108de0c980431e0a29d424d8ea4837711ac83a41b9808237f4296854717ce39ba0d0c0f90952012490b40b188e614b40208dfd02fe02c42a085471f4e39bc0d093b320f21c443d98477193905fe252806d1e0d046656f8fa8816302c422783e5098a41f48bf90750082129482883f10bb204649608b0e816302c422784a520ea46b483040b1889e) (ReplayFast.packedGroup 6 0x12c00680150026113c23c846f193a3e8407580790e1e0b12009c00f1f3e002c0cb80091f4601046fe8013011235c2009c015001e004c7d08047113e3502009c013002a00340048fa3001612cc0cb808f01f2013c2a381b91cde41e4033806d0e49011e00680411bfa003c7cf804b0016065c0048fa300ae0b14872870f00f24f540238c9c809f46dc1f68023006a06240394013802600247d1800f1f3e0f7c00580411bfa3aec2c685ad0e921eec1bf849d07f235c44078054802701046fe800f1f3e012c00580091f46013c75d810102fa16340098128809f003c7cf800b032e00247d180411bfa02246b8804f01d603bc64e8f91051601c2027c0411bfa00247d1800b032e003c7cf80891ae200540278e6f113e01f2044c49d1e0901f600680411bfa003c7cf804b00123e8c00584b3032e169c0478c9d00ca0ffc873817b0e1e482c03c87910b3a350428591b6809f00340208dfd001e3e7c02580091f46002c2598197011e03e407f8a75009e1e940bd8d710a5a14d47d091b7006a008c1f68073815a1332038c18921d101b60758054802b0b0c0054013914e16b2006c00b01f20054296800d193a004c02387331f41011e005852f0a0a3e92009c47108f23e842978fa4801b02ec14880411bfa003c7cf804b00123e8c00584b3002601c422780790e1601cc7d08d93046239bc03680471f523e44002800d15bd01ce22780411bfa03e423784bf1f4a3ea49ec80051cde011c0704071801e3e7c232800f00ea022400a852d00823e7c00580711f4212fc8db844b07da14a421185290dc21622038c0411bfa012c05d80790e160a440048fa3096610a46c982310bfa39bc0368f9102321a4c0f6404780123e8c0d2931d00e1005605d80411bfa003c7cf804b00123e8c0238e6f00e6327403e8089011a3e846a08014811b151c23289ee811332747cf80411bfa3e94289845f0a5627b203ec0411bfa003c7cf804b00123e8c00584b3089e01e438587110f421f5c8dc8fa108de478c7d2407380123e8c0078f9f07be002c0208dfd00e6113c23884791f4219a47d24073808e39bc00585a7001201046fe807301fa040475d81a500fa05e4681814e80e7011c737806d1f22418c7a080bf0176003c7cf800b032e00247d180411bfa03e40398f8710920a7c0e18f9d1f561c048bc87530126024446d81b480e7011c737806d1f220a440078f9f001600247d180411bfa02540398fab054a3e740d588171f42022404c8fa5113e35c424e8fa911ba39a43764089808237f40bd8183050235c2039c0091f46002c25980411bfa00340d28ebb02fa0dc2036c0f9052e0a4c14c8f9d1f0e3eac04a9178808f003c7cf80411bfa002c9cb8013193a02246b8925d008237f407f80091f4612cc227847100e63e82009d0790e2202ec00785711f3d003e00580411bfa003c0368e6f008e4e5c86e8751002602ec3064013801601b47378047008237f407f8013089e00247d184b3032e023c3d2883301d63e442b58c9c808f14b429a804680db004c82c8c9d00da3ea203ec09301f20a4407084c31f560a9414f80fb1f3901b6231845b1f4a3e842a382c6808f0b1c7d04013801e02940058197008237f401f893b21ee4072007c0411bfa05ec0c1810e801700247d180411bfa3e9c15e8fa5001612c47d0800f0026327401f893b0e1643640238f9f08d21c841f18e6f09964e5a023cfa7057a00247d1800b096a3eac0078fa5008237f40098c9d007e24ec38887530e1a1e6c3858761018212bc07c851307be100424d849d090211fc6b8880f01223aec0d485b301c200347c3818b1f2205ec8eb92711e81004e7d382bd00123e8c00584b11f42003c7d280411bfa11c482c8f9f0a26004c0d685531f2e46dc37280350a4e3ea45c7815902a9004e0208dfd1f4a144c0048fa31cde03fc92e804f1ae1003e7d28441193a41640888f9e80170af47d2800b0882327421982bd1f4a0444005c00b1f56003c7ce81951f4e00247d1808f008237f407c8013193a00fc075893b00da1c444248753008d004e0058fab001e3e7415e8fa51f4e00247d180411bfa03e403e808d00260a5c4248f910b66457c0d48f411d7604040be90591f523e7c2f383df234e10143cf8730811b0af47d3806b1f42019c73785531f4a01046fe93d308e246dc7cf85270a26245203ec0e70eb235c2009cfa700163eac267800f1f3a06540048fa3011e01046fe80f922421ec438b874d002635c4048807d02fa3aec0d480e1055a24847c8407d832a00247d1808f2179004e0ca80411bfa060c6c2813b036609b47c883c70fa9002e0078f9d032a00247d1808f008237f4152800b1f3e004c6b8804301ce01f4052806d80ca01b203ec0411bfa004c6b8818301ce002c7cf800f1f3a0a940ca82bd1f4a3e9c0048fa3011e113c03e8c9d00ca11648738fa10ed21c84737407d889e002c247406da16224ea009c00b1f3e15241cd84aa8017003c7ce82a5032a0af47d280091f46023c0208dfd07ea144c03e8c9d0026002c0358fa1009e35c4036852b08e22452027c49d1109004e0048fa3011e0af47d2800f1f3a0654152807d193a01046fe801300da35c4073849d15aa4482009c0091f46023c15e8fa5001e3e740ca82a500fa32740208dfd0a260fd400980e701de35c47c88fa9009e1e643d086ed1f42)))) (q (q (q (ReplayFast.packedGroup 6 0x36c274869320b20e4485480531d2e274420f401589c60d4400580cf01762d649a3914501b603741ca929b072213a48b180150d2e03ec34a401589d2138c1a890a90ba23f5402980611d2e107c97c800d8d262742005c0cf0092138c05d80150182006c0068b0d0b7a002c34a939f0dde13a41c883512152111c2df84ed01c20adc1c493b122c61f6401481750166170c0129383017201cc0508b9e81732ee454b8b35159502861ec834b072217340398ae920de2ada039c9490ad202e44e881e4804b29cc5a180b91b5d00563ec80cf001a2c34274802909c602ec24a804900160e240ba84ed01660e442de80c10b4e28f409786950b8645949cf83d9069603c405085cd002a193c403880b0ef21f040128b4d0c6a3f82012d1092206047c0ed83c9204e17ec039802503ad02865db8bdb16aa2a54564815d0c6a2cb200ac5cd002a2d145388b4d155218d40508daa802b092c55d8a59158605741be400d89da033c3ec84e90b86002c2de80c1001a175422380d3002a02168b180850bf5005635186a9002a17c44a4883881a71f6406785bf10e20ab4069400d819e01243ec84e9005216fc43880bb001616f42f9905d001a1a54069c0fb164100362fa82b7273e03b432a838b061a2d64096800c801716f42df85d10d9621c433f800b0d29027603085d1083e413498190a917aa0272067c0cf009202ec2718495019e1f6427480d30052024407740d380520e4c048801d005e0e440f780f3126e248c4a588c1111e2b8c45540cf81a6033c2e040c18182033c06985c10182199434a80d1003a00bc08792c10222012493f410f8fb2007401784e30176043c1a8811100924d6a088c3912501043e4a289570cda252a07ed1130c190306332863901f603f40868b20801f06b485f8287072e0e3414585f5084e4b0406093750d5208f4147800e821b1f642e19145227e0a1c85f40fd8c7203f42e183d70dcd03f631c8b0d0cca03ec1ca82cd0722138c05d8389141626344ea8a2712ea290c4d48595145d03ee27484e306a20a1c5ac84e306a20e4485480fb0ba23f5403084db03de071c97c40fb8596138c1a880bb04ca006c24a9219108e21a41eb81ad06f20cfc04c8cd7137d03e65428a951516050454740f7818242a405b40f196822e8455a8ae70b9a41ba077c911000a22ac447894b1246167c49b40ed814a05cc0b540e9887e1692071c5e1091a1164298903e818302dc82e83ef0bf102fe96d83c2817b0344069868a8177138c2e980bb277a3c9a038c071082502ee2e98f2702ce198c7ee920d05060e2c0f740b98172369422c8c168173115c2318c0e8163282c9f98974815b400c7708f251fb23fb43fa8d96814b07248624007800e2c4c98940478f0a011a051c207122d026e3798a36813300ac1a58515013227043ec90650dce0fa437086c5138626dc4d88561136a1a9435186b1137a10c404d87cf0b4e16ac4dc80a304c226ea051c59d0be6129477b409b87ea0ff42f989ba8133026404d80a312ee1bc427189728147026404d834b0a2a25d483289630dc21b144b787d912d210c435886a30d4a0fa44b386e70ac225dc4b2930907f21f243e787f70b4e16ac17f896b014625b204dc34b013602b43ec90650dce0fa437086c50ac21a9435186b1014a27ac5038a0d140227fc05880b907ea17ca05cc9eb086227fc3e785a70b56028c50140b184f22812052c0a5015a0d2c37086a30dce15841f487d9016202e417080bb09c6262c50c8a250606076c0f185f5146502ee05680b1013202e41a583e9026e1b8437385610d8a41943ec894f01761bc451f40bb929a0db4218862f05c2049417e83031c66076c9a886f10bf628da05cc9ab09c60e8a058c391049d02b609683910119026e04d80a5872e019e1c980668137126c28a834b013626343ec90650dce0fa437086c5131e260c4bf856113021a9435186b113124c2421883f90f921f3c3fb85a70b560bfc4c2898701473bdc2ce409b8142026c3798515069e028c24d809900560d2c3ec906507d21b843628411015a0e444f08499014a276a056c49b1346266c4cb80a588620fe431a8d331b4a4d446d140a3825a0e444d4409b86a60d3c4d5839113d1019e015806681330e54015839900cd02360158b7f13520d3c4e040898daa0e244a3407d81ce03a478c407981fe1d443a7870f0e5e437438b80790252049c9cb88dd1b0a4c2491a92ba809f17442f98ee70dfd0106332807303b6013c03e80410b9a29545378a8d04961944406878d01c62a4a020c08914da29440208a9081130b8c242864d100e1de4881834b0dc21ac436387e109f60efc535407d94c229345328a5b090a173436182e5083648bc27d84f514be48cc52e40738c924b2c1a892c100e617d489f85fb0d521a8c370847707ae0052039ca6714b22a3c125848503ba3d4a038ca8b08622a02026cd4305ba0132036c6a90be214a2033d2fb0635015e3f68f4880ab3f5496086ff00c246d2027d2a30d8a46242e892c1009e1bfc85481cb0a8a0d82027c6df25823f542e8841508d6187c37f8439265207ba023c98703ba2682020c24b05ca0cea00ac1050c2e004e00980151a1a08b47c24015847608bc64b40139ff2332c11a8f66801f0dac006ca3d11462254801400b81960ab440140099e0e002c0cb80091f4601046fe800f1f3e) (ReplayFast.packedGroup 6 0x138c05d800725c200343ec802509d21aac35185d50bae17442f8908f0e460d1c370937d210e016c1ae80190076053c9e390b302a2036c9bd927306621a5c020863100ca01bc0018c2d1be2373c7108e0906f60112037c3e70c6a10da032c99f142e0192020c04100ca0f9c21b84310a8501960018c351bd237dc6ea8e2703a63832020c0410c0610dc03e809d183d010611c8041086e29fc22d8c20808317fc3718e0708b60f9a01dc019000e003484784e30d5613a4351834700b600ec2ea937d0ba21f6439185f10bae009400580bb00820194037807d1866306429a80a50c06022a052cbd717a612145d7409d843a022e48b8c2080fb08d411489171bd501be61682351be1019605d84e30016009400687d90bae174400385f109d21c8c35185d5211e4df435583470076016c00c80410a86014c032806f086228e45158485140d01be6078c79189632340c18193206609b413990c51965019622d82350452245c7a1405393e227dc24289ea8083150c2f08245008203ac0728d60808301047c1821b122e3f22020c591008214d407f8da51e623df40c181b520661d443978d74808339ac10d89171ce9006600687d909d21a8c370835d000e423c27186ab068e016c84385d526fa174439185f10bae02ec970802500161a346ae8053008238e48228f37206e36ac74985910031014e02d8d5d0fb2053c9e390b302a24dec04583310d2e207421b8e37185e388c71d8065034501060208229046a245c7a240419aba31ec67f8c2f19e630446268197003314d424b4007800e00342fd8fd50be61a8c37087d909d20d7427680530d2a199426d908f0176138c12e86ab0b8e20ec012939f0d2e1a2c8b282b700820d240e0814f0216006400f806f015e01f43b2897712ca25ac2f7896880fb0f9c0ad4041801a17cc35187d909d21b841ae804107264d3a02ec9db0de62872020c4e30bf62a7c0068fd50be61a8c37087d909d20d7427680530d2a02ec34b815309b61a2c15b9165273e001c12e85d710760094408934f1dea0e541c4939d003217a411582ed041a01044af4007801a17ec7ea85f30d461b843ec84e906ba13b4029869509b6423c05d84e30d5220ec012805d07264a8c1ca83d10b1e2a7c003807c80bb00342fd8fd50be61a8c37087d909d20d7427680530d2a136c84785d71076009405d805d07360a3448b8137273e01f63458291011e0aec16d80c710aa0b4403584b112c625bc0ca90bd0c6a01f202ec00d0bf617cc35186e10fb213a41ae8ef500b901b64df84851371017600685fb1faa17cc35186e10fb213a41ae84ed00a61a5426d85d70d561f6405d8917269e4e7c34b925480a71a8c35487d9050e0f5c77a90bf075e4d3c0a7823c801b13a4014800d09c602ec02984e301764b6c00680a1004a002c036805d0e8a04dc4598c2e80bb138c05d92db001a0284274805d1166195c04e405d804a138c05d92db00da31ec04c8cd300ba13b400680a109d24aac19b91b7015e33cc60889fb08a633ac000837280db02ec271800b09d20284006806d00b9027609b85891c6901b64fd8a43141628bc4ba89a91496118422d846326421ef43e387d10a3614dc50d8745144d017604e805d09c602ec96d806d24f213b40068393016602c46d5409d80ba02841b9406d8176138c006805280bb138c05d92db001a026480c805386be290a01ecd97007a3c944149032801b067c2718351014213a4014805d001a014c97f84e909c60d440ed80a10132002c05d809d0e8a1b44036409d96ee006c36d8a9b10461ddc94a909080db138c1a8800b00da17142f981cb0a39014e0068b5909c60d442748029253602ec00d81db0142026400585d11faa013c1fa805325561d142e283890d66158409c86db1046209c3bb87af013a119c0528ef5056205440bb8f251b2e17b454c82371d0d02963778003060a05b204ec6ef060d014e2e8804f1faa138c1a884e90142429a006c4e90052138c1a880a1001a17447ea8053009e4dfc099809c801b13a401480a116b2138c1a880bb0712009404c800b06aa0174006904d06a200a494d801b03b63bd485481cb02ee02dc05286cf0d5e17c4053876507ce10b2053c01b082e1ad436d88230eee1bbc426830514d102962c48e3d07020f9a006c4e90142138c1a880250176006c0148b5900ba02941c483c7253601b4922804f03de3bd40e38177001a1a541e983d703b20732006c4e306a201b400685f280bb017436c409da48a0272050cb5b029101ce04c830d06263c946cb8e1f1052029a027d3bd0be900962748b150ca5005610e8c02801f35b46bb821b182d002e0059145009e06bc00a8393004a033c274869301f6003a027c01509c602ec0d7839b072606a40648427004a002c06784e90d2a1a5c2e182f701ea174429d81eb22c60a0c9ba837305e2195c07492ab0771009600a8393002a002c05d914501ba009434b810d0d29009627192c11faa462436293491b8e013c0f588bd0b060ca41a34015802a3714012800b017604248a286970d290056005934709c6009408484e9005202cc0398015019e169c05d8695228a21ac0d4869725823f5405283f502d603e418683130bd901ce0968025804a005406084e30d2a170c1ca8d3307ae1b9c04c80b11b310096005865b268e02ec34b92c11faa018427183950166)) (q (ReplayFast.packedGroup 6 0x138c20584f1063101ae02c89f7171227ec03289fd0de227e400889f513de1bcc4ec8391000e01a44d882e1072a27cc4f683e709e61422034c9fd0de627645c492a313f50196001935880b34d6402c866525ee27f433689f51b8e1a541eb85a080b327f42d08393000627cc2e5897f0b6a0e44003836f20de0e244e34055843e102a012c0251b8d014e09885d10ca901461a6855e807f0d6404f400b807e002a025c5dd11a1012604988ee8083113c3e1403d8216159201dc051166d00a62278ae4804b0d8c9a487d90361006e1b0840d2556015200cc251044e33941128fb2801b000c277400b8086012c60640079636138c003899b1356266400189a1001a268c005899d003213a44cb4019a1e6485417f400789c626642748006802319dc18e4007932e26ac24d80031342003484889a313521aec2e482ff0c5203643f8899d000e1ff421883250c1208044c8400da12226a48c4800d0b06266a006c9a1212226a48c486c50afa4a7c4ce8007132e4a8c1e586410edd002e4d09091135245dc4cb82ff0fe21e046a5857d06961bcc4ca909d13220d6c1c48992800f1f144d5400389d2000c2718019001a006c003803500464aac6ac91c907160e3485440078006138c00c800d0b3a16e43c88445001616ec824801b017613b42e18011010a001c1c682c91ab21ba40ea869505ee421c14689490455001e001800d0f22138c00c859d0016170c2768085209216ec2dc8011088a006c0038d33004a00a44a4841f210e01846ac913f07160162014c019005216d2008c43f00221a52014d04907121d04374822a804b138c00d8003003200342ce85c30b4602ec0ea8525071605bc272400da41e0032005c4e300060064012838907260e4400d80bb0b3a356400f8ef500164722012c3170006138c00c9049003602ec012826d071a012421380290186245c26d84ed25b616742d18d590dd216ec520801f05923dac03f81f68053000c1c6801b09c602ec7ea91d904fe4b6c17984cc804b138c0018019004a4b048ec830b0395009627180030032006c00380bb25b616742d185c302ae009435186c90bea013c2f983f50052047c88d841f210e42a41c58d5880534d345de818514ed009600184e30032412405d92db0b3a16ec43880a30b861e4400d802500520754291838b09f20bbc1b993a680530094271801b0176000c00c904909b613b496d80bf0f22168c2dd8871014600a41c582e91ab22904034801f061a4722014c39d076e05bc97e40258006138c05d80248037000c27180bb003613a401486c9004b1b7c84685c3017d006e0018395073202ec271839b09d2136c0148819003216742e183690dcd006627f904c800f097c003400d89c602ec93240078176000c2718351001a17cc0cf86a9000e0e441c48ef525b63562003c4e306a202ec001800d0be6067c94d85d51faa001c932879109d206f2006c0070176006c27183510da62d6c3408099001a09b41c9828d009241641b984e91c3e3c9466c85890cae048c01e400d96b6138c1a88061000e42a4274841e800f02ec00d84e306a2000c27f8007072e02d4039400789c60d4400192cd09fe02ec003852925aa2df4099816f1259001e003838916b1001e001800709c602ec005c5c303a9001e00180bb059d000e005800d0d82138c274800d000e000c02793030082245c274800d000e000c02780250fb2138c05d92e100de014c020803b003227bc22d85431442180c651405380760064001804f09c602ec00392e107ea003401284e90082014c22d8431147228ac5038141090a14d4626405389d200340038003009e0104271803b00320fd405d805313ea27c44f689f713d617342ff82490c9a14bc84a403b803210a4001804f09c602ec00392e107ea00343ec8099004a13a400580410076035c20f83db00da0194037806b00fa014c03c904480fb10c451c8a2b140e050424280798a6a3a4a035c06b13dd01be84387d902a24704364873880d701ac2a18a21144621848228f371a023a4c2178197007e03ac07f87a5026a051c10191aa80cb421c9708e391c3e1b741a3806506560542036c00b0b8901961228542808b0f9c21b843115650066001804f09c602ec00392e1001a1f6401284e900160064020883b007640dc06b908700a6150c02286df207a1b240a880e2808b138c05d800725c2006400687d909d2000c0278025008220ec81b8f31007638cc67c854300a6035c20f80eb001640fc0cb84b3011e0264808835d0bea076c1fa85610dba0d1c16f804505f20e3c21b8a17027e173424287751421011618b832b064e0ca474890251f8203fc150877280831f642718dc723121b142c188bd068e0ca402a40198006013c00684e3000e1f6427480050032371c8c486c50b0622f48268055210e0ca437e40198016171400184e309d2003401287d9107600ec06b904d0032001c84380410dba1abc1ae9303009e17d4022832903de0a1c16d40458006013c27184e9001a1f6441d803b01ae0064003908700821b741ae841f05f20e249a74041804a000c02784e30176001c970800d0fb2026400591c120163c7c668900f02a203ac01f81971d023dac6c881831e0a183403c806c8077000c2fa800709d2002c27183130272171200cc025001a1f64274883b09c6001c06b8c2d2606245c1148dfe8007) (ReplayFast.packedGroup 6 0x30ec173844704120d14011c3630141007600e8037006a0b9c01883ed00461bf41f7849f1075007617391b7016e01d4014801d04162a942a985c480530b9c2a385450c1e2a9200ec063236e02dc0378391097e249c03a806b072e0d8c173842107320e2c186801d0aae4c14070811b029616fc552906d0c2a3ce434a91e70cbe0eac039802904de117c1078ff0803b10840178095003a02440029225008601b40f98003067213ba035c39100ea02dc8db82e7072e49fc1058aa50aa601aa039cb2700e601f653e938b27062d5a03ac391097e01bc16e83b700ea0e5c9e1407580c60c34031832d124e0412039c1590c8222e2037c06306c613b4487406d960600a2031cc3b236e02dc03181cf00da30ec05b91b700c60e4416e82e70c1e082c2a283b30b8901b605b91b705ce4ac44a8806b8a8e1712031c2e721d6018c1a040698dd62e0a033c587000101962c1800080c7153c17a404594964fd427181491986279c0018a351416001c274808d002207841fd864109b201ca01dc62b24d50056033901a80270e5c135400f8322065c76f40018b8a0e4c00780011462011400984ef01961b9c032852d213a140c036839506ce01a41eb91890426058c77a907101ad004e0098395001e000402280650a5a1b9c1b38003081613fc8a24013872a1b9c007800100da0194296909d0a0601141b380db01ba4fec03483932312000c1eb81f10426058a007c39523120004032852d10761b9c1b38001008a01941a5909d001e10dc0038011140e26f450a82e107f2158c91b400f80020114032909d0022004c21886352606003c108869c8027000449389490021003e4d9893f1369000600986e706ce18cc01d8013012e022c27580650a5a13a484e86e7269201141b386df22ba1a940318525001e00041ca831e801f0e541c3821080030354000800f002a30041148d62802b08d400a4063a13a01942968085008a2324047403b8026022c275909d0dce0194296808526920d9c1a58075007643b406b83950726011c03e401389d6004c82c90ed0bed004e032852d0726161404b84eb213a1b9c9a4804506ce457490b80131dea0c446b9839507120f441eb805905a2031c0374013808a019429693490dbe1a8c2c2808b09d24274373808506ce3c9c031801300d601943738367072a02ac04e8e331c7a14cc6e0401384ae1d74009409d8d1e28ea04bc08b09d6008c8358097081211ea04bc4eb0dce008c835909d269200dc108808b00ca14b404283670c7e0f5c0b14093843a4c2a047c39500ca1b9c1b3808f0d3236da047c00703c2254a045c0650a5a4274373934906ce023c0458471012618fc1eb81048127019429682c7011e1b9c1b38393215217da047d34900ca14b426b844c8117084c06f81d080fb36dc63084371426080403e40458726137451885c509c61b9c493808f072a022c022909d00ca14b40428367012604dc0238db70022222c26882c107ae0c3a049c927011e398c032909d0dce14b40428395008a12941c483d70546058c2e080db2312084a047c0650a5a462441d408ba27e0116373836703e21b9c26e802700ca14b48c4883b213a35cc1b38909010e0e541eb82db008a056a043c13723e20e6c77a40859c96171203fc66f263d01968c4806480fb18ac120407983c2077455c4065a2ea0192037cb0712b90196373834b06ce001c84e89b700de2884361820100ca42744db8a29075201ce1c4805880df1b9c1ca8969023e0d9c003812501ae283a036d3c9225a14aa035d22922ba17d446440698e5a1112033c6f50dde0452032c2e12239010e015901b0a5a0c5c04980950122025c77c8fe31b5e010c74a8331065e3f1c8149383038a066c0328e3d0202060487e815f0c9229f43a18757017a17f468440658056406c29680431d2a0cac198802d005e19e418884fd2376148c2f88e7a808702446d780951fc6024c77c802d0056406c18b9263020e1cd487790cb008638f4032832d20524e0c8e3829d23ba05ec8388f8080cb024c77c92630e6a1c5c8778199020e025c82180911b5e02547f180c5010e00bc7e3829b0cf22044888826d1a0e18440728813090243d2021c31701263be4931873b0eb61cd40838097208602446d780951fc600ac80d8181008622ec9c1832d1f8e24ac68483e107be17f481e905d206101660328059138a1bcc4eb405993ae1bc44e984e900ce273403489cf0c5600441c8800700b207844e491c512821fec4e5877f1a96134c1b289ac80d3019c4e6893d2692001c02c80110fb207844e486411282272a02cc059139a019e00189d30de2275a02cc05900cb275437789d680b3001c4eb86f3138a160c1929189135a273c2e484d303c218ac9264055802201543ec898300b2262441d86290862179417d81e103e23df202cc05501320bec00886c5231242342b0898107fa1e14320830109b2222c1c7897a80ab0bec033805907361794271858305f6015202cc39b0bca0044271841d116207843208059050e3de202cc0110c8207842f2839309c6107445882fb026e3de48048ff11c5603d4013836919e20c5c110882506623ee2008c9fd0de62764008839312fd004603289fd0de627641c8800713e62e244fd81e30fb201a44d8806513fa1bcc4ec8391000e01644fb86f113f22e244fd839513e600444fa806b0b06))) (q (q (ReplayFast.packedGroup 6 0x1ec1b2834b007a00042b083a1086a0b840ee8aa680370fd41c88065072a01f4013800309a204dc00d8063009a38cc7ea80f68037002c000839100ca0e5403e807b004e000c268802b026e0d943ec8763010a30d4854801b009e1124616402b87ea009c0ed85fa804f01f401e8031004e078401581dd005a2b142718078804f002c018839103e201941ca8137000200fc013804d0ec6307a01fc39103e201941ca8137007e37da018c00b072201ec0f88065072a04dc1b28001069600f4041808b08ee0bac0188df718c2284c03f888a8063002c042807b072201941ca813706ca009c018823b221637b2045c39100ca0e5409b8def004e3de2042c39100ca0e5409b8c1f004e3252041c00b072a01ec1b2834b007a00042b08391090600ac34381fa810301f40328a1880fb01f4032894c805700f41c88065005501f61c9803f0de2263c005807b0de200041a5803d0ac20774182877d0f96145c27987d9145101ee00580670016371c00586e10d8e0e541c88065007e026409b804680931b84005403d8722001a01ccd4b001500c60498038804f012402984d10006284a011cffb009a400a00ccdc7001500160028009872200841c580a8800b0e44010800507160ef2002c021000a0024856915f00310086994800a8013001400580991fca008c6b9803100110016005906500160094002838b07220ef4010807b007a1d74013407b800a0e440544027813233347b4822d1fc90086040801f07160e6404180c902e2032c01084df225a009c92e800507220ef41cb82630152355c6b3895880ef1f6400540758dce002a00ac00b00021b9c36f801504f901ce846800a80e307a4021406f81320c1202dd2330015011e70f80471c2e4d4470c805b2792309a023c04f1076386201fc03f00ce0e540328391027900fe1c9839500ca0e4403780031426014c02381f109c6284c20e803f1ef101be0328391072a1a62032c065001501b63798a3e80d7162421186e0802310ac008406388aa0042030c0770021016e22d801080af18d400840538c820042027c453002101362308010809710c400840498c8a0042022c0990465010e04c83208083026419e403f8bca101a01ec09916dd00e660f82291bd500de0f880568017002c02240358c520042018c223200500a604c80592206001a005c00b005100be5f28ac716a22dd401f8af8805b0fe4008402b83c20aba014c56f0006191c48086ef0a0228da011c6c5004a4d3a00ec0050361005e1fe8010802b1b7c37386c706b9004e3008604801f176448188eb0cee46246e3887b23da4fb4194846f0a7900364788ad280172d6437786f514920e4c271800300560e4413d4005800a0e449948838800b0014186800506c6004c002836309c6243a002c00d062600140158017002a00341c882fb03f20e2c1cc83970e8e07f40058b090306008c5208183040a170c007801c804700ac1cc8397071625644b082bf15064f0c93f82a9067d0076782801d01ce4bba00ec12b024e0fe40808ed6802b009c006d017000a005c015800d2382005427183ab008100568e080138b020112006c5fb000b003400b839100461b340098005066249da002c5d10d9a0b9c015839723b244ec08b8015062a0e2c1cc81e70d42290453182b30122001416e935b0159005628f8399159d004e01186cd2792005c173802b009600b489d8029000a007400a8013163100b60118017001a0cc430e802d27921a4c1868104805b008c1ab890e8053404466c84592036040c18a83972671008e0119329121d008e0118399001a000c1738acd09c600f409085cf0d9e0052011c0030046138c20e4023801a008c1989329002e49141cc93c727920e441cb830d09c6160461b8dcb147a053c1dd90bf00e1008e80b83970199005689d88d50875003601182e70722003436692b10686082416e801d2382005200ed13b062a0e6402f88d5123e00e42e8824c802b0824366802b2792005c173807b002a093402986570b1224cc80d4015881e004a006c01705ce00ac014834302ca43ac19f86c924360e2c01680612426034406580db01be0adc1cb9167001a4f044668399002a00742e1811c802b00ac0228159002900b69e48315003a44dc3c58a2c805347040a293c9002e0b9c0158029062a17d41cc878b159a28b2014c38b21564f241c883972786169200ec5210b11003620c800c802f00c4017801d27920e2c1f18c3b05ce0e4400b802905ba231401c805f16320cb41cb93c3020900a600e83e307220b9c61d838b005e00c43428037088e005c9e48349068600a4307939b04160bd41b1919705a6152c016830923ea0254024853b009a15a442e402d87c6111c1c887db00b60e640bb8397009e098c32f91e724fe1a5403683ab00f9005e1f1838b18760b9c1c8802d003e00d400b935101be037427b83490686183c1b183b909aa107a01ac38b07c630ec1738391006a00de06f84f70886210201ac3e326fe00b417384470ba21d9c1264031803a0f8c61d82e7006a4e44018854f17a900d6354801d07160f8c61d82e7072200d400b9351006213dc17a85d126de30dc1b184e323f100d62a3801d0e421712017c01d07c600bc2ee80b6805f00cc1f18c3b05ce00bc018854f0d5d00c600b80dd029d00be017838b07c630ec173839109ee008c1a1402f87c6) (ReplayFast.packedGroup 5 0x4404a800f801e007c003801d23a20234142838f00b1007e00f838f004a001c0f080290de61dec9278066804b0e6c00fc007003a04943798092803b001c01d800703c21fec3bf806e8033078400f40158c5617240204013800a02c2007c01b000b01cc00284e9015d0006379866d0bfa1994000800f003a023a007c66b0122004c050800100ae000c03b80a30096138c20e800f205d004e000803f0029000602e80010cd613a403e40018cd61bcc00080130122000c017838b062e02a402d80a1012a016400b80708027000437983170cda19ac2fe866509d2020c100838b013a01a403180430f061fcc00988430422025c12d8d8700c9004e2fe86651f66004c3158097009a4fa480a40018de60064335808b09d21bcc00c866b011619b44d286650006021401a83170bfa0004012807904b60e34108809d004e3eca012c03500060c5c2fe826d03be00da00ec4bf22fe111c1f7865c80330bec18b8018800b007400240238132430a00fc0992205006603d80048023000c0574005807a00e40118003000a00440a8871f003e00649f5882e804700e4008815302a2012405380db0066085401180b70b49008e00880b900e9004603a80ad007200fc035809900ea00fc00280230022213400386f30169004603a8763000a01d401f8023026e009470a8ddd007202b4044844b1c3236e461380eb000e07d42e18e1d0a6a028c51089b700a200440ff4025800a01d401f8023026e00e405680250132011a012c84d18c20e9405a8006804701d43b1838f013205ec01280a9013a01d405680231999009603a85c3013a026401c80ad058e00940548ccd1cfe400470a8ffd1e36018407f853501fa2052012c075007e001429c805f010e0064108882e803b02ac00e80ba801f005c016809e80170094005400d801e002a000c001001901a6000806880ab015400540bb800209f205cc14d001502de0008218816b000448340a9800202a2059c001042d02c60008b64815f00049b040ad8b0e002a055c6c70015029e362800a814b000459840a380022772050c00113b5027e0008b5e813b00041de409780022dc204ac00113bd024e0008960812300044f2408f8002278a046c00113d1022e0008ae0810b000456e408380022dea040c00113c101fe00089ae80fb000458e407b80020da203cc0011539019e000897c80cb0004557406380022cea02ed3250015013e9a4800a809b45dc00540278002009a01fc583001500f68e0800a80634624005402f803a0012015c001005e27a4003898f00b20a5452240278de62b6200dc05d0003002c0338393072a01f40138003003602044b9800b00fa)) (q (ReplayFast.packedGroup 3 0x341c78005002e00aa002c013001e006c003800d004a008c0028053008a0e3c00f400f801e0062012c6f3003100160028bca804700145e3401f800a2d2200dc005003a001c00c801f0036049400b80af001e00c42b0802303c60152007c00f00d9007e4108018803b026c00cc01909c602ba00cc019001e013c0404019815e001404a80a1002e001c00f8019003a09b402a4019800a025400f838f0142005c0038077014642243e6877f004a00640524025800a007c050801700ee028c84487c90fee001c0f080530c35007e00785610062020200ec005000e028405980b50045003e007801d015e000c51b401d8de6) (ReplayFast.packedGroup 2 0x5784e9000e02bc002838b0042000c0058009012a020402c808d000201fa004c0090009001e003800b80160012003c06d015e000c3798a37000a00844e1823f072e263a000c00100290016008801d000a0e6c00d400580321bcc00780af0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29361 : (runProg 6 (evenMask 217) (s29361,get4 s29361 0) p29361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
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
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h104 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s29361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,Z7738,(R u1 Z3 1)⟩,⟨(R u20 Z926 20),(R (R Z4850 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1734,Z6717,Z1734,Z1734⟩,⟨Z2620,Z7101,Z2620,Z2620⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4076,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨Z1874,Z6793,Z1874,Z1874⟩,⟨Z2863,Z7250,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),Z4452,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1312 u58 58),Z5415,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2117 121),(R Z6872 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7407 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z657,(R (R Z4774 u12 12) u76 76),Z657,Z657⟩,⟨(R u94 Z1476 94),Z5650,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u112 Z2279 112),(R Z6980 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3572,(R Z7562 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3854,Z7772,(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R (R Z4871 u12 12) u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1761,Z6735,Z1761,Z1761⟩,⟨(R Z2664 u116 116),Z7138,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z267,Z4230,Z267,Z267⟩,⟨(R u7 Z1146 7),Z5206,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6811,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7298 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z446,Z4532,Z446,Z446⟩,⟨Z1363,(R Z5442 u127 127),Z1363,Z1363⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,⟨Z3384,(R Z7447 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z5703,Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),Z7009,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3642,Z7590,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3984 u12 12) u76 76),(R Z7832 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z994 20),(R (R Z4898 u12 12) u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1805,Z6752,Z1805,Z1805⟩,⟨(R u20 Z2682 20),(R Z7170 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z315 7),Z4308,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1195 20),(R Z5276 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6832,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3032 57),Z7326,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4696,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1389,Z5530,Z1389,Z1389⟩,⟨Z2220,Z6923,Z2220,Z2220⟩,⟨Z3443,Z7491,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4811 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u127 127),Z5766,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2453 u127 127),(R Z7051 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3677,(R Z7616 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4015 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,Z4944,Z1067,Z1067⟩,⟨Z1834,Z6769,Z1834,Z1834⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7200 u80 80) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4376,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z5349,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2069 104),Z6852,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7360 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z621,(R (R Z4738 u12 12) u76 76),Z621,Z621⟩,⟨Z1421,Z5606,Z1421,Z1421⟩,⟨Z2242,(R (R Z6944 u80 80) u116 116),Z2242,Z2242⟩,⟨Z3517,Z7516,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4833 u12 12) u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z7074 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3739,(R Z7676 u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3806,(R Z7746 u116 116),(R u1 Z7 1)⟩,⟨Z958,(R (R Z4856 u12 12) u76 76),Z958,Z958⟩,⟨Z1741,Z6721,Z1741,Z1741⟩,⟨Z2637,Z7111,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5021,Z1114,Z1114⟩,⟨Z1894,Z6797,Z1894,Z1894⟩,⟨(R Z2876 u127 127),Z7258,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4460,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1316,Z5421,Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6880,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,(R Z7416 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4779 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5662 u127 127),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2292 u76 76),Z6988,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3594,Z7569,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7792 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z980 20),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1765,Z6739,Z1765,Z1765⟩,⟨Z2669,Z7148,Z2669,Z2669⟩⟩,⟨⟨Z271,Z4242,Z271,Z271⟩,⟨(R u71 Z1161 71),Z5233,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z6816 u116 116),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7303 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4592,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5498 u127 127),Z1369,Z1369⟩,⟨(R (R Z2187 u110 110) u122 122),Z6898,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3390,(R Z7457 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4797 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,(R Z5707 u127 127),Z1566,Z1566⟩,⟨Z2412,Z7024,Z2412,Z2412⟩,⟨Z3649,(R Z7595 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3992 u12 12) u76 76),(R Z7849 u116 116),(R u1 Z43 1)⟩,⟨Z1030,(R (R (R Z4902 u12 12) u76 76) u127 127),Z1030,Z1030⟩,⟨Z1815,Z6756,Z1815,Z1815⟩,⟨Z2719,Z7176,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),Z4328,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,Z5308,Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R Z6837 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7339,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z535,Z4710,Z535,Z535⟩,⟨Z1393,(R Z5550 u127 127),Z1393,Z1393⟩,⟨Z2225,Z6928,Z2225,Z2225⟩,⟨Z3449,(R Z7499 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4816 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1611,(R Z5782 u127 127),Z1611,Z1611⟩,⟨(R u57 Z2509 57),Z7058,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z7630 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4030 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,(R Z4951 u127 127),Z1074,Z1074⟩,⟨(R u104 Z1845 104),Z6775,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2827,Z7209,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),Z4408,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),(R Z5362 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6856,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u64 Z3218 64),(R Z7368 u116 116),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z632,(R (R Z4742 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5616 u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2256,Z6953,Z2256,Z2256⟩,⟨Z3524,Z7522,Z3524,Z3524⟩⟩,⟨⟨Z908,(R (R (R Z4837 u12 12) u76 76) u127 127),Z908,Z908⟩,⟨(R u65 Z1695 65),(R Z5861 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7080 u80 80) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3756,Z7690,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R Z7752 u116 116),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R Z4860 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1750,Z6725,Z1750,Z1750⟩,⟨Z2656,Z7124,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4120 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5035 u127 127),Z1129,Z1129⟩,⟨Z1919,Z6802,Z1919,Z1919⟩,⟨Z2885,(R Z7276 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z422 65),(R Z4468 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,Z5429,Z1328,Z1328⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,⟨Z3355,(R Z7428 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4784 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5671 u127 127),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6994,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,Z7578,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7813 u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z984 20),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1773,Z6744,Z1773,Z1773⟩,⟨(R u20 Z2673 20),Z7155,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z296,Z4264,Z296,Z296⟩,⟨(R u71 Z1169 71),Z5245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6820,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7313,Z3018,Z3018⟩⟩,⟨⟨Z486,(R Z4619 u127 127),Z486,Z486⟩,⟨Z1375,Z5510,Z1375,Z1375⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,⟨Z3420,(R (R Z7472 u80 80) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z761,(R (R Z4801 u12 12) u76 76),Z761,Z761⟩,⟨Z1579,Z5741,Z1579,Z1579⟩,⟨(R Z2425 u48 48),Z7033,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3661,Z7602,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4002 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z4929,Z1044,Z1044⟩,⟨Z1820,Z6761,Z1820,Z1820⟩,⟨(R (R Z2743 u54 54) u61 61),Z7181,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4346,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R Z5312 u127 127),Z1228,Z1228⟩,⟨(R u104 Z2057 104),Z6841,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z3069 u127 127),Z7349,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4726 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1398,(R Z5576 u127 127),Z1398,Z1398⟩,⟨Z2232,(R Z6933 u80 80),Z2232,Z2232⟩,⟨Z3471,Z7503,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4822 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1633 94),(R Z5788 u127 127),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2535 121),Z7062,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3719,Z7639,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4038 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4977,Z1079,Z1079⟩,⟨(R u104 Z1851 104),(R Z6780 u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2848,Z7218,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z5381 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z6861 u116 116),Z2083,Z2083⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7385,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z646,(R (R Z4747 u12 12) u76 76),Z646,Z646⟩,⟨(R (R Z1445 u76 76) u84 84),Z5640,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2266 u12 12),Z6961,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3534,Z7530,Z3534,Z3534⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4841 u12 12) u76 76),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1703 65),(R Z5868 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z7088,Z2596,Z2596⟩,⟨Z3775,(R Z7710 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R Z7757 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z972 20),(R (R Z4865 u12 12) u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1757,Z6731,Z1757,Z1757⟩,⟨(R Z2660 u116 116),Z7130,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z247,Z4202,Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5056 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z6806,Z1923,Z1923⟩,⟨(R u57 Z2941 57),(R Z7293 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4496,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,Z5437,Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),Z6889,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3375,(R (R Z7442 u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4788 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5696,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2336,Z7000,Z2336,Z2336⟩,⟨Z3632,Z7584,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3966,Z7822,(R u65 Z34 65)⟩,⟨(R u20 Z988 20),(R (R Z4894 u12 12) u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1790,Z6748,Z1790,Z1790⟩,⟨Z2678,(R Z7161 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z304 7),Z4292,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z6827 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4676,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨Z2212,Z6918,Z2212,Z2212⟩,⟨Z3427,(R (R Z7484 u80 80) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4805 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1591,(R Z5749 u127 127),Z1591,Z1591⟩,⟨(R u112 Z2429 112),Z7043,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3668,(R Z7610 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4008 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,Z4935,Z1053,Z1053⟩,⟨Z1827,Z6765,Z1827,Z1827⟩,⟨Z2761,(R Z7186 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),Z4364,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,Z5327,Z1232,Z1232⟩,⟨(R u104 Z2062 104),(R Z6846 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3091,Z7355,Z3091,Z3091⟩⟩,⟨⟨Z602,(R (R Z4734 u12 12) u76 76),Z602,Z602⟩,⟨(R u20 Z1405 20),(R Z5586 u127 127),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2238,(R Z6938 u80 80),Z2238,Z2238⟩,⟨Z3503,Z7512,Z3503,Z3503⟩⟩,⟨⟨Z859,(R (R Z4826 u12 12) u76 76),Z859,Z859⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5813 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2544 121),(R Z7069 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3732,(R Z7650 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4048 u12 12) u76 76) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4990 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1862 104),(R Z6786 u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2854,Z7232,Z2854,Z2854⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4436,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1282,(R Z5407 u127 127),Z1282,Z1282⟩,⟨(R u57 Z2093 57),(R Z6867 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7393 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z651,(R (R Z4768 u12 12) u76 76),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5646 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2271,Z6972,Z2271,Z2271⟩,⟨Z3566,(R Z7544 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z4846 u12 12) u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1723,Z6713,Z1723,Z1723⟩,⟨(R (R Z2611 u118 118) u122 122),Z7095,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3782,(R Z7732 u116 116),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R Z7739 u116 116),(R u1 Z4 1)⟩,⟨Z930,(R (R Z4851 u12 12) u76 76),Z930,Z930⟩,⟨Z1735,Z6718,Z1735,Z1735⟩,⟨Z2623,Z7103,Z2623,Z2623⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4084,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1107 94),(R Z5001 u127 127),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1876,Z6794,Z1876,Z1876⟩,⟨(R Z2872 u127 127),Z7251,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4454,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5416 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6873,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R (R Z7409 u80 80) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z663,(R (R Z4775 u12 12) u76 76),Z663,Z663⟩,⟨(R u94 Z1481 94),(R Z5651 u127 127),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u112 Z2280 112),Z6983,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3574,(R Z7564 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,(R Z7774 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R (R Z4872 u12 12) u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1762,Z6736,Z1762,Z1762⟩,⟨Z2665,Z7139,Z2665,Z2665⟩⟩,⟨⟨Z268,Z4232,Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5207 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6812,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z7299 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z447,Z4548,Z447,Z447⟩,⟨Z1364,(R Z5453 u127 127),Z1364,Z1364⟩,⟨(R (R Z2183 u110 110) u122 122),Z6894,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3385,(R Z7449 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4794 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R Z5704 u127 127),Z1557,Z1557⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7014 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3644,Z7591,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3986 u12 12) u76 76),(R Z7838 u116 116),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z4899 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1808,Z6753,Z1808,Z1808⟩,⟨(R u20 Z2684 20),(R Z7173 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4312 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,Z5290,Z1197,Z1197⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6833,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3033 57),Z7328,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4700,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1390,(R Z5531 u127 127),Z1390,Z1390⟩,⟨Z2222,Z6924,Z2222,Z2222⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),Z5776,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7054,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3707,(R Z7621 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4018 u12 12) u76 76),Z88,Z88⟩,⟨Z1070,Z4946,Z1070,Z1070⟩,⟨Z1838,Z6770,Z1838,Z1838⟩,⟨(R (R Z2770 u118 118) u125 125),Z7202,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨(R u57 Z1242 57),Z5350,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6853,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7363,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z623,(R (R Z4739 u12 12) u76 76),Z623,Z623⟩,⟨Z1424,(R Z5607 u127 127),Z1424,Z1424⟩,⟨Z2244,Z6946,Z2244,Z2244⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩,⟨⟨Z882,(R (R Z4834 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z5856 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,(R Z7075 u80 80),Z2556,Z2556⟩,⟨Z3750,(R Z7683 u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,Z7748,(R u1 Z9 1)⟩,⟨Z961,(R (R Z4857 u12 12) u76 76),Z961,Z961⟩,⟨Z1743,Z6722,Z1743,Z1743⟩,⟨Z2651,Z7114,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4104,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1116 94),Z5027,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1897,Z6798,Z1897,Z1897⟩,⟨(R Z2877 u127 127),Z7262,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4462,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u94 Z1319 94),Z5422,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 Z2126 121),(R Z6881 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z7417 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4781 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5666,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2295,(R Z6990 u116 116),Z2295,Z2295⟩,⟨Z3595,Z7572,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7799,(R u65 Z27 65)⟩,⟨(R u20 Z981 20),(R (R Z4878 u12 12) u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1768,Z6740,Z1768,Z1768⟩,⟨(R u20 Z2670 20),(R Z7150 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z272,Z4248,Z272,Z272⟩,⟨(R u71 Z1163 71),(R Z5234 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1963 104),Z6817,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2962 121),Z7307,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z466 u12 12),Z4598,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1370,(R Z5502 u127 127),Z1370,Z1370⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6899 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3412,(R Z7462 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4798 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1568,Z5715,Z1568,Z1568⟩,⟨Z2413,(R Z7025 u116 116),Z2413,Z2413⟩,⟨Z3651,Z7596,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3994 u12 12) u76 76),(R Z7851 u116 116),(R u1 Z44 1)⟩,⟨Z1032,(R (R (R Z4903 u12 12) u76 76) u127 127),Z1032,Z1032⟩,⟨Z1816,Z6757,Z1816,Z1816⟩,⟨Z2735,Z7177,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4334,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R Z5309 u127 127),Z1217,Z1217⟩,⟨(R u71 Z2021 71),Z6838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),Z7340,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z538,Z4716,Z538,Z538⟩,⟨Z1394,(R Z5558 u127 127),Z1394,Z1394⟩,⟨Z2226,Z6929,Z2226,Z2226⟩,⟨Z3455,Z7500,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4817 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1612,(R Z5785 u127 127),Z1612,Z1612⟩,⟨(R u57 Z2512 57),Z7059,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7632 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4031 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,Z4957,Z1075,Z1075⟩,⟨Z1846,Z6776,Z1846,Z1846⟩,⟨Z2830,(R Z7213 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4410,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5371,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6857,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u64 Z3221 64),Z7379,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z638,(R (R Z4743 u12 12) u76 76),Z638,Z638⟩,⟨(R Z1442 u84 84),(R Z5624 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2263 u48 48),Z6955,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3525,Z7524,Z3525,Z3525⟩⟩,⟨⟨Z909,(R (R Z4838 u12 12) u76 76),Z909,Z909⟩,⟨(R u65 Z1698 65),(R Z5862 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7082,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3757,Z7693,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,Z7753,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R Z4862 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1752,Z6727,Z1752,Z1752⟩,⟨Z2657,(R Z7126 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4196,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5050 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1920,Z6803,Z1920,Z1920⟩,⟨(R u104 Z2914 104),(R Z7281 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z424 65),Z4472,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u94 Z1331 94),Z5431,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2151,(R Z6886 u80 80),Z2151,Z2151⟩,⟨Z3359,(R Z7430 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4785 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5686 u127 127),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6995,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3611,Z7579,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3895 u12 12) u76 76),(R Z7815 u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z985 20),(R (R Z4891 u12 12) u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1787,Z6745,Z1787,Z1787⟩,⟨(R u20 Z2675 20),(R Z7156 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z297,Z4272,Z297,Z297⟩,⟨(R u71 Z1171 71),(R Z5246 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z6822,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z7314,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4620 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1376,Z5511,Z1376,Z1376⟩,⟨Z2198,Z6911,Z2198,Z2198⟩,⟨Z3422,(R Z7475 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4802 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1584,Z5744,Z1584,Z1584⟩,⟨(R Z2426 u48 48),Z7037,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3663,(R Z7603 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4003 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z4931,Z1046,Z1046⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨(R (R Z2744 u54 54) u61 61),Z7182,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4348,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z5314,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6842,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z3071,(R Z7351 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z544 u76 76),(R Z4728 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u20 Z1399 20),(R Z5580 u127 127),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2233,(R Z6934 u80 80),Z2233,Z2233⟩,⟨Z3472,Z7506,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4823 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u94 Z1634 94),Z5791,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2538 121),Z7064,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3725,(R Z7641 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4042 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z4978 u127 127),Z1082,Z1082⟩,⟨(R u104 Z1855 104),(R Z6782 u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2850,Z7220,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z363 71),Z4424,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5382,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z6863,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7386 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z647,(R (R Z4748 u12 12) u76 76),Z647,Z647⟩,⟨(R (R Z1446 u76 76) u84 84),Z5641,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6964,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3550,Z7533,Z3550,Z3550⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4843 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1704 65),Z5869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7089,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3776,(R Z7716 u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R Z7764 u116 116),(R u65 Z19 65)⟩,⟨(R u20 Z973 20),(R (R Z4866 u12 12) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1758,Z6732,Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z7133,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z261,Z4204,Z261,Z261⟩,⟨(R u7 Z1141 7),Z5193,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7294 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4500,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,Z5438,Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),Z6890,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3376,(R Z7444 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4789 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5697 u127 127),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2339,Z7001,Z2339,Z2339⟩,⟨Z3633,(R Z7586 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3974 u12 12) u76 76),Z7827,Z35⟩,⟨(R u20 Z989 20),(R (R Z4895 u12 12) u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1791,(R Z6749 u80 80),Z1791,Z1791⟩,⟨(R u20 Z2679 20),Z7162,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z305 7),Z4296,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z6828,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7322,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z491,Z4680,Z491,Z491⟩,⟨Z1386,Z5518,Z1386,Z1386⟩,⟨Z2215,Z6919,Z2215,Z2215⟩,⟨Z3428,(R Z7485 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4807 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1600,Z5750,Z1600,Z1600⟩,⟨(R u112 Z2431 112),Z7046,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3670,Z7612,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,Z4937,Z1056,Z1056⟩,⟨Z1828,Z6766,Z1828,Z1828⟩,⟨Z2764,(R Z7193 u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),(R Z4368 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),Z5338,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6848,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z3095 u58 58),Z7356,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z605,(R (R Z4735 u12 12) u76 76),Z605,Z605⟩,⟨Z1407,Z5596,Z1407,Z1407⟩,⟨Z2239,(R Z6939 u80 80),Z2239,Z2239⟩,⟨Z3505,Z7513,Z3505,Z3505⟩⟩,⟨⟨Z864,(R (R Z4828 u12 12) u76 76),Z864,Z864⟩,⟨Z1659,Z5833,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z7070 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,Z7654,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4060,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4993,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),(R Z6787 u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2855,Z7241,Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4440,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1288,Z5410,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z7394,Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R Z4770 u12 12) u76 76),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),Z5647,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2273 112),Z6973,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3568,Z7549,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z918 20),(R (R Z4847 u12 12) u76 76),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1724,Z6714,Z1724,Z1724⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7096,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3783,Z7733,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,Z7741,(R u1 Z5 1)⟩,⟨Z943,(R (R Z4853 u12 12) u76 76),Z943,Z943⟩,⟨Z1736,Z6719,Z1736,Z1736⟩,⟨Z2632,(R Z7105 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4086,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 Z1110 94),Z5010,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1879,Z6795,Z1879,Z1879⟩,⟨(R Z2873 u127 127),Z7253,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u1 Z396 1),Z4456,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5417 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6878,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,(R Z7412 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4776 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1487,(R Z5652 u127 127),Z1487,Z1487⟩,⟨Z2282,Z6985,Z2282,Z2282⟩,⟨Z3579,(R Z7566 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7780 u116 116),(R u65 Z24 65)⟩,⟨(R u20 Z978 20),(R (R Z4873 u12 12) u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1763,Z6737,Z1763,Z1763⟩,⟨Z2667,Z7141,Z2667,Z2667⟩⟩,⟨⟨Z269,Z4236,Z269,Z269⟩,⟨(R u7 Z1149 7),Z5216,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1951 104),Z6814,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2956 121),(R Z7300 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4572,Z459,Z459⟩,⟨Z1365,(R Z5472 u127 127),Z1365,Z1365⟩,⟨(R (R Z2185 u110 110) u122 122),Z6895,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3386,(R (R Z7451 u80 80) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4795 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,Z5705,Z1560,Z1560⟩,⟨(R Z2347 u125 125),(R Z7020 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3645,Z7593,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3988 u12 12) u76 76),(R Z7840 u116 116),(R u1 Z41 1)⟩,⟨Z1024,(R (R (R Z4900 u12 12) u76 76) u127 127),Z1024,Z1024⟩,⟨Z1813,Z6754,Z1813,Z1813⟩,⟨(R u20 Z2685 20),Z7174,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4316,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1200 20),Z5300,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2016 71),Z6835,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7329,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4704,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,Z5540,Z1391,Z1391⟩,⟨Z2223,Z6925,Z2223,Z2223⟩,⟨Z3446,Z7495,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4813 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1605 u127 127),Z5777,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z7055,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3708,Z7622,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4020 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z4947,Z1072,Z1072⟩,⟨(R Z1839 u40 40),Z6772,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2825,Z7203,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4400,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5351 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6854 u116 116),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7366,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z625,(R (R Z4740 u12 12) u76 76),Z625,Z625⟩,⟨Z1427,Z5614,Z1427,Z1427⟩,⟨Z2245,Z6948,Z2245,Z2245⟩,⟨Z3521,(R Z7520 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z897,(R (R Z4835 u12 12) u76 76),Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z5859 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7076 u80 80),Z2560,Z2560⟩,⟨Z3752,Z7688,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,Z7750,(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1744,Z6723,Z1744,Z1744⟩,⟨Z2652,(R Z7116 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4108,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u94 Z1119 94),Z5031,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1905,Z6799,Z1905,Z1905⟩,⟨Z2878,(R Z7263 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4464,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1325 94),Z5425,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u121 Z2128 121),(R Z6883 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7419 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4782 u12 12) u76 76),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5668,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2310,Z6992,Z2310,Z2310⟩,⟨Z3596,Z7575,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7800,(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R Z4879 u12 12) u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1770,Z6741,Z1770,Z1770⟩,⟨Z2671,Z7152,Z2671,Z2671⟩⟩,⟨⟨Z294,(R Z4250 u127 127),Z294,Z294⟩,⟨(R u71 Z1165 71),Z5241,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6818,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z7308,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,Z4614,Z473,Z473⟩,⟨Z1372,(R Z5508 u127 127),Z1372,Z1372⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,⟨Z3413,(R (R Z7466 u80 80) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4799 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R Z5716 u127 127),Z1574,Z1574⟩,⟨Z2415,Z7026,Z2415,Z2415⟩,⟨Z3653,Z7598,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3996 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z4921,Z1038,Z1038⟩,⟨Z1817,Z6758,Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z7178,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4336,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,Z5310,Z1223,Z1223⟩,⟨(R u71 Z2022 71),Z6839,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7346,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4720 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1395,Z5564,Z1395,Z1395⟩,⟨Z2228,(R Z6930 u116 116),Z2228,Z2228⟩,⟨Z3469,Z7501,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4820 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5786,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z7060,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z7634,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4032 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z4958,Z1076,Z1076⟩,⟨Z1848,(R Z6777 u116 116),Z1848,Z1848⟩,⟨Z2836,Z7216,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),Z4416,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5372 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6859,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3231,Z7380,Z3231,Z3231⟩⟩,⟨⟨Z641,(R (R Z4745 u12 12) u76 76),Z641,Z641⟩,⟨(R Z1443 u76 76),Z5630,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6957 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3530,Z7525,Z3530,Z3530⟩⟩,⟨⟨Z910,(R (R Z4839 u12 12) u76 76),Z910,Z910⟩,⟨(R u65 Z1700 65),Z5864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7084,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,(R Z7695 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,Z7755,(R u1 Z16 1)⟩,⟨Z969,(R (R Z4863 u12 12) u76 76),Z969,Z969⟩,⟨Z1754,Z6728,Z1754,Z1754⟩,⟨Z2658,Z7128,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4198,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z5052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1921,(R Z6804 u116 116),Z1921,Z1921⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7288 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4473,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u122 122),Z5433,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6887,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,(R Z7438 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4786 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5693,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6997,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z7581,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3898,(R Z7817 u116 116),(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R (R Z4892 u12 12) u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1788,(R Z6746 u116 116),Z1788,Z1788⟩,⟨(R u20 Z2676 20),Z7159,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z298,Z4278,Z298,Z298⟩,⟨(R u71 Z1172 71),Z5256,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z6823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7316,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4628,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1377,Z5512,Z1377,Z1377⟩,⟨Z2207,Z6913,Z2207,Z2207⟩,⟨Z3424,(R Z7476 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4803 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1585,Z5745,Z1585,Z1585⟩,⟨Z2427,(R Z7038 u80 80),Z2427,Z2427⟩,⟨Z3665,Z7605,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4004 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,Z4932,Z1047,Z1047⟩,⟨Z1822,Z6763,Z1822,Z1822⟩,⟨Z2757,Z7184,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),Z4352,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1230 u84 84),Z5321,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u104 Z2059 104),Z6844,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u64 Z3088 64),Z7353,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z545,(R Z4730 u127 127),Z545,Z545⟩,⟨Z1401,Z5582,Z1401,Z1401⟩,⟨Z2236,(R Z6936 u80 80),Z2236,Z2236⟩,⟨Z3473,Z7508,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4824 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5794,Z1637,Z1637⟩,⟨(R u121 Z2541 121),(R Z7066 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,Z7643,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4044 u12 12) u76 76),Z141,Z141⟩,⟨Z1088,Z4983,Z1088,Z1088⟩,⟨(R u104 Z1857 104),(R Z6783 u80 80),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2851,(R Z7225 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4428,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),Z5388,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6865,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7387,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z649,(R (R Z4749 u12 12) u76 76),Z649,Z649⟩,⟨Z1447,(R Z5642 u127 127),Z1447,Z1447⟩,⟨(R (R Z2268 u12 12) u48 48),Z6965,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3563,Z7535,Z3563,Z3563⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4844 u12 12) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1712,(R Z5871 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7091,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3778,(R Z7721 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z7768 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z974 20),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1759,(R Z6733 u80 80),Z1759,Z1759⟩,⟨(R Z2662 u116 116),Z7134,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z264,Z4214,Z264,Z264⟩,⟨(R u7 Z1143 7),Z5195,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1931,Z6808,Z1931,Z1931⟩,⟨(R u57 Z2946 57),(R Z7295 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨Z1349,Z5440,Z1349,Z1349⟩,⟨Z2164,Z6891,Z2164,Z2164⟩,⟨Z3378,(R Z7445 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4790 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1547 94),Z5700,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7002,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3635,Z7588,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3976 u12 12) u76 76),(R Z7828 u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z990 20),(R (R Z4896 u12 12) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1794,Z6750,Z1794,Z1794⟩,⟨Z2680,(R Z7168 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z306 7),Z4300,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6829,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3030 57),Z7323,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4688,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1387,Z5519,Z1387,Z1387⟩,⟨Z2217,Z6920,Z2217,Z2217⟩,⟨Z3430,Z7489,Z3430,Z3430⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4808 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R Z1601 u127 127),(R Z5752 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u112 Z2432 112),Z7049,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3674,Z7614,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4012 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,Z4942,Z1058,Z1058⟩,⟨Z1832,Z6767,Z1832,Z1832⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7196 u80 80),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4370,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),Z5346,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6849,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨Z3107,Z7358,Z3107,Z3107⟩⟩,⟨⟨Z609,(R (R Z4736 u12 12) u76 76),Z609,Z609⟩,⟨(R u20 Z1409 20),(R Z5597 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2240,(R Z6940 u80 80),Z2240,Z2240⟩,⟨Z3509,Z7514,Z3509,Z3509⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4829 u12 12) u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u1 Z1663 1),(R Z5837 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z7072 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z7659,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4064,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4994,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,(R Z6789 u80 80),Z1871,Z1871⟩,⟨Z2857,(R Z7246 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z387,Z4448,Z387,Z387⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5411 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6870,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3319,(R Z7398 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4771 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),Z5648,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 Z2274 112),Z6976,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3569,(R Z7550 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1726,Z6715,Z1726,Z1726⟩,⟨Z2613,Z7097,Z2613,Z2613⟩,⟨Z3784,Z7734,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7744,(R u1 Z6 1)⟩,⟨Z954,(R (R Z4854 u12 12) u76 76),Z954,Z954⟩,⟨Z1740,Z6720,Z1740,Z1740⟩,⟨Z2635,Z7106,Z2635,Z2635⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨(R u94 Z1113 94),(R Z5020 u127 127),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1893,Z6796,Z1893,Z1893⟩,⟨(R Z2875 u127 127),(R Z7255 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4458,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1315 94),Z5419,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u121 Z2123 121),(R Z6879 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3328,(R Z7413 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4778 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),Z5661,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u112 Z2285 112),Z6986,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3589,Z7568,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R Z7785 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z979 20),(R (R Z4874 u12 12) u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1764,Z6738,Z1764,Z1764⟩,⟨Z2668,(R Z7143 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z270,Z4238,Z270,Z270⟩,⟨(R u71 Z1158 71),Z5219,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1954 104),Z6815,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2957 121),(R Z7301 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4584,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1368,(R Z5480 u127 127),Z1368,Z1368⟩,⟨(R Z2186 u122 122),Z6897,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3388,(R Z7455 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4796 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,(R Z5706 u127 127),Z1562,Z1562⟩,⟨Z2401,Z7023,Z2401,Z2401⟩,⟨Z3647,Z7594,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3990 u12 12) u76 76),(R Z7842 u116 116),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4901 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1814,Z6755,Z1814,Z1814⟩,⟨(R u20 Z2686 20),Z7175,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4318,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R Z5302 u127 127),Z1206,Z1206⟩,⟨(R u71 Z2018 71),Z6836,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),Z7333,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,(R Z4708 u127 127),Z519,Z519⟩,⟨Z1392,(R Z5541 u127 127),Z1392,Z1392⟩,⟨Z2224,Z6926,Z2224,Z2224⟩,⟨Z3447,Z7497,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4814 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5778 u127 127),Z1606,Z1606⟩,⟨Z2507,Z7056,Z2507,Z2507⟩,⟨Z3710,(R Z7628 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4028 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,Z4950,Z1073,Z1073⟩,⟨(R Z1844 u40 40),Z6773,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2826,Z7204,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4404,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z5361,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2072 104),Z6855,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7367,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z629,(R (R Z4741 u12 12) u76 76),Z629,Z629⟩,⟨Z1433,Z5615,Z1433,Z1433⟩,⟨Z2250,Z6950,Z2250,Z2250⟩,⟨Z3522,Z7521,Z3522,Z3522⟩⟩,⟨⟨Z899,(R (R Z4836 u12 12) u76 76),Z899,Z899⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z7078 u80 80),Z2576,Z2576⟩,⟨Z3754,Z7689,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3822,Z7751,(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z4859 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1746,Z6724,Z1746,Z1746⟩,⟨Z2655,Z7121,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4116,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z5034,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1914,Z6800,Z1914,Z1914⟩,⟨(R u64 Z2883 64),(R Z7270 u116 116),(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4466 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1326 94),Z5426,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2131,Z6884,Z2131,Z2131⟩,⟨Z3353,(R (R Z7421 u80 80) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z705,(R (R (R Z4783 u12 12) u76 76) u127 127),Z705,Z705⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5670,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6993,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3606,(R Z7576 u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7801 u116 116),(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R (R Z4881 u12 12) u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1771,Z6742,Z1771,Z1771⟩,⟨Z2672,Z7154,Z2672,Z2672⟩⟩,⟨⟨Z295,Z4254,Z295,Z295⟩,⟨(R u71 Z1167 71),Z5244,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6819,Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7309,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z476,Z4616,Z476,Z476⟩,⟨Z1373,Z5509,Z1373,Z1373⟩,⟨Z2194,Z6901,Z2194,Z2194⟩,⟨Z3415,(R Z7470 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4800 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1577,Z5720,Z1577,Z1577⟩,⟨(R Z2423 u48 48),(R Z7032 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3656,Z7599,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3998 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,Z4922,Z1041,Z1041⟩,⟨Z1818,Z6760,Z1818,Z1818⟩,⟨(R (R Z2741 u54 54) u61 61),Z7179,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4340,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,(R Z5311 u127 127),Z1224,Z1224⟩,⟨(R u71 Z2023 71),Z6840,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),Z7347,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4724,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u20 Z1396 20),Z5575,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2230,(R Z6932 u80 80),Z2230,Z2230⟩,⟨Z3470,Z7502,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4821 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1616 64),(R Z5787 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2530,Z7061,Z2530,Z2530⟩,⟨Z3716,Z7637,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4036 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨(R u104 Z1849 104),(R Z6779 u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2837,Z7217,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z342 7),(R Z4420 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),Z5376,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2079 104),Z6860,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7384,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z644,(R (R Z4746 u12 12) u76 76),Z644,Z644⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5631 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2265 u12 12) u48 48),Z6960,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3531,(R Z7529 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4840 u12 12) u76 76),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7087,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3765,(R Z7703 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,Z7756,(R u1 Z17 1)⟩,⟨(R u20 Z971 20),(R (R Z4864 u12 12) u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1755,(R Z6729 u116 116),Z1755,Z1755⟩,⟨Z2659,Z7129,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4200,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5053 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1922,Z6805,Z1922,Z1922⟩,⟨(R u57 Z2939 57),(R Z7290 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4484,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5434,Z1341,Z1341⟩,⟨(R (R Z2159 u46 46) u58 58),Z6888,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,(R Z7440 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4787 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5695,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2334,(R Z6999 u116 116),Z2334,Z2334⟩,⟨Z3620,Z7582,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3907,(R Z7821 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z987 20),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1789,Z6747,Z1789,Z1789⟩,⟨Z2677,Z7160,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z302 7),Z4284,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5257 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z6826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z7318 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4644,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1384,Z5515,Z1384,Z1384⟩,⟨Z2210,(R Z6915 u116 116),Z2210,Z2210⟩,⟨Z3425,(R (R Z7477 u80 80) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R (R Z4804 u12 12) u76 76),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨Z1590,Z5748,Z1590,Z1590⟩,⟨(R u112 Z2428 112),Z7039,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3666,Z7609,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4006 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z4933,Z1049,Z1049⟩,⟨Z1826,(R Z6764 u80 80),Z1826,Z1826⟩,⟨Z2758,Z7185,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),Z4356,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1231 u84 84),(R Z5326 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6845,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u64 Z3090 64),Z7354,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z599,(R Z4732 u127 127),Z599,Z599⟩,⟨(R u20 Z1403 20),(R Z5583 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2237,(R Z6937 u80 80),Z2237,Z2237⟩,⟨Z3501,(R Z7510 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u94 Z1643 94),Z5807,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2542 121),(R Z7068 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,Z7648,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4046 u12 12) u76 76) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4989,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1859,(R Z6784 u80 80),Z1859,Z1859⟩,⟨Z2852,Z7229,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),Z4434,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5395,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z6866,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7392,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z650,(R (R (R Z4750 u12 12) u76 76) u127 127),Z650,Z650⟩,⟨Z1461,Z5645,Z1461,Z1461⟩,⟨(R u112 Z2269 112),(R Z6969 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3564,(R Z7537 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z915,(R (R Z4845 u12 12) u76 76),Z915,Z915⟩,⟨Z1717,(R Z5872 u127 127),Z1717,Z1717⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7093 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3780,(R Z7728 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,Z7769,(R u65 Z21 65)⟩,⟨(R u20 Z975 20),(R (R Z4868 u12 12) u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1760,Z6734,Z1760,Z1760⟩,⟨(R Z2663 u116 116),(R Z7135 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z265,Z4218,Z265,Z265⟩,⟨(R u7 Z1145 7),Z5196,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6809,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7297 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,⟨Z3382,(R Z7446 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4791 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5701 u127 127),Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z7003,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3641,Z7589,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3982 u12 12) u76 76),(R Z7830 u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z992 20),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1799,Z6751,Z1799,Z1799⟩,⟨(R u20 Z2681 20),Z7169,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z312 7),Z4304,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u20 Z1193 20),Z5275,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6830,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3031 57),Z7325,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,(R Z4692 u127 127),Z493,Z493⟩,⟨Z1388,(R Z5520 u127 127),Z1388,Z1388⟩,⟨Z2219,Z6922,Z2219,Z2219⟩,⟨Z3441,Z7490,Z3441,Z3441⟩⟩,⟨⟨Z811,(R (R Z4809 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1602 u127 127),Z5759,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u112 Z2434 112),Z7050,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3675,Z7615,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1062,Z4943,Z1062,Z1062⟩,⟨Z1833,Z6768,Z1833,Z1833⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7198 u80 80),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4372,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5347,Z1235,Z1235⟩,⟨(R u104 Z2068 104),Z6850,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7359,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4737 u12 12) u76 76),Z620,Z620⟩,⟨(R u20 Z1412 20),Z5602,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2241,(R Z6942 u80 80),Z2241,Z2241⟩,⟨Z3515,Z7515,Z3515,Z3515⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4832 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u1 Z1666 1),Z5854,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z7073 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3738,(R Z7671 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4072,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,Z4997,Z1103,Z1103⟩,⟨Z1873,(R (R Z6791 u80 80) u116 116),Z1873,Z1873⟩,⟨Z2858,Z7248,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5413,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6871,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z7405 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z654,(R (R Z4772 u12 12) u76 76),Z654,Z654⟩,⟨(R u94 Z1475 94),(R Z5649 u127 127),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2276,Z6978,Z2276,Z2276⟩,⟨Z3570,(R Z7555 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4849 u12 12) u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1729,(R Z6716 u80 80),Z1729,Z1729⟩,⟨Z2619,Z7100,Z2619,Z2619⟩,⟨Z3787,Z7737,Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29361 ok29361)
