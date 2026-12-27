import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s32558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (node (lf 1417379) (lf 9150359765465805717532) (lf 1417379) (lf 1417379)) (node (lf 118210990497987) (lf 8634112164368642523208) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012121219142) (lf 7453376400973216923670) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 106507) (lf 15704612970) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1117009263874179112) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 6789032397843495747592) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911055) (lf 7305793449980110340134) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1026937272333533268) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 7305766411889671651336) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3350935) (lf 108857960038470) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 117660227125306) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 6789194529629104635916) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309873))) (node (node (node (lf 1335429) (lf 3260783) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 8412616103305648078876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 9150639015030982262860) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 7969741122048971030554) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 119856096297000) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 1117019159478976552) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 5903633718300100444168) (lf 7449731147) (lf 7449731147)) (node (lf 1666396739890462770) (lf 828755796233224234) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981046450943836164) (lf 1117018061242564708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 8486484158687564480566) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 74773099577352) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 2214846487) (lf 117661166649416) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 8043744292016778559552) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 6125012668180596998164) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 8634103132980131954716) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270217) (lf 8265123247394833252438) (lf 14564270217) (lf 14564270217)) (node (lf 1630363545428901930) (lf 7305658338692754096160) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302673) (lf 1035927978913873974) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7305631303900850290696) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7969903263730184568880) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 12885426216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414164371814563866) (lf 7822320309438543102010) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865737) (lf 7969660049559096819724) (lf 66526426865737) (lf 66526426865737)) (lf 3162395)) (node (node (lf 35736342749213) (lf 125358553464916) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 9150639008433912496192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101296800) (lf 6494019607249497178132) (lf 15101296800) (lf 15101296800)) (lf 3195211))) (node (node (node (lf 319495) (lf 12483387450) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1116998268757737512) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 9150621008329054142554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941733) (lf 6789167522324991524902) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 963880277192015879) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7969759126551875895304) (lf 1744981) (lf 1744981)) (node (lf 1933532) (lf 101161378644024) (lf 1933532) (lf 1933532))) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 9150548933142830039098) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1008925627905638600) (lf 6272613637970259607564) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3227943)) (node (node (lf 1008911880453079196) (lf 128657893703776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 8043744296414825070664) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 6789122477532624715798) (lf 15504007331) (lf 15504007331)) (lf 3178841)))) (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 1876141) (lf 8264961085922410414108) (lf 1876141) (lf 1876141)) (node (lf 127008023044291) (lf 8043744298613848326220) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007367) (lf 972859988790345750) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155211) (lf 819740903416971292) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1117010363385823272) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 630578719991365640) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 882796792738512934) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 1117009265149542484) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 7896161326730020814902) (lf 100617327796375) (lf 100617327796375)) (node (lf 990910679573102740) (lf 882780299124572168) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178761)) (node (node (lf 121506572230797) (lf 109964048269376) (lf 121506572230797) (lf 121506572230797)) (node (lf 35737953509409) (lf 9150485886046581620800) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853197) (lf 7453313345080875483148) (lf 14832853197) (lf 14832853197)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 8486421093999130017820) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166948361) (lf 9150548947436481200212) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 7453250302382673575962) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980976582794) (lf 128652189450280) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 9150404810258172526636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13893198023) (lf 7231799291609604079624) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7231952435987167510576) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 10469310492) (lf 14295408787) (lf 14295408787)) (node (lf 1405158271937331240) (lf 8634085132875273601078) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9076770979996205891734) (lf 5534689831825006821388) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 9150548936441364922432) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 7231817312605183361044) (lf 53332690018385) (lf 53332690018385)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 1008900880973791272) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829174300739) (lf 8486511197877514797142) (lf 58829174300739) (lf 58829174300739)) (node (lf 131407411962027) (lf 7231952427191074488352) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433739) (lf 1035930175722176523) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 6789149491433807593480) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 855785089639366712) (lf 2023639) (lf 2023639))) (node (node (lf 7896026205551422750854) (lf 14362001448) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911211163) (lf 8412616119798322495546) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900407449987481672) (lf 7231799293808627335180) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3293467)) (node (node (lf 87046201075363972919820304) (lf 119861129461846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 7969822183543728963604) (lf 6913040483) (lf 6913040483)) (lf 3490125))) (node (node (node (lf 1368199) (lf 13691314252) (lf 1368199) (lf 1368199)) (node (lf 15906250925) (lf 1117002666804314152) (lf 15906250925) (lf 15906250925)) (node (lf 1679437) (lf 9150612004428334268512) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 7231916401692590342182) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 1026930675532202056) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 8412553067204515938358) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531272257522515988) (lf 7453277314084833198088) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2015422) (lf 891817185193279550) (lf 2015422) (lf 2015422))) (node (node (lf 8043618172539944263818) (lf 112162400469046) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 8486511182484352008250) (lf 12953575611) (lf 12953575611)) (node (lf 1117015867454554312) (lf 7305631306099873546252) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3424553)) (node (node (lf 1335331) (lf 136354743648356) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 9150548940839411433544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 9150422815860589019164) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 9150566957436944203852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 7010483408616565243930) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 981870490002604060) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 6124985639985762959368) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958125) (lf 972868784883367974) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 1053962168901124186) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 7453376393276635529224) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 121506572181645) (lf 119859653066816) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 9150503900445091135552) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101304989) (lf 7969849200743446724620) (lf 15101304989) (lf 15101304989)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3473779) (lf 1335443) (lf 1335443)) (node (lf 1333096279248805926) (lf 8412670146501176623132) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 13490512069) (lf 8412724220483030745172) (lf 13490512069) (lf 13490512069)) (node (lf 2040037) (lf 7453313352777456877594) (lf 2040037) (lf 2040037))) (node (node (lf 253963) (lf 1116987274916986924) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 9150449846254446313516) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 5903651732698609958920) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 7969822198936891752496) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 112160655638556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 9150611981338590085174) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348821) (lf 6272559594774731063308) (lf 53332287348821) (lf 53332287348821)) (lf 3227925)) (node (node (lf 6375858207) (lf 119860458373196) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 6272613642368306118676) (lf 53332689952801) (lf 53332689952801)) (lf 3162439))) (node (node (node (lf 1155205) (lf 117656804573195) (lf 1155205) (lf 1155205)) (node (lf 8633913990596238000266) (lf 981884780365135912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 9150611998930776129622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690218) (lf 7969822190140798730272) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695879) (lf 981890281211904064) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8412724198492798189612) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 747672310303211528) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 7969876246530466807864) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 15704342568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 8265060181606887161914) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622509769) (lf 6125012663782550487052) (lf 123709622509769) (lf 123709622509769)) (lf 3522845)) (node (node (lf 123705863954589) (lf 128657222615126) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681079912863791333380) (lf 9150503904843137646664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913024035) (lf 891794095449096212) (lf 6913024035) (lf 6913024035)) (lf 3260753))) (node (node (node (lf 9740205138888510980100) (lf 14630871130) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 1648378493627121710) (lf 7010591501604692099110) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 9731940489) (lf 1117002668079775816) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 9150449851752004452406) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 7010591485112017682440) (lf 119311307530437) (lf 119311307530437)) (node (lf 991297) (lf 891820483728162884) (lf 991297) (lf 991297))) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 8634103149472806371386) (lf 12953575583) (lf 12953575583)) (node (lf 1558297154224275530) (lf 7305658327697637818380) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 1400995) (lf 819740897712603164) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167501956) (lf 8634058121173113978952) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 23891583044) (lf 7305739397988488773654) (lf 23891583044) (lf 23891583044)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7527172387765978988572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 8486529206778466173004) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 6272640667264605274138) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017446539126980612) (lf 1116978478823964700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 1035953265466703912) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 666607517010395144) (lf 6376005711) (lf 6376005711)) (node (lf 15973843120) (lf 7231952432688632627242) (lf 15973843120) (lf 15973843120))) (node (node (lf 7748434236364146507923) (lf 1053965467436007520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8486466144289054965814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 8781541966586139164680) (lf 135804250415303) (lf 135804250415303)) (lf 3244301)) (node (node (lf 990878240020267148) (lf 128655746220096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115624206496) (lf 8412670166292385923136) (lf 106115624206496) (lf 106115624206496)) (node (lf 8265136760400524181660) (lf 891789697402585100) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162431))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 9150566931048665137180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512009) (lf 8486529211176512684116) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 7305793443383040573466) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 981884783653765174) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 12396576851988690042896) (lf 7305604282303086018568) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 882802289357127728) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965446) (lf 128653330300956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 8265006138411358617658) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 7231790286609372577804) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 10671579287) (lf 136353133035596) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 9150593972437638709312) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 7305631310497920057364) (lf 6510288929) (lf 6510288929)) (lf 3293511))) (node (node (node (lf 1613957) (lf 1138728) (lf 1613957) (lf 1613957)) (node (lf 164929965760554) (lf 1008908577555300392) (lf 164929965760554) (lf 164929965760554)) (node (lf 129207314784459) (lf 8486511200076538052698) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941739) (lf 882793493264105504) (lf 1941739) (lf 1941739))) (node (node (lf 7600842271574581133446) (lf 1053947875249963072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 9150611975841031946284) (lf 12416606357) (lf 12416606357)) (node (lf 14430134419) (lf 6494019600652427411464) (lf 14430134419) (lf 14430134419)) (node (lf 16712130745) (lf 909828285167910968) (lf 16712130745) (lf 16712130745))) (node (node (lf 120407194837147) (lf 116559775957036) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 8265096210403906191418) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930389) (lf 7231817308207136849932) (lf 136904298930389) (lf 136904298930389)) (lf 3277089)) (node (node (lf 123708011454621) (lf 128657491050586) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 8412670170690432434248) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 81370169344020) (lf 15369789635) (lf 15369789635)) (lf 3391829))) (node (node (node (lf 900799099506311300) (lf 15033524320) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 981901273039798312) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 5682227753418909384712) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958123) (lf 828753596270444582) (lf 1958123) (lf 1958123))) (node (node (lf 11879456905) (lf 1053954472319729740) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 8265042165009354391606) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237829) (lf 828737103596027912) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 7969903274725300846660) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 105565599039546) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325087) (lf 7527172407557188288576) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 7231889365801174908940) (lf 120410684874907) (lf 120410684874907)) (lf 3522861)) (node (node (lf 12013854883) (lf 1008892084880736284) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7305793441184017317910) (lf 15906676933) (lf 15906676933)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 15369347235) (lf 7084369465202851627036) (lf 15369347235) (lf 15369347235)) (node (lf 118211393167559) (lf 9150639012831959007304) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400242012121219110) (lf 891795194960723990) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 221195) (lf 16644104312) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 981902372551442472) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 7231754255613330292744) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958095) (lf 7453367402570055188518) (lf 1958095) (lf 1958095))) (node (node (lf 1812111379) (lf 1035944471588290644) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 8265060179407863906358) (lf 135802102669463) (lf 135802102669463)) (node (lf 990910679573217428) (lf 7969849198544423469064) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3514795) (lf 972888576495386698) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 123157785346106) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356228145) (lf 8412616123096857378880) (lf 35738356228145) (lf 35738356228145)) (node (lf 120410617757850) (lf 7305703363693911605260) (lf 120410617757850) (lf 120410617757850)) (lf 3326257))) (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 8633977032190565351452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 8265105231896812109908) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143297191) (lf 6494019610548032061466) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 123154362794024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622121) (lf 1117021358502264872) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 6124994647185017716744) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7453340383171314171946) (lf 2023651) (lf 2023651))) (node (node (lf 1243039678052057092) (lf 1053968763756265483) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524816023607) (lf 9150566945342316298294) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108004270019068102) (lf 1071931485487497224) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211535)) (node (node (lf 4228128799) (lf 119860189937736) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393488019486) (lf 6272586620770541846548) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 9150611967044938924060) (lf 102815948431523) (lf 102815948431523)) (node (lf 972888033719779464) (lf 8412697199984778100822) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1630361895557480490) (lf 747685504442744864) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433745) (lf 1053942377691824182) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 7896161321232462676012) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 720650712538939400) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 972874282441506864) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191810515078) (lf 13422362664) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414162721943142426) (lf 7896107285733515526202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 666609716973174796) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 53330676293661) (lf 126458065109076) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 15101264032) (lf 7969786154746709934100) (lf 15101264032) (lf 15101264032)) (lf 3260747))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (node (lf 11611234445) (lf 918844280247222312) (lf 11611234445) (lf 11611234445)) (node (lf 8634058124478226456714) (lf 9150639022727563657306) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941709) (lf 7231889380094826070054) (lf 1941709) (lf 1941709))) (node (node (lf 5435957261) (lf 981894679258415176) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 7822257256844736544822) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369477) (lf 6789194527430081380360) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577847487) (lf 1071957873766563896) (lf 16577847487) (lf 16577847487))) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 8265123232001670463546) (lf 106115691405495) (lf 106115691405495)) (node (lf 1117015867454570708) (lf 6789122472035066576908) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260711)) (node (node (lf 8265006124671624773776) (lf 136354475212896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747289221) (lf 8265105225299742343240) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 7305631311597431685142) (lf 15772442819) (lf 15772442819)) (lf 3211609)))) (node (node (node (node (lf 548871) (lf 3359079) (lf 548871) (lf 548871)) (node (lf 1876101) (lf 8412535038512355262492) (lf 1876101) (lf 1876101)) (node (lf 127008023109831) (lf 8486466156383682871372) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007335) (lf 6125039693076896153626) (lf 15504007335) (lf 15504007335))) (node (node (lf 1269899) (lf 864776899690758172) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1008926169741606952) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 7969624018563054534664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943791) (lf 891803991053746214) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 1008926172627337306) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 8043735279319965663286) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 7969876220142187741192) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 88521223348365) (lf 112163071557696) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362477601) (lf 7822338327135587500096) (lf 4362477601) (lf 4362477601)) (node (lf 14832853149) (lf 828739302619283468) (lf 14832853149) (lf 14832853149)) (lf 3277113))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 8633995046589074866204) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 8412697198885266473044) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040039) (lf 765696604417376282) (lf 2040039) (lf 2040039))) (node (node (lf 7527046286980775231620) (lf 864785695783780396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215841098488869093392) (lf 8264979109117012951084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7305739412282139934768) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695592) (lf 9150593966940080570422) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1108004270018969750) (lf 5682263784414951669772) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326223)) (node (node (lf 6375596059) (lf 128656283091016) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 8265123235300205346880) (lf 6644359235) (lf 6644359235)) (node (lf 6510338137) (lf 7305604288900155785236) (lf 6510338137) (lf 6510338137)) (lf 3227973))) (node (node (node (lf 1122437) (lf 1105931) (lf 1122437) (lf 1122437)) (node (lf 6862972516324592599178) (lf 1116987273641295912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 8634085150467459645526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411765419) (lf 7305739403486046912544) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695883) (lf 1053944576715079738) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 9150548925446248644652) (lf 1466515) (lf 1466515)) (node (lf 5839151171) (lf 7231871349203642138632) (lf 5839151171) (lf 5839151171)) (node (lf 2023607) (lf 7305793459875714990136) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 15033172008) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8486403096093294919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509781) (lf 7305586270103599759372) (lf 123709622509781) (lf 123709622509781)) (lf 3326235)) (node (node (lf 10625756967207516225552) (lf 123159664394326) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042054213) (lf 8412634141893413404744) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 7305793440084505690132) (lf 7181475939) (lf 7181475939)) (lf 3178833))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 954875276826345512) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 8634112177562782056544) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 7453277330577507614758) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 1035937874518523976) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 9150422830154240180278) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531270608053633044) (lf 792708306576998408) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1949886) (lf 7969903271426765963326) (lf 1949886) (lf 1949886))) (node (node (lf 8043618171440365453450) (lf 116560447045686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372703) (lf 8634085135074296856634) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 2886000675) (lf 128658296356966) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 8265123239698251857992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848542276) (lf 7453250300183650320406) (lf 195719848542276) (lf 195719848542276)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 8265006121918684200988) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489772093574) (lf 8412724216084984234060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16577781959) (lf 7231844337501482516506) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 1035951066443415592) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 6789068426640514777096) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 91265773994022) (lf 16040960177) (lf 16040960177))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8043744286519220420662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 891787498379329544) (lf 52232641372183) (lf 52232641372183)) (lf 3326217)) (node (node (lf 720662262378037388) (lf 123158187999296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 7896161332227578953792) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 7305793435686459179020) (lf 14832804045) (lf 14832804045)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8634031075386093895708) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 8486511196778003169364) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876169) (lf 828746999200677914) (lf 1876169) (lf 1876169))) (node (node (lf 385035) (lf 900819990092513334) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 7527172396562072010796) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 6125012661583527231496) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8781478938181588418608) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 9150620988537844842550) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603593) (lf 6493920523659648335884) (lf 48934106603593) (lf 48934106603593)) (lf 3277077)) (node (node (lf 10805829787) (lf 123158993305676) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8412724209487914467392) (lf 14161584323) (lf 14161584323)) (node (lf 6510338081) (lf 6789122476433113088020) (lf 6510338081) (lf 6510338081)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1008906378532012072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509478091) (lf 9150621006130030886998) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458493610) (lf 828750298675085344) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433759) (lf 1008911878707740736) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 7969741112153366380552) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 7453376419664914595896) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 16643981352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 8633995063081749282874) (lf 102816283967642) (lf 102816283967642)) (node (lf 136904298930391) (lf 6272586616372495335436) (lf 136904298930391) (lf 136904298930391)) (lf 3178785)) (node (node (lf 123708011454623) (lf 136353804124246) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115943860034904068) (lf 7896161336625625464904) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181459523) (lf 7969885233938512265236) (lf 7181459523) (lf 7181459523)) (lf 3293521))) (node (node (node (lf 79791760605864921497911300) (lf 15033171975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1053954470104891432) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 9150639028225121796196) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1648378493358686254) (lf 7231952430489609371686) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10805715085) (lf 981896878281670732) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 7527172402059630149686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530389) (lf 7231952413996934955016) (lf 119311307530389) (lf 119311307530389)) (node (lf 794689) (lf 7969885260326791331908) (lf 794689) (lf 794689))) (node (node (lf 18143888236557) (lf 126456051843126) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309487) (lf 9150611983537613340730) (lf 105015911309487) (lf 105015911309487)) (node (lf 1558297154224275482) (lf 7453232280287582666764) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 1466531) (lf 864776894657396764) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 8412724213885960978504) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 828744800177422358) (lf 15369789637) (lf 15369789637)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 7822320292945868685340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 9150611993433217990732) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 6789149501329412243482) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 100064886702120) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959783715651750) (lf 1053967664244621352) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 7969660047360073564168) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 7453313361573549899818) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 9150548930943806783542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 909801896888844296) (lf 119311441649815) (lf 119311441649815)) (lf 3260685)) (node (node (lf 990879889489035404) (lf 136352327729216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 869299194036617376) (lf 8486457142587358347328) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690034775) (lf 7969885229540465754124) (lf 53332690034775) (lf 53332690034775)) (lf 3244351))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 9150611997831264501844) (lf 14564270277) (lf 14564270277)) (node (lf 61030076604459) (lf 7969876230037792391194) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 1008906381149601846) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 8633977040986658373676) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 7969687068957837836296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 8412580091001303466042) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 7305577262904345001996) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 8634103152771341254720) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 7969714097152671875092) (lf 6510223393) (lf 6510223393)) (lf 3342663))) (node (node (node (lf 1105927) (lf 11543863340) (lf 1105927) (lf 1105927)) (node (lf 164929764409356) (lf 1116994970222805032) (lf 164929764409356) (lf 164929764409356)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726117) (lf 7969876233336327274528) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 1187857) (lf 1187857)) (node (lf 1466517) (lf 9150620983040286703660) (lf 1466517) (lf 1466517)) (node (lf 14698569923) (lf 6789167505832317108232) (lf 14698569923) (lf 14698569923)) (node (lf 16711884985) (lf 7969903268128231079992) (lf 16711884985) (lf 16711884985))) (node (node (lf 102814874558611) (lf 117659287601196) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 8634031091878768312378) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762026697) (lf 7305604284502109274124) (lf 136903762026697) (lf 136903762026697)) (lf 3326241)) (node (node (lf 123708011454609) (lf 136354072559706) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747322053) (lf 8486457146985404858440) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 5903651740395191353366) (lf 15369789603) (lf 15369789603)) (lf 3473749))) (node (node (node (lf 900799099506311300) (lf 15301927012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 5903588682303826657288) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 7969822193439333613606) (lf 16040943823) (lf 16040943823))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 8412616117599299239990) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237781) (lf 7969822176946659196936) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227907) (lf 972885277557784644) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635340) (lf 109963645616186) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292335) (lf 7822320312737077985344) (lf 12819292335) (lf 12819292335)) (node (lf 120960977617098) (lf 7305676342096147333132) (lf 120960977617098) (lf 120960977617098)) (lf 3178801)) (node (node (lf 15235080355) (lf 1116978477548240924) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 8486529204579442917448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876165) (lf 7453367393773962166294) (lf 1876165) (lf 1876165)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 1876131) (lf 7379517370382741323804) (lf 1876131) (lf 1876131)) (node (lf 127008023060679) (lf 8265096220299510841420) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400238163494748198) (lf 7969885235038023893014) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1008923970718318632) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 7305541231908302716936) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 882796791798988838) (lf 1958063) (lf 1958063))) (node (node (lf 1812127763) (lf 1035944469373550603) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 8412634131997808754742) (lf 105015642841255) (lf 105015642841255)) (node (lf 972894631594852500) (lf 7305793433487435923464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 118753564754000) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 125356808634426) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356228129) (lf 8486403099391829803072) (lf 35738356228129) (lf 35738356228129)) (node (lf 15101305051) (lf 7969786150348663422988) (lf 15101305051) (lf 15101305051)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 9150485866255372320796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 8412679184486756958292) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805189808295) (lf 6789167515727921758234) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7526974222789667537028) (lf 123154631229480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 7379517379178834346028) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 7305793452179133595690) (lf 2023635) (lf 2023635))) (node (node (lf 1243039678521843716) (lf 1117019159478976523) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 66524279136297) (lf 8412724203990356328502) (lf 66524279136297) (lf 66524279136297)) (node (lf 972895731106496662) (lf 972852292611670024) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244303)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (node (lf 6644342851) (lf 8412679173491640680512) (lf 6644342851) (lf 6644342851)) (node (lf 12913148743045081579550) (lf 6789095454835348815892) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457347))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 9150620974244193681436) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 7305676353091263610912) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 864793392365174842) (lf 1695889) (lf 1695889)) (node (lf 1499315) (lf 8265096202707324796972) (lf 1499315) (lf 1499315)) (node (lf 6107603027) (lf 7969714090555602108424) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 972874282844225584) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 13690830888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276715) (lf 8043681238323460374586) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438565960) (lf 8781316788803793485836) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3244315)) (node (node (lf 10625612834976808796176) (lf 128657088397396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 42336097181763) (lf 7896125307828606435400) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709823844512) (lf 7231952420594004721684) (lf 123709823844512) (lf 123709823844512)) (lf 3342667))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (node (lf 15906218155) (lf 981894675969933352) (lf 15906218155) (lf 15906218155)) (node (lf 8634058123378647646346) (lf 8486529217773582450784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941677) (lf 7453250308979743342630) (lf 1941677) (lf 1941677))) (node (node (lf 2214731785) (lf 1008916274136809479) (lf 2214731785) (lf 2214731785)) (node (lf 34638441930775) (lf 7896044233139708969014) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 7231916385199915925512) (lf 48933972254741) (lf 48933972254741)) (node (lf 2015470) (lf 8781623057767711047736) (lf 2015470) (lf 2015470))) (node (node (lf 6862900449933387776138) (lf 105565330604086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 9150566947541339553850) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117012018962530504) (lf 7010483400919983849484) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3309863)) (node (node (lf 1008911880453079184) (lf 126459138850916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 8412679177889687191624) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 6789149499130388987926) (lf 15772442787) (lf 15772442787)) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 125355869618308) (lf 9150404801462079504412) (lf 125355869618308) (lf 125355869618308)) (node (lf 7896134315035445444742) (lf 9150548943038434689100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577847527) (lf 6272613645666841002010) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 900805696709787676) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1053962166686400552) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 5682263782215928414216) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 7969885243834116915238) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 1026940568519524363) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 8265096208204882935862) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 882780300064096264) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 121506840682645) (lf 116561118134336) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389105) (lf 8043699256020504772672) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305045) (lf 7969822179145682452492) (lf 15101305045) (lf 15101305045)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 9150503880653881835548) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039078920) (lf 8634058127770183745620) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892553) (lf 7969759136447480545306) (lf 1892553) (lf 1892553))) (node (node (lf 385041) (lf 900814492802809900) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 9150422824656682041388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 675614716265152520) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 7453313364872084783152) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 105563585773596) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 8486529194683838267446) (lf 12953526455) (lf 12953526455)) (node (lf 1108003719927611542) (lf 5903624713299868942348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178773)) (node (node (lf 4228112407) (lf 136352864600136) (lf 4228112407) (lf 4228112407)) (node (lf 97322144410151951708749891) (lf 8412697187890150195264) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332690018337) (lf 7969687075554907602964) (lf 53332690018337) (lf 53332690018337)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 9060024331) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 918834384642424872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 9150593984532266614870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207851638955) (lf 7453313356075991760928) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302663) (lf 1116994971498381370) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 8265123224305089069100) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7453367412465659838520) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 15301640232) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 8633977048683239768122) (lf 104466155454634) (lf 104466155454634)) (node (lf 119311441764553) (lf 7453160222693544607756) (lf 119311441764553) (lf 119311441764553)) (lf 3375389)) (node (node (lf 10625756967207516209168) (lf 125358687682646) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 8486421118188385828936) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 882786896194338836) (lf 7181492323) (lf 7181492323)) (lf 3211601))) (node (node (node (lf 40134925950981) (lf 14228185172) (lf 40134925950981) (lf 40134925950981)) (node (lf 15906218125) (lf 963882476215304232) (lf 15906218125) (lf 15906218125)) (node (lf 44535388921869) (lf 9150621011627589025888) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7969786164642314584102) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 1035937872303685643) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 7379562420672666271798) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522401300) (lf 7969786148149640167432) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16510730430) (lf 972881979022901310) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043618172539877081226) (lf 117659958689846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575607) (lf 9150593969139103825978) (lf 12953575607) (lf 12953575607)) (node (lf 52232909840411) (lf 6272640659568023879692) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 6644129827) (lf 136354877866086) (lf 6644129827) (lf 6644129827)) (node (lf 8412670170696942895236) (lf 8412697192288196706376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 23891583074) (lf 7305703369191469744150) (lf 23891583074) (lf 23891583074)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 8412580074508629049372) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 8486511192379956658252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 7305631313796454940698) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 1035913683047514123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1053965465221333032) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 7231790284410349322248) (lf 5436465227) (lf 5436465227)) (node (lf 1958065) (lf 6789194546121779052586) (lf 1958065) (lf 1958065))) (node (node (lf 12013756563) (lf 1026943869671735392) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 8265105215404137693238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 7969885227341442498568) (lf 119311441748167) (lf 119311441748167)) (lf 3178765)) (node (node (lf 990879889489084564) (lf 125357211287616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272048) (lf 8043735284817523802176) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832803997) (lf 882782498147827724) (lf 14832803997) (lf 14832803997)) (lf 3506491))) (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (node (lf 58826892337187) (lf 9150539909450900865052) (lf 58826892337187) (lf 58826892337187)) (node (lf 14564270279) (lf 8634085149367948017748) (lf 14564270279) (lf 14564270279)) (node (lf 2040009) (lf 7969822186842263846938) (lf 2040009) (lf 2040009))) (node (node (lf 385055) (lf 918834388870463542) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 7896107278036934131756) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 6272586614173472079880) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 7305766433879904206896) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256632915856606773254) (lf 123155772080156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 9150639002936354357302) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882133) (lf 6789068428839538032652) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)) (node (node (lf 10805829783) (lf 125358016593996) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 8486511185782886891584) (lf 15235326147) (lf 15235326147)) (node (lf 6510288977) (lf 7010483405318030360596) (lf 6510288977) (lf 6510288977)) (lf 3227975))) (node (node (node (lf 1220741) (lf 10470121500) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 1116992771199516712) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 9150639020528540401750) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062978719843958954) (lf 7305766425083811184672) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695903) (lf 1008911878976176192) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 8634085127377715462188) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 747672311242735624) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264353848) (lf 891813886658396216) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 85232590957989897410068490) (lf 109962706092076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 9150503897146556252218) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 6789095450437302304780) (lf 136903762043081) (lf 136903762043081)) (lf 3211553)) (node (node (lf 106113677893777) (lf 123159932829786) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 8043735289215570313288) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 891794096388620308) (lf 15504023779) (lf 15504023779)) (lf 3342673))) (node (node (node (lf 9740205152083120300038) (lf 15033491552) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 1117004865827602472) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 9150639029324633423974) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13503516619794991923246) (lf 7305739406784581795878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456909) (lf 1008918476045942860) (lf 11879456909) (lf 11879456909)) (node (lf 93696104703966975552176150) (lf 7896107283534492270646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 121510330785941) (lf 7305739390291907379208) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162371) (lf 891820484667686980) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 128655075131446) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 9150620990736868098106) (lf 12819325111) (lf 12819325111)) (node (lf 1558295504352788506) (lf 6494019602851450667020) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326251)) (node (node (lf 1859747) (lf 900805692213231644) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 8486511190180933402696) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 7969822184643240591382) (lf 1876195) (lf 1876195)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7896107269240841109532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 8634112166567665778764) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136196747268) (lf 109960223064104) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1450033) (lf 1117018059967332392) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 666607517949919240) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 828755795293700138) (lf 811091) (lf 811091))) (node (node (lf 46731190509587) (lf 1117015862219309152) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 7969903241739952013320) (lf 135804250415255) (lf 135804250415255)) (lf 3293453)) (node (node (lf 1302559) (lf 112163608428616) (lf 1302559) (lf 1302559)) (node (lf 106115221553312) (lf 8634031095177303195712) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690001951) (lf 972854491634925580) (lf 53332690001951) (lf 53332690001951)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 8486511165991677591580) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502109321) (lf 9150621005030519259220) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098570) (lf 891797393983979546) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 1008906381418037302) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 9150485875051465343020) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 6789122469836043321352) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 891809488611885104) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 12214255656) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 9150449853951027707962) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 7453151215494289850380) (lf 53332287332425) (lf 53332287332425)) (lf 3293463)) (node (node (lf 12819095703) (lf 119860995244116) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 9150611986836148224064) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 6494001592850987663380) (lf 123709890961569) (lf 123709890961569)) (lf 3457353))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (node (lf 164929965760524) (lf 900825483422728232) (lf 164929965760524) (lf 164929965760524)) (node (lf 129207314768067) (lf 8486529214475047567450) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726093) (lf 891800692518862880) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 918844284475113544) (lf 1140957193) (lf 1140957193)) (node (lf 1515669) (lf 9150638997438796218412) (lf 1515669) (lf 1515669)) (node (lf 14698569875) (lf 7231889363602151653384) (lf 14698569875) (lf 14698569875)) (node (lf 136905708208312) (lf 8781560007372927746104) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 9150539925943575281722) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930377) (lf 7969687071156861091852) (lf 136904298930377) (lf 136904298930377)) (lf 3162407)) (node (node (lf 864779649745649808) (lf 125359358771296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 8634031099575349706824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772475619) (lf 6272586621870053474326) (lf 15772475619) (lf 15772475619)) (lf 3490133))) (node (node (node (lf 109960357789828) (lf 15301959780) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243499) (lf 1035944469373550632) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 6124949611188743929864) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 828753597209968678) (lf 16040943791) (lf 16040943791))) (node (node (lf 792721505079361672) (lf 1008922873824018516) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015777091735) (lf 8633977046484216512566) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 828737104535552008) (lf 119311307415701) (lf 119311307415701)) (node (lf 3252619) (lf 107758448410692) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 112162668904506) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819292319) (lf 7896107289032050409536) (lf 12819292319) (lf 12819292319)) (node (lf 120960977617050) (lf 7453250294686092181516) (lf 120960977617050) (lf 120960977617050)) (lf 3211569)) (node (node (lf 12013887651) (lf 7379472334386467536924) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8634103157169387765832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 882787995705966614) (lf 1892455) (lf 1892455)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 1417349) (lf 7822239228152575868956) (lf 1417349) (lf 1417349)) (node (lf 127007486173379) (lf 9150539935839179931724) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040911075) (lf 909809593470238742) (lf 16040911075) (lf 16040911075))) (node (node (lf 614411) (lf 85771235426332) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1053959967663112232) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 7453115184498247565320) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943847) (lf 7969876236634862157862) (lf 16040943847) (lf 16040943847))) (node (node (lf 10134659219) (lf 1117009264881107028) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 9150503894947532996662) (lf 105015642841239) (lf 105015642841239)) (node (lf 990909030104334484) (lf 7453367386077380771848) (lf 990909030104334484) (lf 990909030104334484)) (lf 3383707)) (node (node (lf 121506572230805) (lf 136351925076026) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738356162593) (lf 8633977051981774651456) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 7231952416195958210572) (lf 14832853205) (lf 14832853205)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 8265060165114212745244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8486466160781729382484) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 7010528444612839030810) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 126453166161960) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055115281) (lf 8264961094718503436332) (lf 26941055115281) (lf 26941055115281)) (node (lf 7449862223) (lf 6789077433839769534472) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 891806190077001770) (lf 2023603) (lf 2023603))) (node (node (lf 10537312403) (lf 1117021359777448042) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023593) (lf 8486511180285328752694) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108004270019068054) (lf 8781623031379431981064) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260687)) (node (node (lf 2080595991) (lf 125357748158536) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 8486466149786613104704) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 7010456383720266088468) (lf 1843297) (lf 1843297)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 9150638988642703196188) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 8412724221582542372950) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 7305703374689027883040) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302667) (lf 900822189384204346) (lf 1302667) (lf 1302667)) (node (lf 1532083) (lf 9150539918246993887276) (lf 1532083) (lf 1532083)) (node (lf 5704933443) (lf 6272640657369000624136) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 7305766438277950718008) (lf 2023655) (lf 2023655))) (node (node (lf 963870386419851398) (lf 14227767336) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015911276699) (lf 8265042167208377647162) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900407449987498056) (lf 5682272791614206427148) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3277083)) (node (node (lf 10625756950164884652048) (lf 136353669906516) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412161093) (lf 8043699260418551283784) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 828743700665794580) (lf 1859683) (lf 1859683)) (lf 3457357))) (node (node (node (lf 1237127) (lf 13422911560) (lf 1237127) (lf 1237127)) (node (lf 11879686285) (lf 1008916274136809512) (lf 11879686285) (lf 11879686285)) (node (lf 8634058124478159274122) (lf 8634103170363527299168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906676941) (lf 6789194543922755797030) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 1008916274136809483) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 8264979114614571089974) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522516036) (lf 7305703361494888349704) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16510730430) (lf 7305793463174249873470) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043492070650799079562) (lf 109963377180726) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 8412724206189379584058) (lf 106115691405471) (lf 106115691405471)) (node (lf 1117015867454570696) (lf 7231844329804901122060) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3326247)) (node (node (lf 1008911880453062800) (lf 128658162139236) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172896167502018) (lf 8634040106774604464200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 7231871356900223533078) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 8264979100320919928860) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 8265123241897275113548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 6789122479731647971354) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 918820095219302428) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 5903624711100845686792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 7969903258232626429990) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 8412670160794827784246) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 8781532959386884407304) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 121506840682637) (lf 117660629778496) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 8265060184905422045248) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305037) (lf 7305766414088694906892) (lf 15101305037) (lf 15101305037)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 8265096193911231774748) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502125765) (lf 9150566961834990714964) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711999689) (lf 7969786158045244817434) (lf 16711999689) (lf 16711999689))) (node (node (lf 647185) (lf 1035922479140667403) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 7379562415175108132908) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 130855776895174) (lf 7969669054559328321544) (lf 130855776895174) (lf 130855776895174)) (node (lf 135255098540210) (lf 828759093828583472) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14295408773) (lf 109961632350236) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 8634103147273783115830) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 6124985642184786214924) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 6375596055) (lf 117661435084876) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8486484164185122619456) (lf 13356277955) (lf 13356277955)) (node (lf 6510338129) (lf 6125039689778361270292) (lf 6510338129) (lf 6510338129)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 100064618266635) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 963870381587218472) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385855918090) (lf 8486529212276024311894) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071986469458690250) (lf 828750297735561248) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433735) (lf 918839886428602432) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 7453232278088559411208) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 882806687403638840) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 15435874344) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454618) (lf 9150485882748046737466) (lf 104466155454618) (lf 104466155454618)) (node (lf 136903762043093) (lf 675616915288408076) (lf 136903762043093) (lf 136903762043093)) (lf 3490077)) (node (node (lf 106113677910173) (lf 126458199326806) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 8633995070778330677320) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 7969876226739257507860) (lf 6913024067) (lf 6913024067)) (lf 3244369))) (node (node (node (lf 9740061023700435124228) (lf 14362402902) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 981896874993221672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 9150639026026098540640) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 8781442903887011250214) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 1053952273296474184) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 7896071254737473241142) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510599237843) (lf 8781442887394336833544) (lf 121510599237843) (lf 121510599237843)) (node (lf 991329) (lf 7453376426261984362564) (lf 991329) (lf 991329))) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 8486529196882861523002) (lf 12953575599) (lf 12953575599)) (node (lf 50033349713947) (lf 6789149493632830849036) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 1368227) (lf 136355146301546) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 8486484168583169130568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 195719848542276) (lf 7969786155846221561878) (lf 195719848542276) (lf 195719848542276)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 9150449837458353291292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 9150593979034708475980) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7969714100451206758426) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 1053928084040663068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 7305577260705321746440) (lf 5436465223) (lf 5436465223)) (node (lf 1941681) (lf 7305703380186586021930) (lf 1941681) (lf 1941681))) (node (node (lf 14161240211) (lf 1035951066443415563) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 8412679167994082541622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 891787499318853640) (lf 119311441748119) (lf 119311441748119)) (lf 3195149)) (node (node (lf 990879889489084556) (lf 126456722931776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624272032) (lf 8265096213702441074752) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832738461) (lf 7969876222341210996748) (lf 14832738461) (lf 14832738461)) (lf 3522875))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 9150548916650155622428) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125705) (lf 9150593983432754987092) (lf 119310502125705) (lf 119310502125705)) (node (lf 136354878750920) (lf 828747000140202010) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 647199) (lf 954863185621057590) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 8265042159511796252716) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 6789095448238279049224) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 7305793455477668479024) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777031044682629126) (lf 126454307012636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 7379562422871689527354) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 7010429357724455305228) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)) (node (node (lf 12819112095) (lf 128656551526476) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8634085138372831739968) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 7231844334202947633172) (lf 53332287299617) (lf 53332287299617)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 1105960) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 900822184887795752) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 8412724223781565628506) (lf 129206375243971) (lf 129206375243971)) (node (lf 1071985919098699946) (lf 7305793446681575456800) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695919) (lf 1035933474257109003) (lf 1695919) (lf 1695919)) (node (lf 1515699) (lf 9150593961442522431532) (lf 1515699) (lf 1515699)) (node (lf 14430134467) (lf 8781397851398063046664) (lf 14430134467) (lf 14430134467)) (node (lf 16712130777) (lf 7969885253729721565240) (lf 16712130777) (lf 16712130777))) (node (node (lf 102815008792731) (lf 112161729380396) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 7896161328929044070458) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622493385) (lf 7010456379322219577356) (lf 123709622493385) (lf 123709622493385)) (lf 3244321)) (node (node (lf 123705863938193) (lf 125358956118106) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 8265096218100487585864) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 972858889278717972) (lf 15772459235) (lf 15772459235)) (lf 3375445))) (node (node (node (lf 79174032212100) (lf 15033171979) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 963886874261880872) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 5460866824533992112136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943847) (lf 7453313359374526644262) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715081) (lf 1035940071326973963) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 8043681236124437119030) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 7453313342881852227592) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 8781541999571487998020) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 9150639005135377612858) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 6789167508031340363788) (lf 121510733373595) (lf 121510733373595)) (lf 3457325)) (node (node (lf 11476983971) (lf 954848888546983964) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8634085142770878251080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369789637) (lf 828744801116946454) (lf 15369789637) (lf 15369789637)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 9150621000632472748108) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805726941383) (lf 747682205907861530) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 112711552868493) (lf 112159514787880) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365801) (lf 1053968763756265512) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989323) (lf 5682272789415183171592) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 7969822195638356869162) (lf 811059) (lf 811059))) (node (node (lf 1243008891726479364) (lf 1035953265466703883) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515577) (lf 8412697182392592056374) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 972852292208951304) (lf 118211661586583) (lf 118211661586583)) (lf 3326221)) (node (node (lf 2214846491) (lf 116561655005256) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 5682272796012252938260) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309887))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 9150639019429028773972) (lf 13490495625) (lf 13490495625)) (node (lf 1630363545429098538) (lf 6789149504627947126816) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 1026920779659116598) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 8265060173910305767468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632368042000) (lf 7231844327605877866504) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040055) (lf 7969885249331675054128) (lf 2040055) (lf 2040055))) (node (node (lf 118209782210711) (lf 12482723880) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814629402) (lf 7527172404258653405242) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 666609716033650700) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9150620994035402981440) (lf 15235375299) (lf 15235375299)) (node (lf 15101296856) (lf 6789149498030877360148) (lf 15101296856) (lf 15101296856)) (lf 3162443))) (node (node (node (lf 188423) (lf 12214951990) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 963875879145439272) (lf 11879686315) (lf 11879686315)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726061) (lf 6494019617145101828134) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 954873081494143048) (lf 2214731789) (lf 2214731789)) (node (lf 12349489300) (lf 7379535399074901999670) (lf 12349489300) (lf 12349489300)) (node (lf 8043744303020015894674) (lf 7305676339897124077576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941725) (lf 972878680488017976) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 125355869110316) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 8265105217603160948794) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9150593986187843240136) (lf 6125039685380314759180) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3211559)) (node (node (lf 1008894837821505680) (lf 126458870415456) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853765) (lf 9150539933640156676168) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 6789095455934860443670) (lf 15504007363) (lf 15504007363)) (lf 3539285))) (node (node (node (lf 109960827576452) (lf 15436144742) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 1053958868151468072) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 6272523563778688778248) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958119) (lf 8781478932684030279718) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 8781478916191355863048) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 972886377069412422) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 116560715481146) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7084410014100092207262) (lf 8043681241621995257920) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 120960977551514) (lf 765688907835981836) (lf 120960977551514) (lf 120960977551514)) (lf 3244337)) (node (node (lf 15235113123) (lf 8264916049926136627228) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 9150611991234194735176) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 7969876227838769135638) (lf 61029808136231) (lf 61029808136231)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p32558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6d406c506783de0832802d005047d3c760468f1c8e4f0194025807a81771c9c05d4fcd808e01947e6506580963ce27b1c04b1ec530262898c08a0c710e403d50618282007c7d2407f809a01fa399c8230e65417e21084b8a0bb1844110505b8f621c2237fc05d010e1bfc81e505982de077282bc82d101941563e585af0979414e1d390368437086c05d4fb384f63eca3e0c8450f814146046828701b1118e04784628e43017405d872110861c240398007108d413e15d80d8a09b03ec0ef4feb8b5e16823dac0bb1fd604da392c0bb0e421c9442188370e121ed4038800907ed119e0478466a09701a414480d8a093109c25b50458352020c822504785da1d92822c10505da3ff2821c03b01311ca605d872920831fe44128672a07b125402e83a7207940fe02e903d88420fe281dc0bb0e4a3ffc039472b8e5602ea81cc05d026d40de31d84509e4f16c479350359ffe1f3a819c72101753ee612a82aa908f3ee410c482d908e20b435050319f6201d27f8c0e5045609d43b24fe58de6071a7e4c5b109791d9602e8fe50ff21d9410b8013000e3f227f2c05d0e221cf47f8421b9fca086a3cec8230f393f4605d8fd1039540be12a82be9faf006405d8fd70df140b63fc8772a057068c813c5b1204d40a63e584bc8f5720dc3d547bb8f421eea391c7230175409e24c8f27817612f47938720a04b00f402e80e502e201c4811c72f023d408680081c49fc307bc7f0501f820e3ea60338fa8a03b017406e809500e2406e7ff8718a033041409a4239867208e280bc4c90b3615ca7d5c0691f55405604282388f1f211c3c7501380ba03940d081c5026a3fb43ab477190461dc2808c06500923e92807c7d50f421c7a806c7730ff21c727fcc08901ea099c7fc47038e061f727d5c2891f551fae42387eaa0171ca405d47d9908e1f62804c1d907313ebe1ce80f31f5d1cbe39788450e151c0607887009f77019c0de8fbaa00f08ec802c0bb1fae1db23b5c8430ed53d860258f60a00707ac2ff821c8ec320dc3b050018eae3ffe41b870c9ff701841158ffa9ffb017c05d8feb02751e36424878c9ff700f40374717908a1c5a3bdc77b05553dfe3508f7f0ffd3fe602880a29fd321143b64fe59fd21d823aec1d907391ce603087388e03022402380a28dff1eec05d87010e551bde3ae87650dee1bfc38487b91fc93fde39280ba9fcb3f940394ff5906e1ed27f9c7650ff21ee239cc1eb04311bf602f80e7045e02ec39087250dee1bf438487391fe301bc002813480ef012403b4fef809201e27f3cfe701753fb641b87389fd71ce47f4c8370e493f9e3938f5102691e0637f87809fcb00241fc4faf8112062c7d7473590861cd27f1c06f1f6302ec7d887089fc30a5403482fb043d3f7e41187469f8b3f143ae4fdd834e04d27edc8430eb91d0e42287428f63210c3d84fd981761d0c7ebc8450e453f560e28fd381763f467d8875282d3022c0b44fcf81820afa7e6c0f100ed3f2e08381408e771cec41187629f9304d40378fc78e6a3f1642187089f8707147e0c11f0eab1d547dfc8450e5d3dfe424882a9e233c447bf88149f6f02347db4fbd8dfe1d927ddc2fd02813ee63b280bb0dfe1ca27dbc291049d3ed621e807c82db022c0b64fb383d6085a0b6c10f02d91dee05d877b1f63210c3904faf809e028a7d6c069052a3eae0f7821e9f5306f40a0407d80ca01f27d3c069052a07bc1104fa581ee01da7d1c08b02d93e8633f86e690830f6c3c4c5930a011c16382878883f7153c36e41f983f207ec35747038e0621020bcc14d02f13e7e16282de9f3b1b1419886dc9f373d2401b4f99899a153c09685028f0b21243c24f97898a13a27cac5890dc120be41786a09f271afc3734f91822a1aba7c7c6bf0d061b9a3f4c69507291c1e38387e90ae13e362b9833f0f2b1fc43fe87949f171f5c7c4c8490fd13e1e36a87e9109220e27c2c0fb057d3e0e0ec85c49f0315cc35087ed1eff20f44174f7d869e0d44169824c9ef73ddc3574f79857a0ad406c4f77806200cc2f34f7583fe0a4c1264f738522092a7b8c28f04993dbe2c9866707c2121a7b6c4c309cd3dae00f803307d13da60f981f106a53d9e1a78353011a07c4148824c9ecb0da41a74f6380ca03e403b4f5d8b1a3d727b0c065088201f27afc58f1ebb07840ef81b707293c961db8f249eb7023c25483b708cd3d6630486ae855b09dc156835d0ef61e6642187989eaf031406a81de80f3019407b80789eab00240028001092e107c28883f7026e3d4e3db8f5190461cea7a7c40f1e9b182430986ae9e97032c06880369e9307cc0fa86ae8a4b1b34292806b0952103a7a3c06b095210327a2c6db0ad13d0e08684de9e83163c2464f3f8d461aa42934f3d892a12ea79dc0f7036a077a79cc0f71e6f019403b4f3581ee019421e80788feb210c3fa4f33820e04c20f3c58f092107860f380c103c13cc633586e09e5f1afc36e4f2d80ca03e403d4f2b80ca10fc03d4f29896e1ec4793c8430f953c9604784a908bd14ae29586a50a493c8e26b84d91e43082c10280369e3f165c3704f1d8526093a78dc1f70495200642388009e3319ac78bc58f0dc13c5622385749e27188c7844f118b961a82787c11702cd3c3626884d3006d3c2e161835706793c260fb828f044d3c1e2cd84c90ae108c610983210461) (ReplayFast.packedGroup 6 0x44ce10682c905bd44c6071804308e20262897c16502d2045c2bd512d8096110403d50598bca4162895c0330216043420a861f8c32187c35751298bce1aba893c6930dc144960448198a247165437051218d961b92181c2f90606447e1dd83b90d5d44763dd83f6a00b021413e83392009121e2c784869f8b3f1410c511ba0860fa288cc81d0fda15c288bc6830dc9445616383529dbb10dc03d4ed38936125c76e8ed30c1e444e218840ea22312643fe510f80560502886c067037a0362885c6c90dd1442601d842708e201c4883d01b012d4416215807122071c4c3ea84bca2031a5c37050ff8cba195287ec6890dc943ee23884b8a1f3196437050f7841a432632c90c8a1eb007c79b50f3803a3cda878c1bd05160e3417e837ea1df1964876c6790ca541a60339068a1d71dbc7f6901884d309a437050e984fe3fda873c56b02a9439619c81a902a1438e1b380d8a1c3198c78f48418a9a133442050df8b6e12da86ec3a107ed436e33d80d8a1b3142c0a150d78cc61b8286ac1070291434e3b390d18f4219ba867c4fd219b410c1f650cb861e0c1c35743ad875a1e92864c5d70ca9431e80081c6a117422c7d950c58bea1aba854d0a9023d430e01d806ea18311c404b50bf8db60cd285ec3ed0cce3d0285dc5b7038d42e6218840ca16f0ebc1f450b5806a0faa855c7fd0e561c243dd90aaa16717d410650b1885601d2857cf49041942b636d8564a15701cc00483f6a1531cd439650a78a2604ea852c7970d41428e2728120a1431fe43385091a1220dfa3b6c0e704e6021412b803b0ed9427e1ce837ea13b142c2fe8414a1370cdc0a850998b261b8284bcfff00e5425625683af081d424e2c886e0a0473fec01e9022a1230a64372508fa10a050283bc7fd20ed42361d083f8a1171d8c3c58328a1130ebc21883eca10f1f2c25b508582220b7a831c5fb07d9417e04a87190e62047a829c7050d4141261d783ec85570aac388418f831e1b82822c58f03c540fe81f86e0a0870ed41d986aea07f01441368485014d40e60d587fca06f1214370503386fe0a64812c6c90dc940760248f36a00710e4393431b8636050a7f9c04b1e6d0aae3c082aa8efb013c3be431b8da20c52189c3130d4e0c6a7f8cff307f1211e03088468437018410d4f4f80d63d3a7e4c0ef20bd1bfe24e86fe8def018c37b45258a4a149a11cc08504713d7e07490489ebb12647e44849810e40da422c08720a5210e1409044907b018c80148378206409241ac081203920ce2cb8f5e906316547ae482f80d6418a414c1a12071209e0d08ff0904b125c81f48238102410a039c05d00e501be02e806e80e30174038407580ba01d20a8c08302a1085e03082168133020404c409d8102027211dc0850475054e041815282ab020c0aa43f980c60fe204ac08101291136043844c87ef018c1fb43fd80c60ff21fdc06307f50876030821c8433018410c413b80be04ea09bc05f026d04e602f8138826b017c09a444b810e112a227c087089d025e04080968137020404d423f810a08fa228c08708a108f6042823c80ef019c03b481d907a20ba407c83d101d1da641e8768900720f44014019906e00623f2c8370fc91cc641b87308ffb210c81946f590861bd23dfc84310391e8e42187be8f2f1e8c3cb47798f461de23a8c7a30ea11fc63fe87f08fbb1ff43ee47c98ffa1f223a7c7fd0e9d0eb641483ac902f20a440b4811905220423e3c8290f8d1ef641487bc900b20a440246fb90921bea409c8491025202e424880a8f431e8441347fb8f421fea3eac7a10fa91ebe3d087ae8ff31fe441247f790461fda3f3c8230fcd1e2e411878a8eb3208c3ac46f9908a1be23d4c8450f511a8641a86a0905720cc35047a590621a8237dc82b0d410eb63d283ac80331bec00c46f98df2006237ac6f500314086072805d2041420e19c81a904fa0d6a840c05d033e039c115803d02e2408283fc2910cf20da41294fb380c23eca7eec10500be3f727ccc5951f3107ee36181fa9eeb02347ba4f71811a3dc27b9c08d1ee53cae02c8f2a88bf023c22f40ab811202aa053c089014d3c4e0348f12843f01a410f4461811e1182232c08f08c9089e0348226844701a4111422180d20882112c0690449094e046825284970234125424d811a0932127c08d049d3c6e0468f1a84a30234128440f80d6103a0a0c0670281051e03381468293019c0a440a581120292051c089014502a604480a8828b019c0a2414380ce050a03dc06500f53c3e0458f0e82cf022c0b34165811605920b5c08b02d510460358410882701ac209440d80d610327a3c3b71e8d3cb60258f2c9e6b013479a4f0980d23c223bec18b0ef93e960338fa4a0434084037507d836a3f2e0338fcaa0b3178c01b470d8e1a20dc3bf82ae8eef20a43bb4ffb81ce3fea3bec0f3011202940518f1903bd1dce03381b502811db611d876d0ee621143fc877d0e3a0aa404a838120b1418603381b520c13e960238fa4a0f719ac2435019835201841769018a0f317ec1f550778f9612ea3a3c0830e8d41d62de86e0882b01ac20a479b9fda1e6a3a3c1550e8e08fa839c6db0acd1dc633c86ea8e8f1dc43a3479f8ff21e7a674c22919d141c6173876499d308b4674506f8d4a1ba23e2c7a10f8941b638a874190861d02835c03307dd4176034905ca0d3)) (q (ReplayFast.packedGroup 6 0x16146d1489b8b1a152c48248878ff2402a440c333110a443c044808d011648ac6d888811c3231fc443889b1ac2489c91185931142227c0a680931aa5226e443801d07260e3c79c889b029a376c4504c7f811e023486480c9005a087c06380bd01120b74711923107260e3c0ef889b0b0a163c65a88f31c4e024c6ba8c7f045635b2713c08f011a222475188909c4702f48794e19805a095400e820c9bb7031c05e85870b0a489c0ef8d609b83022404592191aad35960bb8dda996b24442c28d64910308dc12a90f71101226e064802d043e02340458ddd1c32388c7138cb505da08ac44d4d75811202346ba81751b8123ce447814d11e548c66b08854a45f023c044848c9b63095400e802d0dc219841064da3811e022c2bf4d61811a368c6b0817302ea36c26b0cda30112023469881711ac1487e0a6921e9223244444b522b8112022c915922d8b2207640cb50f7811e0074046802d21ed48ae3778878a453111c2b85223811e022c2c39222a44f00ac00e81309d4708dc2238ea31bd60bb473249218cc2198c32c892111f6249c912c5cb046e111c3215223899e1602910c6df032d487e11b921d888e38a290dc4c91e29486690a82ed1b3e376c0bb8d46a21f031c88752178c0e1aba90ac0890116382c6d081771aa1484e332826ea423205c3c94e0d900a17aa6d1c089011a022c6a98e0d02ee368a907c5cb0bd924460a689109c5b08dc7165201811e022c876c4d50b0536d6047808d21d9359637789189aaf02240458d57240236d40ba8d649c231e3c3c34d579aae3842906c0890116383c6aa81771b49229619288a4a4170c94443520983d61bd2903c6ef1125235637788d4a40b023c04584d50b01406e01d80712036208a46dc8db0de62472901c6c30db9369e33c86989aaf369c0bb8d56a40305c40b98d369ad705d46b551ff9b9238d40ba8d8ca3fb0a3c0fb8220a3f73f1c09a51f9a3ee07bc314820ca3ef0a248f651f580a6029a8f9c1fd03fe1aba8f8c6af03fe0d4a8f7c08504e6402a8f6c1ef0441444e1d79112a3d717fc1fd51e9820a1ed28f3c46108ce47962c4917ea3c7021c24f87fca3c30a040d88ff6a3bf06f48eec3070281476e2d485a2a3b303d413080a6a3af06ec1a48164a3ab03ec8e9c1b701b1474676884271dbd37166e384271b89473e2568412a39b0a1c12f91cb83e2092a8d4c1b7235146f603391bc8fe713543f951c98b9617ba8e3c059219947168d180d901160d4a8e1c46d08d634e28dfd1bf066947062e485cd165d452e8a583f68e5f047c3978070a37f06dc0f2855303ba16442df51bd80d614aa8ddc4ad0dc946e60798d3e8c330eec3728619081d46be36191aea36f00ec2368096a36b10841fd51b38ada112a806c257201937fe21584271bfd403604a900d202946c63118226a35f154c29351ad9fbe1c6c04b51ab834e04140a851a985160dfa8d3c0e9092a1ed2851c0452145469631d8670a347023414880d8a34304040828d2a8f6b017c3da519f84ae46760f59014a337016401b5199856e19ac04f826ea32f146c8cac1b9021e05228bcc4a922f1464e0dd834905220dfa8c8c3491ee5463e362832f0db946362a5855107d109ae13580f5014d0d8e1b182cd0699462e2cb80a1033546262e485eca30f130c29884e8a30b202c3ff51838b1a1b828c0c58d0a0145fe26a857ca2fb04240b2517b899e14028bcc3b7081d45ce2f583f1900620521f3c3e700460fc28b8c05308fa0ec41f4516d8b0e133c281504f8fb220042f5869d09cd2496267850692471b44296491f8da20c5a48bc3dd121f13342824905899a140a47bc24506a523b62eb864e91af162c3f9c15f0af919062ed85d9006d0d06267857a85670acc827417b8c8205ec3f987970dca1bac35f8341124919060bd87ef102e1902457c6850d0622ba464c68501b122be2e081d783ae074406c417b82f6245c46488ae86831bc41a048af81020214370866522da22bc40d877904b5232604180870b0a1634487916712090d061a088d6912b09143284341810602141aa834106d223223e3c7c70fdd1fc615c869882f745c40bd892308eb19e4372417b91da1b8448f88190fe2020c0438475120a459c487858b0b1222540bd88f6923f1bbc49291730c62247a23ad1710b26165447b889502f61904372417b8106021c040881b10321d443e4817b0b7611d2476c087010245b4331881911ee1f2423a84b311da1bbc31a8924a2ef0a4c8bac1f1049945ce043808522d545c635f86ef124945be0e1817a8c83021c042866d0cf219028b6c087010a198432c891f124645ae2e58642a2d3199437046418c82248a8b3c4c50ae9459603087b91fea3ef47fb800f0431458e04480f301b145862c48580a2bf0ebc217840ca0af415c301515d80a602928adc7170f6545661fc905b00e5455e39a8714a2ab05dc04a515384ee0e1c1ad51518bba193a8a7c5910335453601f841d07f2452e82d8070a29316142c78167003e02928a3c047014945160dc810f02c9450e36486e6a283045489fc2c702c944f607c8f2aa27706e40a05021870e068c8105139835a0bb409a44c7845609ec0f5805d010a00f47fd81010e121c2c37a8fdb0ed63efc7d98739047e1aec17582ed0b9e0cfc0918791098e207289bc5fb07d60fbc21d85870a0544d626a85850af5) (ReplayFast.packedGroup 6 0x1ea438552518b9217aa926c2b9073921fe926887ea49f10842138ecaa49b227431a885700d601a4014801b10ca1084213863107da3a041168eca90ff18d4432806b00d20194014801b10da18ac318885710fe0fb443d83cb19e6341466582290bfe339434a8d0ea49721d4259866310d132560358c950842109c6e54c9580d6019464b841919294926014801b0bf20fb2923c7d50971490633486e0a47348e431a8864a473490444e8f2f065e01a403292472472334a923c06b00d2108491c8e8ca48b0ccc79748bf8d8a0cbc45f52418d7e18d49205243a202339a8a6c3a1229922de035806900ca107c2158ccc913b227445b524190ea48f4432923b0a7a21b244ec333113948fe35d8f7ea47b21d4432853710dd48ee0358067099a14a291cc62b246948de3d483cea46b215c91a885c8e77087439d813a916f22dc43a5235842621fa919c5950b2e0fa2918c25f057d23ae166831c916f1bcc431489d8c6a227435f88bf03f6215c42e862b00d601a443f88b304263a2a459c87f10ca0fd4437489d916e1afc014801b117e18ac31883ed00d601a40328ed51cf233e4767841d113a22cc10988eaa45f08ac42b48b78c6222da45fc06900ce22fa45bc6bf00d2019c45b88bf858a0c6245bc02900360fb403488b710ae21ec432886d045a0f2c74248b78052006c1f6806900ce01946568cd11a120b9c45988b7079622fa916c06900ce0db4189522b8e1e1edc21083f7001201c28a9c1a322a5489e37b8218a0db038c0d581750ada430483690d2a447162c0cd52198742106c1fb521585060862906c4b7212f425c3e74f81808e3e027dac04d1f69482e7a5840ea2e712b420751618c2e47b287bc3b108bd3f560d183851fa9434e081817502a5434636586e6a01b07e410f47498672095c3a48151000a004c80647498e923f7c816871b0472001c04a50bd8ada0552806c273201941ae02f81af20153f1626b8fa1877e1aba7c6c27b04393e06078807a854f018c2ff80870c7607ac15390d304310a9e1538775847643443ba42a7854e221e443866e9cdf15442df4e2b83b6170270cc4ab0c8e0efc2304deb8a9616fa0ebc1d71241377640b87ee9b6b01a4110802d01b1368e161814d1f0130662e585cd1831367e33f8d758d8e1b926b2c4cd1ac31b443574d4f809201f26a3c4d107d532d61e591c8924316442e0491d8d9624661b686e8922b13542bd8909a2f214b247fc6df032e065402780a691eb17242f584730f92201a478c6d10a4522d62e591730c7922862e587ff102618f2444c01f20d521c66648e73083a39d2435ce611cee18ec73f485b9b620b923c9cfc500e5157631d8e6e85cb218442f82e50f26216c6ba8855110222d46ba910f10e20534797808b011223fc049802b003a15642ae813111ea16f4435808f011200bc00e90bd091121c6444858510e122266d188708f270b946ba885f1112220445888991b82443c064808f01120234016808b11f6024c3c98237124e31fc489814d11fe089c2ee86870cad1e4e044808d0116354c0a68c7f12250b9642f82c311122204887808f0112023445088b111e2488c48988f911f6242c4938237088e37ac6be8e9b05ca024c19e88990f2616543708817124123e62c990d691e32224450890911e223e448e88b110be2204887808f0112198c24685890b2e244c44c814d122a242c49349158586023404582371c5638946ee85af05ca3e32488c6c71f4123e6047808b098213148b0891291e3443c440888910be22844788633003a00b410648f191f6242448e80c9005e007401688f107d2087c25983c71d0a37f41738ece91eb022c04488ff242a48341738d651b3d23ce35f88c3913e1b822aac555240522f645e8d4f08d6352245ec46d08de37f245cc6950dc922d606488a5805a087a450c01d005a18c4106489f8d221b9244bc6bf0dba18d42b048938ab23cba447c5532405222642d86ef21ee223c44488bd112631fc45c4893829a0224046808b1216230c11b8d530126370445a488fa21e220442d86ef112e43dc44f88930b1a223a44fd22321ee227c37085931141227e91186590cc6227a44bc85b0dde43dc45288971102443c6d18d611143242c44fc89f11ea244411b88a0913f023404588f3113e23e411b8e2491eb0324044802d0116024c10f88fe912f220444748918cda1baa447cd611b46223c44888f5112e242e32c8db491eb023c046823712292296440885b0dde43dc047808d114a16142c788f5046e242c448888f122b111c9058e9a921708dc046808b114223cc712889f864a227a450c08f011202340498d7d1aee111c19288a091eb216c37790f7114a163c2c286df11e923fe6aa8d4705ce354247ac8f51b6a244247ac8811b6a23e470c83251151229636f8881112623d42c4890b029a22946da8918914b02340458237114a389247ac881114a224c47a809311fe023c044802f003a02340458d771aaa08dc65a90c9122a0fbc1e68d86a1ef35d443c50f3879a3ce64158ea38fba139a718c7dd1055389e33086e09c4702240458595025a06626d9c597091936966d98da502e634d270cc08f0112022c6aa8e3108da38ca6e0c58f1ac122064408db110b53586331922e9aaf35846ab83391b81376e2ab85009b63022404682b92425220644088609aeb0224045922c98ff))) (q (q (ReplayFast.packedGroup 6 0x12c643f855e81a301ac03282a719ea03444278cc10962344c2d3806500d6019c65581a1020204dc7f68757019a02fc00d80ed038e05bc0bb8171190a32e405280a322923cc2258c06500d6019c65582a719ea03444278cc10342040409b8fed0eae344c076925d038e05bc0bb8c8500ca01ac05f801b014609542588c9d19bd12c6076806500d6019c65581a1020204dc7f687570e6e3fa40348ccd019a0094042827b03d61ed480a84b1066e071c0b28171197121460bb8850993b02fc00d8263014523ae04281eb0df1214606f8096909f01ac032806719560404427926b07020194035806719560e3c68081ad00d233341c98ce704ea0bb409d873d0f3e0d7a427c06500d6019c6558101109e169c2c88d131a2e23ac428924300ca01ac0338cab035e12640348ccd00b609d4077927f0e5523ae0358065193a34540338cab1a2e06bc68984990202213c0ec859100d2333405f854b11d632e40418cbf2202339c07788431ffa340417091be997f01940358069199a09d41418ce70d2a3462475c06500d6344c0b78069199a105c02d8183190a1b84040804101c6492468290c10d2e1c5467382750ff9213e034806b00ca33340338cab019a02fc01281dd1a2e0e4c1c781af19ce3404689827501de0bb424c88431ffa32e4427885111d6059264ec06b00ce14bc483c52b10dd23f647e8543120d0346032806b00ce32ac0688d150a1e345a64dc04102ea0482644c0290036163477a40d180ca01ac644850b19ea326c2c6806500d6344c20b86e10cc621a492a80d11a0a11ac6884c9b882e42b264bc04520d93226032806b191233d264ac5370a7621fc48d4c898a1601940358417247a41cc68a476d899a141a153c76d24fa01ac03282a719ea33cc20c8cf8854f49f43b68c95054e326c20b806b00ce1b6c6e5477d997e330c20c8cc0854f1db493e8c9d019a01ac033806500b6169c6e88ecb1dce0a9c6828cc11956325c37081af1a261df424c8c850102038c238869719ce09d483b42a79dce019c0328c89195206bc37082a71a1132261d0841909463b9c066806500b632546568cc3035e144c370877d19121a5c6758ef70f760ff42ff86911a453bde040827501c21caa777d1d7196d3b2e0df927d0eda3b9c76586e09dcf009400d858d0b2204c464a4cad80ce01946548c99883232b264ac065192a3262765c6df0b8137463b6927d00d601a40328dcd999a332c20c8cd08edb1db42138dcd00d63b5416e8dd09d4b431c0374dcb8ad24a242b3476d9b9a49f464d8c9d082e01ac7658dcb1dce4a2c72b85bd0dc201ac0348e810d2e3adc115806b00d23a0406780cd017e006c01386970cb2198c332869101a23adc12680a71dee3bbc7528d9303d618ec3b6528b80d63b2c36d8dcb037e4a2c285856509f61702945c025003621bc2a5892102613b9e0358ef10db6126407484170ace142c77392790b6221d2773c06b00d23a040338df9019a02fc0f281df071e060477352878b3e1fec39f4dcd8842107493e92871b994a2627986c90a594a1e210841d24fa0b747675037890640da942c5fb0419498627c8e2724c13c2e11b8f0aa4fb105c93e9256a5031cfc93fc7fb0b4549f620b8c9b09f2418a780c6ad0d4e14b2381c70309cd326e74682dd1935375e073822b04ea1ff43da8709000a01ba6e9c4172479326e0358c9b1bae374c2158dd09baf108c2108dd6993701ac0328c9b192d3a360358e8d19bb337421184211dbd337676b842b1da9327620b8c9d1baa337493f927d0842107421192811e023bea940d27f24fa3374940528383d6211a940c423083a108420b92571df549f664e8dd519ba49fc035927d08560b7476a527d80d6105c77f842724fa3bca39cc27b0e7149fe66e8dd5193a105c035806524fe3454689842524fa341293fc065082e49fc68f841924fa342a93fc065082e107c20d8d0924fb495c780c029003613fc77ac58f07d13a36035806519ea33ec20f8cf89a1f1d8410c4cdd9dea327420b80650052006c7808d2108323a3468642a7892e019493e8cdd04f61a4406886971a1e341c1538ce4a4fb033c01386650cb2093268dcd1b08de3222780cef500ca01ac68b4ef59dea1074213806b1e013bd677a8c9ca4f71bc443152799cae108472c4ef5882e00a400d8ef508423a3477e4ef580d600a400d8ef51d1b13f474652718cfe189a746c3ed07d2199c93848eb8da223aa6ecc2ed1dd122de03580691d1a22dc7454dd5a4ea21d264ecc9d00d63752451c22b1145327664e84211bb132760328c9c9937326c20f8c98a4ef1edc7fa8f511fee003409b52758b4e4972939c6a90d4614a2938c02500363c7c098526f8502411a936c593120949ae0669269817e0792933ced524cb107476750638052006c8314e158bf6099c1064d5b9ab638540ba8d689ab705dc0b88d5aa4c71cd409a4ee79dce210c71c52618dc2198c1f5525f88b2193a92ec87f24b71bbc44152598b2a04b428340d181a200a4925523b874e112a8f4c1a723d1323e364923a991b161c3704c7b98f2323c63b8173191931e663c8c7b02ea32c263cc17702e231e292bc6e124ab00a400d86630bf20faa925c6630cb2118291cc84b0f6945669278cf4913b005c003915890ff48e436d9239113a21fc2ad887510ca12cc925909910d1494e01f807107a2) (ReplayFast.packedGroup 6 0x226c436882710761f642168419092e1db428585a700ca34340d79287039910b602d852f104e20fc3de82a70236226c43680d1085a0f1c434858f0de2218c885838f0b81209e36a86b70de2442c42e836d10c5112602d80d10db611243b5476f81a2016c36d876a8edb1314273476ba4b621d238ec2e123251c0e26287028ba7137c357405b882e3754067805b0842108c20e8efb1912174c8808ec28ba701a49178e90899705dc0b88d5c898f374c20b80290036131c64783e880b7033c02d851100d6019c48344c7a4da21fc47e853d0a82246a02dc05b00ca033c20b8d1f083249d468588751912171202dc0651a3e033c02d84170832342c64485be80b7033403282a701a204040678d1f092e49a4034806519a6016c1c9838f19da340c13a80ef05da06b44258fe68893105c644925681a3033c153806700ca006c01380d1194e040467c8419092e33cc26581af0a26174c671844900823854640444980ca034420b82a700ce329c67c80cf083233cc2658513098e1cdc7df844920c601940338ca70202046c06680bf09c204840b781df0d2f226c43745d380ca019c6538069199209d40779238899703440328cfc898f034403280cf054e019c6538101039a33f2224c0d100ca33e40678497054e019c6538101197a212c0d080ed24ea11247f681370a2633f2224c06500ce329c0d080691992016c01287571fee071c140827b02de05c46788eef19b50bc643f856684d3322437040d1819e1084153841700d601a400d802701a23a349338e791ff63abc83185fb09f209a410640d185e203421d6c4790dc10bc615380cf0842019c6f981010e163efc01e8417089107360d781c18a2604da068c0cf083a108476740cf80d603440e080cf249e3b52067c417019e073417885bd24ad0bc60e0806b019e019c6f880691cea21fc92e891b05e20eb41aa82ed062622ea1d6c06b1d563b1c1c886f111a50bc6068806b0382497403488a31ce90736068806b19ba070606780d100d6070417881cd1d7e10ac75e41cd85e2073415383ad01a112c68b683e8875b0eb4080803d082e22dc7fd870b1f7e112683184e102450eb603580671c0a10ac70142f1882e0734175c0290036498483141cd819e0344153811b082e033405f806b039a1b6c1758f4503be159c2ca876c85d7034403582a7019e07342de86db0236105c175838f05e2442c2b242f1a0de141a175c0d100d6073436d82a9a4f6220a0e0c69703820e4c154926b0b7a4402154c41700d600a400d9079039b073421584291de1073677984271dfd07061c986e1019a02fc2cb9044819f0344153806b0382392c0e68e47019e099c05f801b0146029c2cb9100819f01ac01e8d6901ba0aa41758719012a095403580671bc601a472080cf017e0afc196838d10ba0bb472a42eb855201ac0338de3020200f420b8731024213848318e57084e3972154c06b1ad2019c6f1810100d2390401e80cf019a02fc012816f1ab6059419b82eb1caa06b414082ed22721cf43cf835b07020afc12a825f05523912175c025019a059419b80cf017e01ac1c691d71c8a40bc154c06900d639040f5827b01ba020420b805b0052006c80a876f205a006438e882308d20f1483c8e56839b0a9c03580670382378c08080691c82034406680251ff609d4384876b0e6a44e472a81cd02de0aa46b48d5b23ae05947228337233d0aa615380d1038201ac0e6816f00d239047fd87110f0209d411580e7017e006c7dc80a2839b01ac0338de3020201a48118e4083830a9c068806b00d2019c07281c105d60aa40d08de91bda49d47fd870f0eb20e2c0e642a981a20a9c072803d082e01ac034806705e23a2c7018ebd02023fec11587091d4a1cd42d38829192a0aa477f42f181a20a9c072803d082e01ac0348067084e49d40e387571ffe1cc41d68ffb1bd20bc474043ad80d6019c75b8ded05e3418c08084e102410bae178927501a2109c17581c1054e039401e8417075a04040d08fc1038d0eb603580670052006c6fc923322010bc617581c101a20a9c035806900ce3b547458e0302020bc41c0838d1bb2404a178c11b05e2105c06780bf057e199436d86e10b2216542b442f180d6105c06780bf0052006c77f869708520afc3708ef1231616541f442eb8382214a154c1a10202039401e87090e161c3c39a8fbf0eb220a409081c70a1613842d384b08383034415380e5017e01ac033801b02de05dc0b881c11c06366471e81a1014609547fc8025019a059419b806700d6380c0348e8b1d7a32147fd822b208e1c24774876b23ae467475341c1854e05dc0b780d101ca01ac05f806900ce016c00d8427109e0bac6f48d4b1bf20294051848308fa09548808e011bda321404384951ff608ac38487110ffa1e040e082a885d700940b780cd054e0344213884f02ce05dc0358417017e01a400d82eb116e35c474080a5090a32e437042eb83420a9c08080cd02de00940688427109e059c215817102ee039401e806b082e016c64e8d931b3632e48808d83190a3fec1158827208e1c2438582f105d6363c39a91d7105235ec04284c711d61ff426584490ba60eb265cc0290036162427c83e8993b02fc00d80a5014619ac06680251f2a059a642c06b004a09d4140827b1d6a475c74b484f82e205bc03580bf0036356c71c90370149)) (q (ReplayFast.packedGroup 6 0xda495152cd8b16389a965c66d0dc94b260f892a48deb1bd43d383d0a58f1b2494e52c5898a15ca961c195033203cc05352c1898a3c5295fc021006a0fa295ec53f0a82269295dc9e3135a14f44e352b780b62192763c2d30699308e6118ec7255a271a611cc2325764ada611cc23186e14ec5eb52bb8a6a15045f152b9811600b43e452b797f214cc62652b588c64ace25591e0a5634a9c1a781b703290d461a78351011a0b4a957c08b011a0d42956c5390a86268216ad29502b60b5240cc9a50a76272a16ad2951032055c0a142d385a60b5401b5125811644928d3c087234d065e0f28196a5470d441a7808d0d4e4a8a856cf5b08c642b42965155a2aa4a72955c369072d4aa64e88447135d4a9e0ca819901e60792952c28704994a8e1b48f7d06a20a4c37352a18d6a1adc58a4819859a0dd4365881906394a7e166906306ea1b2c1a68d8f0d5d4a761b486e88bb70b4c2ed86aea53707541cc529982963c5294bc4ad08194a561668375069d4a4e166837506994a461d88464a51f013c051528d94c24a2e3798a96a513316c93fc6f3176149f62f086ae9037013c07a80a29033214c1a647c986a60d3c148824c82fb206c40c87510f9205f293dc6f3147d11de36686ae82fb024c23b817d0786046c28352758b0e133c02c80550a0d49c68c48c308fe319943f8526b8de630da751c3cb196a3a8c40352618b224982934c4c524cf130c622526182ce0d4a92ecc690de62ef25d9c6ef0de22eca92dc3cd1f15495e02c83eca4ab13149215249829608cc1a9504f879a413a921c3cd23b7476c3ed84e6a47b031406b82bea47303cc05152338b1e16fa917c1410a5948ae119916aa44f130c37d44ed89da201a90ac3cd0bd5483635d86faa3d70fcc30045798af21aba8f0c6bf0dc9476e40291c8a3ab01440554fa1877a3e828e8c5350a7e311a8dfc09304b541ce02880a494271bbc3788a1289db1f742764efda0e61bbc77e51b1947e1bcc50b519f97221bcc60b519d8b0a1b828c5c4dd02c615f247ac4b311e945563538f64a2930dd48a3c6cb0dd144ee634853118a144de1e68f6ca2570edc2548460a24313142618c42989714d462550c78182431a478c8f10a55442636486ae9273070c49c50c782ce03140198466a1831e541a150bd9dea3c6a856c0d5028141ce5e086f318dd41c640b916aa0df135c01b506d877e119a831c37521a141161598698a06f154c3618522a0471f7440350158d8e189a809c6a90d46148a7e2cfc508cd3d0e7a186aea00b00dc16a8fd789b21aba7e4c6bf222d3dd62e58f7519693e2e26291671f16139a7e0d1d119f53e3625586989eeb0fc43214f718b9a42927aec81d102a190a7a2c1b301b13c6e61b86f1172d3bf63788bb68f2f1e5c1a14ef78c860fc42f64ef58de61bbc5cf4eef8a7a14c45be4ee983ee0a3c1294ee78de62632765c6bf0dd13b1e29e853f0a622fa275ac53d0a622682755c5391375078e0d981e29d4f06cc0ef4ea581d248323a4c2770e91186628c86189d2f016489b4e8d83524012644c0e91911395e074922a9cab03dc3934e47845a41c247ac3c911e9391607782ae9c7b01848f04e3981ca071a70bc49923b53856256912a9c0b126c7e446ff81d21bfa64dc103193538060d590bc9be312948f54ded81c643026f4c28b23a9376e02091549bb3038c884423984fa08e26eac0ed1eb921262508848908b1274422483d84fe20f241ac03b1069374e2c68dda9237016448d48b7892a22da175c0f505d5214602088509ba306d40a14dcb852e46c23f9c58b0fe5366e087913a904703744114d93858e0d32476c65b11d9112630584489b1f19247ba4d83851e3c6a6bdc46308c2133c1d885069ae317fc6614d6b8aae16fa6b4c5570b8935760ec89209a9707bc10f4d23859a0c52690c5590db923c6478907c9a3315342804d1186da4342680c28904491c9639280030022452a67ac1ef044533c6356831899bf1c240384cdd9f8e01c2666c2c7069d330e44e9226998307ac7c64cbf8d9213542914cb9879a4722265c4cb1ad6385a656c58d0a05327607d85c2992b0d4c12f8f66991f30f41e68c1e991310ac2db84bc990b03c48a34c7980923cca48dc25f120f17ec47ec1f1041923ae267857c91a71abc82188bb8bc200da45bc3a308d6112a451c60f22e5214e0fb8f70909f03dc896484ba2420dfa413c65d0bc6115c32747bd81f607740f282bf0edf16448b44703807a039c03744c7898e2e5c29a8bb8898f14c429c8b9e88931a8c35481f905120882175c26100a6028a153c083020a069c7eb426981f244b2068c72700fa0314011840c819f17fc90a405b80ce034402d80cf054e09a421184211c1109a603380650236105c657841b1952495413484c681a3016c067841705d6019c656841d084237f202dc0cf0892034420e84210ede3bf40d7805a8d2f164c283405b8b4e0a9c06880cf083a016c29781010236128c28981cd10de1a5c39f855310da1fec441859f0e06209a216c4191a410bc60c180a481a3112402d80d1054e105c21682f11e8a046c06680bf00ca009400d84cd0a0e16542c9858703be214c0b380a518f110b602d80d1085a1b6c441442d8892016c06782a70236105c03580690da610b445985650b1a141c35286a924e110b6224805b0a5e0a9c08080cf0236) (q (ReplayFast.packedGroup 6 0x22c0478580a6a704f418c5351859e4c523a4c0e10e914d3e35586a3062d4d3631086aea29f07648a7534b83663e8a96dc6d125b54c76105931ca6930c944b2533d8cfa4cf434c4259846e0962469c4cd11a54d1e231923d263d4d161ec84d10a0d4d0e33b86509faf1b347eb4197817a031c0cb532d811e4cb29a0c2cf1ac14bfe05e80c9057d05760ae92fea67f0a1c1274d6189aa358299ec287051a194299dc28704954ce6026807ca66f06e40a14fcf81a63f3a6f6c0431bd94cd60f88250a6670b1c16f53318cc2175c34a8650a65f06ec7d14e8f9d1e34741158ec0a65b0ec401b508194f6084c6194e5b826e00343fe4e3b820204da6e7ce5b1d0e342c75d8dcf210238ea995c29104a54ca631d823a877b0ef422f532786320c540de8142a5c33af498a92e09d6333ec758822b1cf54c9614a8220a647144c8f44313858a0c4a75ec2c51ac10c6e11b825a86270c6c1894ceb99d63ae420e8ebca4cf3dd49338c2ea64305642be531f9f1a118a98ecf21261a049c16f531b807a01c2956c3af261920669568818a6330c6498bc1130d5d4c563688fd6a627049c01b530d85920b2c01b42cf859e4c32988c2f90d5d4c3e28e85170d5d4c0e26a9302a61b0b4401b530b852e0882975c99f0a7e26926ebc0611bad4b96975899a9b671b4426c82d10d5d02860508db29d6b3ad4972472580c61c92984c99b260f25dc190895292470c8c193893c827f04fc49153058216043435753038b1615ea980c1110a513a360f58e8ca5ff13742be52f98cf2194297bc6e30d5d438e1b290e2a5d7263429a898ea5d326f429a89c8a5cf006c014806500d60fbc22152e389b611826fec9c50a6a27426fccdf9138d26ee2a089ba92b7256429a895a9bf326b429989d2995337f465484211bf14b560af85808f8f1f1c78a52c1875e104295cc5cb0c794a7e1b4834c9507130c54152998d923df2924c83b0da948ae26284c3174140861e69020a44f16447374b9b97361db28f8c4c323b50976924825ca2cf0de40ab834ea0430f2c5e84f8f86ee1a143734f7d8b2222bc3724f75898a13246144f1b9bba3c5277ac53913993a8e29c8c24996b3de41ce42d5858e0b525cec6cd0d5e22ee2ef88ba902f133448285070a9a14f602c83eb08e700d410642d58a7a11cc09682df102e0b5419a48d38d9a234a561c7d50eb523d629c853f1585205e971836903e20d3216ac2d5099a4a7a401d2270ffd131e1e684ed197111ce23988f50dde11cc975853d13d111ce26392c7102e200c26387f308e62e725dbd00f096d2e76163853d1dfa1bc42e590e117564ba426283cd0bd61ffc7c492991ecd205e26386c9253a11cc29e8f1a9007131c3f984730d9214f461b8c5b10064a7429e8c6f0b9633340a586e721c219b491592e890070da4239853d18de30dc26387f318b643849748447102e052c8b387ed100632e240bc2c71ecd11ce2638b9d0d924a7437784728b574b043ff45718de62ac2239c2c70fe614f477e86f3251243842628b91102e111c1e685ab0b6a11cc2b84b9d898e1b2429e929d1de9131e97384c6971708ac81044c78a7a0b1c5c58b9d21c23c6c26386f113c5131e5db8ba3098e4b52620c5351395303e400920e973b2e2c163853d1dea1bbc37990e117622ea45e08b91098e205a5c5c2c702be3d9a3e3d2f3239114f629e92a306d2022c0ab8f931f1e21fc3428f792536036229ec53d0f8e23d697589dc8f8f14f497586f313291a761e687c68a7b23d47cc87f321c214f44f082c70c6a27544df89b3134a111c65a8f750d3a1ffa47ac2c711ea04b416f90e125d61afc31a8b8a91eb14f44f0853d058e438447a89bf25f22e7426288170c6a1f1c8ed4b9d9882303c5c6c4c3248523d616392b921c214f40af858b0c6a3df41a987c90d7e046c8f984c1137e4b5c27592430f8f0f2c5e444738f8e11ca29ec8f50a7a4bac35f8635058e04b416f8b8b8db64bda47ac53d0b2a435a383c7070ffd14f65c688f521c21bcc4cc86f30c6a14f44c884c517152e3687086bf0fe6057c47a86f3058e47c426086351d6a26645c5c6f31d46490c5bc48f58de643845c58b9d171a2e5422386350c5623d25c6d0e10de615ac31a8b8ca5fb0f0c8ed522b888e48aa97dc0bb0fee167a97cc63525ad4b565d58817171d4a9e02a90669efb065495380d3036e3df2958c5cb0c7d47c68f887c8a4931de4404453d8a7a2622301c2130c05100e201852aa457459c6ee863c9f17407422144eb89d62e6e81191c8971b0b1c7c58b8b17362e327c5cf8b058e0f24259899102be162c3f987c92562008401a812d07d24b542b08efa9f170b1c5bd8b7f1737161c096815f25611a76924869c902f111c1e6876d1f161f6c0a5881724560d4a47acb7b11ea2e6a97bc595025a142402c92f5a0860faa751c53d1d454bce7c487fea5e3447c20a469d9f12204c34e52ef879a1db481185f0a5db046c29784e8a5d74bac973c36925cd4bae31882c71c4e3d9c0c39149066a0b7a974d19f0de22e3a77cc3c71df63be42368d96a5cf4b8c0f88d92a5cb4b544cf52d7a5ae2692971c3691b264b7c12652e189ae3c8296fc2930dd54b7626b9108a5b7135c35752d99f7e1eca96bc53313954b5629b89baa5833e2496052d3a586014c0cc469d888e3c5434e92d18c7a4b3e33691e0a547) (ReplayFast.packedGroup 6 0x7ac3fc82551a6219bc8c88f730c720d143e4545d8cde11a431c84608f27000c0078792a8b710cc03d5047a08e34a2a2bc01104f203bc24b80630e561f54a2b84bca8b347f469854578b5e350a7f8cff11a5a1dcca2ac10f277f34ac830c1ab1a853fc60cf8d9b1a5520f67968417227a34e421c8d3b277e17fc1d08ff1010a0a0c2ff883d094a0b848308d2d227a34e41d080611e5a105c69f83f901da3fd47fb9453834a350a410c28509361034207850b0a3617f46a18d41036219cc70b87f710414bae2ff83a1094a0ff290bc60d242d4af621888a291ff198c47f52bb91921a6277dd2bb1a16108477d52bb8832107468f4543a5764bac95e8543137d514649989350a7e24eaa27cf9f289b0154098544ba7de51264f194478de6266a9f7c6ef27dd36965d9925c8ae315c456b4d559aaa3692a22c92d0de224eaa21c5190a2a1abaa20c5c90c09071607281c492b325644b0543f8a421abaa1ec6d10a4d4c862c59320a73f24d4377893aa12f03a484b939ea1f7125c87d5371895a4dc43118035082950ee3138636991f323c63854398342144409c5437892e16dc20f84bca86b008c2075433879a130c27554318dde2a42a17c05907dd406e06e901aa85b0e8ca16542ba85612e2a16c46b273e18eca15c7cd0f821132a14c2e110794e7e235939ea20b03a4882542797061bc45ff5425a01e12e2a11c27f234950860b08ccca83f1ed4245941d802a0fda9abc35303760d326d6c96512de070c4954d7d929625040e1892891b304540b248d589ca106c4cf48ab838605e223bc4cd08ed222e44588aa91a3130c29a84e8919f199c9ab48c58de22352445c88b11b2234446788c51aa708dc0478089011a022c0498d7d1aa6111c0a688ca8997132c6d653578b260f849ab541b8aae32b2909c089011a484a6d5c0890116064c06380bd03ca16448924d5f82ea357a6adcd5b1b55335e06480c705ca0dfa663ccc70c76335aa0cc173038d4456046808b2229505e8bc848ca4fb1b1c93e4ec789b615ea1a8c35104863b1a1a8c03702c60d42a0ac08d011e4322a09d33300aa0922a08c6f31655503e2d881a503955036377894aa81704040d78136a8131bc44c7505ba0b6093a2f5cf7f0bd51e9e3d887a69e53125c794824ea80f06b471d540581d2452aa01c53f13bd50063798c6ca7ff2cac9fec6f315e14e1e022938684930914124820c8c071aec30153fb836645529fcc3691d954fde31393f7060a1aba9fbc29520194fd61b48394a7e747cc12650b5804242d29f8c04f01554fbe3788992a7db03dc0ef5351a6a200da9f5c4d507794fa610982c305e54f9e1f7855707d532860d3819f194107262d881c8a7cb0174073827301754f8e2c2859102cd4f6e36f826e8e0f13142e583cd0bd6111c3834501913616342a580570a0148a626492288af315e41a953438bba4d0a6aad3db1aaa05d470753e1821204342be53df8b2a141a68cc4cd1a314f7633b9150a7b705dc6aa4d5182ee05c46a84d71894a35c29bac0dd00e5384e14982529b771aec10993749acf164c2844d599ab205d40b88d669ab335640bb8e129b5736ac69d4da19b4234ba6d7c02300f536b66a08dad02e636ea6d5cdb902e636aa6d0cda102e636ba6aacd6302e235529ecc63b11dd229645280d8a7af0b741ce53d5805e0faa9e9c105026d4f460828152a79f47cc12553cd83ee41729e5c3b507d54f268f98f72a78f09dc7e853c58c161aba9e1c03b00e14f0635b86b515e94ef600f93bc867f0b0c19f53bf893612946cc53bd80660faa9ddc273055d1ebe3d7871ea17703b485d53b983ee0a3c10f53b781a6050299bc10f266d4ed607b81e4a76712a41db8414a763419c9d7c2c5065a015416f53ad8022005c42350df883e437a9c1c65b27054eae253867485eb017c03082f4a75316142be53a7820e05129d2c29704494e8e0de8146a1c7438c6c9905107294e862c3917ea73f125425c4d6b8b1a35aa9cec6a90af925664ae853f12b1256e4ad89608cf719ec32850cf80ae433a22ec45d0af54e6e26c8528a7330cb47cf516f8b9620142f6474d858645bc1ab874d0f1a0cfa3cac059265915ce3ca8572848f091c12082d4a72f06cc0b2539581de12e281dc05d20754e4e0fc8222a723185c889538fa6663dca9c6c1af0a1e38ea9c5c4a324314e2624b8511243138e639b8fbf0245093e24e83a707ed07fe127824b03fe193a2d6c5ad034a38e2853c1af214d4e1e1d0841b270b13941e753838bae1942475c58711d54e060738072a6ff1c3c03848d78d4a235a9bec64b08c1405e0a69016a6f713542965379a30a18129bbc51310514dd6161835705e54dce4009188912b197c44a53718c464c2a72bc4971cad391613c8e44a68719649a152d58b164b526edc0df1bb54dbe2c2917e82bb162c0ae517b8b0e45ea93bc1071ba137ae2c68dea9fcf017c7f34ed3892a3b4a245c05f24ed122624586df0911452e213803f00e11d8e3b1870f00de001c10c48299cae10847a88829002a00148a551e9810647a29b6c04b1f354dae84982d485630adc15880d8a6d316142e04f6b80ae3dac09853678d7e1b9414c8ecaa6cb012403d536380ae0fa29b0c2cb05bd4d7e0ed935a91931a0c464535d8dd24d6e1b8836f01b14d660ed8398832f022c0448196a6af0224047848ea6ab))))) (q (q (q (ReplayFast.packedGroup 6 0x2400281350e7e3fb48fb87bb0bfa209469d86231a8a486624d82851fed47a669b81b11a8538f60428fc7045a0b8c7d987611c7a350a8d0c22b27013f4e69d84170882350490c8dd49b5f105c6ea8d429a97142c2b5859e9087039403843fb894a018c13f808507f606c40d28d371a5a208414580b30f790fee252827f010a210c1fd85ff23ee34ba1fdc08504fe129442180631f8e402c7de872b0f76108405994b107f634a428591f71a5e50a40a3484380c63f1c8058fbd0e561eec21080b30bfa2094a5883fb002e34a4285814705c20874a518d2e90430e047e383911a5a06947e9940e891709fc99441c189160fda059c1c118ee02cc20b94c0838302cc20b8d3f1f8e070469d8d4b1a5e035421584271a8234e4889915f0bfa183c285851b1a86351469494bf050620848f48d37037634aa059cd3f291e02ca414d14b1a7102ce69f819d108634b40598d37037a06ec69491a11a8620a46a0850f026e1cfc66ec7d51ba920a666e8828816734fc7e38daf19ba31dc05988431a5a352c6978061033a0a048138d42816734fc7e381c11a76352c69780d5010e020c0598d3d1a560edc0dc81bb1a5234dc6a188210a16143c20684371a81337669f8fc71a9634bc93680830006003469581b9037634a469b8cdd227149b66a58d2f24da3514a5b8275293552ee3ea84b6a96f49b46a28d3f1f8e36bc6a58d2f033a1c84115949aa4db34fc7e381c11a76352c6978061033a03541418ff71ffe452c0388d39007200141d784310bf6103484483eb0a1649b43da851b1a51210e69f8fc71a9634bc0ce81b5036606dc4218d28a8ef34cc823c6951a893f1e07480ed296d36be2fe81c11a763f1c63b8439038234ec06a80c11b5e103a7e3d0471a9634bc1408215042234dc7e39476a08f17f40e08d3b01aa411ca1cd1131a71411e69f8d4b1a5e01840ce803f2296411c38482130e6a1ff4041800d1a5604d40dc8d28838334fc6a58d2f00c206740e08d29037a06e40da8d371a56350c6968281010603b4a1c8c770842409aa1cd439298152b620c90dca87334fc0e08d29037234ac041819d1a9634bc03081b51a5a03b40de8d370502350c20b90268383515c0e048439a6e34ac8d0828105da52b2414d43918ed070669f88431a5a125c076882918ee07046a09439818244b2421cd3f092e352c6979065036606dc63b8d2b1a8634dc07485131085070669f84971a9634bc28881c11a5a41940d981b718ee34ac69b80e91085070669f80ed03821cfc3ea94368383352c6979439038252eaa5fc4a3297e34eaa60c0c10e4d52fe253849f1a8a34f41db88a29f8f3f1c03a50479a9634bc030819d1fc6020c69581b90376411aa5ed1f304a5411e8238d36a9770bb469b50e784a6119c19b90e6a97303ac07394b79a5a419463b41c1833a06f40dd8d29234207046a15477837a06eca3b8d28a96b185c1104d4b9a9603047f94d4b81a647b463b805d033a17f430886171a8a34ec2528d4b1a5206f40dc81b51a6e34ac6968285010603943944d4b8c2e31dc6a58d431a76144c0ce82e102723d4472b8d3ea967163428354b18a260fea6a5c0d31a9552be2108d3ea95b020c7f354ab802234c41fe85fd23f952a6170821ea94f12b420a54a58faa1cfaa51c2ff1f3d41a607d9068a81f03a4a0754a1892a0e8c2265467a0ca34b40768441087e350469c94372433125c3e78ff528ce4862a4fc0210441527689e8d3907420b84a2f90651a5a068420c83f90f6e3d44a2b8138a9371a5469954998bfa0a3c69882891a660a5c6a2805f04e25262204cd45093603bc2fe827101ae142c20284091a52017c0d688211a5e0a3c6989499a08247ba410c1ad00be0bb439d8ff71ffa1d84009821c8e770034007873a881310244105497870e1ff43a9900b0f3e0b8417f9153210634a419b8d2b1fce071407f9480a92b06840d194939a520c2c69b531782224c5aa48cd3f291f12646a1548d828234a2a45c50b0a260522a44c29500620454a4486af262a1b34113548980620a5430d82209e131cd478482e1061604e46944f098c223c22a43c49b1a7d521631c82529cb71f3c3e58fed1cb5520e03280f901b152060b78164a8ff0e140d1808504fa02ec7ea879d02de420c1ad8d2b066e0592a3ec08504fa3fda8cdd043233551ee034806f007207bc01f8037208634e2a3cc383035a34d417f8d289e4f5194a3c8f271a6551e66a1913d238603b424a85b1096e1f3c7fa824f0a1a09a46a04f27892a03b40318087279a350c0d28f26a79b09c4139827504f234c469793cd1a89519620c8d39009a51922cec59d097905260a48d28a8af144c6a14079803e01e29ddc0e900e5207e210841f083231dc6a08f351a711efe14984ab0c96118423180350aee45a41264783a8d234bc0f780ef0f7e1f2c3d08783103e3fd43fc84a500c6108425e859d0bfa47f48f68d31052a47bc69b81ad1a524eec11182ff1a694eee11783832775167621084a5104a0feca2b859d1a851dd613f8774a8ef3f746955475874e0e8c69d8d3928e710cc03f5283810a4a0aa38c2e128df34c4a36d1931a5551ae69f94698bfe1294077946318ee3d848328d411a5a50dc20f87cf1fea0feca33c50d1a85519620b807ca8c703bc141822b28c310846b8545f892e34fa423c27500c2211c805877b03d2) (ReplayFast.packedGroup 6 0x31dc6968d3f045a067c69a80bb20161bfc8788fdf0ff234f419b81550ad619d431c846685df00cc087811102260ba401580250166036415b8d2f242e0eac06d82e31a6e01846958083015a1b8c3578d43035602ec3fb82ef1a7a191c3cf42ef835615b42d085af1a7d0ba61718d37056e34bc030810f1a5604440568493278a0ba417783ad1a7611446a284ab1a7e350c69e81ab269a478c82a44519a6251ac699883d18ee08b469a835321e10eb617782b71a5e4f141748d3103d6124c06282e31a6e01840878d2b010602b407f84a9095a350c69e8d45035615b431d872b0e8e1f1419b884928ea31dc116822b1a6a43c469942ef856e34bc9e282e91a62043c6958113075a34ec25484ad1a86160c69e8d45035615b431d82ef15190eb669f82b71a5e4f141748d31092601840878d2b010602b41d68d450956350c69e81ab0ada02ec3fb8fea875b124c0878d2b015a17fc830928285d3043c695906105d10c4617e8ff085d3124c15b8d2f00c2043c6958083015a007c05d900b1fee1cac7ef87f91fea1f141748d4508a212a469d8d3f0bfe0c441d08d39075a186e31c866e875b03fc019803104a6093419b81550ad6119433583ac8623124c06283f9104a0c42228c10f1a56020c0568493056e34bc03080bb1fbe1cac3e282e901fe00c469e82ef04a60cdc7008d42862331dc20b807a85df34f42498083015a018439587c50c7223b4177856d1a850bbe2498033003e114422783a7074611a469d8d3908620faa174c49301fe00c425684ab1a76350c69e856d1c020e9c98a42e3856e34bc030810f1a56020c08880ad01fe00c41aa81a905c64f141778fdf0622124c25684ab0e5634ec6a18d3d0f8a15b470083a706720ba4228431185c6044c088921705c64f140878d2b010602b40d482b71a5e0184019811102260eac39587c505de3f7c1aa80ff0062350c30d8d3d0ada380419c8d310622192431c86af08a20e9c69d8521294d186e695861b0f3f119c23085890af9186e03086390c963a3469843ab9a86128c24f8d3b1a7a0ea6a5391e7287d0bbe9e2810f1a5606a415b8d2f00c2020c056949101750b8e9e282e285d318e41888d3085c735140878d2b03520adc6978061010602b430d9487201602ec7fb8fbd0fee3fd43cf850b0f7a34ec2ff92eb1be20ff469c8417002e0eac1d4821d05c60bbc17493391a6a1bec63b883908461b546a086db13d91ef6285810f1a5606a428d8d431a82385c69f479f821e34ac04180ad03520adc6978061290e1cac3e2900b0ff23ef40198d430f3e17fc69d93b3082234f42188d3f0ada22dc69c479f86aa0adc6978111021e02b401880b3275618e41888d3119820b840a3461b8166186c36686cf028d186e1aa86ec86230d3c12942b7821e34ac0418113022202b4059946505c20c4418582ff0d5e34dc69a81a926ee34ec03182b70c3617746a292971dd2129469893c520161e7c841838107060e1469987bd1a594f167e38d3ea6ef5194088811306221abc018861d0441189630e86250d5d4c562288dcb866e52123a5c0b3028e1b349e240ad815a1d2c6a242b780620882056c2b704e200c410f827f1a6209e469982851a6e372c69d82b7017202b41388031061634a411085fd262a31dca4e8d3ea62b453448d8d389b974ddc15b94891a7a372c6a28285262a34da6e5c0330062372c311864705a2530298ac271056e00c410f8d3f291234f4254937704fe34c432682b7017202d405680ff00660b84168830b061a4c543578d29081a137409a84171e4a1cfc2349246a9134ddc15b827100621114a5882d1298634dc18594b72912351413f8d311ee6197c8a88220a91300cc31194a709b2522408c54c385a24ddc15b8033050a09f46a28d310c461924a60d315294d52dea5882b705f64ccaa58c2b704e25196018821ea6ef0adc1388031043e0adc3a58d4504fe34c4774828506ea34da9a6c42128ca31da94bc2d1021e0c2c1a7474b856e09c4018905c8c37186c9a642b784e200940158031016634bc13a827b1a6634c4a5b82b70566093215bcd431a5e09ec69882831a8a192c69e8639050234dc15b83491a560cdc13a8d33016600ac13894b7290631dc0128de91a5a34fc05c80b501fe00cc2d8856d1c021d143a58fff0f8a1fec228859f00120e9c2858d3b252e105c42142b79a5e09d469980b3005609c4a5b948318ee0a0469b80251bd234b406c8d3f04f634c41418d45017202b4019803104a63dcc32482b706fe0b4498a94b10d0e350c08994a71a524ddc69d54b79a5e0a0c6a2827b1a6209d4699827100621a2412f824ca9631b8c32486aea9471b94351864e8b4b1fdc2d2549ba3c20cd28f3c4ab0c8e479aa2cc1b11fe20bf469b5443a2f231dc2188d39285300fca07c5a9093244129c0c0b302853ec602e84991f8e3ec29b8d02526e13ec67d8914aa6e300d420a93b3294e104469e8d451a86124c9b85027834a409a9b8c435087210c46a08c771a72470c2d483a31ebe1f343e0844d03e218ec6985329835a3ffc02f8fc728fa34c4384800d0ffa0a04697861123f904e60d6805f1f8e49b499487091ffe1ec439a8139026a142c0068015243235149b88d3b092e2094a3e85fd28b14ca67e3914b1a72410c0388417084210ac69d8d410892185ca218410a4db06b402f8fc70006)) (q (ReplayFast.packedGroup 6 0xbb409d8d36855f009469d82af1a8a17fc0898d29035e144c05680ff278a1cec7fe413b827634cc15781131a520b841738d35071a526a157c13b1a660a3415780af1a5600cc0188085010e34c415b8d3c855f4f14157413b822634a40d780251a76144c05680ff297204ec63b90651a5a0ea46a287b5006202140438d311a7a0ba41d6c64b1c250ea6012946b1a750ba60578d2b004a34ec0898d2901fe0cdc1a48d3705da429c3cd9152827752e40898d29035e009469d8513015e34ac0568033006208ac09d85ff1a8a0abc04280871a6234f414982b78956192c129816308cd0abe0898d29015a06bc0128d3b0a2603fc3da413ba2ca4eb41fe40af822634a404180251a7602b49e28d3f092e4c8c6a14025822634a417181131a5202bc1d48d2f05ce34d41768d3705d231dc15b813b0bfa0b8402f80ad0066007c012802b01660eb41578d33071a34fc1bf8fc70d8e0b4c304860f0d5e351408b8d2b01061ca2157c1131a520ba463b82b7027617f405680ff006652e411582af095a1d8c7a881370a16103420b87930e410abe05694b9056e04ec2fe82e918ee08ac9418d31022634a405782ed1a6e0b846a28847055e020c1c0946c855f52e442382af001e343c3bf43ad85160a446998d31297208ac94143a98c2e04ea174c439003e01f215bc13b1a7e126c3078d44827734fc6a18fc7006604ec20781131a5206bc24c82b7087231da15bc0330276103c20b84150a16044c69480ad01fe04dc3da8f5100064dfa09dc1131a5202b407f84930952350c69e8d3f035e021c7e387b51a7e3f1c0898d2900be124c6a181af015a12a469e80870ffa1c24019850b0a1e10446a0842f086e34e48a58c76815f02bc6a181131a52124c0d78d3f1f8e03fc05684a91a7a021c7f340af9a7e350c7e38033015e103c2fe840d09b2142c0898d29015a03fc0d784991ffa020c39d8d2b1a5e045431240af85d23d4438783ad18ee02bc697813b1a6634fca5c914b272234e209dc03102760a2415b40af875a31dc1748f510e1e1cf47de8417015a0eac1d48d33015e04ea1d6c2e90e7e1f548328d2d1b5e34fa1d4c431105234fa039c3a900e50eae11591a10753001c10b42e98752044c69480ff026904ee0898d2900be02b407f803305d20a2414582871a5e34dc69881ad010a04ec9e28ff685d3044c69480ad01fe00cc012802b01660364a4180db01f631dc69681a1026a3f9c7a8808300061c3c6958071022a045c17443a982260bbe69482e3835e350a15bd4871a8a188c110423f851200c4a54413b9fda1d8409d909d1981044e05680ff0066043c08881131a56020c15b945505c63514146829905260a5c6998d371a6234bca5c833900c20bbc11f8d3b1a860ea469e8e01093e3f6211fc2b705c6351414b8d2f052634c4056828d1a6601840878d2b053234dc19c94b928aa020c07f823f02aa3f7ca2f80ba847f0adc1718d45052e34bc1468d33015a0184a5c9455021e34ac041823f28be1c8a11fc56b056e0b8c6a28299021e0a4c6958d371a620ce400f80c3052e34bc0f580ad1e6e31dc06b803300623fa43d48239047e095431c820d08ce17a42fd8d3d1a720e9c223841d007e0f42177c2e31a8a044c088921685c70adc1718d33051234bc0309455021e34ac04180ad05de521c9e2872285df043c69582b705c634cc1458d37050e34c419c82891a5e07aca2a80d7015a03fc0198fe90e8608fc0aa86390c7615ac2338d3c85c70adc06b8113022200cc01882e31a5e0bbc69d8625082a04f411142ef821e34ac15b82e31a5e0a5469b828f1a620ce4a2a94b9010602b41778c7700ba129405d879d075634d41c1835c87570444089803105fe1d2c11142ef856e030c87a42e3856e030c00f82e3045651ac63b882f1a750b8ea5c82b71a86129c1718c7728d634ec061900285c75154030810f1a56020c0568ff71fea402c7de80b305c634ec2ff80cf0436005c17083fd0a16051a171d455021e34ac04180ad056e035c089811100660b8c174c4171e9d0b8e390903b0bfa00fca1c42b7821e34ac830802b004a02cc17480d9075a34b48dc82ef1a8a41a4699849b0756036c1718d37056e34bc0878d2b0106114442343ad85de3514a43810f1a56067c22883ad1a7a0bbc6a283ab0056009405982e901b2036c15b8d2f00c2020c05680ff006600c405d900b1fbe1fe494186751a6218e4873445188a234ec174810f1a56020c05680330bfa103c88984391a8634e469f8fb118ed11461d68d3d05de35141d5802b004a02cc17480d901b60adc6978061021e34ac0418113015a00cc2ff84a508a234b40cf900b0ff2186c3cf43ad85de35141d5802b004a02cc17480d901b60adc6978061021e34ac04180ad01fe00c425083ad1a7617fc2288d2d033e02ec80592831fbe1fe46a18d311c02372c33a445181b641948dc881f1ae231da1d6c2e90226044401983ad1e9a10521d6c2ef1a8a1284015802501660ba406c80db056e34bc030810f1a56020c056850b1a8606ac2b685a501750eae015802505d20b8c69b82b71a5e043c6958083022604440568033075634ec7a78431087234e469f8c77045634cc6f48d2d033e3ec46a143ab8056009405982e901b2036c1718d37056e34bc030810f1a56020c05680ff00660bbc6a285ff28d6129469994831bd2) (ReplayFast.packedGroup 6 0x33c035805d01664144143891b095212b41c9838d1a72350c69e8d451a5a34dc2138087050640aa0a7c14f06ba34d469f8fc71a66033c0358117002231dc02e80b31a62021413d87390ec23ef41fd836301b2124c8058d4328b241ac69443639a62023c45383631a790fee69880851f8e004463b805d051a0a2c6a28d3723d248621aecd3f1a66033c0358117002231dc059814f1a621ce43af8fe906ba0fec69e808f01b20a341458d451a6e126c71e43fb829e34c469981170e721d7c7f4835d1a7e033c035801118ee02cc22284951c7a34dc14580d9114e0d8e304860f0cae351431d88a886bb07ac13d80851a7e34cc067801118ee017406b8493095212b471e8d431a7a351469b848b104240ba0a7cd3f1a66033c035801118ee02cc828891b095234e469e803f084e425a067cd3b022e004463b8d3f1f8e108424b835d1a7a40f47fa87cf019e34c425c891b2385033e69d8117002231dc69f835d1a7a40f43dc8fbd0c36033c697827b19820fec37f813b85c23fc469440cf8c3608cc69d8117002231dc69f835d1a7a40f43d987c1019e02cc03484490512229409d904b0cae0d8c6a2808b04fe18ec4228d2b0dfe053c465461b84660d7469e8d3b002231dc69f8421019e02cc30d8d2f08920a246da813b2096195c31693d91a89186e08b801118ee40f43d98fe903d609ec37f86951a8a47a4245828b205d052617082ed02910fee24b801118ee10847e3805d04f6330c1168d35071a34dc8f482ed28fa1d84660435d819e02cc047904b1a5e34fc69d8117002231dc34a8d4505060d741168d3507f60ae47bc838d004e006c0338d37041a34a41768629065a23021fdc6951a8a34fc0088c77050e0fea067cd3b019e1a546a28d3f002231dc12f83fb9a620fec6a1435d802231dc7e39460819f045c249801118ee1a5491e8d451a7e3f1c210861b0dee2274067835c8c3734fc91e861b06bb0d74697461b802231dc2108493050608b469a83931a5a350c6ea90410fa50d768fb8fab055f18a49d841f988424eea08bcd3f03f2045c143c2872461045e7e386951a8a045c69785ff1a7617f415791791a7a004463b8d3105f234e41d7902508210be6250842728590abe0e08d3e83f3045c69785fd0d2a0ae46a28d3f050617fc69d81f9038307046a141f99f8e521c1c0801118ee01748bc8d3d1a86021c4108d37036202ec395879d0f420d743389423066e18e499f8d30838310c469c84351a820044a148c76822f17f48fb40d183f20882008c1171a8a004469d84391146008c03e401185f234cc9e68d3f1f8e419469680d11a5200447b08d408023125c0d0841f0a220704008941e822f0be469993cd1a7e3f1c8328d2d01a234a40d0805f0936186c69d81171a8250dc2888e5a822f34ec69f8117055d070620f81c08c3719b421c861b010e34f46ba91788c37350c69f8fc709360344694805f05f234cc9e690651a5a068439587fb087216c483b84690c3634f47a38d4b1e49186e69f933923850be607c8727227a34e469f90651a5a10e47e98d4281a334fc8328d2d28a6350c0688d3305f20344699913d1a7203e48328d2d1fa61c9a2d7c02527010be607c900281a3186c9e690651a5a009405985af1a76034469a83891a5a3f1c01280b30286146c6a185c3093221dc4398fd081a310e439380d1028201f4062851f05f2008c7a7461ba0ca34b42d88d428b5f519c1fc41c1834214440e043f9809601f2134c4970832423208bc44120ca34b47938d3d092e09a43938fb500fa045c69980c3018a34e401080230f723fd413c841904421fe43e793950bfa517208bc4970e4e3ed403e80c31a72008420c83a1044217f41fc40739a7634bc13a80631f8e124c0628025016651a46a284ab1a7a350c04383a7269a045c80587fd1fee3ef43848ff507ee522c28682e11a8201cc8968c76822f009405981a5035e34b46949065022e31dc12787b90f763ef438983fd00e516960d781b1292516869b894b487373f1c14a828f052e34dc6988d45035a021490c41c581ca0b8402e80250166071469a949128fd09f630891f6838b0714699851d1a7d071613e8085292a0394170805d01660a741cd949703de07142d285a100e116962498069004a00e401f8d39265a4e4469e849d1a7507161c38709038a1e6419b91528b43105ca5f8d42838b009405987090e1e1e643ac9083038a5204695439b9a6634d41c4822f037e0d541cd89408a3b0b8417f82fb06020bdc69481391a6d114611594b91ffe01d21fec2e102810ea6a5c84bc856f129413c94b9056e34c404282af05d335042118fe119ea34dc17f8d290a2206b4a0f42b7a3fa0abea358d2e847f050c0a085170a3a4c42113c3af257904ee14b86111b69045e01280b321b1044e14481131a7608842fe86111a8a521c9e2914c82270a24a5a40ad834a478a012c0251a76517c0568d42815f169c25b40ad806204ec697823f052a52a409d8d2f047e0a540898d29035e009469d8513015e34ac08b8115015a03fc01890a70e7e1eec9e28ffd010a021c0088d311a7a0ff41a485fd1dd2089c326830d0d5d08fe69b80251a7603fc0898d29047e429c39f87bb1fda04ec69781af0a26017c05693c51ffa51f4a55423f827634bc11f8d3329720b840898d29035e00c41119499043d04ee0898d29055e))) (q (q (ReplayFast.packedGroup 6 0x146c6a085b7002231dc2158c9d0072036c02e814902f610145338af911ce053a0bdca93164e05ec0a7c20f0ff90526007807301f634b469f85af027634ec28d8d410b6e32746a1803901b6004463b805d0bfa510c69e80ad04220854529413b80721ec40398d3f0b5e142c0088c77084237c482340b780721ec400780731a7e16bc28580c3002231dc8fb85fd201a147c69d9491236900e62d7800f002231dc03980391a5e47dc36687091a7e036c05f80bd004a452c69c8fab03de0c248cd40398fc21f2c384800f00e603ec6968d3f0b5e142c06d801118ee02dc1168d35019e350421585b71086452c2a280391a72138448d85fb1a62422413d8d3b092e1c9418891e8819f003c03980fb1a5a34fc2d7801118ee146c69d8d430842375205bc00f1a7e16bc06d801118ee42c46a0851b1a76108403a40738b5e02dc69d851b1a82004463b8073085634fa039c5af016e34ec6a1851b1a82004463b8d3300e634bc00780db08a21f3c69f84990b5212f205bc5af0a1602dc38487b1019e34cc0398d2f04ea004463b822b1fb600940598d3f092e0fdc00b83fd042d033e00894af18ed02de01280b3028234cc0398d2f0b5e142c1708d4304ea004463b822b001e128c05b81a51a5a46e440f81f90756002488e8766816f003c06d801118ee017469f8421016d01ce69985af001e036c05e801118ee009405981410da20bfc1848d35045e01cc384947a816f42ac00181f880e734cc3cc80b3004a050417f8d35061634dc1c1827705c2350c2d2835e801f0094059800f1a8606bc6948143001e0bbc69f949100e634ec0678d2f016e004463b851b1a82350c21585a908a21f3c1d4400f9a7e52440398d3b00d602dc0678d2f04ea004463b822b2972009405981c11a6204ec69c803f084e052481d8709010e003c7ed8d3d042e12a417091a307f504ee0e08d31011a34fca4880731a7601ac05b80cf1a5e09d40088c77045652e402e80b3075e04ec7fb80871a7a12a48d180d91a6e0a4c0a785fd08121e4c20b8f46829f01cc69d80871a7a12a4889413b838234c40468d3f00e634ec03580b70166053c09d840f234603642068d370526102209dc14f292201cc69d801118ee02dc0678d2f045652e425684a91a8a34f4043821b082217f409d88471a6d086e28580b7019e34bc13a94b9002231dc02e949100e634ec2548d3d010e1cac3d087fb045634fc2568d450ef609546a180d7038234c470b86711a8218e428a851927e5070669f949100e634ec05b80cf1a5e09d40088c77045652e402e8085250647bc7fb85fd0ff23ffc0a48d39075e053c8bc91731a7a46946a2414f802231dc05b80cf1a5e105c2284149807e109c9dd413ba92202dc0678d2f04ea004463b822b29720094059821b05c20d7208bc60f239d01ce69f83f3016e033c6978275002231dc11594b90166518c0398421092e351408b8d31011a0a4c06c80671a520b8c426813a822f033c697801118ee02dc11594631a8a0fcc03981171a6e0a640a482e31a52443404593be8293033c6978085092e004463b8421016e09d411594b9027701748184117819e34bc0f58085092e004463b8421016e09d411594b900ba009405981171fee42ac3b0850b0292085a08bc497002231dc21080b7019e34bc13a822b004a02cc0d68d29022e085c3b38fdb0e12468400481430a16447208bc1ad0275033e05b801118ee033c13882971a8a34fc24d814f1a761e0c08b85fd0ce5045e0088c77016e52e40678271052e35141478d31052a34dc69f814f1a760a7408b849b010a112467a8d39007e07041178d3505d21b6c31b86610d3107060088c770842126ca5c8286829f045c69f80cf051e34c414b8d4501ae02dca5c801118ee4e4430b8d3922f20be469e4117819e0a5c6a280b71a7e0a3c6988085052a34dc138823f022e070469d4117882e126ca5c801118ee045c2fe8cf5029e0a1e0fc903b0e2251e43c08e44829f33d40088c77007e34e421d82b71f3d045e08b814e847f004463b80b7019e07bc69f80c900d200941178d35038234ec11f828d0c2a0a1a11fcd39002231dc05b822f1a6a033c14b82951a7e0fcc1d08443047e33d418086e6847f004463b805d004a02cc2fe860b104a08fc7fa839b1a5111262fd8cf50c6e0d8e162832f05bd0a36034801118ee00941178d3503de33d4180828785ae466a067cd3f016e004463b80cf1a76125c8f685fd0c22351413c87830ce5053ea5c801118ee07e401c8009007e209469c87b90bf607bc3c08fb90419045e24b801118ee1084a5c87090e261ec43ea859c819f185c2d08617016612b46da40b79a66033c05b8d2f0c2e47da05bcd3f1a66033c03580b306c602dc24d84951a8a34f4146808f01b102de69990471a66045c1438d3104f634fc7e3801118ee017405b80851fee1d8466082e106c6033c03580250166053c69e808f01b20a2c1fdcd3706bb0bb4a46414f9a66045c1438d3104f634fc7e3801118ee01741ae80b786c60a1c69881eb002231dc0a7822d1a6a34cc067806b022e02cc05b91e905160e3406c8695057e023c6a282551a7a18ec3ba4363850e34c413d801118ee053c1168d351a7e3f1c69980cf022e017424984a9095a350c69e8d4506ba51640d78d2886bb18ec0428886850f004463b814f045a34d469f8fc71a66) (ReplayFast.packedGroup 6 0xd7e792844286bb06f414a837e86b710a42d6900110850c4685d875521450c3624f91b2861301540288198847307ac8758238860b043483743018c7e484419e42ff8cca323217dc10902cd0be608482f78366059a177c0f305d3013c05242e385be37cc1658144859b084c6b642b7a23e1042157c62b0acd0a6626e84db1e410a3e32e925e851b00d412582510526209a144c6c70d7e18da143c45921dd0a0e331867908b2528a13ecce31d5e109c75442758086037c0b991ad02a509a633288fe84bb00c400f820c847f09742f6421da7c61b8210dc6631e2d086633c86e6842f19f486d421587c61a5a108c2c5123e081c09e803683ef07dc35a86b70d6240943738b1306da1bc45d041f78cfe07da0fcc2c5065a4e641ca831500aa47e20fbc6b30d6e2c8448e86f1175d0716a0189c2838306cc9f6417b82f6278c4e3853113a505ee0bd8c41137d05ee29f8eaa829f1a9435683168277034c110413985720e5209acefb084e3452089c65911da4f2c32740cf87b6359a05fc731024102e629a9136816f159c28140b38cbe091432a40a18cd60282058c49903621ff2039c29923a500e607a8051014e3c7c7fc402580923b72008c56d1811003e0769110801b0a247d591f7055e0afa003c4530cba4542002c00505c202c409a8d2e800b0044006800f01fa02c46978005001e02fc05e801118ee00948fb80071a6e00e4698827f1a8a3eac0f78621060a01ca01cc0071a6e02c469781f71fc2097c9c74007801e34fc0588d2f000e00e4694801118ee001405c80b501b60a149368d4500de1c249949262816302c40024007800a001c69780b184ea0a0ca3b4007800a001c69b8277050a34cc13e8d44801b001400780fb1a6609d413b8d2f1a6e0034003c0071f590036002800f01f634cc13b8d3704e634c413c8d4504ea34bc05a80391a52003469d80b10e12515c78440b1801e46e40088c7701f634cc0068d3b0842036c03a400d800a09dc69b82731a6209e46a282751a5e02d400780db018a02f40088c77004a188c7898305061a4bc4285947b1e121c22002c00f000a0034a4791b8801b004400680fd001d00360029487208d001e00780c303de088436780bf017a004463b802505f60c1469a919b045e34e40898d32800b003c05f80bd002231dc012800d000e34bc0028fad05f60c141868d35045e34cc0f780738272044c69c4005819e00340038d2f00e600e4694800f01b6004463b805d1fc600147f382e1026901ce01280b3010a021c0418d311a7a34ac0fb834923223ba47d1865f0aee1b82003c073001e036c05b8d3301620e043868073001e036c0088c7700de033c0018006816301cc00680391a5202c41718006819f00e41774007816e34cc03980391a52003c06d80c5002231dc02e87fd1fee3f8c6eb87090ec2001c28580750432105c1fa85fd082634ea058c0391a52003c06d801118ee021404180b11a6234ac38e8764816f01cc00680391a52003c06d801118ee03ec69681a11c8e1d9469a82e1071a02dc042808328dd02de01c8d29001e03ec69681a11a7e036c062801118ee01743fe8fe30e12001401f807521621ed469c84211a82142c8af8d3a80e7003401c8d29001e036c062801118ee0174115822d1a6634d407d838d1a7e34b40d080730ffa3fdc3848ff5229602dc69c8009000a3f9c3da82130a16209469d83af217101ce01c8d29001e03ec69681a1010a020ca388072816f003c06d80c5017e02f40088c77004a452c0388d39085610842fd80591a8234ec84486db2226457c1d78335059e234a006c0391a52003c06d80c5002231dc02e8d37035a00346998d3f027634bc17680b6801b00340088c77029e08ac06781ef1a5d053e00780db002231dc01c8d291a6e06b409d926f1a5d04ee006813583de003c061821e819f003c061801118ee08ac10f8d2e801b34dc0678d2f026a003469c8025010a34c40fb80871a7a003c05f8794801b04d4006800305c200e469481ad001e036c0088c771a7e109c8fd8070826b00e469481ad001e036c061801118ee01747fb8ff51a7e04d469c916123da34ec2fe8268826b00e469481ad002231dc00782e1017e02f401281351a661bf469a82f7060204e60f7919a826b003c06d801118ee017401c8d29035a3fdc7f682e1004a02cc07d91f71a5a1b3c28e8fdd027234d469582cd29023f52067c2e1007234a469b81ad001e036c062801118ee0174937822b1a6634fc05bc0730ffa3fdc7f387090ec20014009914b00e2087469c84210bfa444c69d4073801e34fc01c8d2901b6004463b8085001a34c409a891b1ea234e4387914a807304ec69780b7292200e4007807301f634b406d801118ee01740a7822d1a6a0bf469b81a305021ff40428d31002231dc007807301f634b469f80db123634e48a586950e2635143ea9487019e32246a0414f827634bc05b82e100721e64007807301f634b40a7833702f634dc0d1828106c105ee17e9332829f04ec69780391fb602dc1708fb31a62473403941498b62168a09dc0b705c200e43cc800f00e603ec69691f706160bfca4a8d371a6a0e1409d833706b60a143088d448277004463b800f00e603ec69680b7061634dc0e291cd1a6102de03985af027634bc8fb86cd016d04ee007807301f634b42d7813b1a76350c0d28d3f0932)) (q (ReplayFast.packedGroup 6 0xf407a8eaf01b64ccc1e28df3228a38cc0818171033e047c7e1873307020e1c3878ec91ff60c2c73c43c58186030406d80f51d5e03cc7278dc701e233e401e81a11b8e04049998f9f05be450471981711f860e041c3837f1d91033646c8829019a162422a930c85c73d4c3a3405b99f2016c7cf81259b360b8a02dcdc719f200f47cf816f266637cc080805b0246047c719872d0e661cd43a0870f024a39e480c8ffb1d9246a475741259f5a4ee476490e51d39016e6e3803d02de040408f87330e1e1cc438c872d00ba0b7c35386ad1f3e4ccc0c18d8b010203743de8095012e095402d84511d5e3b3c8e68fab078a3a749048e7882470b7c16586ad1f3e05bc6e381d9039e05046f981010e5e38cc04581831b16010408f872d0e621ccc39a87190e1e419467c812501ba1c0c3de80951d92048c12a94071dbe114428593df0ac11cbe397906519f11cbe6e381011f3e05bc01e811f0e5a1ccc39a87410e1e1c0c764901921ca39e49dc8e9c8e070e447578ffb0c473eb473c42e39f3e4ccc88780671b8e38cc0818083007a017416f82cb03e605bc08f872d05c6036c06e80e71b163abc0288267001a473401b8e791d3a0e7c90442e39b8e00f40b78e330206047c399870f1f3e443c09982df00e2004c0918edf08a23b3c20e8ed50a360b8a228c1f300b24a12091c4290246016476741259b1633e406e8dc7008205bc20b81251b361dcc0c9412599f2371c6f981010e5d0286911816c80b704040708041023e1cb439887350e32025412b8e9d1b064f2473c91391d91004e20b8207002601f467c401380b60b7c1038f9f2666443c986839f0596105c100801309c208246e3803d08a23b5420e8ecf265a0f9c76c846901424514719806d024a371a228c1231dbe00f402d930d073e0b2c28d8409232e0edc6e88ecf1c663b6472783c7024b040c7708171061a047c39987c28247108c2148ed508123b3a009c0131b8d01b60a081b51c9d004e20b807d19f200f40098125024605bc08081031be64514719401384aa105c03e8cf9007a1cc439987190e1e01b472780131b16037404a816f02ea4e5c719401384aa105c03e8cf904c6099c74e8eaf00261c0a036c7330e1e1cc438c8255082e01f467c803d01ca376c0378d8b04c6099c74e8eaf0027016c036822b1cf23eb422882231d923b8c30b8ed5083a1294767932d1db218ec00981b11dc1004e073805d04e61d2431187330026048a604c08504e63fda5d7c819135908fe152823e89db0f34276921497431324590c14d0b492c4e06280d503b92a3625590f694a749dc2e245b38756189a0bcc14d02f216cc96249bb829a227249cc67923c1248e44e8e111041247e3798b6c922f1bcc4f148ff8de62faa473c6c9075e46ec207448f8122123a2f2c2cf006e17946b248d3803a4f52465c5cd0c0523060db83608ae70d5c2b942ab84560aaa457c6ab0d5204f408c4573829a13142b9833e829f053c14a8728915301642fd9088914f037486148a5899a460244ec357067d21ce36184d526de154c439488791b23dec0b2452589aa14942bd487789aa45fc3648873a28a149a426d3bd0a0d1c8639089e08a4b13548bf91450a49212670c857a908f24548a2917e908b19e4812483d8d4e1ab4a5e482f9e063c146ce8d25105b11b480d4405880a1602414c11502d51d2e0cf874a86b700fc1ad43bf877e479a413c3331b55115622a8ec6904b1acca204821864236ea3a4c08527c906a60d48748903f127491d47f988d652823e2c49729590d763358f9486170c2c1ae44878cc6121a3dec0dd27851ee601d93748f6714349c547af8cb24be23d0c54d122d1e7e2c78e2a8683161c1a042ef83160bba17cc18105f11e7636491168f3719649ee4501899a14020b6c1b902d91e66032936c8f271644457478385a24c62153c05f054d1e062498ed28eff1b7c2df477b86de4b7a3bac58524c11d9e32c933c8c7b18f46fc476592464c1a3b1c6631f190ee61d783b90a0d1d869438e3a891b3d1c246475f81e64572178c0f305e11d5602a8f9a8e97037ca0c4747834e4f4a39ec26700711cee02983b108fa0faa39cc2930c9645d2394c6a519e104d609a8efb0846107c20d8d08826b04d43948429084a344a394cef10856341209ac1351de51c968ac8ed48ceb172429a86748e4324e44cc46f58cca448a2e8c5c90ba21bd238ec6bb27d11c4621a88a28e1b19fc68847058b2a346233ac6751ed91bfe2c88f828dfb172430146f7879a19d489b467d8b1e170233ace0d0fb519ce2e48600826b04d477f4671899e49d4857466f8cde15fc2bd81bb0d4a1bb232bc0d90d12195c337c6df2945195e2bf857b225e1a94354929d20c61bb48c986568c931b2c993463f8d864fac357463d8c7a14ec4dd463d933e14d44d046259d6a4b5c4df4623810a401a310c15f0f91186e18b8319052a034230ac451044a0a547c9448b8e0a122a2d7c3eb0db2410a2d2c4471e3618f22d1c36d03f1168616292e08b3b0b0c41644b9892e12e228fc043079e1ebc04b451d8a6244da256c1a1038d122e2e486b90d41114e9ad910a88a318449d244498d8e1a34372440980d64ab2202c57b02d50ff6684846d1a0d0fee45e8dfa8757447c20643a9804200c4098439b81e602a21c2c4910b12119c24443838cf234421b0d0910dd1) (q (ReplayFast.packedGroup 6 0x2cda5cac3cd088e4b3c45a4903888e0f3496588b492031a9487e83bc91eb2ffc459c6ef17e5220e3778b4690ff4854161923e90f71ae42e490a48c8f2f7c8108bfe88bb006c10f845d006d15ee2c286a90d4615ec32386e48caf070c4d2445b8036416210ec45b0cad058694e86a506d21bac6c9915502c605842c2857b043a198c3df48758aca1b248bf8d9b122921be35f932106c121b63438d7490d34d2c0cd41e78cc6079a432c3d70f11218e1a481688a43148436784148143144c050485d803604ac9894857820e050a3b5d31702850ff61fe8c828743107474242f387420f3a154c6671e2d083e2c28e2680d732f467e85b119f101a687c82d4804f0b0c107835905e5006e42b801b0c6a220c1548027063e48b4192885c8053107472e401b803621fc0144065a2d2063492640298ed6006e432802700ca006c441832510ad006e170831f00d601a4014801b111e086c31883eb10f621a41e4862b116648d47404065804e0c7c154922d10b9009e95b8c41172a220c37788750c5a009c47a806510de1ad431986d5107620043ec88631202462448148638cfa019443d913710d10196437853510d9009e5ca88830dde31dc43a801b00d60194013863310c6110c2de8c89a2d20832431c63310ea006c014843b07de218c78b4c77972a220c3778d6b10e931065ca88830dde21d495b855123792e5631a92b697170b1c94f48638cc6218a577c58521f124962c3892495ab125c1fb46698cd2448a431c63325cd0aa643182a895931f6c2e48e0c958b06940e34a5f858e0d82501c12d27be22fe35682de90c722fc31a886310ba215c19092b693e709246c94929879a19d22e8c58d0b7d173e2e785d0921314d47b648f58b1a35a21a5c6af06964f3a46cc6bd17d122f602c91328527193c32a8293279d20de148883c9053165428447c3818a029a3bac1411211176e2ed90048ee7053456a8213088e38723a4c6c911ce14a2398c37d22151cbe47a8ac90a6a2b12381c46d1045188e633823716cd17f664287010b1e41ea252c63b1d5911460458f4487f71de412c419383260b547d14011802237ba030c5b100c1004675f8ebb1d8a3b047618e2f08d600421e2c80b0c090d1e368852924e61ab41554339888e496a191c49508da12dc80780988617163428442ed9e1a141a155d2db26a10a5e14b82ab17520c9452f42ab86460c845444297949e2c6c1938aee84db4c2c868423d89922e5211cc6af043f137426d803683e707cc10f8a03064a285a10fc321064e28320f9c9f113f60c8c4f941a9917a0fec6a684711c0d068e29a853f1509068624d84bc824b16142df41238aa616fa08fc48322b903ae06a845e81cf328465881a1193d03363ba85c0815b12ac9be40a18f8a456c898406d810640e2033c50f0e8d018624a80ed015a421a01cc1bb068e236200cc96b12ee14d44b640138b0a15fa006cdc700724ccc00691451c66040c0418f9f05be443c16580131d5e3fe48e68fab1b163a7473c81eb00c200640a0805b837a06d41cb8fce80330104165806704aa081c986839f00321c646ed806c80270b7c165800d1f3e004c7d48ec880270b7c1658f9f1b8e00e4999800d228a38cc00980a11b1605d40d48e9d276e472a009c2df05963e7c01c9333001a45147198dc7040e004c0a080c1036a3cdc727883719f1003601c93331b8e37cc02f810100b6003404480f301d63abc7cf82df00a2028483986ab03e60b2c12a826304da033474e8e33010a09cc0d38fcd19f200f4073811f04720ce473c806919ea087c2fe82971dc61944091870b0e6e1c8c0388137094a128420b850b1daa3d1c76c41239fd21d0c11e81550c7615ac76c8f5b0f2a3b5476784a52299047e07382731d923eb473c82ab1ff503ae00680391ff100366e38d8b0082016c6f9810100724ccc006825505be0b2c9cb8e3302ea03ac75780e120bd03ae02d80392666003416f82cb272e38cc7cf82551be6097c7d58e9d1cf2049411c8ec8801b371c6c5804100b637cc0808039266603ac75780fb001a39e40928ec922721cdc7df811f02ea38cc0d98122824b06dc1c8828b06fe0b14365831881d7371c6c580411be64ccc07581f11b06472c7b98e7901a63b2417681251c6605d408090a91fb9049601c8123a2820b7a075cd8b1b8e016c01c93331d3a03ac0ba8e33272e045416f40eb84ae03846e380411be6040482f40a18072014418580a280b7371c6f98e4f00724ccc7cf82df00b6362c044805106163fe40528eaf019a03ac71981711f9a33e401e8929024608ac3118ec880b70684080804102ee037c08f8fc30e621d5c7f24039a666371c0b78f9f00b60b7c72782cb014237cc01c8d8b078a010406f81231d9100e67e68038814300e402d93331f9a02840c9403980b6393c7cf816f1b8e33e401e80e500723b2409181251be5048e0d18101023e3f0c39683870e6a3abc89c8fab1cf100e602d82df05964ccc1e2812300710f160c9819b0b164cba01cd3331f3e3eb473c8dc719f200f40b7830b00723abc7fd870b1f7e047c08081031be638cc0dc90332329016e832805a82470c2c01c8123073900e602882672266029c333803886174ccc6e380c3018203d407980f11d5e393c67c803d061605bc7cf82df0d5a1a9c8068e791716427c764430b81e6393c6e380f119f2) (ReplayFast.packedGroup 6 0x37440db91630db61244394949f07d915fe0dd816509ba221a180d3a925c615fa10cc9a702460a1c19f80b90af60864315828f06020cee3798b7c86031bcc5bc8b850a3a408c8c4428f97c62f2434e8bf50986494419d880715f21f748c7852f226d0a1e19f80b9051e0c045bd828717e5168e26184598a62490a147c33f01720a3c180d0e10c8a3574455428f81720cfc091828711b20c048708287051e162c35f836309aa40949818ecb1b3e21bc70c90cb12290d8e3798b7916fa2e1c7778b8c8603295c19f428f8b1645a45c08ab714ae2fdc53387930c562fd2143c01b0d7e31fc7be40b98172198c7ca833e843b367c42342198036198c33c890b08b208740ff866f208907fe331867908b20a1c14781ff0d460a4410c40b9867e02e45ef8c770b46320a05cc33f060220ac1b18a1f0172135436486e91b3e0dc44438583225615a465f40b9943e0d8c1808123184623d405c8bd117d22e3460140b98dde2f2434e8be317ee19d426180b90d6a172c38687d705861bea50fc3010b460cfa1b1c82b06020f9c19f86790cb221141b18c230abe23d457f8b41143e1bbc5e88647157a2d2c5124a1f97921a7450f8ab71697024c6cb4b41815203d434c4aff8cf21fc2576d3dd0bba23a67a3862686c719e42c28d7506c520ae180833f0b1620ac26a86c91b3e24740ae932102822452415c33f0602295c6ae812318462bb45a0869b16962fa460188e915fe130c2e587dd05861af44154b4b8dde1a745f18bf715f24a8426185cb05863ce25a0c33f166f162c8b44aed9aba23d252bc58b21f123fe895858286030c0450d421d8036035c06280d5043923a65e88be90a3a2fe22bec6790ee21b9435286a30d9615f48c987ae86030c0419f85851b3e23a4423c6c9108d23a62c285650b7d0c0650d88e902460cfc63f8d9f284e1dbc47f830113eb006c3658f7c91ff006c63f9298860323fc1808b7917122df44948b8486031bc45f48aff1806130c1ab830091ff2abc3788abc91d30cfc50d857b8cf21b942bd87710d4a1b2c3d791932751237e17e93a28c8b13547658371123a478435f858b02ba4c0c37081410c8a44ac29648ab8ac24912441d12f0afd20569218b868603172c11b83008fd30d7455b479fa09e4922091c33f024616962c490d68247169435f8123222e2d045a483e7167e0f3400d86bf14ae231c1998f2f123a1ba49ae862b15be0dc415e8b4b042632d47d68e69109e39cc0f3c22f1995048e5a485a5067e1e7c59f8b3716822f6c00d85890d7e445c2df93671d960a0c33e81230a5e2d340db8b4322c6130c97e81e68f3f2cdc5a08bdb0b0a47842df86790a5e154c5a68b8d1685004e00d85890d7e3b2c3cf837126ba4acc0098d5d225d169619f88df169e220c2d1c5851b3e0d8e48e88750b7d0cfe4cf897b0b4a2f6419f836286630cc41b687e91a210cfe35f8333134e0cfc1b681390b450cfe35f86e906aa268c31589a9098a172440a814d067e259a40ac6631e3e24ba19fc2c30d760cfa1b1c99f179e23a45ec8bdd13ea23fc46c898915da131440a83630fb61f7c08d88050ea2483c455893917ed2bb63798a1e93eb18ac47f84c511b227d45c28aed14ba172416186bb04264b3c82b49f593ea1bcc5fa49f5898a17244fa814d17c20b0c35d889da14a22724fac9f5140a0b0c35d905310412fc635f8ecb118219f25bfc14d124523fe47f8b7e97c31bcc57c4bdd966e2f6e3798b4697b323a45ebcbc713592f560f887ae97a71a9c35582c904323dcc3d74bcfa1c21692386cbf50e1a2be25e3c6ef13492e0e2e68e3094cb094c70982910dcd286e50d8b890de62fe250dc6f10dde2e0248cc79b0c6d23a610d85a491bf2ffc5a7433f903a1e4419f43fb87f6483a46cccf1170520568c792ed06c50c06161833d06021e44336881d204a236234dc6cb0b45169665086bf0b4a24e440a8bcf178e2cfc5e18bcb0d362464579469b898a1a6c66185cb0d76330240ac99f1942169449c92b50d7e0f9c40a89190036341446f8bf10b961afc53288e3079a2bdc3158bef0676084c92884c109861ffc9c98be110163a0c3ce84530c06030c31d94bd1cc5237e1e68b9511be2bf47ce852f25dd237e262833b1a0d20565f68b4917fa13142238d9f123a2fec57d880f8b9a33f22d2c5a513391e4e8c482a507f70fec404469b8c562f322d2cca111d22f545ec893917ba1e4c5a08b7b0b4a13245e9869b0982111c2e591e10cda4ae4379881517ae203c8f590368f2718ac5ed45a58036172c46f91e10cda16940a686f314361e4c5eb4cfd85861aec40e881525a12fce3798bd691d3328447489391a0a33f45f9862b17dd2fce49c8d0519fa2dfc5f88bf30982130c5f08d090de62fac2a9918e9a132dfc35f8ecb06c206f48d788fe97e70f3419d8af717e6490a67ec3cd172a33f4683c62b180133f6262833b19fa2bf2682cb45172a2d3267ed251100e1f743b68bf38a5e463a474c62b16922e0c5f684c517f624e45fe85cd23c2006c474866d0b4a053451086f30f262fca678c6f317e5338e18f82de99870b0c48e8af299831bec3ff920e99631bbc5e44ca19b3e18da64fc2c30d6e2072641c6ef17ad0cee2e482c30d7617aa19cc5cb088e13141e68339226e3ce43ed833b20e122d622388b498ef2f7c3788b7a98831b244814bff8de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdcc8864831858a0c7499b8ccc90530b1417e8143020e0b7a3cbc12f0f2d203e354861d0a590d1ea2783a9027a0d1a3cbc129006d1e0e29a89c08663041c18c42ed8f064c9a160c109026102e6163820711ee056c05c41998a9622920bec8e922a1004e0be82ed066205f417693f90025058616182371709004e0cc817d0d7e004c338819902fa004c17688f906663cbc41881610ab218ac0fd892f134e27f437084fb05be0b04414880f143226a44d18797134128762cd8da294332cfc5a18b4d168a2adc22386bd0b96132488c480f901e2d1a414caf910522a924fec69123c120c65e990f909f60b7a0ccc2ed02fa004c332916905720ccc926883101e61fc4100826f0cf2384a0b0c2ed0026165437a90f90332058416a419980260bb40be90e1033120a656f8af715ea2bcc57e8b41244a37749144199866604b45018f2f09e20662176c2ed02fa004c47c89fd0ab218ac414892f12aa26244d389a9133a08fc4a14a05a23e3d3a4fec01322d21634176c2ed1311203e5e48bf517d62be45f18bf7088e132440748b38b1a45a2426c2bd0d311e5e2e486bb0d43166c2648da282fb05f44d6416191f20da4957858d02c243e495186a114ce4024787816705f62132350c36927f61bac893839882fb096c50f817d178d190e11b8e2882fb190c510897b0026096c2c691691bd61a6c10d90f90d4225540be82c30b1a45a44aa88b3046e1e5c4d148b38b1a43e44d54797899e4ea41a0814b088a0d0c908916a82fb16345028af315fa2bdc11b84cf27520d040a5844502fa45aa350d1690d364f044fe8ab50d4228745e28be7029a48943cb8447098205f2350c2c3099222cc0a689ab0b9608dc35048b3943222cc5114ab9846e3d7255aca0515ea2bcc57e8ab3829a13243cb49fd93fa2ad45598abb154a05342648f150b96327c3f64a219aba096a459cf112449190e12d88b316922bec16180130b1a37ac10d90f922d22f945e58bfd157208dc6ae8a21170a2fb426793a91b3e0d040a58bfb088a17340be8642970b111c264814d218215d25bec6f516f92e0602c851096fb16540344a25944a3d9a3cbcf1b24491a863cb86a095f7247457d4a05923a28124b3c967064a250a5bdc7ff10264ac25bcc4cd11b12d3e0a68f1496971b1c45d86ae96832bd42cd8af6956f2d0c2cd8b448ddb141c26984d1040e080401b46878d8e1a1c3764895836a051a135c26b0d1b1a34236846b1b0d1a3676684711b110ff61fe8d1b08d611c4643426b9b163b642378ece8333165437093df0332066c029826b043906669ef8595224a07545a081990d7e478444a92b30d121a3455b8f771f212d060ea903e956f2adc3744abda65e1ba2434c86903312ade1a0932e94c716549819025095635ea414c12d105232b402c8d468b671dac18e428f8d521ab42d9401380260a3c9fc8a6294cf0af448a4a638026287c1474a2584ba059a50fc369122218da229c79d08a524e61b492af07324a6c0e7891590561baa147c28f133d23d607a80a8847f1724049823e851f262414782ed8de6269200dc01b05d9114600d8450868f006c1a34239803608e210fc01b043d0aae00d82aa8bb7006c2ed45e5803617923aac01b0ea90a6600d82988423006c108430580360c120ebc01b03ad22ee00d88ba91b3006c5ce42178036085a229c01b08a5232600d919a8f2b006c3ca4073803601ca455c01b25750d4600d83508c83006c320489580364d72158c01b056121ce00d935e90df006c871482b8036232240ac01b2659203600d93408fd3006c98e45a180361682394c01b1ef91c3600d930c859f006c167469d803632d2169c01b05a519be00d91c48567006c15946458036458a31fc01b1ef1160e00d8f208aff006c79140d98036036201bc01b006d144600d8f0c891f19b41aa9142867715dc877428f934e004c12d821b07ce0a3c2a990251b3e4524092866d0cf20cec5318bcd15e60efe2e483638c060cfe9b9880c86770f3419d85c924a21ffc40589670c06250a19dcbef172a3002147c9a10d7e445c16383ab0c56086c8f08ecb229219e49d293a3133a0f342618967128626a44d582131bce3a04288924284b7096c4c4428786ea442a12dc6f11359048e1bc8eca8173116c44a4013867e02e414381230026006c35f911709aa480442284531d96367c48e80c10afe211c2c18589043344ac230852d00660502009c21900250876199839c80270a1c19f80b9024622ac63f91e10cf2004a10cc5851155004e35f911700261ba46cf857f0601048e14380b9067e048c5bd821910e62fca10cc12316f60cfc10c858517e508660918b7b050e02e419f82190c8a2fca10ccb7b0af62fca091c287067e02e435f91170432162409184d5108a40947658d9f0afe160c1df912b08c218fc296803323bd048e19f82190b0a269c09180b912720a3c19d833f024602e44d382190b0a162449c866f051d0866143833f043a269c0918287067e02e410c8645051e0d8c315833b0a62130c33186f3170e2e142e591db07860d74557823723121ffc40488130ef2190c12d8445091d0d8e19f812301720a1c4d382190c8a0d8c147466f8a62130c379881516f10a3e5c08bf7051e18ac5fa8a670f261fa2147c62b051d191600d86bf222e16fc37493671b3e15fc9d4830109b61374331867d17e2) (ReplayFast.packedGroup 6 0x1c3c4538d79084e35fa31dc5fb08e51296252822904562892252c63b1d2a1294759463b845a18ea684ceb11a1208a41168cec9a13334c1178e6c9a0f473c1e043a187423732677c6ef13c127664e289e713b24bbc4db447388e60fb2674cfab1f5a0e52499c033004604c2498c4cb1b9e24bc49983c7126120a606180d303bd1b3e88a82c704710dae16286cf062a0dac16286cf10513366307813492fb3eb43059399260a513a4abc97d136a0fec4ab48a19142483a31dcce919de18ec66c4d0587ce3cc467fc48327b533f611683a18742109c2108e8087430e847454ce1807a00ec002455d9cbe15747354cc799c2349c31d8d1c93c7339420c8ce69107331c66741cb81ca072a037c32b0f161c3c03788a701d2366420e8d949103109c20e8e028e4b0cb488a88808a831c94441926519f10f5e27e83d70a8114de4f1853713a52a96162836b1549178635583c08bbf1aac2ef85e10f2f1e5c16f4cf7a39e47825d3d3a30dd12e0e53a8447151d12462488ed0912308dc5634883a49e10646794873a30e130c35e82c3170518762138e488c070b7c02a8f328807100c43945938c3a0c62276c3551122180a248ccfb083a3b5a233c60b26490f862e484ec8407233c1f085930cce4d1424880510036080c05180c508ce3dba180c9cd0d9616148a486e5110612ac2308301006605925cbc6b30d6a2e9a55bcb8f079a2e5a3f9c7f3156d33c62af8e7a99b713543648526998346246354ab78d922ada65fc3250f3d32d64688c4697df17545f74be9a2ee1baa41bc6a71c2620dc3734a2599ee33fc31d8cda847b48ac11e498d87c22492302c35326ae0bea2a0c21505bd14ee65a86f10a7618142a0863317d214ec4c6860513261b4c972852f0d92442c09285c3036e28941b04be98de214ec30286d3197d14ee37893ef1bd6181429d89891ad64fba4c6c2091982181437893ef22d22fa44c689950b0a163c8128991131619b4661c3cd1169264e4c6853f1325330645993ee979f10245e74cbf931a1504972853f244e264a302c605196b1bc44cc48bd981e22f2302c6050de2259230fc61f0a59320e3538569179d303e5018e2307b21fa2601c9470f3e2512302c6f11906303c35b8c030daa20fc4088941131218a44cb85cd0426180c302866d07ea40944c74cad840a0b1c99987c904160b0264fc3d90e19321e330918298071b4c3b28c02990718cc6074c7f842639da607cc0f18ef1bc44ca4c659f5a4ee46c94c438b0a45a245ec12d117a280a607c6f10d6e3004601c3251281300636a8c0f10752dc67bb9108939f273c0984b5396e21e7c5a944018d4e2f3c200870c8c332ffc30c42158d5a0852347cc7f0d1d2f2e2c28bca909b198c42640b9a22a02e2407c6a3101d068607781a091cf239c9604149893205225fec0ed17f9072607681c8970f1a9c5c34b899c462e22452ce231149218e0dd886297ff1b248dd44558b12115241bc345106d21be88a886e801f06940074149834a05224e1c9c313d92ff624b90de839306940e44351a55e0d424c0d3a726c205122a0c98d0a8226224bfc97f0a6a2602147c6a5051d16062c0846101aa45f44754b878d5a2e1c9d44bfba0862fe602b83ee94431b1c5104bf7840e4bd21eac3d51ba52fd61e58b008a7714ec4c74a21917628825bcd115058e4ccc0948b7891b3481426a88d89727102446c421585921e5c10a870c847b08f45c948c191821ba21eac3df07aa1e5c288941a97e73e5c6214bf19dea27725f7c6c704712e2609693df04162e22347c4491aea1a3c0eb4bed8aa2442c1c785c297d74c04357469d92de14fc4b545398a721a7458645398a7e14e45844be98da60ace37892e4848f0b1c15940a19ca6393c6b18e491c9602846f04157999a364c0ab824701b11a7629a8b1485670acc12f93568d270dc40e78693073107563ce84530182075434e46938d261baa5f3d2ab27ea4fec8264be59b4235446af8e0a97c717342238ab8956f2adc1b049a9a3a226a25f0c6e9222e2f7e1b888730d392c663598b18944b0b1c5124bdd898a2d3a5edc039037645f416f4bd9956e13540ae922e979f1ab42914bcd90ba1c3416f4bcb83a617025e3c33526652f1602a8036973b0b7c12e944c95730b0c55c4b198d6a1adc58c4b958dde31aa49cc2b9127121262c286a310912e261028510914b165409693450a06134c2c145db8cd64262280c5d50d9a13342a58501114a0f642ed4b8780721ba25c2c6f112812d5e3778b2482b32af40ac8360969b13642c14b4980ae04c25a3c505003616342b34afb8bee2bea5a2cb130b85212635488490dc92d0ea5386e48d134e0c864868908bd20c63658375252647f44184b41a60a04c2158c2b126b1066e02880550335269e17e86e886f70dec34290d08eef04247b341a38346269a12cc2590eee1f6a59fc5cd17412bf65ab853916b1277e49b81c313bd2bee27886ae95f341cc1374af78b0617642d049cf9eee4c124e6c6cb06fa1ba23c1c7831399270e4e18535139d2bd67bb8db295e700d4011820c95bf313c632918718712aee266852c956f13549904ab5a75e08322c0c4cf0b0e10140848580954b4ec4414c8290631288e0628f36944314443574a1f83aa065250cc6ef14b127f6024850693533a8c61849a794ee14e453d48e984ba137a1b9c3150632)) (q (ReplayFast.packedGroup 6 0x19ba144c03902fa18c436f8289026a074c34c8293871a1baa144c59117ad05f614980390b2a164431285970b160e041448f9f26660b7c67489810d4e1aac36e8637002605f44ec8fc1026a231c7a3860f0fe244cc99a805111ba331a144c2930072162c2ca8127025606349268af3041a137c1448f48852700e42c5859506660b5c31b8013026a1824309860f0d5e447c3f888e882330e3c488406f91be046201cc06f0e4a0ccc01c82dd05260f62306c4d100b213ce47c83ea852708142fd820b05250f66037838386663282195d11708190a4e2888b4680df0fe4037417d8cb219dc0be406f80de00e487c829300b213fc27c939926660b7c42d86a705960b2438686dd0f2a0f6448c4293807201bc32c91830526159c195812f02522bfc1c1832d08b61d9c27982050f5e2f9c12544f38c6e23f49a143ab9e8e473c4764293807201bc3188aff15e63cbc32c8c8d11f243e436b84ef09f64ccc16f86ab0ece0a4c9e7867b08bd0dae348943a86cb1834664406f8d020dac196803900de16341b2805907561e24919853c8757389c3c5436580de0dac67480390b1a0eac8c086a50d52134436e91831c4e1a4431b862706ca17121d5c06f0d0200e42c683ab05b604a41b5832d09e514de4b389ac89e713cc2c68e27051222b2216c2e7041f32a4440820e86d700e4037868127320dac27e92330bf614f21b5c03900de1634713806f0d0200e41b591810d4a2a940fc432986523a4a1b5c03900de156434093b106d618da196d11505c90ad612682510186034c06b886e84eb3fe47d7420f993232aa037c03900de159c47c8681085a198431485fb191a0cac094820f0822160c09a879a841f00e40378567085a389c2fd832b09ea17d43148661041e14dc6838698841f00e40378567065a10b42fd832b025223e4340820b0156198464682050c520e0415a91f7049a1a6c4c08be702d619bc7a384131eae039e0738bd71f82237446340e7997632bc68e8c8b1a16349410780e7198a15b40828274903301641f5442d994201be797862b0d0218c457984110d0218c401c80130c621b5c03780211e9213cc899406f8c621b5c3388af30f1623e423285410c561b4c1c0820d156a04bc028898119ea4ccc99a806f07fa20643cb842c90330ff414e8957136d01be1d08cfd00dd1e6e88a888c865b0cb45d74789840a0f64283442d8f1210b23cbc3a1045233f46738ceb083233923c5c05909fa44ca3c4ca7114da166c5374681807222cc100867f857219949268139036e20a47ab864504de41fc34c4537a2f61e242318f570739141e3868796875722fc283432d903214da195c8bf0a090ca666a84271d11083e6858c8b08e2347a037c32b0f161c3c194806f114e0eaa01cc3f900720cb4107839304b319e4340420f807219646d3867f26660cb401c865905721a548e6820f04b2227a33fc0390cb2369c15c867e865b00e433c8039065a1a0632c8698865b00e434083330c7a1594196831f21f21a541c6889f239a246c666814b0f3623b42228f470aee04d44d189ad133e13142ba93c11f0d1e6e2b286370f363d1c2e1866e913f4d0c9c186368d031964926839d0d2a19fc99982df239a1aac328467f8752015416d820d02624cc40848f652399183673a84211cf110b6686842d1a2d181e5fa8b04875700fc1738d4887371944329808f08b50e5e1098be480730fe401c41d38c52473a01cc039072e0eac0e986df0cc2198c57983e70d9e0d9620685bf1ead074e1b286990c1a473c1cb839b0756181c31b85fb026a1c9401c867f03a62f5a33fc699239e04d45eb81db105518361b2869907360b5c1cb83ab0c52183c90b825d15e6137c7ca801307ce04d21cdc039072e0eac303863d06ca0e5430686610cc61a445ce863707360f9c35686a70d564fdc4be80131e8e34244a38ef9128918361cb83ab0c0e18f41b283950d3218349cc8ce91a121a0c33f8943082618dc2fd81348c1b01541d4820d0bea1b8c5a04607866609621d5c39706ca08241008207075618dc3f8860d0c0e183c5a0868105ae4334367c13500251a061ca933312a90eae92283978072159436b889f041d0d9601c83910755096631886dd0d4e2e72107d0750ac100e6477839906d223bc1cc825900720ccc2b2863d1fc20e04107801f00460164028820b002604d47a3840d091203540b28930841f096401c833305ae159431e88ef07323f841b283810c760e5c10d80ab126206ec0b28169041e09721cbc25900720ccc16b856511de0d9431d83970c6e198434c91cf0cdf04d45eb43978c76159431483970026028c05581350c1e21321b2c3990412080431b895506ca0e641b3820704021fc4340860d0c0e485c33786cf1e1e03f4131835292ab004c9958d05026a183c3f848ef80720e341d5c6950dd50e5e31d85650c7a18a4009825d026a184c1d580d502ca23ba01cc25905be1a9c1cb8039073a3fe44aa85c3073a1a548f0856492ab158431286dd11df132c9cf425982360b7402a82db27ae49340988b9d006632b414e863b0c6218a42b28411026a26ac4d0899f12aa26b412c897a91c7172c5d048dd86520b9c6ff8e08918f289466948ad80aa3d2435787550bb2083212cc25911a1223647788dd118e22b44468d5311c5289674384271d21187630e8e4e865308b484583290f16) (ReplayFast.packedGroup 6 0x2a541098b2883f330c41e38c1283370cb402d80e703aa00e208cc3c90796301202dc05b01ce00e40cd9399275e046436882c51e3208240fc944f0c06136429682b50c3507e65fb81988233016c0738119072a00e40cd86d1058a4ebc9cc81f9063207bc11793250baa11dc5a0422f833600e436880e7058a016c0fc93b1063107e601c86d1058a4ebc30184cd033235947a485f70419046601c819b0da20b1402d80e702320e4411781f903323c641048bf68233066c02d80e700720464117c6d1058a4ebc9cc8b410c060c6440791f68337016c0738039033608bc1ce81db08a504662a5858d0b89016e073803900b61b0c0fd811927324ebc162821d87522d04301934f08ce0c6208cc05b0232039c86b821d0572493409c8833109a46640f8907e843b00e486b81fb051200e4361863103f62e7416586ad0c56066c10e839510660b240db87748513016431d405b8232039c01c805b27324ebc14482091b6223e431b86d1056a0ca2144c03900b64ebc9cc811901ce1b441628347099a04a47a488ad119e083202dc11900b608bc01c828906d6039c1ce8d9f22f2114c164c0f3091108be88a921305c9073e252855d10d608bc441405b8512046407382b9065a016c8bc82c905be3fe40e784888593016c15c811905120b2440d805522f218ec244405b85720cb414482c901ce00e4366840b0c7e016c1c682df0d5a15a4293438d81ce0ae419680390d9a0b2416d83ab17390a2616480e70072066c1ce828907190eae16d857f115a1abc08385691e7d0e3664182de841f083c6aa42c991f2046215ac2c51682180c2c9420f98f608b45f241a98f2e15020becfa915750466073803902321b0c0fd862b02fa0b14a27860309b2186a0bec03903520ae415e817c8353039c01c811903f618c41f3862b043a0e547ab8829036e08940ca81a905be0b24009820f081e19fc579420f8742150410782e70f2e24f20d4c0e7023218ac01c86c3043a3d5c31881fb056a1aac0d4943516810ad61d4867f173906a60738395036e065401c86ad0a590466073803902320ae40d49399275e0b1436882b5068f15a43018f3f16810ca62b48346856b1b4416284cd1aca3d248594289a0fa15a429541cf80b210220d4c11903370af401c82b902fb0cb4229411981ce0e541ce81b70072077c05e81190ad213340be9399275e0b143688d651e9204a427d85df0c82116c2f3916915e505f608c8569007205f427c853d1c4e45a440b417d81ce0e547d6803901ce0e540e78bdb023215a41ce81b710524e843648195099a13847ab86450a162aec79286191b3e442416d817d035214dc006868d033506a61448ce103520ad419481af07b237141178dbc856b08ac116827c835306a414dc9b30dde26e2144c3fd05120ad414d897706671bbc58142b5865233446488cb3199e31f464b8cca85370b9c1098c81196e324c0ba8a288513329c65282291945073e0738039023215a4999805509f62de47138636833732c45e84119923a039c1ca839d036e077c05e80390d92065408c805903362f3c16f419b8d923dac26681290a462e4c3a441198072039c1ca839d036e0654364819b0a863eb408c419b899a149a08ccd090231065683e908e8233250c49e82b5118e0b9c7e040e781ce438408c41578c821aba073c38d01ce1c9401c82d70705039e08c815705120f9c9de803901ce152c096872516fa45a487c81952536114a0cad2d314c64cba0abc11902ae0ccc01c81951aba15a20cac4cd24b1055e01c811906661bfc39286370756065494d8399039e1b3c30b840b0c1e03640ab87f1266a0a6a0cac3330c6e0eac01c81190dfe0e3c367860f0d321fc436f82d505ae0b7412e819b032a23649974597a15a00cc232453d89fa3daa08cc119071b0e3401c86952285140e5c18aa288e71b347ac852287730164239411980721c9416b8119070717d488492dd16990466199863702320ccc1c1821b11f215a433186e10c6e0b5c01c83990d320ee430784d91f7614aa1c1c38300720e3c885438380721c941c1820b041202ac07e8452890f25346018952883b084c49b43b98dbe485c34c40059ab631ec20e8d59000a0ee40b98da887db45e48b988ec87b3040471c8e3a87af109c2108eb6877336dc20e8db88757196433b869886d7198c1138698865700cc1f6403987f200e215ace091bfe32ba0bed40d12a5039e14483e711a642d40968b810a0500e6073817d056a18c4073803902fa0ad419590e107cd0cae14483331c460f5c8b4853c856b00e42b2856711f21654713876f0a79051e96083af028d0a262ca859707cd05f6073803902fa389c144812d0c1a140a144ce2701ce435c1f3417d8072165407385970bf60f9a073c03901ce05f414482b50666280c6ae8560856b3d1c01c85650ace388c09683b903b2121c376914f03361f0c206428982fa039c01c82890666280c2b091010eb90a2601c85650ace389c711812d27be076437686a50d52066c370906706d505f60be82890c5633da144c17d01ce45a4713863715e6051a0bec0e71c4e1b3a0a3c6130655039e01c85950b2215840be80390416082410286290b22162c2ca86df070218c4611869b065a33d41448bcd00660f647a381d30756104c34c82d5056a035437583910e7a051c7d180e687b300e40be86310b22))) (q (q (ReplayFast.packedGroup 6 0xa4e6178b11187a2a045bf8b5c8097012c16f420f8c661592051c1e11b1a39ec6e48e511afa05dc20e892a8097083c051833500720a4c4378af3070a0e3c2b185a5285e012c9d98461100a110a025d1d50526083c19a838f02f6158c1c2886f04ba0c7c025839307ba28b45218a47146e2e3451a43938726101435286e487271b7c1c984cb02ca0dc4375439387261a62025caf3285e475412e8039063e529c34a844320ca012c1cc820d06e21b8c0b28f49099613041ee8a2d1486291c9218a3487bb2c6436a883b10020f7490785938dde28ea1eec88314650e3e2c285c11796076c1c78914870b2bbc33c859306df472c8e6836f059320a41cc4293866a00e48b6843b1249083e045802d003a022405e80c710b6088c0ee8f37066a2164107885481470b7c18f8335007219d4164887704ba2bcc26f838507ba158c0bd856f21ae21ec4f789db138e1d8c1e180a30cc60a4a3b1c76d17361f5c5b98f890ef915be3e4882c870b086c3e4832885730ae461f42c9866a00e418f8b1910ee097457984df0ade0f742b1817b102e435c331887b0daa20ec40087d910c20f0c0518293870a12243b186830525028e7e680510592028a430c8610eda17c43778c3090f71ebc87786a3276611e43cc8442902f1f2440b456f9632086c3e4887b12b600643c189c325d225fc6fe82c30b96462411b87ff0f1a204c37d83430ade45aa43dcb190daa20ec400887b110213144ec920f136a27944b8895f17c62612446c5cd1571220e520879f145522064e2920f138121ee36a883b100221ec4ec89d7197226c243dcc2d241e30aa43bc33510df18cc01c4861939224244de467f8cfe27a233ac2df066a00e418f8d6b0cea23e4319882d10bf20cc1944847829a387240dc81b15ad20ce5f886ef13c2483c3ff8813130625744d9922513a920b640b8328903731345b68c5b18de28fc5598c16902f2c6436a883b0dde20043f5880f241e3302407cc13188e319c62b8b671476053490d467585be0cd41ee867508e920160628ff28f8f2a5c5958c6d072e28fa1eec77b239502de2eb87c680370814105801b0a220f7405b47c988ea15743518bd48f8f1ebc3b391ca8f8730dc1e68c168c3f1b1c30f902486f30de4a10479b888e393219ccaf117222ea459e8bb117824b945cf86bd06711e5e1eb83a112c90f5e1eb8029071215021ebcceb07ae278a3c5d26b173d177e49983a90bbd1c965de8b7318e230ec598872518e649a435d82c31ee11d363a68bbc8f1329146298c61202e31b23beca4318be314480b8c688e9328d451b9187147d190623a863e88134094885868506fe06dc33e41d7a04a442c3ce868519ae075a11ec64126d1057611e815d24d213a43ed87d7100a1e3439287490811191e2c882df25861a9c165815915790e361c686468eeb314c61e8c1f0a3a31b23aecb75148a31844dd8b328e9b2dcc1ab8b30882b10546394749879a17ba392c72516611cf660d8c7316e6290c5988c5f15b20584628472598e62dcc7858ad8857330f42e682b88e1b314c61e853118d90e7660d8b7314862cc46348c5f15b2024c1ce46ff924e226446688b111f6354c48946ed922e1972367c85f10aa355c43046cda2562f6235ac3a908ad136626c8b7083771b2426a83610dd214b40dd88fe8d37162c46b815f06a64e7412182388cff19fc4bb464183021904460468d95d62cc45548b23244a2cd233fc987058619fa0aecb11185e30a461e8c3b16ba05747ba82c310f508f65588af1177e2e4459e823d17622f0435d8be282bb2c4461f8ac71e162d720acc15d0d5a1a9c0ac4681a33e0f3485e45ef8bde47242e48c748cff25dc4dc89ed13a6271c35d867b8b92130c8794677879a1f1a33ac6a30f5d19765588a1715e22e445d48b3d176205845e04657a8022efa320c6a5275118fe78e8fb70dcd189e492916d0876159a30ec135135905660ac93a8852305a40dd86e881d73dcc148837f006a03aa164c0c50591174e82185d28c2f013c098460d8da642f477e91db1b4918062fb86d30dde1bc477e90bd1b4a131c5c745f78de2264a2f0c6d30dde1bc485e8da517462adc33a8bb483ef1ad435981f7184e302c9778c4e8bbf179c7a145938f5e1a8c372455d8cb219e423a86990d464cec3d7453d91a22fca06ac45f0dd60354425453788aa179c6b04535963e14a680b8b16894b2bf429a853f16bd11762c388770a9a211a1b5c58506d6117223bc65d1e2d119e37789dc88af1f2422b82fa80531df493c84270051115e069824d26ad10b60ee85c286cf04bc1b343e587ca327a20acb73046e2b62204c40916a9102e88f8f4b25e110265c88b0715823c2c61043fd8b9218048c285ec87ab30fc4488b5c87831a9435183c087571ab42f043a18a8210b41d0439d829a1d321cacd911dda3bac4168d02871b0e3461d83c70796306a1c6c3c90796301a1b5c58523150d9e28883d4832b06d40ca428d8cae26220cdc2c70e1a0a340cd43478c3a32f2196cd9b203e0d3a194c9ef1276274c4ed898713d226e4559896085931054221419b8d56066c38642b9946a30bc5ae8c07174230a215ac4471141066e22b90fe81cf0d9c66640658a4e10d4296403987f200e202dd11f0a5100e601c939900b6039c032869a8073016c0738039033636c40ea42898402081c5e6422f98d6) (ReplayFast.packedGroup 6 0x1e3c273859d074a0f443d6902d071e05341a181ed04750e3e62e890d0b9d0dbe6188c2b1462405c61243338dde283a166c6ef16cd0a4e1498b9e8553012c33c865f0d3211d4351825f0f5d05860cd9289055209d40b0419b84ea29540cd8a8e8597317c54e8a4318e22cc45bf8bbc816f02dc5b642c9840e0804283423f814602dc9fe80b704ea0b0c944819b047e0aa650b8a37148a13242458820847f09d405b928902c31bcc5df8161175108560e1899a83372a8454489fb02c3172435040b79772316c54b8a3f029a205a051c91f1679012e02580a302c20b940cd80b717a623e410a823e84eb09d458d86b9166509d635d86bd18a508fe35686a727260b2c2b1817b13d227bc4a9896105ae2bcc3cc8d09053a0fec4c342158096028c0cd80b717a62c6447c817b0406119a05bc19b0146085405b81f382f619fa05bc04b03e602dc05182150d5a0b2c2c3888d0809074e0e98ace83e707cc10ac19b0096028c10a80b7047e05ec1c98b19101e119a11fc6a70ce1085605b819b014620cc051819b0751080e1c9880e83e702dc051832883a72b1c560890315b9066e025816105ca1a9c88b82d717be1ba20bfc9d7098a1bec4f385cd13c90586051804b0d5a058405b853b02fe066c2c4845526aa085442c419b814605840bf88f90ae505fe10d816182c202dc29d944882c3028c0258b87016e14ec39e865d02c20e3c1ee82a507f608fa051c86f00960b2c05182d705b6082c154817f0336389c2c4816b03e5066e4c6820282ff50540cd40a380961ab4353939302fe475405b853b03a60b6c16b86331846157c98480a283a7198416586a7191a18cc37f93470b060f941d581d30dc905fe02582cb170e05ac16b82db23aa02dc29d86ff02c219742c1838502fe1d94319841d0c7a15948ff417f8b1a4d1205bcbd30097218405b8039009623e43198b9c81d72a5c5508a5514b62a2454089fb15462a3c2e684c31439012e05b8861009609d402a8ce901d6046c1b7886f15e623f41068bf903ea1ebc164833303460b340bc920f100e20243a787dd0ef21d241ea83e10b72461c0bf8acb012630321f0cc4d2866305a199c333059a0f84907880710121f743bc874907aa131c27484c318190f5656383d5237e301a166c4151836290c6388b3115b2024c16643e1987e31d41f08c20866729d454e8a81098e2a8a164cb190592068c4d485390e5e129419282c30dde14c42e5920f046e1ffc7308e990df6138c84042c996321bbc2b782c9064a0ccc5948b0d098e2c922b7ca71152a29ec2638a908a63312c61a436f816e012c02a803901d60dbc3198af3041a07d43d785810a620ca21f8c68d07e24622298c0b70072012c02a863315e603ac1b7820d03ea1ebc2c08833016e03ac1b7804b00aa00e4319820d03ea1ebc5798581075315bc1c9c6ef03ff252c192896e82f331546378531187d02de1c980b701d605e40ff9448873b2ef44018b9e83ff14ec0ff85e0816f0e4c0bc80eb10c2012c08d80b70a7620141d4839d08aa18cc20888770abe308c1d4853b1dae1bcc50d8c6d07ea31321d4c53b17722bc45df8ba9167a2e7c4398bc0873b14ec40288770a764fc4402927b073a0a948cf86f301262cac6368d81042634046b7439d8a7615c21c9c0eb289205e42c3857d0a7505e6075839302f215cc1ce4179872603ac025811b075214ec3198c23251242f47cb87d70fbe3e243a8876d1772285c0bc8b3c87bb14ec59a8bc107ba291a1d4c5d70f5e1d9c1d4824a872703ac47c86750a761bb2075c0eb10c22e746b5863681d721bc0754293852628d21c2c385156103ae154886100964fc40758661233a14ec98489b90cba05844b0934713de0a944168d01267e15ec11b8393142115ee6bb857b1d3520b67568d810af7111c44040eb8bae15ec41680eb0f5d223622289e912c227bc2e58987046e3bda164c6d5107620043ec82c915be1bbc65a9270901f1b5441d88012312483c5ca42c9a312483c4f542958dde203a112cd01044a0a541644573851615ca11fcb7514222d5411f8b3c910731a452181c31779218616e804a8bdf21842f748819472024c608487b87e24892430d189191d15ce29d90bd1b4a1db440141f38c66308c2af933519ea21842b981f30a7621dc5d88ab1167a2f040a68e2c90ef0c84a0845738a7615cc73d8af104262efa430c0b70a762a8c5308aa1151229545258a5b1502173435c82c31e1649a4852416182c2292a42cd0bd0ae23694402885910072bc45df8ba9167a0b0c35d85c910064622352c6f30d4a2b5a42cc6f316da1a963528c6e8347068c54b8a890a622a0242aca9114e21e7c53d482d8cf21964877864f0d46190240dc1351435205e5958c6d12462db2402c53b25191f262988c0c8efb1e1438e476d8a7615ca3b1c3fb123d1a96636879318d10a2e33186790d323f3c3b8828b10950e7633a853b0cba0e74379881a8ceb196433c84750d461ebc32780eb81d61dc22b9c57324f6247c3798c5b16562dfc6364573951e2a5c544859b0ae505865478aa313f62a2452a8a5b02c229d21eec3dd16ed15ce5478a8113f629542b98a5a883b28e45168a37142229145068a471eea111c35c888c87bb318c5bf8c7487272dd45758b6516aa2ddc1098447012639ac47a8d72871f292c1c2caa915b62ab45008b7f159d)) (q (ReplayFast.packedGroup 6 0x2992054c53b05221904054813907ba0e1411b8e9b1c4a35dc750856d110106565aa8b7514b62bac5b28b770426111c73b417d908a0062075c01902fa03ac6cf845c82fb242c42d853b110903ae6cf80ea829b2a5c5dc8c6f054a1d8a075c0190d920a442668deb2726065401c80eb1082153423a8597033605f419e83f30386024c0a689fb148a28345238a430b9a0d0a0a6c215045e05345998b0707e22cc20a6c21505ea05345608add15b60aa4567414d867e172c11b8343183e31840a6921c86871aec109937923110cfe63a8c630426053471085b51c3d0bd660d8c7118be31cc20a8213088e3992117cb2b18da305c62d8c6f15ae084c22382371cc908562818a8f15460854525409396aa2dd452d8aeb14222d945bb80931559070e26686c90b2e37ac0e1823f0dde27fc51d8a09058608ba11fc6c905221bbc11f829505ea0cca19ec6c90a450cce5818b1d1652487c55342f5858608bc5698abf0ee62b32154c213088e211a117c22f046e483c3ff878d10260cf424792b0845f08bc635833f10490a566098c5715a2319c223814d0c4638a211fca7115162a5490f8a48842b0534321417d88a60af401c854d0d9203ac2669169040e4f6c200820101e6442426c803707320eec0be41c38666165c37781a396d229645a88b6315ce2aac5b580938126111c10991d51ae5065647c80191bd6078419a84cd0d920a44422853b0b2e4c2405b81610329066e8f98a64832b2cf45aa8a1116ca2ddc0e1879a82c346c40f082151c1e053493f41578072442c2a88bed0b86065420141399542295452d8aa315022a3c2818a4b0d7617342628ab881d700e4266854d0f4204bc094840102ad012e9338c63188a316c6178459182100666cf8018804f18b401c401980960aa40cd816110de1fc43368019004e05ec075813913d2068c2d283a912ed068e13a81a316222c6c59a8b8d160d068e16181a322de0d8c3ed8774834730fc62a8c75098608fa075c275153a03ac52a8a5b06ba0b0c0d14027803209d4154819b0096058443787f10cda3c646219267004e04e44f4829522de172c3d282c312ed0a564ba8c75058608fe10985c920ad04e61c78b72804f29d45478a9d1546330c540401982c2012c3f8866d10de00e420b819b05522c6400c813902f608fc165883b107e1fac14a85a5004e0a5c8b78b1f164a14a45054027852a11a458c82cb107220fc408883b0fd60954161802722de05fc1b74027864a009c166c6fd13d50a5658c82cb107e0a5414b916f16ad0b2e1c986d4852f1bbc594429596320c9436a883f10220a548b788cb13c90a5658c83250daa20fc40889c506ae279a11fcb1910de08fc1668c01064a258a11fc6ef16d504e600c82a916320584437819b02720f1450c82f5052a169411f83ab058624f214ac343286104e63778a9480330aa458c804b02c2216c01c819b1e32310c3f886330cda0a5c16583e1052a00641f2840522de20fc36a831f17c21b8c09c4405a2422c145058b2d163e0fee2e68b2087cb2c3c5858b011612238c503429585860c941f286d5107e20e414a916f02fd0f963c1836313850a5641f8839102245bc3c2829518710f8658c89751bfa0b0c19286d5107e20e440889c502fe0d5e37e879f18390b2e58c82cb06ae08fc1e283ab058629344f88a4f174229421e2c5cb0b9a2a621d5c7a522de25321abca7d14ee27dc5358b3f14f10b2e53f8a9b14e62a7c4948a86852f2c644bf893f052e25d45728ae315d22e345704297864a1b5441f8811052e45bc4658b6e852f2d4c5ad42958b9a13b438e423f898a2a0a0b0c19b0552012c11f81610a764ffa0b0c04b0552066c11f853b052a0d7405b829713d2028c1618160852f082402542958a760824149829706ae1d345cf8b9117722ea42d18bc085272d845bb8b7316da2d742d18b54847f14ec13a8f1918860a4c933823f07ba0824165829515d628345838b23029a16ac65c42958b9609d414a83c505860eac40e8bbf0f221d721e2c3cd0b962dd45b08b650426494492187070ffe14341e243ab858617342ce881d0f0e1fb44108bb117ba285a14acb55145a307c5c88b7f182108fe29d8aa31542295452d89fb14c22a3c2e682c3029a22720cdc2a90096082414a91690cca23e48c18587047e1fc44f4866d03360e3c1d48b1b1666283459a8b07164647045d043a9871e27bc1b1916f0fde1e221c7cb7515d60d8c5bb419b952e066c52d423f809645a42c3866523060a54104823f05970b2c5b9429580960824154853b1632176c45982ff0fe219b41c783a9052a0eac3778b1d16522c5450488e316050eae16186ef075627842e587a506c631642648c4886c7172c1b143ab902245bc37e8c6a852b2c6414a8b2f163e2c145058b2d167e2c5a14acbf1064a1b5441d87eb05290ea64a686ef15162a544fc8a7111c62a121c7c6ef13050a5e13a82c31b4a068c3c5838f074a0f3438685c924a21ffc3c2871d052e17aa1d2c7c9182d0e3e13a82c303461e2c8cf8681209e1e1c32b82c30b921c7479c829789860a5a0d1caa115122a040d1867b14e90d0e3778a71150a24a454942f58dde29ea0f6ca59197e2d4208ed13b1875009e4d48b190daa50c441d88390fb21fac3c2836f0a7a164c3ec912109ce01143f5811d004e14d459240278586009c17a82c30fb2) (q (ReplayFast.packedGroup 6 0xdc22d8fa1016506560ac80270032006c57982d521c2196433c8699247a117ca51415980320b1c00d85910ede43e47b38159030217020becaa314ea2a745408677151d009e00c801b0412438471386610b2216549b5867911da18cc2fd8f251846157c5e382dd07f24fbc98484911359006e6cf81590032006c47c8195058e18140be81bb0cc6015412f82c7004e177a0e2c6e30d3106ee00d801911f205641638605032a05f435a41a3a17a3bf42758da4832b082400c801b11f20b1c0ac86b50c52006c33186e111f2086c33c88ed0c6611e49d9855f0d323cb409a825a82fb006419a941281431bcc050401b9b3e006a0b0c2c7222a081c0948a2082bb2dec9074159978e006209cc6610d3217d497b40a1942e2efc1cb8af08037006416383352666181400d82450a7609d4984825f04ca098c104916904aa07c49d391150c6e04e42ef82c909fe0d9c88f81e112a61a6433680a10e42266c44189df06c625da09cc209058e4ccc302824504ca097c98f916900aa445409c8599059213fc1e083f30d3219b44f683fd13d104e68c1802785821a64371834e803700641638335266618140f8845700aa23f433c88ed0cc218cca259183126615945a2845e80330064870801a80473d24894401b8032006c59b801b0032008c013886d02b1009e011801b003205740ca81390d1e158c0bd8027066a14ec984878b24ba467c1e68ed115e650ba09cc01b0d8e19c2011c0190036008c0be8139032a05640b081f2833730dc6348c6f189a1f0c8f841958032295c00d417d8032006c011813914ae056458c817d02f60b2c41d8801032a068c0cd8325241e0a5a0cac17b1632075a0bec0190036295c0ac802302c304b4313413990de04e20acc6c90d9a4c0a09cc0230032006c2c58335117a05640ae90f90fe64a3409c839c82bb0064966801a82b3006400d858b21f214ea011c0191aba006400d833502b208f416f401b8032438401180390c5a00640118161032a006c0be886f0dea05744e381bb183e2c1c60d8c2106c619b43f841bb93b613144f483cd0376476c2738ac918e906ee0bd86c9120627ba0bec02315fe006a0aeca5514b629d45408a8f153a0574550401b82c20654011801905ca006c0dd817d038a2b045638acf15ba256492a8ad8838b05f40dd801900460654172801b02c200e431680b713de071460f8b071822301c60d8c1923121aec16184c51efd07164f7823713b6111c0e18b3118e230ec16185cd0d7613147ae41c390f617ba0ddc01900460654172801b007243e436f886f08ea211433c86a30ac6193c328877b0496008401a942f08be288c1af401b825a165400d825d10d206ec0608fa3143d06ee02880a682c300648708023007218b40b0419b92e20c944a64161832a05f4011801910b6066c0f681d5063e058434e8b570dde06ea0b0c6ef0032008c42d81ed08a60af494d835503aa0c7c0be81eb033606544ee81c3038a058438e93730f0d05860b08b5883871adc16581c303a61df441c41ed82fa07ac0cd8195163205ec165883b0fb2068c19281ff12da25c44b5851d12d1068e58c86ef034627720f5c1952819075e37781ff10a906ee59386b30375074e619879f1829070e35b81ed16b106ee586879f1605068e4df879f1365066e0be8023003204b42ca91230cca1a4c12e88691f460144961419580323574011417d90de008a0b0c53f1305006e01c812d0b2a22942a6801a82bb1724262887e816f0a4c5aa8b5d16ca2dcc6208b768153303c4528b8905ae2bea011cd9f0152006429d90e1004602dc19a80eb261233d44cd81f30f3a118c9458efd233e4a243798447165631fc63641398d4a0a4a05bc0190ede075c6cf80b70032008c3b78af2816f02a400c853b066a03ac8708023016e1dbc392813919ea4c24232825d032a058408d815d12b6270c3c989ee82c31644323805110d1008e00c833501d64384054853b0cc2424c46d86290fd233d401a803300460e7c31985430ad20fe41049309066a33ec73d93470272094476d8d091d3e3f3c76f81eb04f63e8c0a0863b01d2125471a8df51da200fc15340eb8dea22f205bc339177902a619a801921c2242c32c86790cea0a2401980230736097c34c4093864e4d2200cc0190f3a1b2404984d5108a367c37480a9007216941b88633110e086487640a98032024c81286850d921ba4422833506fe2f6c0de91e50375024e6cf80a910b602a401c80eb0032114c0ab8633057a0964049884d0cda02dc4f689e912a646243ff880b0dfa25da05bd40d0dde277405b869d164e1acc10140b793ba1adc10183bf0389024e054801908a60af401c825901d618cc0ab82250f3a1b24231859922d2024c05b89ed13d217240e985ef0ffe2024409877902c205f45169225148d05f61ea8977098a0b0c906416198c6220418d40b78152006401c863301d6055c05b94510dde07fc5178a27147a28ec359879e816f1bbc00c80a902ae089401c84530c660af412c879d08c61b24075819b0b3245a4049823f07e60a440ff829506661adc161880f0a5e071419e85c9231213047bf409381261bbc0d18a0e81530064364817d0a7602a420480b7130e14ec984833505220582054c17d00321e74231853b26120cd407586c9204a442c81993a501820654054866503361a5457c419b83e2) (ReplayFast.packedGroup 6 0x6416280fc80a3012c0378019058a1b2c357801b1e92014405c86650166445c978847500420336221863680a300643658f49009601bc16286af00364e648b68505208601442f340b39f9a0352010d04307de00842f3405186f60332025c157009600640598563139a01bc16286cb0d5e3c640ac85dd24fa112412e820d02ca01449d4906d0911056678c80190d960b1423b8af30045055e05981570c5a15920abc0190d9602cc2b182c50d5e2124297806f0b8e006c9cc8f9f063e0dec06686e50cda04744f49267029727bc15c9243137104760fb86d5107620042f689b50de22eec50a8b3b175a2e845d240d59ec609ba05ccaf30aba179a025c04b016702cc05c89250d2e035207ed2171ae9035600c86cb273201bc16286af0b8e006c1bd80cd2596035477e919f25120ad46d240d58dde1bc477e8a1316722e8c5c78ba1175503362f1867901aa43ba05cc0190d963d24059856700de13e41ef8c88816701bc00c86cb058a52cc8218f4900b208342ed93e6815729743788a688143231437f406f80320b1436590c4803700648a4801903e21b2c532801b04ca097c6d340698dce0a44037401b80321b2c162801b10620dd494a9337063a1a1c429401b80360064365863e8037360c00c86cb058a006c35481f123963dcc06985b280b700643658474809710ec2b2401b8d964f249e7868b21a1006600c8027058e02ac00d8353030e45a400c8027058e006c0558353030e01a400c801b0156009c09382c706a606048b380cc8037006416380ab065a009c095801b0d924454050824310ba0c1488f852c804f006c3648019058e012c26a929d004e0d4c0b182c7222a0cd46cd93330a5a447c3aa404b80320b1c0138b8b0095009e05580190166090c122802700361b241639115065a45a410383050412016c31681610ad211ca02dc9cf004613ec02d40ab80324ccc055801a8167006c3648019058e44540508b8b06a60cd499980550c0a042416084cf1159028600d86c900320284055d2c7066902861639115266601540f8830511fa1abc45685d70eed009e013801b003244540ab8deb058e0cd43018209266608041038305058204c430f88f709b1009e013801b003244540ab8deb0d920b1c2c2812509aa39bc35780ab0baa21d2013c019003644540ab82c7004e012e3028bc6804f006400d82c7222a055c6f590251b1e44242bf80aa8037006400d80271272006400d802706d2012c3b882d480970064163801b004e0da48b3911514ce4022013c019058e006c7b29195004e012c78c85db0ac605ec78c82c7253e09041ae824504aa11a401c841706d23d941c0833704c6097c1cc90651eae114406d90c7072a0284417901b03620ab46c2404b86d20b1c94f87710ef645d2013c019058e006c7b29195253e4ee401c841706d20e0488a8337004e0954104826304be4fd41cc831f05ba4fec83287f10d061efc41582b101b6012c2b1817b072a4a7435880a100ba33840388487105e1c2474781b123c60ab41408e6c814333b465781ad0559012e00c91150036009c10482c7253e097c9fa8369073241949fd87f11056036c34182b11eca00e431687bf0cda0b74131824504aa4654119841707020cdc27082ff253a059c3588033294e012c05980a117e2057467740b3872a20bc0d882ad19da37bc6e18ebf19c2144c1ec404b8a5e012c050c9e902ba27ba025c2cb107e2044233916f12a20b3414b402780320b1c00d929f004e4b241b48770804f0064163801b253e07c41b48399004e20a43b8824c804f4fec0ed8369222a02cc10b86ea8037006416391150036009c0af858b11ae0d4c7b483090472087c96a864d0d361882013c01b01420d7407e80b90032012c29d8027058e0cd4999811d0d8e18b45fd8c230abe0e349848ed0823b02843328019066a4ccc07e82070096009c00d82c712660b044e78351192a071207ec0a105fe006a05cc0a11886006a059cbe91b25028601380a100320b1c055c3351739028600c801b06f2009c12e8af3009614ec163927511fa32341a0924b16260334a24409381fa20aa025c02700360064163809311ee197c0b182070095024e00d82830cb2006400d802704ba475463282c7233a3234025805521f21dc41bb80931b4e3e142f0928d01420cec1a940a1869202843e340938cf21b1c3168aec8097006416391150492116c1a6865507361b8c2bc40278cc2006400d8209004e323419a8cac804f006c1418019058e445400d82990bae1abc013820b040a196c646836b17de082463280ab0cf21dc4476834927662f1c16e856302f6012c98480931709012e0f08e7b1ca236347728ed71c6a05cc2ff8936804f0d3437193828037006400d802702b20654059853b21c2199437a804b04be4c7c19a856302f64c2476d933303a6046c4dc89ef098e271a025c01b032a1bd4332916900324384163802701660804103815918ca459c88a83530296056c0c4803704de0a7415d82471056012c45d84072029012e29d926702fa18dc1ff81d5017206ec0bc811d074a19dc02541d5888a12ba0e9cc1b18be111c63941bb8a76066c93380b903a6012c9778575160e2e440dd8c1e83a72ef46288c5f166231c478381bb84621da43f640b9987e30ec617920f25e615d2059c2010032081c163911511ee02e44f9815b0dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x92c06b90f68033253419389948023367c00c80a30022438402d801900221b2c0108023040245a4532819111724f6a011c021002204b400c86cb058a008c1bd91ed05ba0c541b6812b0236016c05c90af0982180402540238032008416e80110256049c0558019017a3cdc36582c506f647b40178205264e0c642fd85f50c664c3c905813510cd008600c801100b602e436580a9004200c40198af504ba299437a8665016622242b186371686110a010c019002202dc36f80230d96016c1008a650166081c2ca858b01523e7c05c82c50c6e008436582c5228e0bf403286a900d20aaa010c6cb0ac6102c01085d30885008636580210885008e00880b70b2a162c36f80a900324e6402d80b906f647b436582c515e64d1c01184df0e6201447e693b50325014606784c10dca19b434a805112b217dc050405180a2053c066806e819f130429786e50cda0144066806f1835033677e92891b4a1a0445a40b780321b2c46140a9803202dc05485f51b6502a600880190d9602a405c856327320b142fd8633019902de0088e270b16082400c939900b602e406780c7016d033e00c93990022081436580a9058a02e4464863315ee1594066c3f9056e206a05cc6cb0b221dbc71380b90256083401689f481731644892872881570b7410282090d960b1457b88ad0c9204ec05540b7811202f40f281928157215c07e40a3850e20c2050c0b71b4901463778bb30c1a1bc455b404b9b4a1a040d14011803245246cf8019002207bc7d3826c8023004400c86cb058a012c16e83190c0635940fa8051014245a410484fb0bce447c80940a183ea0154859404b8022006416280a1009608241038201014645a442284d90156358429b80cc815721143ce87310d9616647e280ab005e410c067848881571b2c034803701560aaa051c04b00320b14100820704123e7c9cc8011139a442c17e81291e7e0aac05e842c8097028400c93990096028c05c805b27de27a44cd86f3029a258205ccaf30032004406a93990d960b1481292330cda19e401184c1017227a403789db12c227bc0e1898681731bc40ac40a380220064398804b01aa05a49cc80a1017202f40ee85c3110a022490381250995012e00c801127321b2c0258129023a1b9433693ef13d227bc051815d046e258208ec8450021012e050811d0cc2467400890250cf200649cc80b91b82012a05bc0b713de08dc0ae41298aa218da092c6330a850476319856881ab1b2c66d89a71f3d03368a3902506fa38640b290ec81730b1457b80ab0b41028600880190d960b146b2845d099a028410481f5015602e448790430f2a2324011808d21dd02e62a6863681571b2c457813d02d20df418e40a18022133422e8019058a3594365873102d222bc0508af3108a008a050c4cd00320b149cc8af7228e4bfc09c40118022006436582c500aa0b7410e82dd06f61b2c1628129264e367c8f640938d2a024a028c12f0252242c32c845b0dc213d4357404b91161bc437f401b805a00bc2f340118032006c949801927321b2c162804b017200440668f9f0cd63c5c0f080a111f20d740bd80510522367c1bd86cb23da0c741be80ab019f19ac133809f115503366cf8011009603340678af304ba169426f40cf819a004405c80cf0c6d033600c80110172086c36582c50c660adc1fc85fb0cdd028617e914680a300ac01784de8023367c05c804b0036006436582c500220824103820100a202848b486650b3202cc26e84db08160fbc06640a18402081c00c86cb0a2201a645c921280a300641628011041202e402586a900361b2c09288b300a2445c33292f101660332008c01927320044050806900961aa400d87af02f61784a23819a80d302840088019273202e402586a900361b2c16284cf09a60dec3d791d523da0bb418f885f02d6078426580692361028600880192732012c0508299118a2212055c4cb2889028600880a10b32389a050c01927320044025801b09a2134c34480a10b05004605c804b024a035408e8019015603549cc82b3002102ae00c82c50d9602e406a820b222e4bc431980190d960b1488d807d0c39004600c837b01724e640088c9d057d004631980190d960b1402586a90172049406a820b222e0ef497889cd0ed60a449cc911b00fa04d400880ab02960a944c440d581720064092804b003603549cc84c10b1a14241e18c87065231dc2f887ff1f121bc44c8898b133224b45a78978829f2a740e98e8e82971bc4557411d95e623a206ac1250d5224043bf86548173367c02580d50ac613bc8b4804b01aa158c26984cf0ace00649cc82c50c66047447c86cb06f602e48f6831f264d047600d804b0d521eba06ac14f0a5e012c35484c1003600649cc86cb01aa055c7cf8f1918861ebc18f86e50cda04740a589e8823b04740fb869f0daa20e437889970b9205fc5cc415993162664496899713220fec4bc415780961aa400d801901aa053c579825d09be1ebc10d8300829f035410740fd8d520b14176814f044103562ab8c870c6d02e62978069065101be5608c1f184229d45c8879316a901a63788bb3172e203a028c8890ba5012e6cf804b00a201bc00c82c50d961abc00d93991e9202e47cf82070cd602cc1ae80691eee008c2059043019901a62f1890b0cf201a401b40b995e60a2c2f3405180a2) (ReplayFast.packedGroup 6 0x9e404f8e7e82af39f40b481571cee0edc0bc8d6f01ea399c13c82731cfe3984056809f813e1ce20bcce7d1cf212640bc871f0faa017a0bcce7d02d2055c73b83b7017a058c66480f901ee399c71f827904e639fc73080ad0c9611a47ad88510b1236fc9f081f11789058e73c8499029a036c881816282d705cc70d4163829a1ef20abce79093205340b587cf0f9a3ffc3d587c10e2e058c73380f501f2055c6b741639cf209dc13c82731ce239fc73081791ade058c45b8ded0ad615b40b788631c3505e60788cc91cfe053473c82271ce600fc23583a302bb1fe40ae83d082d7053473c80db096e11b42358d6f1ce603d4733827902d505a673c8e7d0932002c6b780f101e6017c6648e3f1cf2053406d800380ba1f3c3e58fff001e000c038405f829a39e406d84bc801739e473e8499029a036c06280810016379402f81af0ffa1cac3e587fb096e11a4238846d1ce639dc792856b0b3e142c2878165a2be39ea005c0811cf239f424c80db018a030c05e800b1c7e03dc8348cc91cce01740b4806d0162386c0b28e7082d7089c73f4165821e332401d8e67029a39e406d87bd0e161c4c38b87d502ca053a0b4c14d1cf2036c3e584b702cb06842388e7f02c7089c7394161999200ec02e8e67010239e424c814d01b6030c2368051096e095412b87cb1cc201b405891cb1c360d24738400b810239e473e8499029a030c0b0850b02c61e8c007805d0002002c66480f91cce059473b846d00a2113412a82570c7245d4730416580ba332421c8f4682c7053473c80db0e121f2c25b847108da39cc73b8f4708664f0c66441619cfa06940408e790932053406d81630ffa4bec3e5856b096e11a4236816082c706fc0a6805d199210e447088e50a36170a0a6ce79029a39ec2128e73083e39d406291130c26089c37241619e4a39da0a6c15f018a05843078f61029905860af80c502c239cc88986130dc9058673c84271ec233220afc4171cf20d9473a8419267239ca0adc3b120f1056639c8e6082af1ef4664414f8132025c12b816f23ae39820a6ccc91cf20d9421391131ce5052e169883c828b09cc03740cf899a033ca1e413f803225b44a483210072263a019c033025204e2019c5d12466170c20b801b1caa105c1f38033082e0f9c66c8636806704d408b88a324061b0c01984d70a4e06d41818140827b0214874413b865e007209cc01b002504be2f48012825b3384038412b828620340a041258d7e049476541298c6a0042093c0c301820dfa092c1bd06c1048e0708c08823318c400940fd892a11ac7af40e5883212e2064c7350f62144c251941d0399031e01f8071280a0394721407d836e3b2a00ec039066a18ac07e8039066a007416e8826803b03f40639115007203241bf802b028a00b411180bd03ba1b3c01c83350db600e419a863100720cd407e9115005a088c00e807d0232048c4334119817a031c0ee80c906fe00ac0a2801d02621b3a07ec039066a1b6c16b8039066a046409388f9024a03f2093c2d7023200e419a80fd00b21b6486640fd85ae0fe408c8039066a03f40094125a77a42d436c88c882470b6409780fd11f216ba08ec01f0655046601c8631066903f609a86d9056d03564a080b78de6252a049d1cf0dc900de73a84a31cf900d603d8f2b13f9006600c801b8c62004200cc019003621f200cc0350c5200d400d891d0c56006201ac31f006a03f47cf8055040a00dc2d0403581fa1b4400d831f006a247400c888f0c6a07ec36e80b7012603f418f86d1058a0c6428b80d515e61d5205bc0fd063e006c01a891d003207ec8fe92a70cca45a405b819123ee09ba07ecd9f002203f418f86c5058a3e7c102811881fb247400d831f01a6006600c89e881a71b14069405ba64a4c2c7c940378d52176436882cf00b600da06ac6d101a902363628d20806b0b14671401b802200d406480c7005600b436285e9063e0b1488a811d0036223c0a1932701a60c5c308884a80370494015801d005a08347cf8131023a0b1406380bd011e0224046808b0d8a07940cb922127b61b7431581230d2a47dc32983130632006c07e412583f6048e01682c5019200ac362932720ba478208ec125273100d636285e9063e00d4447862b01a70b140698f9f0402046201ac31f006a04743628f9f04020b140914035863e047401a809387f208041038f9f058a3cbc2b083050556186409f8127016e45a40c6819101264782093c6c51696182c9a94125858a1b1401c81238aaa18bc08c4035823a0c7c7cf82c9006a0b1436281fb0c56046208ec6350239034e162825d264e3e9c8f6831701a6050a08ec31f023a0b142f486c50dba15845ce82c50d8a3e7c579812b10ba419c0fa930f0631047618f85e903f618ac162837b04ba47b4324411b8de6250208cc119264a0cc49934119862e0c5409d885681fb145c86540d585a24d4a066c3cb0199033e09e85e4819b0fd435c8f6d0fb6204406686e481671b2c05940cd8cda19ca05cc7a705e502de36882c504023e7c499860304223e9c18c40b386ea348a055c0ab1bbe06bc71b40ab834e06ac6fb40278da6009a034c5e900d102a60fe88368147134443240a182460042037c0ed204d01a61e4801280cb04640fc405b827a186a028c0e30645012e3648bea805f1b4c0084023835e1d82010d38311da)) (q (ReplayFast.packedGroup 6 0x42a6855b135e274c2388d6f05de013c053924d281103ce73c850b01b6156c14d84fd1ce600042388d6f05de013c1748e3f02de061470d80f31e6e3322079c19f01da501438787590b76071a06dc4fd1ce639e4270800101b639d40128f47199239dc213803f01e3501423583a301e1036e27e8e7309f639e420c80da81e348dc38540db800226742388d6f009e45a405340c7a3c2159a062d2a91391030e03d8cc881830e8c1e740bb8846416c3de40b5a02238fa056cc851e621c0204fc04700a1026e23f86e081333cac6644095a8b63322042c3b3076a3af202fc0e3284a025a02acdd11bc901460008f36802f11c428f400f9cf6002e2208727000300046b780f1199203d47338e7d002e38fc73c814d001e3984131800a801f01740428144801700046b780f11992017407a8e671cfa005c71f81a51cf216c424c80510d561a9c35680db018607f4125834b068a386c7388083070e4f1a000ce7d002e38fc73c85b10932053406d808100aa12dc3e687cb0fa21c5c3ac800b0392025c000803b001e33247b18e670542026a005c05f1b7e005c71f800b018205bc0b980ac80ab39e423880551ce5017e73c8e7d002e38fc2d88499029a036c0208177028239cc02a8bb7012d01560058e79018a11a423690f71ced005e73e8051018a0304061864501f635bc73380171b7e01543a2805f04aa095c08b8e611c3606ac0fe824b02ea040c84d405f80aa1c6406080c3018a19146b780f7199200ec0058e7901b644c438180991ce639dc23490f680ab030406180c50c8a35bc07b809f1991005e16d8050801715ac00580171c36017c6b781751b7e0154028856b0016005c70d805f1ade05d46df88eb02de1aac3538b4080bf01442b580171c36002c0798e3f02e20b6c6df401780a2002c0b78115018244fa005ce791cfa1264028814d01b6031c6b7812b1c7e03dc07d8cc91cce002c2d4805f1cf639d400b80b51bca02549e881111c35025601d805d01021d147ef8fff0e3602ec3dc829f0129044607d8e6701ee33240a68117106902d6088851b1ba1005e02f8e751cfa39e42d48e7b00a206ac0d781b11c3637947388307232d002e0958e3f01f603dc0638d6f1cfa053c05a800b02c239d400b8e76829f036c73c814d1cfa12640638d6f025638fc0ab81411ce601442cf850b029e37940888dd082af1fdc3e884bc829f39f4062850b0a26143c0b28e74828311c45db8dec825739f40d28e790b62036c0e38e7d1cf2053466e875a818f39e473e849900a2036c06080f101ea03cc6648e671c7e01742d881a5018e04ac738838704ee07243a987f500da167c0b48e1a825704448ee40c79cf239f40798e3f0b6203d473380f11992053406d80c51bca12b43ab87530eb63ffc06487d5018e39d40d08e732226183c73f4123887a353a08bc0510d561a9c35680c304aa095c1a58e6081f33ed473d40bd892a39da056c2fb1c3501be923871280a339e40628e7d00a216a473d805f1cea10d4030811708260a3c7a64061886a146428a8a0480bf030406180c51cf239f42d88e3f0c8a35bc2d48e7b00be39dc030846908e239cc1d885fb08762062030c05f1cee030406180c51cf216c471f86451ade03dc66480fb1cce1264030825504ae398439c91751cfe18e413c8e0521421f4a030c0c10186031473c85b11c7e19146b780f7199212640a680db284a208a02fce790b6238fc07d8e670182030c06286451ade03dc6648499029a0e9c236805f0e061c6438a8ff50f46093c2cd844a80bf39e4236814d01b6030c12a82571cc245d431c942a80a339e473e8499029a055c73a80611ade017c71f80f701f63324733803b002e39dc236816100a20a7c752401781ee332407d8e6700de39e424c814d01b6005c25b87cd0e2e208c12a825702b1005e07d8e670102018c73c8499029a036c06280c1017a11a423880ad1c3239cc73083b121ee09cc2308639002e3fa4816872320d606ac6f280591c36043c095401784ae09cc1d88063047607a400b879509ba03e409181ab035e386c0878de481f33fd41fb850b0a263a5c93b8de480bf02040318e790932053406d81a500be003c7fb87cb013e12dc664846908da11c473b8e73009a10fc0ad405f80de39e424c814d02c6332407c8e6704ee09cc7388e6100be1f3c3e68ff50f821c5c0a08e77074e11b4127830d0896144c70d856b1bca0d240b641419cf2036c061864b015a07c48ba83ad04aa0d240b5809a815b11a423880ad076239ca04fc14d013d01be73f806f1cce03e466480fb1c7e053473c8dd50f9e027e7ff87bc80df02040318e790932053406d80c501820a7413c81a100de1f343e58e3f0e2e1ff4058806d01ee06bc7388e1b199205846f2803b1cee043c0a7846908e2050499b8e73061e4fac7a4879480c3055c73a80631cfa053473c80f501e6399c71f809f1cee021c0308e7f04f201ba030ce77074e03cc71f80f51cce03c466480631cf239f40a6866d00c205e47394061807e03f423587cf0f9a01843d587c104e605720bcce77010e03cc71f80f51cce018c73c814d02f20514730417980a6098c483409f9cf212640a680db097a03cc71f80f1199239e40a680db013e000a0b4c50b266d027e07a8e67018a09dc13c82731ce239fc730864b013e11843718fa0813f03d473382731cc2) (q (ReplayFast.packedGroup 6 0x15c0b7802b030207440ec8e1b0086379483e927726de39e40428067006211a4236918d1cee023c2328f25019e23c42bf8bf880cf39e4664842b06ca146c73d4043820a069c66480dd00ba020473c80670e6a010c09b8497092a142c73a8e7708623d1a033ce79199200ec06e87150e1246dc04b87bd1cee11a420b842b06ca0ec473d918d1e8d010e0d387350e821ff47ee91ab04e20d64170833706fe39c201ac0b50056009473981230b2206fc2e24025804a037406f80b5199100960b7802b0b4e000401a8e7b008600949b28e791cea105c24b8140808705bc0338cc8806b05bc00080351bca010c033cdd91cf1010e03b8cc8806b0304021816f00ce1edc38d8035012e39d4234846f1cee44ac7928aef0055019e0b7802b0b4e3d443ac8747095a386c0c08e3e806b4e2473c40318f7a0374883402b805639f2016c7b10e6a0fdc00a8136805700b473980311cf639e4015800101ce05bc0338de500ee332401a8e3f017614340454035806a019c6f2810701ce00c473d8e790b5200b473980570302063483e92771c3645fc43c808515ee27541f786e10ada11ec73b40bb8b5a1d6472b808a80cf39e40188e7b005a39cc01580bb00ce332205dc0311cf6143c0998e790b5200b473980bb0055039e73c80311cf616a40168e7300ae00ac01a8f331bca143c0338cc9017710cc29589ca80cf105c033808b886239d2033c0e9035e3d540648cde8007069407687cf0fa2000c7ff87590f7a01d40e58d6f0546012e7fc8e66805b00c473d8e790056105c0008e7d0b5212640168e3f0096379403b8cc9280a0d6c389816f0faa036c7af404b893216a4287814901da1fdc3fd87d10eb612dc02584ac805b000405d8e7d006239ec73c802d1bca143c015806701163d4473a870f280a10e4664402d800206d403b802c8187455c3a3402d999200b40ef4051999201260248050809705bc06d40319cf2000402580310229022e17187c48063022c71f80310185036e000846908e20ba46b740c39ce6501438987d501da00ac20b8001018635bc17485bb08d212fa061d4050e261f54076841721f603d2018c08b1ce600040b78dd9006235ba045c43b0055012e73c802b009601b621d8e728097012c8088cc88097000402e80e9280a1c2439a8741005a07840ef8e7d033a06d40d981b70932379470d80e71ce21d1c0828fdd00da0d644c1859b02a900b60b7818b011500ae01a8001005639cc01693651992012c71f85610a1639e4a0287090f621cd43e28e750a3637943a380bb9c360604753404b805a00ac739804b01ee39e2025c04b00720a34497404b80024d94664802b1ce605bc73c804b011737646b7404b837e0004018c185032209a4370402d9cf600d42a192031cf600d4312402b805a00d401586251cf500b601580350ac100ae01a8031024600ac1f386310ad100ae6648e79005639d4210802d1c7e39f42d889a4805b00ac73a850b1cae3d440748421092e00b402b8035018604c43dd818b0e261ef46b740318a1600ac73a8e7b00623324211804b08d2022c7a88e79092e02ec0748e3f01863fd43e780fb096d030e234802b1cea015c01a8001049e0fdc73b800922e201c46b7870b01b61c5c70d80970e8e05bc7998de48177125c2118bfd0f9e3fd47ff83f70012210a025c02b1cea108c01a800126c60ec473b80bb049e35bc3db82ef22ba06143ac8e3f02de386c0cf90bb1cf100c602b800100f500b6015810d020e00b40188f3f0095022e72b8e78806300b401a811d0ad21b0c2f99304805b00d40158e7500ae00b42b08e7a805b000409c8423018500ae02b803520920ebc1f484690116386c0158b49006203fc08581071bca00b42ea8fd7260a1b046118cf0805b069c1d791790822103c84a83ed1cee142c06b84931cfa1d1c2b687370e861f040aa844f066e094c435402b806a015c1d79049022200b401586292415044601a805720920ebc3f4408b806a015c824808b02120ebc3f48b4881b7060401c81e28183143c73e40b9a80a1c4c3ea870f0fce151407e850b022100d605c80db1cf639e400080c1084a10ac7398cc909ee13fc01a41179cfa16a44d240c1827202e606d8e7b1cf202e40958e7322f6045c73a80f30181045e21c8cc9280a1c4c3ea80fb01fa39dc9d98f250c1e11a473f849b1ebd030606d812b1ce6105c73d8e7909c2045c73a843919920304a024117825639cc20b80db1cf639e427087c5022e1eda095c0b9082e036c73d8e7909c20f6c21f8431199239d40958d6f05de38fc2db80f3139504ae07987bd0183045c38740b9882e036c73d8e7909c2000428580c11cea02e43828f2b025502e606d80c11cea210428584171cf639e4270800105d235bc05c8e73087e04ae6648e57022f1f9c2a280fb8b5239f205cc7c5008611c405c40c19082105c73c84e1000210e42188cc91ce645ec382803f280a3c94174870b1cee09ac3d480c081e7143473e40db9cf2138400084fd1ce6036c079846901f6045680e8cc881f703dc01f94050e161ea417980f5886a39d206dce7901f611a406d854f01e904467a38e7681f739e427e8e7301ee13840009365199200fca02870b0f5204bc1e940f7800210642138e75004a332207ac4fd1ce600042388d6f05de013c7c080a719924934213825a81e703cc27e8e731cf2) (ReplayFast.packedGroup 6 0x17e0bb801480af39ec0048dbf199200f4a078e788063416c0384023876212c47924017883e008c73a40159cf2038c0048dbf008200c473d80571ce610942728ded002e1c6400a80be80af00c473d8e7901c600246df804100ae39dc2368495012e1c7c3ea80fb0975015e02b83af006239ec73c80091b7e01040118e7d0b52126402f910508d23324792804d086612c202bc031001236fc0208e791cea125c73d80011cfa16a48828098806339e40048dbf008200c402b80731cea019c7da8e7280cf125c033407381c600246df8041086e146c73e8de5006a040439b87171f7e37b404b81211ce611a4270804d216d015e0188e7901c600246df80410122015c73a84371e8e39dc2368495012e1c5438f87a30faa12ec0398f351c7e16c473e4073886e3d1c73b8e791ce6122445b8e7d0b3626ba02bce79001236fc020849700ae39cc033c4710832017a02bc031000210f403f40319cf200246df80411992376473980670f7a00c4384871308da1f5473b802100da39d473e80e3092e12f46ea80c91c7e015c6f2406d885e3d1a033ce791992376473980e3082e0d9401183af1cee1e0473e91b708da1c6438f8fed0faa12ec2d38035055e4b0201ac0091b7e142c28d940b1bc9008621d850b001236fc01080230a3639f46f281af1c763d4438787bd1f6a3322010ce79004201b4664402181c6019c73a8497001236fc020850b1cae01c43998fdf0e121c2c3d8871707ee005473e80351c7e01cc70d81ab02ea326c8698097106a0544270856b08d2095419b9291257e0f9c5468020806b00246df81770b6200d2039c50b1cea019c07180091b7e010403884970e121ec41fb8015014637940dc8e7d0a2e018c040808f0002366c05584ab01b201cc13880b11ce102ae73a80091b7e010407180710e12018c0408e7f015639c414280b08157432c2f980128147395c04acf5100ef073473e406d800201fa033ce75083e03e41b24023882e000473e802300fe01b2011c417076212a47a380771e4a15ac2bb8e790a1600246df80010932019c6f28023096a16c425980751c7e35bc0c1915c80cf105c004851b00ce241402683e880ef105c7a3850b09520004234847d1cf235bc071849900ea379403f806680eb02040048dbf000204040d787b51c7609c439b84510e2e214471f406d9992105c7a3850b001236fc01e8e1b00da11a423e8e7900ce35bc0718de502ea030c04b406da2f23c94475862907cd015e2d381b50002225448e81e480a3040428992810399013e3d992d9214500964548024809311a423683e900a635ba021c4311cf2332473d842b027100fe21b8726804b009473985a71cf2002c664802b1cee00b621a8f468057501481a80fc804b00246df8e731cf239ec21284e50b4e0094664940501721c4c3ea80fd1cee18b49d940259ce639e473d8425001236fc2728439133d0026015802500da0024739802d1bca041c73c80db007e31e466480750c2e35ba01fc58d0332294a016ce790092332401f81091c3600b473a80091ce6010ca02849b0e1239fc39a8e150a161d1a01fc0091ce601b473d8001007e105c2149365199100fe02b8e1b00ee014471f80091ce601b4012802b0b4e000401f870f0eb21d2c6b78089009e4a3c174813101460b2203bc0091ce6009401580011cf2036c8088cc900ea01da02bc00900da009402b82f922f6513202bc06d0b8600aa01fc03f108500b6000806d1cf60024739841b07e63e2c09c400980da39ec012802b0b4e000402b8009023e13fc2c28d6f012a39d405a8e791cfa170c01b80e30a1a0be479980ab1bca00b481440b5812a39d40368e7b083e39e204ac02b0012163c27f83af08624d8a004ce79001239d40368e7b004a000420f80b50f9e3ffc04a8e77017635bc3de8114817711f417440b5801239d40368e7b083e00ac2d38049199202d46b787bd0e1e1f9c01780f30a8d02560368e7b083e3fd4079824e80ef01dc6b74085887e04e2004c0570002025473c80091ade02141d7805700da0094015807508d211b473b808f09522054792843122262d2485a840d0a02149203ac06d1cf610ac3de87130faa037401585a7017612da004c06d1cf60094000928f05d211f42348e791cee125405e8cc901d210ac05a87cf0f9a3ffc3e0807100ea00247fc8263089a089c0e740bd80da00ac2198fef0b8902160368e7b000203fc08381091bca386c0d380851ade10c406081370e7e1f5405a807f199102d60128e7900020ba40368e7b0056169c074842b0075021621881071bca042470d81a701fe01b473d802b0b4e030409b8fed1ea21d5c387874b1c7e3fbc66487bd085639e2036c025005601b404280b5017a39cc02b84fd075e2d2482493630216163c333848d282e17547eb40bd9cf2000480e8cc9008602ee24c8e7c816b10d4036408580560004012807785d2163c798928e80db0004015901d1992169c73a806d1cf20d9424b80e9008639cc27e807708d212dc3e78fff0f7a35bc2428f1680ef010c73980e9004a00ac2d3800122ba4d8c6b783b10f7a39dc389846d297501b673a8e7900024074664849700da010e012802b0b4e036ca0290351ebd00ee234847d017a12da012c0251ade062c490802a804b00ac0128920806b03743de870f1cfa1d645624025806a332401d80251ce6)))) (q (q (ReplayFast.packedGroup 6 0x44c062400b802e01ec00b8439001236fc73980031cee39e4235800b1cf61394212801f17863e04244401f9ce6000c73b8e79001639ec212800908d6359c18580fb1791005e0af8021001e38fc0b780151ade39e400b801f01d2008a00fc0031cee007c73a824f0f761c4c010800f1c7e05bc00a8d6f002e00246df931b00473e946644021803e005c73a800f1c7e000c73b80091b7e39e40108f3b19920d9401e80e90061008673c801f001e38fc00b8e75000639dc2d38021004635bc071846d1e52105c7b0804c8047321405684830bf9008673c80031cee39d424e8cc906ca003c71f80031cee00246df803d01d200ac0388e730e261f5425b846908da1d7c6b7401f8a16003c71f8017001242146e840179cea379400b85131cf9005e00f8017001236fc6f28101000639dc73a83a7093a018c0078e3f010e008412780230e6e1f0438b881f089a15ac31c8e7d0ada386c013816f030635bc020809701c2027437c8e6704aa07a411a92a51cc1009e0078e3f0366105c03c8166804739d46f280091b7e040403b4021801236fc08080950f6d007e664801706ca00246df803d000639dc73a849d1cf203a40378070802f379473c8469000639dc0078e3f08da11ac6b78e7300a61d7c178816f1c36069c0048dbf0202000c73b80170e6e1d0c0a9856d1cf9005e0048dbf020201dc73a400f800239f40d28e7900ce03b42d88d6f004239cc00b846922ba05bc0e38757001e39e40338d6f004239cc000801708d2457402980a7003e000c73b83af009219a41f5401780ce35bc00f802300ba005a011ce7d1cf216c407680031cee127c0d2808720ee019c6b780211ce639f473c85b101da000c73b849f034a008c00782271cfe09e413f8e671cc20bac0b784bb1586071a007c01f00ce35bc73a800f1f020d92007c0031cee0e9c7ff8ff51cf203b40048dbf15aa003c98d8cc8804739f473c85b101da000c73b87cf1e79008600f80671ade39f473c85b1000639dc0158016803f39f473c85b101da000c73b849f001236fc20b801f1cea00847398045074611ac01584b719921f3c21b87ab270a39ea010c08b003f105c0338d6f1cfa39e42d880ed034a000c73b8001074e0084739843b1cf6143456a87b71fea1d643e7801f217500860018e77074e39f473c85b101da127c235802b096e33243e7800f1fea2b52007ce7d0a1a003a00fc16f0076457200bcf811991000e0048dbf003e38fc001805f1add000e025801f1c7e39e407680211ce639f40d285b1002e071c0b78c851992109c0018dd4802f008473987571ffe5014664800b002d007e00b8e79007e00b40108e73006e3324a0287130faa3ffc074805d007e008c6b780471bca374401381b5003e386c041804f035639f2027c497004239cc04780011fee09c406c84ab1cfe04f413c8e6101ca399c23491d8808f00fc02380211ce600dc66494050e121cd403b4047801236fc07f810100a900fe0108e73007e1c24a028037199100fe28580211ce6005c3d887350f8a39d401a8e7c806f008c04f8d6e8047008473980091b7e008c2858037007e39d473c801501c611c43e28497083205bc0ba8ff51c361f3c05781c0807f00dc000803f002d00de011850b0122020400b80091b7e000466480dd002a05d470d803709520edc28d84511cfa37941388101035e1ed425387111cfd00de664850b004239cc0048e7510e204b438487b1006e4372011c0091b7e01d400b80271bca39f40048dbf020200847398e79004600b60168e748047106424b81cd0a261cfc3dd90dc8043005c0048dbf004635bc010806d1cea39e400a80e302ee05d471f8e1b1e6a33241b2812d0e12009c6f280c91cf9009e0878dd08047005c21d8053000211f405291f507620fa4334873a802f00240288d6f00e6011c00b80271ce611f42198022804f013c0b78073004e386c73e81ab001236fc08180511ade39ec851872d0e6a4e346f28e790622015a027c01700a235bc03980471cfa009c70d8e7b001236fc00080a508fa359c73c8e73084a16a4272804f0a8a1524285850f0da600946f294511e7605c471f404f801236fc08187e30fc23efc39a90a3271a05c403f401780a235bc03980471cfa39ec0048dbf000239d42868017014a11a423e8e791ce61f143d39386802f39f473d8e7500e600246df80271c36040c0b7804f1ce639e400b808480ff379402bcfa51c7d012e240809a804f39f473c80511ade39ec2d480270096060c71f81a501da071c3ad87d500ae39cc00b8dd480af03b42d481a5038e1d6c3ea84251ba9012e01380511ade39e402b8e7b0b5200246df8c8508fa11fc7398d6709ca16fc517402780a235bc73c8057008e39ec2d48499011e00246df800102de3214234847d1ce601142728425009612dc3e78ff51fda1eac3f287b3271a0f3c2a48e751bca0e7c01384a9228a14841678372809739e40288d6f02de03bc0254051801236fc028805f1c7d01d670d817500290146028807380ae39f2028c05100f639cc2548e7b001236fc73c801508e205bc0ba8e1b00e6379473e80e30932143c03a407b800251ca026ce7b001236fc00081b500f6007c02681431ce6243c46a40519cea39ec0048dbf1cf200540b781751c3601cc6f28e7d0b52125c0d7805080e706cc79d810f27c616fa033c0091b7e) (ReplayFast.packedGroup 5 0x1502010c01123c21a543488fc9004a18ac7978635001e000c30a8021058e4ccc05086e100623f2c1fc8797031a16f40f0403180221afc030809280430044315861523c21a5476580250c6a003c35f8003024e0d8403e81bd004207ec3938cf70f2d008600880030c6a18ac8f086950c2a3b2c093872700423abc0008cf90456007a010c0110c56478433c866d004a18c40078003003e00b4190802112d600be1e58970805b26544b2899906c6265a015c1a9003d009600886311e5e18d435f80031d96009c015836100fa06f401288930cfa0f9a015c019058a433c0064027858e01648218006804b0044315863511ce18c479786bf004a158478091c6804b004479786310d7e008e27c84f122d2016485740219d9e0064008862b1e5e18d400786bf00063b2c8f086910d2a3ae41c48e59109e06dc1b082c726661b84010818d03c1008636b86db0aa616f415b83d6803f007c35f80210046164431a801b129a43e44a885cb004a435c4a24025804a005409d40258036253436e888f0a5e15644a486f7128d008e4a5800302350086010862b003d008600f894f0c6a04e401c89410042251c00d894d0d7e1bcc4a58015129214cc0664021805e008401c894112a6008c012808d016d00964a9893d0046008401c813903f618ac4a4894f07ea1afc4498615174e024c0f08d7d1bc6392c1738e408047008409d80391bd60352010c635003f00bc4a94017865e034a00ad0250aa600ca007c6350231002e7cc86f5003a22f2004c3830025001e2799256800718d401c40018002005c00184311ce5000e0038e7b0002105c0048dbf0016332401e80031cee13940788e78800f000421a8016800339e40018e77000239cc1d1800b199203a4213846b025e494a000c0170002142c0a34001801236fc0058cc900ba005c0078e3f000639dc0438001044e39fc2508e7901d20054003851b1cfa379401a8101035e1cdc7f691a7243204f438b827104f239c47308e6707220afc12a82610e0635ba003c0071cf2002c6648e7b0856045a00ac0071cf2005c113800b199204e421580c71cf5001e00b8227075e002c001801f002a4b04012840d0086001c309860907c613c406580d70d5e27440a5886a802b007c0078e3f000600246df9135113600846b78f41002a17e40b78175023a0bdc70d40218012226c00f858f002e003c71f8053090a41240c7800f1c7e490491c401f8b4e002c6648e7901d2000c73b8017044e39fc25080091b7e00f473e91051cf6007c4d78f3d294a00d200fc00b199239e40018e77002e089c73f84a1001236fc01e85a7220a39ec1d7846d009235bc2a5834100a6)) (q (ReplayFast.packedGroup 4 0x5a000c011006a002c87080110006009c00682590f3a008c31a863101d60f9c315800f00524784336801f005a00042138065004a0c8403540018042000413e402980223cbc35f807d0056297c0184027801603ac01188970021008e00580110b2223ca005c0110d7e18c40058f2f0046009c005c0110c563cbc31a86bf00660b1c005809317fe00c2005c03300221afc7c7862b23da02cc0509333005e3cbc31a800f000600a486a83a100160044449896a80670044315800f0d7e000c01985410032185401a812511821e5a014c0111e5e154c2a78028806700bc008862b1e5e18d435f80030126154c2a78ee7137d00be00886311e5e18ac31a800f0d7e000c019809311ce186428a85531d7a47849b380d1006a19b433c801f005a00dc0108321005d00de0f0827d07160d1a019c4e10066009e00886bf0c6a18c4013803504b20f9c1dc91c722d202a467f40358d2a4782019c0110c56003c2a080190c2a13843188f2f0a5e18d435f8029111e2e9c1d0813f12e603344b84029802218ac0078541003218547978635000607842b080291afa06a434a9024804b181c03483c7161d00860108ce5045a39a2010c22903cd0006000822b19e5002e2b0800b03c236b4014400d804a00443158f2f0c6a003c7e4802100320b1400680311a9e) (q (ReplayFast.packedGroup 3 0x1c16e88270005001e00082d700221afc003400580221afc000800505ae001e821863500b218c40034005801600147e680890252000e00082d700220cbc001801d001a0022005c00105ae0044197800320ca006c31a8013001a002a002c00502520044000832f1b360b5c35f8003003a00349bd82910142059c85f939a8013002c0044005802218d400082d705ba00441978003003a0fe400a800d0272001449686f3126900360088001065e00743ce86bf223e18ac207400ba17e04d2000c0110c6a0fe4008862b000207bc02d40018016438400886350c6203ac1f3862b1e5e003c35f800100320b1418c85410a36) (ReplayFast.packedGroup 0 0x220014000812907f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32558 : (runProg 6 (evenMask 217) (s32558,get4 s32558 0) p32558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h82 h84 h90 h94 h104 h111 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4935,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1793,Z5698,Z1793,Z1793⟩,⟨(R Z2634 u52 52),Z7272,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4036 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5155 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z6721,Z1960,Z1960⟩,⟨(R u120 Z2857 120),Z7605,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4566,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨(R Z2183 u122 122),Z6849,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3328,(R (R Z7824 u104 104) u111 111),Z3328,Z3328⟩⟩,⟨⟨Z679,(R (R Z4817 u12 12) u76 76),Z679,Z679⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z6982,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3822,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z4996,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z5748,Z1825,Z1825⟩,⟨Z2657,Z7328,Z2657,Z2657⟩⟩,⟨⟨Z293,(R Z4160 u84 84),Z293,Z293⟩,⟨Z1184,(R Z5185 u84 84),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z6749,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7649 u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z462 u12 12),Z4688,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1399,Z5483,Z1399,Z1399⟩,⟨Z2235,(R (R Z6875 u104 104) u111 111),Z2235,Z2235⟩,Z3382⟩,⟨⟨(R u7 Z710 7),(R (R Z4840 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5617,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2425 u63 63),Z7055,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,Z5043,Z1051,Z1051⟩,⟨(R u116 Z1864 116),Z5789,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7416,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4350,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5266,Z1235,Z1235⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7719,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5522,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2256,Z6897,Z2256,Z2256⟩,Z3441⟩,⟨⟨Z761,(R (R Z4862 u12 12) u76 76),Z761,Z761⟩,⟨Z1706,Z5648,Z1706,Z1706⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7107,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3996 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5125 u84 84),Z1105,Z1105⟩,⟨Z1920,Z5830,Z1920,Z1920⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7568,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4477,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5420,Z1341,Z1341⟩,⟨Z2136,Z6825,Z2136,Z2136⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7760 u104 104) u111 111),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z641,(R (R Z4782 u12 12) u76 76),Z641,Z641⟩,⟨(R Z1579 u63 63),Z5557,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2290 u76 76),Z6934,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3501⟩,⟨⟨(R Z807 u76 76),(R (R Z4885 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1755,Z5672,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z7192,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4959,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1805,Z5717,Z1805,Z1805⟩,⟨(R u116 Z2642 116),(R Z7283 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4064,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5163 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),(R Z6726 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2865 127),(R Z7609 u111 111),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4584,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z5464,Z1381,Z1381⟩,⟨(R Z2188 u122 122),(R Z6858 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3351⟩,⟨⟨Z687,(R (R Z4826 u12 12) u76 76),Z687,Z687⟩,⟨Z1623,Z5596,Z1623,Z1623⟩,⟨(R u126 Z2382 126),Z6995,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z5007,Z975,Z975⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7337,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z297,(R Z4176 u84 84),Z297,Z297⟩,⟨Z1203,Z5220,Z1203,Z1203⟩,⟨(R u71 Z2016 71),Z6756,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z7689,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5490,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2239,Z6884,Z2239,Z2239⟩,Z3388⟩,⟨⟨(R u7 Z719 7),(R (R Z4844 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z5623,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,Z7060,Z2459,Z2459⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R Z5066 u84 84),Z1067,Z1067⟩,⟨Z1883,Z5797,Z1883,Z1883⟩,⟨Z2758,Z7445,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z325 71),Z4403,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5278,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),Z6808,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7736 u104 104),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z545,(R (R (R Z4759 u12 12) u76 76) u84 84),Z545,Z545⟩,⟨Z1487,Z5526,Z1487,Z1487⟩,⟨(R Z2268 u12 12),Z6909,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3447⟩,⟨⟨Z782,(R (R Z4868 u12 12) u76 76),Z782,Z782⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z7133,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4006 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5136 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨(R u126 Z2816 126),Z7580,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4492,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,Z5425,Z1352,Z1352⟩,⟨(R (R Z2159 u46 46) u58 58),Z6833,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7777 u104 104),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z649,(R (R Z4802 u12 12) u76 76),Z649,Z649⟩,⟨(R u127 Z1583 127),Z5567,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2294 u76 76),Z6939,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3510⟩,⟨⟨Z811,(R (R Z4892 u12 12) u76 76),Z811,Z811⟩,⟨Z1760,Z5678,Z1760,Z1760⟩,⟨Z2560,Z7220,Z2560,Z2560⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,Z4977,Z924,Z924⟩,⟨Z1815,Z5730,Z1815,Z1815⟩,⟨(R u116 Z2646 116),Z7298,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),Z6735,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7623 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4636,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,Z5471,Z1387,Z1387⟩,⟨Z2198,Z6863,Z2198,Z2198⟩,Z3357⟩,⟨⟨Z696,(R (R Z4830 u12 12) u76 76),Z696,Z696⟩,⟨Z1640,Z5606,Z1640,Z1640⟩,⟨(R u126 Z2390 126),Z7005,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u18 18) u52 52),Z5015,(R (R Z992 u18 18) u52 52),(R (R Z992 u18 18) u52 52)⟩,⟨(R u116 Z1847 116),Z5768,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7356,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4248,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,Z5245,Z1210,Z1210⟩,⟨Z2035,Z6764,Z2035,Z2035⟩,⟨Z3018,Z7693,Z3018,Z3018⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4740 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨Z2243,Z6889,Z2243,Z2243⟩,Z3415⟩,⟨⟨(R u7 Z725 7),(R (R Z4851 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,Z7070,Z2463,Z2463⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3939,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1074,(R Z5094 u84 84),Z1074,Z1074⟩,⟨Z1897,Z5805,Z1897,Z1897⟩,⟨(R Z2767 u125 125),Z7449,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4440,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5292,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6813 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),Z7744,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,(R (R (R Z4764 u12 12) u76 76) u84 84),Z620,Z620⟩,⟨(R (R Z1497 u94 94) u125 125),Z5535,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2273,Z6919,Z2273,Z2273⟩,Z3458⟩,⟨⟨Z788,(R (R Z4872 u12 12) u76 76),Z788,Z788⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R u57 Z2522 57),(R Z7153 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3692⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4020 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R Z5141 u84 84),Z1129,Z1129⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨(R (R Z2849 u56 56) u63 63),Z7588,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4508,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,Z5441,Z1361,Z1361⟩,⟨Z2164,Z6839,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7798 u104 104),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z653,(R (R Z4807 u12 12) u76 76),Z653,Z653⟩,⟨(R u127 Z1589 127),Z5573,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6964,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4906 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1764,Z5683,Z1764,Z1764⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),Z7250,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z4991,Z940,Z940⟩,⟨Z1819,Z5738,Z1819,Z1819⟩,⟨Z2651,Z7320,Z2651,Z2651⟩⟩,⟨⟨Z270,Z4116,Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z5178 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R Z6743 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7644,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z436,Z4660,Z436,Z436⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨Z2223,Z6868,Z2223,Z2223⟩,Z3375⟩,⟨⟨(R Z703 u94 94),(R (R Z4834 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5611,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2396,(R Z7017 u104 104),Z2396,Z2396⟩,Z3606⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z1044,Z5034,Z1044,Z1044⟩,⟨(R u116 Z1854 116),Z5774,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2719,Z7370,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z4340,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),Z5252,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2053 u56 56),Z6772,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3032 57),(R Z7707 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4747 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,Z5514,Z1461,Z1461⟩,⟨Z2248,Z6893,Z2248,Z2248⟩,Z3425⟩,⟨⟨(R u71 Z742 71),(R (R Z4857 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5636,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2473 64),Z7075,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z5108 u84 84),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1905,Z5818,Z1905,Z1905⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7463 u104 104),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4456,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),Z5301,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2125 121),Z6818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 Z3106 116),(R Z7754 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z629,(R (R Z4774 u12 12) u76 76),Z629,Z629⟩,⟨Z1564,Z5544,Z1564,Z1564⟩,⟨Z2280,Z6924,Z2280,Z2280⟩,Z3472⟩,⟨⟨Z800,(R (R Z4879 u12 12) u76 76),Z800,Z800⟩,⟨Z1746,Z5666,Z1746,Z1746⟩,⟨(R u121 Z2541 121),(R (R Z7164 u104 104) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4024 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R Z5149 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,Z6715,Z1955,Z1955⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7592 u104 104),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4540,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,Z5447,Z1370,Z1370⟩,⟨Z2173,(R Z6843 u104 104),Z2173,Z2173⟩,⟨Z3319,Z7804,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4813 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),Z5587,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2339,Z6974,Z2339,Z2339⟩,Z3534⟩,⟨⟨(R u65 Z851 65),(R Z4914 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R u116 Z2598 116),Z7265,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 Z897 82),Z4953,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1796,Z5703,Z1796,Z1796⟩,⟨(R Z2635 u52 52),(R Z7273 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4042 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5157 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6723,Z1968,Z1968⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7606,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,Z5457,Z1377,Z1377⟩,⟨(R Z2185 u122 122),Z6852,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3337,(R Z7837 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z680,(R (R Z4819 u12 12) u76 76),Z680,Z680⟩,⟨Z1611,Z5592,Z1611,Z1611⟩,⟨(R (R Z2347 u111 111) u125 125),Z6985,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z4998,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z5754,Z1827,Z1827⟩,⟨Z2658,Z7332,Z2658,Z2658⟩⟩,⟨⟨Z294,(R Z4162 u84 84),Z294,Z294⟩,⟨Z1187,(R Z5188 u84 84),Z1187,Z1187⟩,⟨(R u7 Z1995 7),Z6751,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7654,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4695,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1401,Z5486,Z1401,Z1401⟩,⟨(R Z2236 u111 111),(R Z6877 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3384⟩,⟨⟨(R u7 Z713 7),(R (R Z4841 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u63 63),Z7056,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5045,Z1054,Z1054⟩,⟨(R Z1866 u104 104),Z5790,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7418 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4356,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5268,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z6788 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z7723 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5523,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,(R Z6898 u111 111),Z2259,Z2259⟩,Z3443⟩,⟨⟨Z774,(R (R Z4863 u12 12) u76 76),Z774,Z774⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z7124,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3998 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z1108 82),(R Z5127 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1921,Z5833,Z1921,Z1921⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7570,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4484,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1346,Z5421,Z1346,Z1346⟩,⟨Z2138,Z6829,Z2138,Z2138⟩,⟨(R u127 Z3255 127),(R Z7762 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z644,(R (R Z4799 u12 12) u76 76),Z644,Z644⟩,⟨Z1580,Z5559,Z1580,Z1580⟩,⟨(R Z2291 u76 76),Z6936,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3503⟩,⟨⟨Z808,(R (R Z4887 u12 12) u76 76),Z808,Z808⟩,⟨Z1756,Z5673,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z7195,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3784,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4960,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1808,Z5720,Z1808,Z1808⟩,⟨(R u116 Z2643 116),Z7294,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4072,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5165 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),Z6727,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2866 127),(R Z7613 u104 104),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4624,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5465,Z1384,Z1384⟩,⟨Z2189,Z6859,Z2189,Z2189⟩,Z3352⟩,⟨⟨Z689,(R (R Z4827 u12 12) u76 76),Z689,Z689⟩,⟨(R u64 Z1626 64),Z5598,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2384 126),(R Z6996 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5008,Z976,Z976⟩,⟨Z1836,Z5762,Z1836,Z1836⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7338 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨Z298,Z4204,Z298,Z298⟩,⟨(R Z1205 u56 56),Z5228,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7690,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4736 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5492,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R Z2240 u111 111),Z6885,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3390⟩,⟨⟨(R u7 Z720 7),(R (R Z4845 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z5625,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u64 Z2460 64),Z7061,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z3895 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1070,(R Z5071 u84 84),Z1070,Z1070⟩,⟨Z1893,Z5798,Z1893,Z1893⟩,⟨Z2761,Z7446,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z326 71),Z4408,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5283,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2097 57),Z6810,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7741,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z599,(R (R (R Z4761 u12 12) u76 76) u84 84),Z599,Z599⟩,⟨Z1490,Z5527,Z1490,Z1490⟩,⟨Z2269,Z6910,Z2269,Z2269⟩,Z3449⟩,⟨⟨(R Z783 u12 12),(R (R Z4869 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z7145,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4008 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5138 u84 84),Z1118,Z1118⟩,⟨Z1925,Z5843,Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z7582,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4494,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,Z5429,Z1355,Z1355⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6834 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7783,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z650,(R (R Z4803 u12 12) u76 76),Z650,Z650⟩,⟨Z1585,Z5568,Z1585,Z1585⟩,⟨Z2295,Z6942,Z2295,Z2295⟩,Z3517⟩,⟨⟨(R u1 Z823 1),(R (R Z4894 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z5680,Z1761,Z1761⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7232,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4984,Z926,Z926⟩,⟨Z1816,Z5732,Z1816,Z1816⟩,⟨(R u116 Z2647 116),Z7299,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z267,Z4096,Z267,Z267⟩,⟨(R u71 Z1171 71),(R Z5173 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6738,Z1977,Z1977⟩,⟨(R u120 Z2908 120),(R (R Z7624 u104 104) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5473,Z1388,Z1388⟩,⟨Z2207,(R Z6864 u104 104),Z2207,Z2207⟩,Z3359⟩,⟨⟨(R Z699 u94 94),(R (R Z4831 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1649,Z5608,Z1649,Z1649⟩,⟨(R u126 Z2391 126),Z7009,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5017,Z1023,Z1023⟩,⟨Z1848,Z5769,Z1848,Z1848⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7357 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4322,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),Z5247,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2041,Z6766,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7696,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R (R Z4741 u12 12) u76 76),Z493,Z493⟩,⟨(R u90 Z1433 90),Z5501,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2244,Z6890,Z2244,Z2244⟩,Z3417⟩,⟨⟨(R u71 Z733 71),(R (R Z4852 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5632,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2464 64),Z7072,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3974 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5095 u84 84),Z1075,Z1075⟩,⟨Z1900,Z5809,Z1900,Z1900⟩,⟨(R Z2769 u125 125),(R Z7450 u111 111),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4442,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7748,Z3071,Z3071⟩⟩,⟨⟨Z621,(R (R (R Z4766 u12 12) u76 76) u84 84),Z621,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),Z5538,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2274,Z6920,Z2274,Z2274⟩,Z3469⟩,⟨⟨Z794,(R (R Z4874 u12 12) u76 76),Z794,Z794⟩,⟨Z1738,Z5663,Z1738,Z1738⟩,⟨(R u57 Z2524 57),Z7154,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3694⟩⟩,⟨⟨⟨Z164,(R (R Z4021 u12 12) u76 76),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5144 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7589,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z362 71),Z4524,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1363,Z5443,Z1363,Z1363⟩,⟨Z2166,Z6840,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7799,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z654,(R (R Z4808 u12 12) u76 76),Z654,Z654⟩,⟨Z1590,Z5575,Z1590,Z1590⟩,⟨(R (R Z2318 u46 46) u61 61),Z6965,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4908 u84 84),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1765,Z5687,Z1765,Z1765⟩,⟨(R u116 Z2589 116),(R Z7252 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z942,Z4992,Z942,Z942⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨Z2652,Z7322,Z2652,Z2652⟩⟩,⟨⟨Z271,(R Z4132 u84 84),Z271,Z271⟩,⟨Z1177,(R Z5179 u84 84),Z1177,Z1177⟩,⟨(R u7 Z1987 7),Z6744,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z7646,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨Z1392,Z5479,Z1392,Z1392⟩,⟨Z2224,(R Z6869 u104 104),Z2224,Z2224⟩,Z3376⟩,⟨⟨(R Z704 u94 94),(R (R Z4836 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1657 u128 128),Z5612,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2402,Z7018,Z2402,Z2402⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨(R u116 Z1858 116),Z5777,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2735,Z7373,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4342,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),Z5254,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),Z6775,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R (R Z4749 u12 12) u76 76),Z519,Z519⟩,⟨Z1464,Z5515,Z1464,Z1464⟩,⟨Z2250,Z6894,Z2250,Z2250⟩,Z3427⟩,⟨⟨(R u71 Z745 71),(R (R Z4859 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z5639,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2474 64),Z7078,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z3984 u12 12) u76 76),Z88,Z88⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5113 u84 84),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1911,Z5821,Z1911,Z1911⟩,⟨(R u126 Z2803 126),Z7464,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z334,Z4464,Z334,Z334⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5305,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u121 Z2126 121),Z6819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3117 116),Z7755,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z631,(R (R Z4775 u12 12) u76 76),Z631,Z631⟩,⟨Z1574,Z5547,Z1574,Z1574⟩,⟨Z2282,Z6925,Z2282,Z2282⟩,Z3475⟩,⟨⟨Z804,(R (R Z4881 u12 12) u76 76),Z804,Z804⟩,⟨Z1749,Z5667,Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z7173,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4026 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,Z6716,Z1956,Z1956⟩,⟨(R u120 Z2854 120),Z7593,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,Z5448,Z1372,Z1372⟩,⟨Z2175,Z6844,Z2175,Z2175⟩,⟨Z3321,(R Z7808 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4814 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z5588,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2342 u111 111) u125 125),Z6975,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3545⟩,⟨⟨(R u65 Z853 65),(R Z4919 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨(R u116 (R u82 Z2602 82) 116),Z7266,(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4954,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1799,Z5710,Z1799,Z1799⟩,⟨(R Z2637 u52 52),Z7274,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4044 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5158 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6724,Z1969,Z1969⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7607 u104 104),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4571,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z5458,Z1378,Z1378⟩,⟨(R Z2186 u122 122),Z6856,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3339,(R (R Z7843 u104 104) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z683,(R (R Z4820 u12 12) u76 76),Z683,Z683⟩,⟨Z1612,Z5593,Z1612,Z1612⟩,⟨(R u126 Z2377 126),Z6988,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),Z5000,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,Z5755,Z1829,Z1829⟩,⟨Z2659,Z7333,Z2659,Z2659⟩⟩,⟨⟨Z295,(R Z4164 u84 84),Z295,Z295⟩,⟨Z1193,Z5210,Z1193,Z1193⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z7660,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4703,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1403,Z5488,Z1403,Z1403⟩,⟨(R Z2237 u111 111),(R Z6878 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3385⟩,⟨⟨(R u7 Z714 7),(R (R Z4842 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1669 1),Z5619,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2427 u63 63),Z7058,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3627⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5049,Z1058,Z1058⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨Z2748,Z7427,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),Z4372,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5270,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2089 57),Z6789,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R Z7727 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1484,Z5524,Z1484,Z1484⟩,⟨(R Z2264 u12 12),Z6900,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3445⟩,⟨⟨(R Z779 u12 12),(R (R Z4864 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1713,Z5654,Z1713,Z1713⟩,⟨(R (R Z2506 u104 104) u128 128),Z7129,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4002 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z1109 82),(R Z5130 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1922,Z5838,Z1922,Z1922⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7572,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4485,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1347,Z5422,Z1347,Z1347⟩,⟨Z2151,Z6831,Z2151,Z2151⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7765,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z646,(R (R Z4800 u12 12) u76 76),Z646,Z646⟩,⟨Z1581,Z5564,Z1581,Z1581⟩,⟨(R Z2292 u76 76),Z6937,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3505⟩,⟨⟨(R Z809 u76 76),(R (R Z4889 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1758,Z5674,Z1758,Z1758⟩,⟨(R u121 Z2551 121),Z7217,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 Z913 82) u84 84),Z4964,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1813,Z5723,Z1813,Z1813⟩,⟨(R u116 Z2644 116),Z7295,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4076,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5168 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),Z6732,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2868 127),Z7614,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4627,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1385,Z5466,Z1385,Z1385⟩,⟨Z2194,(R Z6860 u111 111),Z2194,Z2194⟩,Z3353⟩,⟨⟨Z691,(R (R Z4828 u12 12) u76 76),Z691,Z691⟩,⟨Z1637,Z5600,Z1637,Z1637⟩,⟨(R u126 Z2386 126),Z6997,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,Z5010,Z978,Z978⟩,⟨(R Z1844 u52 52),Z5764,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7339,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4208,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),Z5233,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2022 71),(R Z6759 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7691,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4738 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1421 90),Z5494,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2241 u111 111),Z6886,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3412⟩,⟨⟨(R u7 Z722 7),(R (R Z4847 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1680,Z5626,Z1680,Z1680⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3903 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z5091 u84 84),Z1072,Z1072⟩,⟨Z1894,Z5800,Z1894,Z1894⟩,⟨Z2764,Z7447,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z327 71),Z4416,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5285,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),Z6811,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7742,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R (R (R Z4762 u12 12) u76 76) u84 84),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z5528,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2270,Z6911,Z2270,Z2270⟩,Z3451⟩,⟨⟨(R Z784 u12 12),(R (R Z4870 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z7147 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩⟩,⟨⟨⟨Z157,(R (R Z4010 u12 12) u76 76),Z157,Z157⟩,⟨(R u82 Z1121 82),(R Z5139 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1928,Z5845,Z1928,Z1928⟩,⟨Z2825,Z7584,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),Z4495,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨(R (R Z2162 u46 46) u58 58),Z6835,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7787 u104 104),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z651,(R (R Z4804 u12 12) u76 76),Z651,Z651⟩,⟨(R u127 Z1586 127),Z5570,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2310,Z6959,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u1 Z830 1),(R (R Z4896 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1762,Z5681,Z1762,Z1762⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z7241,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4985,Z935,Z935⟩,⟨Z1817,Z5733,Z1817,Z1817⟩,⟨(R u116 Z2648 116),Z7300,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z268,Z4103,Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z5174 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7633,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4652,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,Z5474,Z1389,Z1389⟩,⟨Z2217,Z6865,Z2217,Z2217⟩,Z3372⟩,⟨⟨(R Z701 u94 94),(R (R Z4832 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5609,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z7011 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1030,Z5019,Z1030,Z1030⟩,⟨(R u116 Z1852 116),Z5770,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7358,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4328,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),Z5249,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2048,Z6767,Z2048,Z2048⟩,⟨(R u57 Z3021 57),Z7698,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4744 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5504,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2245,Z6891,Z2245,Z2245⟩,Z3422⟩,⟨⟨(R u71 Z736 71),(R (R Z4853 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5633,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2471 64),Z7073,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3976 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1076,(R Z5100 u84 84),Z1076,Z1076⟩,⟨Z1902,Z5812,Z1902,Z1902⟩,⟨(R Z2770 u125 125),Z7454,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4444,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z5294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R Z6815 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7749 u104 104),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z625,(R (R Z4772 u12 12) u76 76),Z625,Z625⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨Z2276,Z6922,Z2276,Z2276⟩,Z3470⟩,⟨⟨Z798,(R (R Z4876 u12 12) u76 76),Z798,Z798⟩,⟨Z1740,Z5664,Z1740,Z1740⟩,⟨(R u121 Z2535 121),(R Z7155 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4022 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5146 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5864,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2851 u63 63),Z7590,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4528,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1365,Z5445,Z1365,Z1365⟩,⟨Z2169,Z6841,Z2169,Z2169⟩,⟨Z3317,(R Z7800 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z657,(R (R Z4809 u12 12) u76 76),Z657,Z657⟩,⟨(R u127 Z1592 127),Z5579,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6971,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3525⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z4909 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1773,Z5688,Z1773,Z1773⟩,⟨(R u116 (R u82 Z2590 82) 116),Z7253,(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z4993,Z943,Z943⟩,⟨Z1822,Z5743,Z1822,Z1822⟩,⟨Z2655,Z7326,Z2655,Z2655⟩⟩,⟨⟨Z272,(R Z4142 u84 84),Z272,Z272⟩,⟨Z1182,(R Z5181 u84 84),Z1182,Z1182⟩,⟨(R u7 Z1990 7),(R Z6745 u111 111),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z7647 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z447,Z4668,Z447,Z447⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨Z2225,Z6870,Z2225,Z2225⟩,Z3378⟩,⟨⟨Z705,(R (R Z4838 u12 12) u76 76),Z705,Z705⟩,⟨(R (R Z1658 u94 94) u128 128),Z5613,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2408,(R Z7031 u111 111),Z2408,Z2408⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1047,Z5037,Z1047,Z1047⟩,⟨Z1859,Z5781,Z1859,Z1859⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7378 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4344,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),Z5256,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2055 u56 56),Z6783,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3034 57),(R Z7713 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z535,(R (R (R Z4753 u12 12) u76 76) u84 84),Z535,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),Z5519,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,Z6895,Z2253,Z2253⟩,Z3428⟩,⟨⟨(R u71 Z748 71),(R (R Z4860 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5641,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z7096,Z2493,Z2493⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3990 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z5115 u84 84),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1914,Z5823,Z1914,Z1914⟩,⟨(R u126 Z2806 126),(R Z7469 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4472,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5308,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u121 Z2128 121),Z6821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7758,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z632,(R (R Z4777 u12 12) u76 76),Z632,Z632⟩,⟨(R Z1577 u63 63),Z5549,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2285,Z6928,Z2285,Z2285⟩,Z3498⟩,⟨⟨(R Z805 u76 76),(R (R Z4883 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1752,Z5668,Z1752,Z1752⟩,⟨(R u121 Z2544 121),Z7176,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4028 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5152 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6718,Z1957,Z1957⟩,⟨(R u120 Z2855 120),(R Z7594 u111 111),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z386 u104 104),Z4562,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1373,Z5450,Z1373,Z1373⟩,⟨Z2177,(R Z6845 u111 111),Z2177,Z2177⟩,⟨Z3322,(R (R Z7809 u104 104) u111 111),Z3322,Z3322⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4815 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),Z5589,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6976,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3546⟩,⟨⟨(R u65 Z854 65),Z4925,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5694,Z1791,Z1791⟩,⟨Z2613,(R Z7267 u104 104),Z2613,Z2613⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4956,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1803,Z5715,Z1803,Z1803⟩,⟨(R u116 Z2640 116),(R Z7278 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5161 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),Z6725,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2862 127),Z7608,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4582,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5462,Z1379,Z1379⟩,⟨(R Z2187 u122 122),Z6857,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3341⟩,⟨⟨Z685,(R (R Z4824 u12 12) u76 76),Z685,Z685⟩,⟨Z1614,Z5594,Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z6993,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,Z5005,Z969,Z969⟩,⟨Z1831,Z5756,Z1831,Z1831⟩,⟨Z2665,Z7334,Z2665,Z2665⟩⟩,⟨⟨Z296,(R Z4172 u84 84),Z296,Z296⟩,⟨Z1194,Z5215,Z1194,Z1194⟩,⟨(R u7 Z1997 7),Z6754,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7668 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z472 90),Z4716,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1412,Z5489,Z1412,Z1412⟩,⟨(R Z2238 u111 111),Z6880,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3386⟩,⟨⟨(R u7 Z716 7),(R (R Z4843 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z7059,Z2454,Z2454⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5052,Z1064,Z1064⟩,⟨Z1879,Z5796,Z1879,Z1879⟩,⟨Z2757,Z7437,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z324 71),Z4376,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5275,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2091 57),Z6806,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7734,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1485,Z5525,Z1485,Z1485⟩,⟨(R Z2267 u12 12),Z6901,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3446⟩,⟨⟨(R Z780 u12 12),(R (R Z4866 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1723,Z5655,Z1723,Z1723⟩,⟨Z2507,(R Z7132 u104 104),Z2507,Z2507⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4004 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z1114 82),(R Z5131 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1923,Z5839,Z1923,Z1923⟩,⟨(R u126 Z2815 126),Z7578,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4487,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1349,Z5424,Z1349,Z1349⟩,⟨(R (R Z2157 u46 46) u58 58),Z6832,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7769,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z647,(R (R Z4801 u12 12) u76 76),Z647,Z647⟩,⟨Z1582,Z5566,Z1582,Z1582⟩,⟨(R Z2293 u76 76),Z6938,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3506⟩,⟨⟨(R Z810 u76 76),(R (R Z4890 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1759,Z5676,Z1759,Z1759⟩,⟨Z2556,Z7219,Z2556,Z2556⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,Z4972,Z922,Z922⟩,⟨Z1814,Z5725,Z1814,Z1814⟩,⟨(R u116 Z2645 116),Z7297,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4080,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6733,Z1975,Z1975⟩,⟨(R u127 Z2869 127),Z7619,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5467,Z1386,Z1386⟩,⟨Z2196,Z6862,Z2196,Z2196⟩,Z3355⟩,⟨⟨Z693,(R (R Z4829 u12 12) u76 76),Z693,Z693⟩,⟨Z1638,Z5601,Z1638,Z1638⟩,⟨(R u126 Z2388 126),Z7002,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z987,Z5014,Z987,Z987⟩,⟨Z1846,Z5766,Z1846,Z1846⟩,⟨(R u116 Z2700 116),Z7349,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),Z5235,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6760,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7692 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4739 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1424 90),Z5495,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,Z3413⟩,⟨⟨(R u7 Z723 7),(R (R Z4850 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5627,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2462 64),Z7069,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R Z5093 u84 84),Z1073,Z1073⟩,⟨Z1895,Z5802,Z1895,Z1895⟩,⟨(R Z2766 u125 125),(R Z7448 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4428,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z6812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7743 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,(R (R (R Z4763 u12 12) u76 76) u84 84),Z615,Z615⟩,⟨(R (R Z1496 u94 94) u125 125),Z5530,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2271,(R Z6912 u104 104),Z2271,Z2271⟩,Z3456⟩,⟨⟨Z787,(R (R Z4871 u12 12) u76 76),Z787,Z787⟩,⟨Z1734,Z5659,Z1734,Z1734⟩,⟨(R u57 Z2521 57),Z7148,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3691⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4014 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5140 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,Z5848,Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z7587,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4500,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,Z5434,Z1359,Z1359⟩,⟨Z2163,Z6838,Z2163,Z2163⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7797,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z652,(R (R Z4806 u12 12) u76 76),Z652,Z652⟩,⟨(R u127 Z1588 127),Z5572,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2313,Z6961,Z2313,Z2313⟩,Z3521⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4899 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1763,Z5682,Z1763,Z1763⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z7244,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,Z4989,Z938,Z938⟩,⟨Z1818,Z5736,Z1818,Z1818⟩,⟨(R u116 Z2649 116),Z7303,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z269,Z4108,Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7636,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4655,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5475,Z1390,Z1390⟩,⟨Z2219,(R Z6866 u111 111),Z2219,Z2219⟩,Z3373⟩,⟨⟨(R Z702 u94 94),(R (R Z4833 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5610,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),Z7012,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z5027,Z1032,Z1032⟩,⟨Z1853,Z5772,Z1853,Z1853⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7359 u111 111),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4330,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z5251,Z1222,Z1222⟩,⟨Z2052,Z6769,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z7705,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4746 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,Z5509,Z1447,Z1447⟩,⟨Z2247,Z6892,Z2247,Z2247⟩,Z3424⟩,⟨⟨(R u71 Z739 71),(R (R Z4855 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z7074,Z2472,Z2472⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R Z5103 u84 84),Z1079,Z1079⟩,⟨Z1903,Z5817,Z1903,Z1903⟩,⟨(R Z2771 u125 125),Z7461,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4451,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5296,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u121 Z2123 121),Z6817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3105 116),Z7750,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z628,(R (R Z4773 u12 12) u76 76),Z628,Z628⟩,⟨Z1554,Z5542,Z1554,Z1554⟩,⟨Z2279,Z6923,Z2279,Z2279⟩,Z3471⟩,⟨⟨Z799,(R (R Z4877 u12 12) u76 76),Z799,Z799⟩,⟨Z1743,Z5665,Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z7163 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4023 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5148 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6713,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2852 120),Z7591,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4535,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1369,Z5446,Z1369,Z1369⟩,⟨Z2171,Z6842,Z2171,Z2171⟩,⟨Z3318,Z7802,Z3318,Z3318⟩⟩,⟨⟨Z663,(R (R Z4811 u12 12) u76 76),Z663,Z663⟩,⟨(R u127 Z1594 127),Z5582,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2330,Z6972,Z2330,Z2330⟩,Z3531⟩,⟨⟨(R u65 Z849 65),(R Z4911 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5689,Z1787,Z1787⟩,⟨(R u82 Z2596 82),(R Z7254 u111 111),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z4995,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨Z2656,(R Z7327 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z289,(R Z4148 u84 84),Z289,Z289⟩,⟨Z1183,(R Z5183 u84 84),Z1183,Z1183⟩,⟨(R u7 Z1992 7),Z6748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z7648,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4675,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1394,Z5482,Z1394,Z1394⟩,⟨Z2230,(R Z6874 u104 104),Z2230,Z2230⟩,Z3380⟩,⟨⟨(R u7 Z707 7),(R (R Z4839 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨Z2423,Z7037,Z2423,Z2423⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨(R u116 Z1860 116),Z5784,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7413,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4346,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),Z5261,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2056 u56 56),Z6785,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7714,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z538,(R (R (R Z4754 u12 12) u76 76) u84 84),Z538,Z538⟩,⟨(R (R Z1470 u30 30) u61 61),Z5521,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,(R Z6896 u104 104),Z2254,Z2254⟩,Z3430⟩,⟨⟨Z758,(R (R Z4861 u12 12) u76 76),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5645,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7097,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3992 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z1103 82),(R Z5118 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨(R u126 Z2807 126),Z7567,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4476,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5419,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2131,Z6822,Z2131,Z2131⟩,⟨(R u126 Z3207 126),(R Z7759 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,(R (R Z4778 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1578 u63 63),Z5552,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2289,Z6933,Z2289,Z2289⟩,Z3500⟩,⟨⟨(R Z806 u76 76),(R (R Z4884 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1753,Z5670,Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z7178,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4030 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5153 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z6719,Z1959,Z1959⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7596,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨Z2180,Z6847,Z2180,Z2180⟩,⟨Z3326,(R Z7823 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4816 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1600,Z5590,Z1600,Z1600⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6977 u104 104),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3547⟩,⟨⟨(R u65 Z856 65),Z4930,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,Z5696,Z1792,Z1792⟩,⟨Z2632,Z7268,Z2632,Z2632⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32558 ok32558)
