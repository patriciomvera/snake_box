import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33810 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 8117414155484147122316) (lf 94562295316504) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96111964126363120197550110) (lf 1117004865827766348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181459523) (lf 1044916484390027284) (lf 7181459523) (lf 7181459523))) (node (node (lf 1138699) (lf 3391851) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 774704904257503260) (lf 12282355879) (lf 12282355879)) (node (lf 56630687899719) (lf 7305586267904576503816) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 7453205266386399789082) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5436219409) (lf 954848892238331932) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 1026915279751872556) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 7231979435594699227144) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 8781541979780278698016) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 126450682822667) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957911) (lf 1026920778115612726) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804051) (lf 6789149493632830849036) (lf 14832804051) (lf 14832804051)) (node (lf 3260687) (lf 7674728336952530599984) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 12819095703) (lf 100059853537304) (lf 12819095703) (lf 12819095703)) (node (lf 4362592305) (lf 128650377511008) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727093284) (lf 8560181044298291658772) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 112710479126669) (lf 3473779) (lf 112710479126669) (lf 112710479126669)) (node (lf 127555698294950) (lf 837755300114546716) (lf 127555698294950) (lf 127555698294950)) (node (lf 40136939708425) (lf 6272613635771236352008) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 7674611231267590848538) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3422740499) (lf 98960341893131) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 819754092523339828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 8781695088973470040072) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 882806686598234148) (lf 2023655) (lf 2023655))) (node (node (lf 10330428896601853558792) (lf 7516782603) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515577) (lf 981896874993221696) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 8560081960708442816524) (lf 14430134471) (lf 14430134471)) (node (lf 3195163) (lf 8781587028970692018232) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 88521290514576) (lf 128649974513688) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235342531) (lf 5534653800828964536328) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 828744798566645782) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 85771235328024) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 954848889352650780) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385855918090) (lf 1044909887320260616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 882793492458536992) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 100059853537291) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 918833286473154612) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 675616912335618060) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023663) (lf 7305739406784581795878) (lf 2023663) (lf 2023663))) (node (node (lf 8043492070650799079562) (lf 128649974775819) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 1117012562409111616) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 6272568606372032331796) (lf 1794139) (lf 1794139)) (lf 3162407))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 117654187327512) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 6789068426640514777096) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 7674674279463350894614) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 119852807421963) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 7822230229749414133804) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 7453250292487068925960) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 7305703374689027883040) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954862087049461892) (lf 9060286528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675520925844) (lf 837769593765707830) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6107619411) (lf 8781343810401557757964) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 7305703380186586021930) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 136347495825419) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 116555749425224) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832738461) (lf 8559982885914686996500) (lf 14832738461) (lf 14832738461)) (lf 3244337)))) (node (node (node (node (lf 155659) (lf 3162431) (lf 155659) (lf 155659)) (node (lf 2214846487) (lf 1026915279751708696) (lf 2214846487) (lf 2214846487)) (node (lf 11732417495893667069982) (lf 116555749523540) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 7674611227969055965204) (lf 15369789603) (lf 15369789603))) (node (node (lf 614411) (lf 3539307) (lf 614411) (lf 614411)) (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848774) (lf 8781325793804024987656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 909811792090529818) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940557) (lf 1116978478823964700) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 7896125292435443646508) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 7305793433487435923464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 828753594659684388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7896026205551422750854) (lf 7516717067) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669479) (lf 102262098100282) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804037) (lf 6789167508031340363788) (lf 14832804037) (lf 14832804037)) (node (lf 3227925) (lf 8560226095687728234544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 35736342749213) (lf 100063074762776) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362477601) (lf 1117018059967430756) (lf 4362477601) (lf 4362477601)) (node (lf 9003074085041039229124) (lf 8781695095570539806740) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (node (lf 127555698294920) (lf 981870486714056732) (lf 127555698294920) (lf 127555698294920)) (node (lf 57729796874309) (lf 7231844327605877866504) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071986469458690250) (lf 7453277323980437848090) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12013707411) (lf 918833289358835764) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 9150404814656219037748) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 666609713080860684) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 891820483057057828) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 112156629106699) (lf 50031738740763) (lf 50031738740763)) (node (lf 35737953558553) (lf 981901273039798336) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650887) (lf 7674674273965792755724) (lf 16577650887) (lf 16577650887)) (node (lf 3326235) (lf 8560226103384309628990) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 10805805200) (lf 116553870278680) (lf 10805805200) (lf 10805805200)) (node (lf 1613893) (lf 6124949611188743929864) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 6789149499130388987926) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647199) (lf 100064618266648) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 963856088607408156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 6789149491433807593480) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897071) (lf 6272640670563140157472) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840616371454885892) (lf 100062001020939) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824083) (lf 8412670159695316156468) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 7305586270103599759372) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991329) (lf 8781478932684030279718) (lf 991329) (lf 991329))) (node (node (lf 18143888236565) (lf 136348502524000) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 7516979264) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 190221619118106) (lf 7453160227091591118868) (lf 190221619118106) (lf 190221619118106)) (lf 3309863))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 10773348927598900822020) (lf 126450683084824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 7453151213295266594824) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 7453376400973216923670) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 126453166161944) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 7527091331768779194412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082885) (lf 7010555456314998652936) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210993) (lf 7305739403486046912544) (lf 7584210993) (lf 7584210993))) (node (node (lf 47830433718291) (lf 112155286831115) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339772698647) (lf 100062001102902) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916739) (lf 6789122472035066576908) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 7231979454286396899370) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 85766202163224) (lf 121506572230797) (lf 121506572230797)) (node (lf 855786745484361882) (lf 1035953265466703944) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794207) (lf 6493974571253223391252) (lf 1794207) (lf 1794207)) (lf 3391797)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 819754091852234776) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 1035945569556414550) (lf 12819325087) (lf 12819325087)) (node (lf 15772442819) (lf 7231952420594004721684) (lf 15772442819) (lf 15772442819))) (node (node (lf 1663115) (lf 3309935) (lf 1663115) (lf 1663115)) (node (lf 12416508041) (lf 8412526031313100505116) (lf 12416508041) (lf 12416508041)) (node (lf 127008023109831) (lf 6272586614173472079880) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 7010510430214329516058) (lf 1925227) (lf 1925227))) (node (node (lf 11879587985) (lf 94567060471852) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 954857686519414828) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898083468) (lf 8781532959386884407304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 891806189405683748) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 136348770959424) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 954865382027067450) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 7453250294686092181516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 7453367412465659838520) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 4832362520) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 1099008067021611204) (lf 7674539171474529533974) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831861283) (lf 1053928081825726492) (lf 58827831861283) (lf 58827831861283)) (node (lf 12101532530700077023300) (lf 8560009900915381501960) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071985919098699946) (lf 7453340374375221149722) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161207443) (lf 98965106982964) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 918833285130879028) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 6789068428839538032652) (lf 16040714439) (lf 16040714439)) (node (lf 16712130793) (lf 1044943972181000228) (lf 16712130793) (lf 16712130793))) (node (node (lf 87421711769747) (lf 117656804655190) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023605) (lf 117654187327552) (lf 66524816023605) (lf 66524816023605)) (node (lf 14430134423) (lf 7453376395475658784780) (lf 14430134423) (lf 14430134423)) (node (lf 3178785) (lf 8560199086184591867974) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 954875276826345496) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 7010393326728413020168) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 6494019608349008805910) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 9328656408) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 1053928081825988636) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 7453232278088559411208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666798638) (lf 7674593220167616217120) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136283283) (lf 100064618741814) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869924) (lf 963869283820683316) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 114912791199888) (lf 6272586616372495335436) (lf 114912791199888) (lf 114912791199888)) (node (lf 794689) (lf 7674728331454972461094) (lf 794689) (lf 794689))) (node (node (lf 1279039888305635348) (lf 125353654616164) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 1117019159478976576) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569883) (lf 6125012668180596998164) (lf 14698569883) (lf 14698569883)) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (node (lf 10846928735012479320070) (lf 1035953265466703896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878448541828) (lf 5903633718300100444168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 8560226081394077073430) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731789) (lf 136348770959384) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 7527109346167288709164) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 7674638242969750470664) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577312605488242360368) (lf 7305766425083811184672) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 47832446984211) (lf 117653516058635) (lf 47832446984211) (lf 47832446984211)) (node (lf 65425170161703) (lf 918834385984782390) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 7453205258689818394636) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 8560181056392919564330) (lf 3195149) (lf 3195149))) (node (node (lf 103914654638221) (lf 963856087935844376) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058221) (lf 1117019159478976584) (lf 12685058221) (lf 12685058221)) (node (lf 6510223393) (lf 7305631310497920057364) (lf 6510223393) (lf 6510223393)) (lf 3522869)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 1319071) (lf 1026919677798285336) (lf 1319071) (lf 1319071)) (node (lf 35738356228145) (lf 1117012562409160794) (lf 35738356228145) (lf 35738356228145)) (node (lf 57731139018789) (lf 7305793440084505690132) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637881009) (lf 819740898383806492) (lf 15637881009) (lf 15637881009)) (node (lf 1035945575865442438) (lf 7453178234893030866952) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1630363545428901930) (lf 6789167515727921758234) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1204243) (lf 94567329038380) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 8781541966586139164680) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 855780690384781348) (lf 2040055) (lf 2040055))) (node (node (lf 31338296188949) (lf 9060483144) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925142) (lf 112155286896704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540295949585891398) (lf 6789194529629104635916) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3424537) (lf 8560181064089500958776) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972919820304) (lf 119852807749656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1103490771497566246) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 7674566193072293806102) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 112159246352395) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 1035913683047874588) (lf 102816082665643) (lf 102816082665643)) (node (lf 58829979623499) (lf 855758700152127496) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 8560181047596826542106) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 98965375549492) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1035926877187342388) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 7453151215494289850380) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941725) (lf 7010528451209908797478) (lf 1941725) (lf 1941725))) (node (node (lf 120409073885339) (lf 119853210615819) (lf 120409073885339) (lf 120409073885339)) (node (lf 11511308769138242404376) (lf 1026940568519524416) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16644751572) (lf 8781559983183671934988) (lf 16644751572) (lf 16644751572)) (node (lf 3195173) (lf 8560226109981379395658) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12013887651) (lf 116554675683352) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 5534689829625983565832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 7674638250666331865110) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 116557292929048) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 1026906484464451612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 6789167505832317108232) (lf 1679437) (lf 1679437)) (node (lf 131407411994831) (lf 7305676353091263610912) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117110136283269) (lf 102263910105146) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675520925874) (lf 98963563479092) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1728595) (lf 7305604284502109274124) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 8560226090190170095654) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 112156629106760) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 7231817312605183361044) (lf 14832853197) (lf 14832853197)) (lf 3506477))) (node (node (node (lf 9740205143286557491204) (lf 3506535) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 6641602571436743295004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 6493929528659879837704) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 6789122479731647971354) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473609) (lf 819740903416971292) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 918828887084367916) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301381) (lf 7453313342881852227592) (lf 121510062301381) (lf 121510062301381)) (node (lf 1666396739890462770) (lf 8560172043696106668064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 9328918592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855638) (lf 981884780768084022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922681647172) (lf 855760899175383052) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326221) (lf 8781478938181588418608) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 1035913683047514136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564735) (lf 9150548943038434689100) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 765693303332306964) (lf 7181475939) (lf 7181475939)) (lf 3277113))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 155653) (lf 155653)) (node (lf 8117414157133615890572) (lf 918828887084204056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11732417495893935570990) (lf 1117004865827897420) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15504023779) (lf 6789149498030877360148) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 7453160220494521352200) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960349040712) (lf 7674566195271317061658) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731940489) (lf 981870490002604060) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 1053936877918748716) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 7305766411889671651336) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7674755349754201849888) (lf 1859795) (lf 1859795))) (node (node (lf 963857191810515078) (lf 128649974513675) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015777091751) (lf 1035927977370370102) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 7010510422517748121612) (lf 14295916741) (lf 14295916741)) (node (lf 3293455) (lf 7674737344151785357360) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 1302679) (lf 954863182198259736) (lf 1302679) (lf 1302679)) (node (lf 4362592289) (lf 136347495825504) (lf 4362592289) (lf 4362592289)) (node (lf 128108474425541) (lf 7674755343157132083220) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 127555161342088) (lf 85766739329052) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729796874311) (lf 6493974564656153624584) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962027) (lf 8560054946807259938842) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5570224147) (lf 98965375156276) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 7822239241346715402292) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 5534689831825006821388) (lf 14027448519) (lf 14027448519)) (node (lf 2023639) (lf 891813885987192868) (lf 2023639) (lf 2023639))) (node (node (lf 10330428900450345582600) (lf 9329049672) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953558581) (lf 112156629106752) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 7231952416195958210572) (lf 14430134423) (lf 14430134423)) (node (lf 3244315) (lf 7305793463174249873470) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 10805821596) (lf 7516717080) (lf 10805821596) (lf 10805821596)) (node (lf 14161633475) (lf 5682227753418909384712) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 891795194289356822) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 647179) (lf 94567328481304) (lf 647179) (lf 647179)) (node (lf 6862972516324592599178) (lf 8412670146501176623132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 1071931485487136776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 891800691847495712) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 83417800140907063963435012) (lf 100064618414134) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 8412634130898297126964) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 6272568601973985820684) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958079) (lf 7453313359374526644262) (lf 1958079) (lf 1958079))) (node (node (lf 8043618172539944263818) (lf 9060614240) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136351858475188) (lf 125351037239360) (lf 136351858475188) (lf 136351858475188)) (node (lf 50033349713947) (lf 6789077440436839301140) (lf 50033349713947) (lf 50033349713947)) (lf 3211559))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 55528894275589) (lf 1026938369496236056) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 7010429355525432049672) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 7305766419586253045782) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 9060483096) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 810742497369554988) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 7674611221371986198536) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856913489) (lf 7674638256163890004000) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 4832362507) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 100060390490166) (lf 1499191) (lf 1499191)) (node (lf 5839151171) (lf 6125039685380314759180) (lf 5839151171) (lf 5839151171)) (node (lf 3178761) (lf 8560081977201117233194) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 136348770959472) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 119853210615880) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 995415378645057692) (lf 720657306655916052) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260721)))) (node (node (node (node (lf 286731) (lf 3244351) (lf 286731) (lf 286731)) (node (lf 4228128799) (lf 1053936877918584856) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 981902374027870294) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 6789194534027151147028) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155211) (lf 3162479) (lf 1155211) (lf 1155211)) (node (lf 12416589991) (lf 6715425576528734748700) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 5903651732698609958920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 1044919782924910618) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805715081) (lf 819749699509993516) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 918828888426643500) (lf 12819243183) (lf 12819243183)) (node (lf 8707800064226900869260) (lf 7453367386077380771848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 855775192826560548) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 9329049664) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 918836583665827898) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803989) (lf 7010528436916257636364) (lf 14832803989) (lf 14832803989)) (node (lf 3277077) (lf 7231979461982978293816) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 35736342749209) (lf 1116992771199516696) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 1117019159479058534) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611234) (lf 5903651740395191353366) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 85768349941788) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7305631303900850290696) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 7305739400187512029210) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14161191059) (lf 954862082686615563) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 837768491032854580) (lf 11879686289) (lf 11879686289)) (node (lf 1695947) (lf 6124985642184786214924) (lf 1695947) (lf 1695947)) (node (lf 16577650871) (lf 936856480001851428) (lf 16577650871) (lf 16577650871))) (node (node (lf 85231410240267290920763402) (lf 112157702848523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66524816023607) (lf 116554675683392) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430036119) (lf 8781478918390379118604) (lf 14430036119) (lf 14430036119)) (node (lf 3375389) (lf 7674737355146901635140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 6443040792) (lf 1335331) (lf 1335331)) (node (lf 42336097181763) (lf 6272523563778688778248) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777095) (lf 7010510428015306260502) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 102263909990424) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 981870487116922908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 7010510420318724866056) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503521126143666995278) (lf 6789149504627947126816) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 83418980840616371656237060) (lf 1026920779927552054) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 6863008549520194945170) (lf 8486457135990288580660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 7453160222693544607756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 991297) (lf 7305766428382346068006) (lf 991297) (lf 991297))) (node (node (lf 18143888236557) (lf 136348770959456) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 136347495694400) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 7674521155976508391444) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326247))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 128649974775832) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 7674512142180183867400) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 7674737329858134196246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 128649974185995) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 819749696624312364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301387) (lf 7231916385199915925512) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129856716849) (lf 7453313356075991760928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 116557292929088) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680295) (lf 1053942375476887606) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 7010483400919983849484) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 7305793452179133595690) (lf 3293449) (lf 3293449))) (node (node (lf 88521223348365) (lf 85766739034136) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107381) (lf 125351842578504) (lf 12685107381) (lf 12685107381)) (node (lf 1761487) (lf 6789122476433113088020) (lf 1761487) (lf 1761487)) (lf 3424565)))) (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 10805829787) (lf 98960341893144) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 1026940568519573594) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 7305739396888977145876) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 15637880999) (lf 8486313007608072929308) (lf 15637880999) (lf 15637880999)) (node (lf 963883583311200390) (lf 6493947543058389352456) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 61030076604459) (lf 7305658335394219212826) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14027071633) (lf 94564442800139) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 8412679162496524402732) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 7453376393276635529224) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 936842186350477348) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338296188951) (lf 116557561364552) (lf 31338296188951) (lf 31338296188951)) (node (lf 135801968320663) (lf 981886979791339578) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 7674611223571009454092) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 7674728341350577111096) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 53330676293657) (lf 112155286831128) (lf 53330676293657) (lf 53330676293657)) (node (lf 97322144410151951708749891) (lf 1103463281961631756) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 6789122477532624715798) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 85769423683612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532530700077023240) (lf 765686706262540296) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906726117) (lf 7305793443383040573466) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013756563) (lf 1026919680415924276) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 954862082686713908) (lf 3959857203) (lf 3959857203)) (node (lf 1958095) (lf 7010429357724455305228) (lf 1958095) (lf 1958095)) (node (lf 16712016057) (lf 1044946171204288548) (lf 16712016057) (lf 16712016057))) (node (node (lf 102815008792731) (lf 117654187327499) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 1035945568885194816) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577650887) (lf 7674737324360576057356) (lf 16577650887) (lf 16577650887)) (node (lf 3244321) (lf 8560226107782356140102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 112156629106712) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 7305541231908302716936) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 6789167513528898502678) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 9060286488) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 85769423945756) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 7674593206973476683784) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503521126143398363182) (lf 8560036935707285307424) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626117) (lf 100064887177270) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869908) (lf 981883681256456244) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 114912791199888) (lf 6789095450437302304780) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162371) (lf 8560172046994641551398) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635340) (lf 1117018061242564708) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 128650377510976) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698504347) (lf 6272586620770541846548) (lf 14698504347) (lf 14698504347)) (lf 3309867))) (node (node (node (lf 9739988966106397196292) (lf 3539301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 125351842578456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 675614713312362504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498697) (lf 6125039693076896153626) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 774704907143184412) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8412553061706957799468) (lf 3288719403) (lf 3288719403)) (node (lf 112713566560397) (lf 8560081958509419560968) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 8560145022098342395936) (lf 974931) (lf 974931))) (node (node (lf 84022336846697872777953286) (lf 119852807749643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 9150503894947532996662) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 7674566187574735667212) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 7231952435987167510576) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 981870486713761816) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685058205) (lf 136347495825480) (lf 12685058205) (lf 12685058205)) (node (lf 193520556703776) (lf 7453205263087864905748) (lf 193520556703776) (lf 193520556703776)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 10671579287) (lf 1035926877187244056) (lf 10671579287) (lf 10671579287)) (node (lf 35738356228129) (lf 1035953265466703968) (lf 35738356228129) (lf 35738356228129)) (node (lf 1603338648727339076) (lf 7453367392674450538516) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815433) (lf 7822239228152575868956) (lf 15637815433) (lf 15637815433)) (node (lf 8486466157489704943750) (lf 7674539163777948139528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 7010528444612839030810) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 1116987273641295883) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1026915279752134700) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 7674755336560062316552) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 891809487940616228) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 6443040779) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 119852807815232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949585891350) (lf 7010555458514021908492) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3490073) (lf 8781541992974418231352) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972919787536) (lf 6442975256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 1103490773510832196) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 8560009908611962896406) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 9060483083) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 918820092333621276) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829174300739) (lf 891787497707962376) (lf 58829174300739) (lf 58829174300739)) (node (lf 15906676909) (lf 8560199061995336056858) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 1116991672963498036) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 1053941275965259828) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 7674512144379207122956) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941693) (lf 6789194543922755797030) (lf 1941693) (lf 1941693))) (node (node (lf 102815008776339) (lf 1117012563684425818) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416639157) (lf 1035947767908483136) (lf 12416639157) (lf 12416639157)) (node (lf 1753300) (lf 8560226075896518934540) (lf 1753300) (lf 1753300)) (node (lf 3227941) (lf 8781695128555888640080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 1026937269984591896) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 5682263782215928414216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 7231952421693516349462) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 116553869885451) (lf 1433739) (lf 1433739)) (node (lf 103915728511147) (lf 1035913683719208988) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 7010528434717234380808) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 7674611234566125731872) (lf 16040943823) (lf 16040943823))) (node (node (lf 810733704834072708) (lf 1026922978950807610) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 1116991671688233012) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 7453178237092054122508) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 8781587019075087368230) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397517) (lf 128650377510923) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 112157702848584) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 7305604288900155785236) (lf 14832853149) (lf 14832853149)) (lf 3522861))) (node (node (node (lf 9740205143287027277830) (lf 3228009) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 774704902110019612) (lf 11745419427) (lf 11745419427)) (node (lf 56629748359235) (lf 6789077433839769534472) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642341) (lf 7010483408616565243930) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957257) (lf 837755301926486044) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 954857684640202796) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323589) (lf 7674674271766769500168) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 7453376406470775062560) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 125353386082368) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407757334) (lf 1026920777310273590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 186922681647124) (lf 891789696731217932) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162383) (lf 7231979457584931782704) (lf 3162383) (lf 3162383))) (node (node (lf 8117288054694580748428) (lf 1053928081825431576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356244535) (lf 981896875395989580) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 792714901499183124) (lf 7181492323) (lf 7181492323)) (lf 3309881))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 1302559) (lf 954857684640038936) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935570974) (lf 981901273442500692) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15772459235) (lf 7674593213570546450452) (lf 15772459235) (lf 15772459235))) (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 8486276978811053899804) (lf 15503646887) (lf 15503646887)) (node (lf 98530627489893313900199942) (lf 7674521149379438624776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 8560009910810986151962) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10805715085) (lf 85770967449628) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 94565516705836) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 7453340364479616499720) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 8560226086891635212320) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 7516717063) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 981886979388473402) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916693) (lf 7305658327697637818380) (lf 14295916693) (lf 14295916693)) (node (lf 3326223) (lf 8560181059691454447664) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 1564831) (lf 100062001020952) (lf 1564831) (lf 1564831)) (node (lf 35737953509409) (lf 1035953266137808996) (lf 35737953509409) (lf 35737953509409)) (node (lf 130307497681093) (lf 8560226080294565445652) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (node (lf 127555698213000) (lf 954848888547180572) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535120453641) (lf 6789122469836043321352) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 8781415875692177211418) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 98965106786356) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 819754094670823476) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1712335) (lf 5682263784414951669772) (lf 1712335) (lf 1712335)) (node (lf 2023607) (lf 936849882931986468) (lf 2023607) (lf 2023607))) (node (node (lf 1269787) (lf 136348770959432) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 112157702848576) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761479) (lf 7305739392490930634764) (lf 1761479) (lf 1761479)) (node (lf 3277083) (lf 7674728344649111994430) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 88521290514576) (lf 136347495432216) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235375299) (lf 5903588682303826657288) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777123) (lf 936831191234150422) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385031) (lf 98965106622488) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 8486457122796149047324) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 6272640657369000624136) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929871) (lf 936836688792289312) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 83418980732527781374738436) (lf 100064886849590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 918833287546896436) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 6493929530858903093260) (lf 53331750363153) (lf 53331750363153)) (node (lf 16510730430) (lf 7674674288259443916838) (lf 16510730430) (lf 16510730430))) (node (node (lf 8043618172539877081226) (lf 7516979211) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 126450683084864) (lf 1531963) (lf 1531963)) (node (lf 190221619183690) (lf 7010438369321756573716) (lf 190221619183690) (lf 190221619183690)) (lf 3227943))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 10773132750418740527108) (lf 119853210615832) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 7231790284410349322248) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 7305793441184017317910) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 6442647563) (lf 1433759) (lf 1433759)) (node (lf 846773498580123788) (lf 8412526040109193527340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1495239061920104460) (lf 8781415865796572561416) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913457) (lf 8560081971703559094304) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087519248516) (lf 9328721984) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638441930791) (lf 918834384642506806) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430150867) (lf 6272613637970259607564) (lf 14430150867) (lf 14430150867)) (node (lf 3211529) (lf 7674674290458467172394) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 774704900767711256) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844155546) (lf 7516979272) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794263) (lf 6125039689778361270292) (lf 1794263) (lf 1794263)) (lf 3309873)))) (node (node (node (node (lf 548875) (lf 3277119) (lf 548875) (lf 548875)) (node (lf 2080595991) (lf 94565516541976) (lf 2080595991) (lf 2080595991)) (node (lf 12819325111) (lf 1053959967663194198) (lf 12819325111) (lf 12819325111)) (node (lf 15504007363) (lf 7674638249566820237332) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 3244399) (lf 1269899) (lf 1269899)) (node (lf 11879637129) (lf 810733699129049116) (lf 11879637129) (lf 11879637129)) (node (lf 127007486173379) (lf 693629111821877256) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016101) (lf 6272640667264605274138) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456905) (lf 94562295316491) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 918828889500385324) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898132620) (lf 7674728314962298044424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 828755793682972708) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 136348502523968) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 102262098165818) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295802005) (lf 7231889365801174908940) (lf 14295802005) (lf 14295802005)) (node (lf 3162391) (lf 7305766438277950718008) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3490121) (lf 1597579) (lf 1597579)) (node (lf 35736342732825) (lf 102258876825624) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 1117021358502314090) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 6789095455934860443670) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 1026906483658850332) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 7453205256490795139080) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071986469458493610) (lf 7453313352777456877594) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403111059) (lf 954862086377865268) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409680) (lf 837768493180338228) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 1044942872669356068) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 981901273039798283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279136281) (lf 116555749425216) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577650839) (lf 7231979437793722482700) (lf 16577650839) (lf 16577650839)) (node (lf 3440925) (lf 8560181070686570725444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 125351037042712) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 6493884492663606050824) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777063) (lf 7305658333195195957270) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 9060220952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1026906483659112476) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 7231871349203642138632) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143666995246) (lf 7231871362397781671968) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 1035927978913873974) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 954862084565925940) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 7674521151578461880332) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925793) (lf 7453340380972290916390) (lf 925793) (lf 925793))) (node (node (lf 15944730714125) (lf 1035953267949748324) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 125351842578496) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853147) (lf 8559964871516177481748) (lf 14832853147) (lf 14832853147)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 7516979224) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026937276964839618) (lf 8559955857719852957704) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 8560181045397803286550) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 9060614168) (lf 1187857) (lf 1187857)) (node (lf 1062952877763674252) (lf 8412535047308448284716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323595) (lf 7305703361494888349704) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454063665) (lf 7674674284960909033504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 116553870213131) (lf 47830836387863) (lf 47830836387863)) (node (lf 30239992635415) (lf 100063074844726) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 7231844329804901122060) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 7674728333653995716650) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638229) (lf 918820090991050776) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107373) (lf 1117018059967332424) (lf 12685107373) (lf 12685107373)) (node (lf 1761439) (lf 7010483405318030360596) (lf 1761439) (lf 1761439)) (lf 3473717)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457347) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 918833285130780696) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 1053962166686449754) (lf 12819292319) (lf 12819292319)) (node (lf 8634112179769926238370) (lf 7674674278363839266836) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 42333143932933) (lf 3408241) (lf 42333143932933) (lf 42333143932933)) (node (lf 15637733513) (lf 810733702350274588) (lf 15637733513) (lf 15637733513)) (node (lf 1035941177349128326) (lf 7010456377123196321800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098570) (lf 7453232287984164061210) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 981879283209945132) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 7674737322161552801800) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 1044928579017981988) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301641) (lf 117656804573256) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 102262098362426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8560054939110678544396) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 8781532985775163473976) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87045020344130017658339344) (lf 116553870213144) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13356277955) (lf 1103489670912180246) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 7231844335302459260950) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980775231620) (lf 9059893259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 1116978477548437532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532530700077006856) (lf 792708304429416456) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726093) (lf 7453376403172240179226) (lf 15906726093) (lf 15906726093))) (node (node (lf 14161240211) (lf 98965107114036) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 981883680853590068) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (node (lf 1121531563521933496) (lf 1044949469739221028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102814874558611) (lf 1026938372113596502) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524816023577) (lf 117655261069376) (lf 66524816023577) (lf 66524816023577)) (node (lf 14430036119) (lf 8560181039900245147660) (lf 14430036119) (lf 14430036119)) (node (lf 3277089) (lf 8781587036667273412678) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 1026932871938015256) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 7453115184498247565320) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 7305676347593705472022) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 9328721944) (lf 1433745) (lf 1433745)) (node (lf 26941055082509) (lf 1116978477548699676) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 8781397851398063046664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503516619794991923246) (lf 6789167519026456641568) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670533) (lf 1116992772475125814) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112755220) (lf 1035926877187604532) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14027440272) (lf 7010456379322219577356) (lf 14027440272) (lf 14027440272)) (node (lf 3187075) (lf 7674737338654227218470) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 126451354222603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648939) (lf 1117021358502264896) (lf 103916399648939) (lf 103916399648939)) (node (lf 990912328639266970) (lf 6789095454835348815892) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375405))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144912192639614982) (lf 126451354222616) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 6124994647185017716744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 6272613645666841002010) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 810733698323546123) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 837764096207568940) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 7231952413996934955016) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 7305793446681575456800) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 9060483136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93694038668630720082395158) (lf 954863183003811894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 8560009903114404757516) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 7305739412282139934768) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 85768349646872) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 954875277631717452) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 7674566191972782178324) (lf 1859683) (lf 1859683)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1335429) (lf 1335429)) (node (lf 12819095707) (lf 98963563118616) (lf 12819095707) (lf 12819095707)) (node (lf 4362592313) (lf 125351842578528) (lf 4362592313) (lf 4362592313)) (node (lf 1603338648727339044) (lf 7674728321559367811092) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81000834017453136398098442) (lf 3391859) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637880969) (lf 8633895967397272535068) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453701) (lf 720650709586149384) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245323) (lf 7305676349792728727578) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 1053936877919010860) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 8560226073697495678984) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 936845484885409828) (lf 16712130775) (lf 16712130775))) (node (node (lf 31338296188937) (lf 125353654517832) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651826838) (lf 6443040832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540295949585793046) (lf 7305703363693911605260) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3522841) (lf 7674755362948341383224) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 87046201075363972785569808) (lf 125351036977176) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13624729795) (lf 1103496271203270726) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 765694402843934742) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 136348770959367) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 918820093407363100) (lf 129205167038635) (lf 129205167038635)) (node (lf 99739700883462732043010058) (lf 909801896485879816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 8560226083593100328986) (lf 15906480301) (lf 15906480301))) (node (node (lf 46731190542357) (lf 837769595577647158) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170915) (lf 98963563216948) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 8559955859918876213260) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 7010591501604692099110) (lf 1810621) (lf 1810621))) (node (node (lf 120409073868947) (lf 125351037239307) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297269) (lf 1053962166686400576) (lf 136901614297269) (lf 136901614297269)) (node (lf 2031830) (lf 5682272796012252938260) (lf 2031830) (lf 2031830)) (lf 3260709))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 1017911383730471075) (lf 1035944469373550616) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 97926681115943860034904068) (lf 5903624711100845686792) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 7305739397988488773654) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 116557561364504) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 1116978477548830748) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 7231889363602151653384) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 8560054950105794822176) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 102263910432826) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296319124) (lf 1035926877858742324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6107603027) (lf 7674539165976971395084) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 6789194546121779052586) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638235) (lf 1117021359777448042) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911211163) (lf 1117004865827602504) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 7453178241490100633620) (lf 14832804045) (lf 14832804045)) (lf 3178801))) (node (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 12282290339) (lf 7527046286976412385308) (lf 12282290339) (lf 12282290339)) (node (lf 47834058006599) (lf 7010438362724686807048) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 7231844337501482516506) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288604689) (lf 85766202163211) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 981879282807078956) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 8560117987306438590472) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7674737335355692335136) (lf 2023651) (lf 2023651))) (node (node (lf 118208171532435) (lf 125351036977163) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091763) (lf 1053942375477149750) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531270608053633044) (lf 936825693676011532) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 7305766433879904206896) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939732) (lf 85769423388696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356244511) (lf 1053954470105055308) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024067) (lf 828743699055018004) (lf 6913024067) (lf 6913024067)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 2214846491) (lf 94564442800152) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893935505438) (lf 1053958868151566420) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 6494019607249497178132) (lf 15369789635) (lf 15369789635))) (node (node (lf 352267) (lf 3506539) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 774704905331245084) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 8559964864919107715080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 828746997589901338) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456909) (lf 85768349646859) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 1116987273641459756) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 7674701293364533772296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 8781695102167609573408) (lf 1728691) (lf 1728691))) (node (node (lf 963870386419851398) (lf 9060614208) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107859607) (lf 102261024358458) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 7453232280287582666764) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 7674755358550294872112) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 1053942375476805656) (lf 1318945) (lf 1318945)) (node (lf 4362543137) (lf 9150621013826612281444) (lf 4362543137) (lf 4362543137)) (node (lf 130307766132933) (lf 8781587009179482718228) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044936280432230536) (lf 963856087936139292) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 7010483398720960593928) (lf 57729259986953) (lf 57729259986953)) (node (lf 129207851638955) (lf 7305703371390492999706) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 98965375221812) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 819754095744565300) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040730831) (lf 5903624713299868942348) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 882809985133166628) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 112159246516300) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 963886874261880896) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761431) (lf 7453313345080875483148) (lf 1761431) (lf 1761431)) (node (lf 3293467) (lf 7674737351848366751806) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 10805821584) (lf 112155286896664) (lf 10805821584) (lf 10805821584)) (node (lf 8338874188302428700867) (lf 630578717038575624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 1044917583901655062) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 98965375057944) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 954848890426392604) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 6494001586253917896712) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929839) (lf 1044923081459793952) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 83418980840614172431630340) (lf 100064618610742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 954862083492184116) (lf 12550824099) (lf 12550824099)) (node (lf 62127843385361) (lf 6789077436038792790028) (lf 62127843385361) (lf 62127843385361)) (node (lf 991345) (lf 8560118003799113007142) (lf 991345) (lf 991345))) (node (node (lf 1286173) (lf 9329049696) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 128649974775872) (lf 34638576050203) (lf 34638576050203)) (node (lf 190221619183642) (lf 7305586274501646270484) (lf 190221619183642) (lf 190221619183642)) (lf 3260711))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 10773348923200854310916) (lf 125351037239320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 7305577260705321746440) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076843046387410583718) (lf 7674728322658879438870) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 126452897726488) (lf 1695903) (lf 1695903)) (node (lf 1062952877965025450) (lf 810742498443296812) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1495237412451287052) (lf 6789194527430081380360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 7231952427191074488352) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238247673875) (lf 112159246352448) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638441930775) (lf 981884780365217846) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698586323) (lf 6493974566855176880140) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 8781478934883053535274) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 819740897712504856) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 136347495694408) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794255) (lf 6272613642368306118676) (lf 1794255) (lf 1794255)) (lf 3375413)))) (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (node (lf 4228112411) (lf 1116987273641295896) (lf 4228112411) (lf 4228112411)) (node (lf 12819325103) (lf 117655261151318) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 8560081965106489327636) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 15637815463) (lf 810733701276532764) (lf 15637815463) (lf 15637815463)) (node (lf 127008023044291) (lf 6125012661583527231496) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355080093924) (lf 6789149501329412243482) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14026940553) (lf 94567328645164) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 954857685445673004) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 8560172030501967134728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 855777391849848868) (lf 2007253) (lf 2007253))) (node (node (lf 31337759301653) (lf 136347495432203) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 918836586081779770) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 7305676342096147333132) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211543) (lf 7305793459875714990136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 53328528777241) (lf 102261024309272) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 1103464381204840456) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 7305604289999667413014) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831894059) (lf 1035913683047809052) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 7674566185375712411656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1062978719843958954) (lf 7674674281662374150170) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013723795) (lf 981883680853491723) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 98960878862388) (lf 1466419) (lf 1466419)) (node (lf 1695943) (lf 6493920523659648335884) (lf 1695943) (lf 1695943)) (node (lf 1693419988264484920) (lf 936857579513495588) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 85232590957989897410068490) (lf 116557293027412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35737953542169) (lf 981902372551442496) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134471) (lf 7305766414088694906892) (lf 14430134471) (lf 14430134471)) (node (lf 3490077) (lf 8560226106682844512324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 7516782616) (lf 2885984291) (lf 2885984291)) (node (lf 55530236715075) (lf 6789032397843495747592) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805324288199) (lf 7674593214670058078230) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187979) (lf 4295163915) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 1035913683048071196) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 7305658325498614562824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110620845065368920025317422) (lf 7305658338692754096160) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 1035927979182309430) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638579237) (lf 963869282746941492) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027440332) (lf 6125012663782550487052) (lf 14027440332) (lf 14027440332)) (node (lf 925761) (lf 7305793449980110340134) (lf 925761) (lf 925761))) (node (node (lf 18143888187405) (lf 125351842578443) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 126451354222656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698569931) (lf 5903651739295679725588) (lf 14698569931) (lf 14698569931)) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 136347495694360) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 5682272789415183171592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243941) (lf 7674755344256643710998) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140957193) (lf 136348502523928) (lf 1140957193) (lf 1140957193)) (node (lf 1062952877965025420) (lf 9150404810258172526636) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724082829) (lf 7453277314084833198088) (lf 114912724082829) (lf 114912724082829)) (node (lf 7583965233) (lf 7231979448788838760480) (lf 7583965233) (lf 7583965233))) (node (node (lf 47832447000599) (lf 117656804573248) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 1116992771199598646) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 7305631306099873546252) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 7674737340853250474026) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 954848888546885656) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107357) (lf 126451354222664) (lf 12685107357) (lf 12685107357)) (node (lf 119861130412190) (lf 7231844334202947633172) (lf 119861130412190) (lf 119861130412190)) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 12819112095) (lf 98962489376792) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 119854284406874) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876069) (lf 7674701299961603538964) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589961) (lf 6863008536317934354460) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575395639430) (lf 7305604282303086018568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1630363545429098538) (lf 6494019610548032061466) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7674638256168252833928) (lf 94565516541963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 981879284283686956) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 8560181037701221892104) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 828759092217905188) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 117657073008712) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 1116994970223116346) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 8781415867995595816972) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408153) (lf 7674737348549831868472) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 87046200935750735069642768) (lf 117653516058648) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1103483074916057126) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 7305631311597431685142) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 85770966892555) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 85768350007324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 828737101985251336) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7674737332057157451802) (lf 15906726061) (lf 15906726061))) (node (node (lf 7748434236364146507923) (lf 98963563118603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 98962489475124) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412361) (lf 7305577262904345001996) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 6789167522324991524902) (lf 2007229) (lf 2007229))) (node (node (lf 120407060603027) (lf 1035945571368353878) (lf 120407060603027) (lf 120407060603027)) (node (lf 11511056563710617616408) (lf 119853210615872) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16711868629) (lf 8560199054298754662412) (lf 16711868629) (lf 16711868629)) (node (lf 3178789) (lf 8781695123058330501190) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 15235080355) (lf 112157702848536) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 7674476113383164837896) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 7305703369191469744150) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 112155286503435) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 8486529180390187106332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 6494019600652427411464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 7231889376796291186720) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136348821) (lf 102258876825611) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995733) (lf 1053941275965521972) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027423888) (lf 7231817308207136849932) (lf 14027423888) (lf 14027423888)) (node (lf 3195139) (lf 8560181054193896308774) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 126453166243942) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 136347495825472) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 7010456383720266088468) (lf 14832853205) (lf 14832853205)) (lf 3457325))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912193109417990) (lf 136347495825432) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839556) (lf 6272568599774962565128) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243913) (lf 6493974574551758274586) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2214731785) (lf 810733704162213916) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 9150422824656682041388) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 7305739390291907379208) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 7674728328156437577760) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 6442975243) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855654) (lf 8412679167994082541622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 828739301008506892) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293453) (lf 7674674293757002055728) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 1026906483658555416) (lf 121506572181645) (lf 121506572181645)) (node (lf 851282596235411612) (lf 954875278705459276) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 6913040483) (lf 8560009907512451268628) (lf 6913040483) (lf 6913040483)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1302683) (lf 1116991671687872536) (lf 1302683) (lf 1302683)) (node (lf 35738356162593) (lf 126451354222688) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603336999258325028) (lf 7674737328758622568468) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275464) (lf 837755299040804892) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 6125039683181291503624) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407546245291) (lf 7453250302382673575962) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1812127763) (lf 98965106720820) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 94565516967980) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 8781587002582412951560) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 1044931877552914468) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 126453166161992) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653868811560468630) (lf 7516782656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761491) (lf 7674638245168773726220) (lf 1761491) (lf 1761491)) (node (lf 3162395) (lf 8560226100085774745656) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 88521290514576) (lf 126450682822680) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (node (lf 65427854647335) (lf 792716001010810902) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 253963) (lf 85770966892568) (lf 253963) (lf 253963)) (node (lf 129205167055019) (lf 9150503880653881835548) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 936823494652755976) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1067481769849749676) (lf 747685501624156192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801155093) (lf 100064618348598) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 1116991671687970868) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 8781316788803793485836) (lf 62127843418185) (lf 62127843418185)) (node (lf 134156258083004) (lf 7231952430489609371686) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6862900449933387776138) (lf 126452897726560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711622839) (lf 119854284357696) (lf 16711622839) (lf 16711622839)) (node (lf 2031828) (lf 5903633724897170210836) (lf 2031828) (lf 2031828)) (lf 3309861))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 116555749425176) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289283) (lf 6124985639985762959368) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 7453313350578433622038) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 117656804573208) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 7527082324569524437036) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 7305676339897124077576) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7231916398394055458848) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087519248530) (lf 1116994971498381370) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098981675319574676) (lf 837769592691966006) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5704933443) (lf 8559982881516640485388) (lf 5704933443) (lf 5704933443)) (node (lf 3326211) (lf 7010555475006696325162) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682651) (lf 136348502524016) (lf 121506840682651) (lf 121506840682651)) (node (lf 102816351084699) (lf 116554675683400) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 7674539170375017906196) (lf 14832803997) (lf 14832803997)) (lf 3211569))) (node (node (node (lf 79174032212100) (lf 3359083) (lf 79174032212100) (lf 79174032212100)) (node (lf 15503515811) (lf 7822194192156302082076) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 7231799291609604079624) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738633) (lf 7305631313796454940698) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 85771235622940) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 94564442964012) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301325) (lf 8781478916191355863048) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 8560181050895361425440) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 126452897726528) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 100063075106870) (lf 101717107957927) (lf 101717107957927)) (node (lf 186922681532436) (lf 1044912086343516172) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244303) (lf 7305793455477668479024) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939724) (lf 810742494416699416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576148527) (lf 112157703012428) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024035) (lf 936830091722522644) (lf 6913024035) (lf 6913024035)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p33810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415a823c301041e0f1c82387c588161f14453880a906b204441a479f915a1e7a85bc2f501e6411c16890b68f93020c07982d50086025a139c8a7115e1eec3e287df04ce09cc33783228eb700543ad87c8a237046c0c58172a233023410f9112a15714cc87d5041a1560ada7e8c08f1fa13f6e0288fda819b03343759040a08b0b540799044a22f018413947818f02033288ac1150a4603aa889c11522231494075510fa0d6026a3c5c88f0f15443602e9066a2171bac2a5507380d641ca884c41f0469441e043909aa20b20743b1510389b2154a44ec641113a21da871c43121c541c683880cca2030bec82350ff903e20c64578830a1fb023c18380ea89a7024426950738b56060a3bdc05d019a1dec456876300ee00148254821819a41cc0ba477f819a1dec3bf88ad114e1d8c4108075000e121287cc0cd0ef61dfc45688a70ec6208487c848489af024426b50fb80d20c2407550f5841e021487a50f9800e01da551c41f154543de1b79056a1eb047c879c36f213543c601c809aa1df427c3e847678a2a01742188766a1db01743b3c4a5090d10863b388a70fc2108241fc83f0a9510862108326a1d7039c06985548f0b1e1406650e9819a1dec456876300ed439e2c685bea1cb01740c88174a1c71a4c26150e1894e1d6602e8758a17b064485e50df8ef60332820d041064d412e8258272913b22c444e86f8a16f025c85b87c8a1af017486b50dda13e1f8203dd03f00f5436e07b90d980ba01ea86bc03d00e543560c880f705ea415a869c751046d434620f8326a0af017483e88630f9209c4007800520ad41f602e876b0f2a41f2838d07104ed2036447880ca0bb0054066905d0ead1f4e43187d2a19f049486550cd81d21552865c0670446169c0c14819914e2062413c811104d41ae83580cc8efb1df4066505f878e033482f81aaa19300ec02e80f7039201d43c38142a18f428411a50c580ba03bc04b80752187427c3b950c1823e05ca159c3c7056542fe04382b28fff22c43ff50bd80ba03dc104823502e61e443d950bb908a20443bc50b98fa642de43187768eb7218c3ad47838f06033285ac8b106661ffc1e550b38326062c1a950b186660d4a801c33307951f363e69003064142be19983508f0f1e1c4578764a15b149c07547c182061f0284cc333213142ae066905d0f9d42a645687cca14f094431e8278a14b021c0669071208d428e45387c4a1431ecc84fc8a70ecd424e0309092a13b064411a509b80be03348398178a1330d4481983ca8ffb22cc3fe50978f9e41dc1915095809e3faa849c03b00e51dc64578770a087410c19150918c3a413e37c904f10d1423e3e1908d915e1f3a838d0710f89420e0309082a117081c0e580cd013241ae3bd88ad0edd2a1607982d506451f06045804d01591d765428a9304c22b5a3aac7c10f921d543ae8763104a41aa844c77f01991d66066877b0efe1d543ac8763104241ae8358076a10f229c41050858f92218c412508384a209ca840c113048d41fe08f906ea0fb01cc0018172a0db41b4066507b812e0c8483cc77120ef22bc3ef507581221484075506fa0de03323c8c8a70f2141ce3c89071914e1dfa837c7811ffa05ca836c783064a1f963ae87e4a0d7001c243478d915a1e32834c05f007a03dc0c8906780e640fe066903f0ec51e9644787a4a0a7414c3e05065841a05ca831c4250641418645687c08f4322bc3d0481d915a207282fc7a120bb22bc3be505b8f6208da0e1c08d0385416609281808f271e4c44787c6a0af05cc03990558f1a414e4568762a0a322bc3c3504f9166226a824c08f20913fce0488ff2a09b1d743e4488191622202825c7c9019a1d743c1504986220b1a0e2c08d0389411e1288270838b04b40e250458642410e06690418fba40fe456877aa07b16340b0503b811a0712819d0330ff940e612a82570e1140de0508510a06b069c0e847e991621fa22ccc71309021662259c59d032a12ca3f9c8b30fe540ce45987e6a06315742bd502f82de0de244fc89f0df140b63d688499156212242cc85911661eaa3cdc7190e891d863b0879a90bf217c4338804a057211c814c8b310b1409e37c885b1156227a812c84710a322cc428502387c60f941a382c4a0430d4c3f78761109a15ea80fd0190e1140763d687eb91561faa80dc5610b8d406601780310c29405e12d83130589405638b816f0b35404e18882c2a0230c3c16245578d6a176426585068a9f153c06b8556a01f156c2bc500d803600c423750098a5e4022805c5b50b5e04da7f1c43d1fc540262d28feca00f0c8c802c7c1200722b43ee500187da0f9a404c8ad10113ffe4118ffd911e1e4a7fdc4950c8f191c32787089ff30fac19d83589fef037407180349feb01ac29484929fe714ac26b4ff18a6603aa7f7c5251fdb08642f74feb82163fa6032807e849304940ae42438492034c1214fe78a4a15527f2c11106593f8e0488529099d3f6604884371fb13f862918fdf80d610d424a4fdd8a4615527edc065021e01fa7ecc4e90a42133a7ebc52309253f562f083f50e7d3f4e2f0873e8d3f1a7c7e8c313058d3f3e12982c29f9b12e434c486b916221aa7e5c65d1f853f2609a81c09f8f15a42b580349f8b0cdc1fd83c89f87094c18782889f8315842e24fbf8a7a3ef2600c53f0a8630027dec4810961) (ReplayFast.packedGroup 6 0x1b828eac5d11f9144fe2f787230e8942661b38172900304cc19d81be8bfb107c10590c68abf08441b78172828f44fc17d825100ba021c01d909302361d8c3b2875320c242a4828910121060adc38a836906da0dbc2fe90990796051c400855f11151f3e35987cea12f0b3c12790968eb71d6c88b51d383d6090a8e8c217048d44c630991308ca7194c32c8708a39f1cfc171832ca39b177c39f51cb8432091a8e4c441087e1c228e3c8270909417e04382fd20bd47160ae91c387e60d62820c08705fa0f1c82051c1a0a6445a8dfd0f508dd46f62918494a37705842ef81fea3730c2c7f251b78836431a8dac24d21ae46ce8298270a36314c424a51af86720d628d6c1cb046946ae0148180a353041c19651a786160cb28d2c0390956138403a91a3a18602628d0c30d0659467e35a86aea33b00647f4519b8bee187a8ccc0ef007201ca8cbc2ff211146561128416a3270f1c10781aaa3230c2c1129112a31f08948aa518d821a3fa28c5c15d02ca04a41ac51898c161aba8c3c42d090946160928188a30716ac0c180310925460687a8472a2ff006c7f4517d8072072c863517b85ea18dc37286ce886710cc40a51798f121dca8bbd0a1046d45d621a91738b4a45c62978492a29f453c880511b85a6446a8b7c4e1013145b61b18416a2d71d4411a50d3a1a608d28b4c5a50925459e0198470a00f0bd431b86e5200e445a82dc86720b520fe433883ea2cb10d424d5163859a02c28b0c1c70485457e11087d0a2bb177439f515ba13e01da8acc5311fbd44fe07c82f3059e44fa8abc75f0fcd455618c8ff0a2a710b4243515181d2105a8a7c7c70ff20eda8a6c31905d314c407542e585d21cec172509785e6425c15a514ba2021e4c832514990ae226a8a3c78d20c945161e28416a287427c0395141886a11ca89fc24f007a0ad489ed0ef00e50bae35b82eaa237010c127809721720ad23e6c087059e093c3e6511586461d3c190510fa0aa01ca0f9c1f103e61cfa87ac43b08721c22878c07320aa4192876c5050e7d439617a907b81e6010c16a907aa1c7044c2a850b7a16e1d8a86fc19120c9435681485c4a1a316ac249439da14609c21cac3950e020e72864c277210a121a862c7dd216f202420447cd85e61f3283dc08320f5429e04190b6a08b020c822508b8106443a825c061209541c60309070a0d303c48454ffb80d63fea823c04f1fd11d5603187549167082483448b180c2411a159c087056522be17b90d0915b022487148ab860243d2453c063214d229608e90c89147020c86248a18412446a44fc06b2229226610490e49127082486a48918a2e43b2447c08321e101de02e807680e70174039407980ba01e203ac05d00e906ae04281aa84e30184138409b8106026a15ac087056906b604281ac835f02140d7448780c6121a04bc083012d12fe04484be890b018c242448b80c6122a244c063091109d6030827484f3018413c427780c209da0bcc05f02f105d602f817482ef017c0bb417380be05ca25ec0890979130604484c08133020c04c409d8106027215bc087056d130e04484c2911722ac44f485591562152415c8ab10551e66455879890db22ac4364839916220e243dc8a710f51eee45387ba8f13229c3c44867915a437a3a9c8ad0ea520be456888a902722b441748079026201a3f8c8130fe11f6e40987da8f3b204c3ce485790ce215a426c867109920f6433883c905b219c41647af90ce1eba219c8990865221644c88849077226441d486f913221ba3afc8b30ebd21fe459887e90eb22cc43a48119022224a422c8111089206e408881a90c7218c448487d90c621f23fdc8630ff51efe43187be8ff3223c3fc47b5911e1ed23abc8af0ead205e45788168f7322bc3dc46f9914a1be244dc8a30df1205645086f88ebf226c37c4433902a10ca00ac75f00291d5e3ab80148ea71d4c00a50c781ee0174863513b878e083c17e8400a20301848805065823e017c8325133840e44ca80bc08f202d40460479010a027023c8094fd780d63f5a89cc10f1fb944de0898fe6899f024426740b5811602d2058c08b016118ae386862a86bb1c441ae435f8e220d7a7e5c0691f95134604884d089ab024426a428980d20a22165c08f05950b0e04782c2858b023c16242c7811e0b1a7e7c08f1f9d0b2604782c88d3f023c34f449580d612520c0c0670301061e03381868313019c0c440af811602ba056c08b015902ce04580b2830b019c0c2418380ce060a314c70d0c5118c638686308c5b1c34316462f8e1a18ba2c8c70f0b210d6e388835a86c31c441b043598e220d6239ac70b0e693f260468fc8838302340e041bf811a06fa24bc06b092d12660358498892701ac2494ff98e223fe27fac43d1fe944d60288fea9f8701a47e147cd8f9a0ad2863d0c700e531a663481cd18a941660339058a267021408e81c9035544c63088034a25b019c896512f8d6a1cfa3ebc7ed11321f5a896c2230301424e07c90928fa3019c2d381868f9f181435741fb8d721cfa0fcc1fb0e7a07e2139c0610fa209cc3e7512ba256072c0e48d38a25735c40e68df2a2530bdc07e841f064141de83b87cea24f1af428350c1841e01841b790c080ff0134032810300fd449620f8406a2470864120449b80d6126a890c1130aa9447e1f683e4901f218c407511d86d2)) (q (ReplayFast.packedGroup 6 0x38c06f80d10aaa4cd4123806700ca4cdc7308cfb03223bb299bc06700ca4cdc6428193195d4cde0ce81951c714cd6476874d11c54cce03580692663180c333532f8d1a11ca996c9990ea225824dfc9bf0ea225fa8a4c71322921662995c0e301a21552994c55b265240968129014a65304fc92153278ed2208c2528485000e01d2992c6a50d4e19828f4c20b23d14c8e32a8708a6430bd4825511d832a44723aac755222d4c7e099812903f94c761f683e2a637086c8395319849a4c5e1819116a62b15248add15b10854c4e7fb8494a6233b3c2528ed0a61f039c06b8246a61b1b643058660a61713cc984c437099d4c1e17c80f321114c162e8903a8f4f0f1c16887a70356000c00792908f4f1e9c3d287d30eea0acc0028096a6070fbc7e9529185e64a42980c20d023e05e297fc56d25fb111438452fb8ba63f8a97cc2fb04f144963a191251a0d2d261088178958714b4350844509a12176442885c95231d243a3874b1791286650c8a9113ee04fc5614a918276050452d4a1994322a4409e8b48a5ef22fc46c8141118921662e381d390b2074a97ac56525e71cac38452f188aa1bd62fc861a8de71bcc37a9020a5df085c93952ed8e761ce40ff81fd00a602c2975c4cb0a1d4ba633985f70c36138c41e887088ef17e423b8694a5cf0cfc0a8835ea5cb1b0c2fd8694a5c7015405a51898122023c8c44cff9f2a33fc2508f9aa5c3332479f84a11e8148e691c8872a5bf022c04786bb05d947068e080768b37211c428859aa5bb0fe43a2517d840e45f296dc71b0e694b66218905ca5af1a2c14452d581ba033c048808b0d724ada969c1951a193a1e6a982d31d0d4b4644d92cf909a15e2966c5e10a1937566f58dd5039634c230ec61d259721bc3f652c9866204ec1a952c786620d4a962c51d0da63c6643187829b370b4c1678d9a9af335e41688f18a58717e430e4dd3811e374c96181cb039a379a961cdd30116023c69681c91ac94b062fc82ad0d2d4afe25c85c4925b024404685d72571237695f892d118e050446e492d827a04ec49652bf918223dc09f8900a05f1c5c81752bd8aba04fc81052bb8fe2213a8ddc08b0052006404691bb03f14ae62b385d4a35703648d546458c8a1c22401c3f105d90f3e15683cf0d2e221440152b390de186a6e9c08b011e02346a88e75039e374a8fac0391cf7146c8fa4d6b811602346aacd550fff4acc6f681cd1ad51fd63ff87f49aab355473d52b78aaa143295ac03900ea430c4474d5d839e07246ae4d559bae073c6aa52b38392072c69952b1a0aa05ca957c05501614ab612c825b0e114aae384825b07cd4aa604382f30f0543fe28d8431091643fc26152a780c209343a952a58a3a10c431e848aa54703cc07e8c44a543041c16e80b0a53f08741ee81bea53b044410b80eaa537044494cc21901d54a56298849897df085c93c4beb8cfe19ec5f746758cea19e43388bea8c3f17e430f4c2d89ba136c69a4bd5985a2f543a38bd2985b1d2c3a78c2ca3bb477424252938d621ad4267528d8d1612528f8c113020a34ea1bdc517094a47c4244437586ea1bd41bd527d842e0d8c93e8246a5130b3c85f527da5120cec1e1928d068e49f406a929525254a5e01c84dd01314a5614482930e0a1c043a185a50cc14a461689290a5271ccc1515291812e42e485f528f8cba0a2288dc69322354a3610b928b8222091a944c217082e035412352878d2612fa942c7a50eea0262941c20d023e06aa940c2d105a632d293fc5b702c149f610b927b8216091a92dc04324b549e61858416a4ef450c3b95275a186025a939c08f062203aa938c6b50d5549be07c8072a4db04cc1ed85e5207549ae08d811f1a4949a6099903aa4cf1d5c3b2482180be2082877d0ef217d4996168926384a242fa930c24f05a642fa83bc2f3064241dc85f525f85e6093c16782b4a4bb147c31a8486a4b7137416a809b24b341e419152578dd60c9a92ac21b025a0622929c5a524a314bc24c52418a524902927c5a51b8d493610e83dd0622105a925c3dd2025492617181070161491e2f080ab040549162fb861ca487156c2bd50918bee42420b2c127037d057e0b2801b02bd490621e849488ef186c436888288db11b400f8476a47f0424058523d80aa13cc21b846ea4771bf431552398fe20d4291bc7050c5d48d619d83e6a467159c2c8523188ca1642917c7030c5548b619c835ca45711943175229a06642c2913c2bd2001489630286a8a447182401a5221810a0224902855d243f216c424857aa43b05542c8521b8c12181c01a521987da1cfa90bc15706bd27563ed82d8930327543a78980a42b1ff43d55213857a1aaa908c2bd07c1483e19983cea4170224041920aa41b02240439206a41715042725209810a020c11881d2a40f17e434d52058aba172a901c061104a421c82690890016445a900c08b020a03aa8ffc73b0e7a141a8fec5d90ba947ee21a8492a3f3015405751f7878e102a6cfc0fb01de03e46cf51f58862129c8f9c48723e3441403b51ef8a5e084c2d785d10bdd444610c8113222147ae020805f01e247ac45091ed8f1a1dba8f5c1cf012d47a617b841f0801479e01f80f923cb12b403b51e38c161aa28f0c2f7083e1e0c4078400a3bf00fc250848723bb441403a51db9b7218f46d851d9809a02ba8ebc30d0a4e) (ReplayFast.packedGroup 6 0x58431dc15d02471c447e9412180ca254467d88d321ce3434216804b093e34740918121053233c2090c06700ca3214104806919a6093407e8d1b0241048e0328083010a22d462b8c9b045e078445b412185ea016c3be878326421d5c826863f0c76048409182710ebe059c454872f11dd346e034806519a60bd40338c850412037c02d80230186147c23f851b1a3e445c68d87c30f8e1d5c406811f1936174c81d83c5224919a64a888d300d2019c99f8669268a439c795934709424d3c07b932b1ea2399c126819121ae22d43b1829920c23e0417a88b308fe445a9a7c8d321ce038c0688555123e3bda9a3c0e301a201ac9a38555123e3bf29a3c8d301c6034403580670aaa4d1c7354f2b92a23cac25080e301a201ac2aa8f2e9e5719a446990e712a2038c06885551e554d3641887c2a6970c0487b53458cd225449a2934b095a234c03590e726563eaa9a5c06b26563eca9a3c19124714d164a884a1094e4d149958faea68b19a446990e68cd3254407180d1268a19a425385551c4919a64a880e301a201ac9a346658cd21bf4332534592a2038c068806b268a4d1e2aa8e1ea68b4cfc4a8932b1bfe4d140348e0505ea03e412680671b96247c6fa93490412435c87b87631c2e41843a191170c7a389a9a2c2991c194cfe4a880e301a24cfc2aa8e14a67f2544469806b0b7e163499f4e5b9cb60644773533fa6563e5c99dc4a11f254ce693b809891bf073c46f4e7fa67239fc0e68d6ea673073c0e48d58a6671e340b9532f91a616f2996c06b00ce38dc0c68df0a46315942ee9230a5ef132c35452398e9223ba8bcc6bd015614424a8c54311a62542621c24d2641277e21884bc937f25fc62e8c3f0396316a4bfc97f188a0734645497f839e0724621497584c2188200ac015104e122a4a8c74913bd24c606f80d1048e25fa46fc09922f20512469c0df01a201943c388df0e664cb44988951048e234c252849d19ea16344bf88ec91a71ccc99f88d292a301ac0328027002e254467b932f248d25460328027002e129424e9238928f491c67b4931a65a1e1c4ba8931128e0ea446949318f0e4cb44ba89bf11a60ebc49a85431261251e4a8894692eb25d42a18986a3e717dc8a448df8f0e4cd446f85b7265a037c06882470046005c97b927f2622064c0c591f302c20f04035806519ee128c67e51f380d601948f948e7877e239a8f9cc6d0946319a46fc8df265924fe009800523e5237e06f80d1266a091c3c387190e6a4bdc93f88df262205bc1df893ea62301ac0338065190e128c64052f780d6019c25784a51cda064477f527f80d6019465884a31955493e2fb861aa48f12942558f8e91a723b44695239a65e33d270cc4a509563862632cc67093a31924bfc06700ca25fa4a8c54312a1059e0b5816720b9477e3b1881d09093bce4228dc38a9236fe3a6854a98f71c6439a4c638d761cfa62fc13f0afd23b6471854311d909be86b876304de219a4dfc71f077a4cea4d8c42d23bd266691c924492ff25bc4bf899918c226be0c98c589333019c0328199132b062c63d497f80ce25bc0328c7118ba063c652496f92de06740c881971b8525be4b78deb032a36fa4b7c18d033638ca4b5c2790f2605e24a1cc85031631aa48fc0df01a2091a473c71f0e691e1e3c3933491b30fd4923478791ce1e1c99c83bf0e321ccc1e0806b00d224fc46c82331262247c4b58995128626fc3a1866892d7038c068806700ca16dc4d8816f0aaa321248fc06900ce0194011801718ea062c0b78c5f24fe26c246cd3390e660efc473893f0f0e0f0403480650046005c48f896b12fe25bc0b088d9132a4d124b7c06b00ce01942db896f12c205bc9a3499580d60194011801702c2236409f8c670c7231b24b5d33907821c64399891f077e239c49f878700d601a40328023002e19a4999897b12d6058446c813f18be1d0c4a1496b930e038c06880670b6e25bc4b0855502de19f4738494380ce0194011801702c2236409f8c5906de318a49fc947046624fa473c7871193037c068824701c601942aa8cae8f0f4cd499c83a107820efc3c3899512d623244cc8943124a17cc198813f11cd25ae4d7875112d52656464899911a608cc4b048c98046005c99c83c10f0e058406f80d10e321ccc12383bf00ce16ec4ca89bf11924cd40c881971b9a129c92748c98046005c0b080e301a201ac03480672622154497b8e3b1dfe3b4c6fb863d031a3c1c464874306de3bca97bc023002e058406f806b00ce129c2568e371be23bd42f2818d25ee13f427c820303f20fbc81d531180d601a49888efd0c723c124cac0e301a2019c0138017266611cc2aa9335132a4d260c881971b95265677b84ad1e09239e1a987eb10c91e1e068871926721ccc1df80e30b6e15543c348df936208cc4b7478781be0344123806711be1e1c4cc88d312c2250c4ca823302de38e246fc06b00d2019c7ac8fb31ce23c140c888c911ce0dbc33487431f511e1e2ba80df01a2091c0358067094e12b47358efd1f5603dc0c8858d11c6233446488df1c3e08c40b8803b028a1e1c0395347890232029a2c13f18bd3f4e1f98fd2a687176c39f52bba57642c246cc8d9135e08cc4b553418ea2233299fc06b00ce019472e8cf703223ba2473c8e711a6120446f533d8d7648dc1ac533b80d2019c19c839aa673))) (q (q (ReplayFast.packedGroup 6 0x3ba411e8ee108660dcc225806b01c6034425785511df90dce035837308970a6477f443380d6019c71b811b00d23b3c09c932d0076016c01380171ade020c077843309761dcc04c84d91d86435c12687650eae414422581451dea15d423744bb80d635bc0778139265a450a219c06b1ade03bc0338e3700d23b3c09c932d0076071c73f84331de21136108934a8867008c06f81bf078a01ac94f8ed908660b4c761443380d201ac767825105f603bc89e90be847b04840358067028e38dc08d80691d9e04e429b932d01be008c84982f50ec642a43c6855f1de208f40e384331ade39fc94f81bf1db20f149324433824214dc0a3806b047a071c09c932d00d23b3c849876b0fca0bd407c80d1002e02b4166911486e712bc2568efd09fa3bd211ec06b00ce38dc08d8139265a01a476790930ec61e342af8ef10eca1ee4828877101f200ec0a28575047a3bf41b98ef508a2113404c8d6f1d864a9c04488b909de3bea1b9c06b004e005c23784d909fa02646b7423d80d201ac76780f901c203440138017004a14d425589a708de11cc76184d90c2e093404c82671ade0b341678503015a3b64161924b07de07f20a3c1210a6e01ac034806701ee065c995814708660dcc1048e4d1cd6395c4a890930ed21ed4214823c86e714dc0908197007601ac034806709763d547358f8302360dcc84944bb8a6e04840cb80f7007625448bb4433828e14dc07b8121007601ac033843312a212ec72a8e5c897710cc4a88537095e051c09080f7007639540358067053239b2219c147265614dc090806700d639ac08d819701ee00ec03983738ec61d943c69051113205141b6c5930aea16ea114c0f700e5051e99585370242065c07b80df01a201ac03480670046005c0e381cf0392051c7aa8e6b1b663adc10480ad037e0b341e2822905ba3cbc7b790d7049a0bec87742298046037c0df83c500ce01ac73580691eaa3e0c749909321ee1d8c7d390a9253e498c7b741478242073c0e38537032e03dc03580d100d2019c02d8017095612bc71781471cba39346a48e651cda02bc05684f3059a0a647348e571d26022428a90930ec61dac43387e504520c820a3c023038e037c0908537095612bc71781c1039e244403580d100d2005c0a38d851e9e02bc282806b00d23aac61c873e828f0824090811b038e008c29b84ab095e38bc0e481cf032e03dc01d806b00b630ec6d28db5053236747499093112643dc3b1876506e60db46d7878d253e22646c78087028e4db44338563097618042194eab804e005c2ec8ea78b1211ba61dc911265614dc75380d1002e02bc05686bd01be008c0e085d900d613cc61d873e9d4f034400b80af015a1af406f80230382176428389c90e7d3a4e035802305ea0c0417d8f7d253e3d82717c1c9038e065c07b806b01a201a4033805b002e39fc7498eab1c5e3acc75c80af041213cc75a829901121454753909305ea40fa72ac20926a9390e4a8890492234cac48885370242065c07b803b01c2037c035806900ce016c03987630f1a1e7c7218f551cd63adc45081c9250643041b183c5082e3e9a721c5370242065c47649118a6e04840cb806b1a3e24444768db2922304840e78d1f1222082429b819701ee00ec06f806b00d2008c72189511eaa39540df83d707a63dbc7d382fb21ed3956034806b1eaa08240cb80f701c2037c01283ef07ea0b0c7b782fb21ee415c8b68fa69c87082407b93549223048403580671cd635244a889109a3f037c0688023002e079c68f80ac922303840358067004a073c48283ef07ea0b0c4888e5505a6390a8a1c03b228522ee86190928a6f01940358067190204849b2891f1956082408d818b02ea1e443d9932b1a2a03fc4a88237038e073c62980ff00ca01ac0338c810412046c0c581750f2a1f947fe8069199e034402d8017015a0b3429b8cdf26de0b742a1853919da22ec17a87808a6f03fc032806b00ce3204104811b031605d43c887b30f1e42340348ccf01be008c04382fb04a2208485f8537078a08dc0df81c9192d4dbe0688017015a0b34034806b00ca333c16e8ced05ea03f4191536b839e4daa9b6c08704a21d5a9b5c0f101314da60a287890f45237e02080f111bd4d9e31487030b214d962c9932ea6c7091c655536180d601949afcca9195e1274655535d8be6343c24e8d1ca6b7019c0328c7f26b3127464245f3894617ca9abc36f11254d560c89177a2ee01ca9a9c2d501354d461b19070a69f0d341b183c2a68f09341384fc5855a3f129a2c0df004640ec1f781c0a67f06446f85261909e1fc41aa4c3d98c2384c2528e14987730f42558c3aa24b094482550e785f64982841d2cb0c413f4e31b93189e570bec8414d1f87da06fa3efc7b90fbd346e17a824d05aa422c04d847f0ee6428c88b4d0d882e340a65fc7e50641272601380170e1e1c3423948ef91de1d2c46649c39dda129477449a79dea129477b48b787ea2442090c121116b234c4e48747138522a64d3853f138521963a18e168cd3415444c412181c6034403289510cd204842aa8c6a8f33208c8438ffd211200240ba41218cd22544090806500d64cac68a412192a219a409080e301a201942aa8cbe8be7127c68641218cd2254446981210be621943cc81a32471048633480e301a21554090472f8c0618aa31fc023002e) (ReplayFast.packedGroup 6 0x244e1f892de907b087c8ea47d98d46405a3eac30f1f9d1ba67b78f6d0942338a272c699107a02c216bc4e505ae1acc4e789370faa020c04480870d6e245c13082d90dd21f62444c4d309a2159c443c4370b2120f600e801f058a03a426847db8c7a1d5234dc085010e483a34cc0d501ae0b1401984d089cb0b5c4ed893705ae1f543ed84d90d7e0224043883d13c2139441b887f0d321a6c36085f50bf6260438d86ee89cb022404184e5134214f44e2483d8e9227123edc08901061aec4e7920d110e1ba641e84e708a6268216bc93705ae1d343ea80890106021c4e086b70d66244c4de826105b21f6441e84e708a6266a16bc7d505ae022404386e9241a1a64972869b0d8226042fa89d50e421aec48d86ef8d0e198429785a523f618b2374c7d50112020c443883d09ca14fc905899a85af022404180870dd21a6444488870fb620f437782d68dd3020c04389ab0dd20b5a4d5c08901061f6441e86e709c91f563ea86b913561d3c4b447d58faa273c4eac74d13791f5604180870faa31cc4d586b513b6245c906826113aa2222639c6bd1355246e3a3891a93530d041cb47d58faa1d3448986bd13511f56041808704c20b643ea887f241a1d344d486b5138131163458c7a8ddf1bbc2724937926e1d3c4904c4187d60f823bfc77f000200348ee4c3b8e0a199a61cc6050d6618aa61ad2930d5530be0c8934a984f1c1c1cd4bf186760fac1f14bed859e44a249fc52d06261a943704755927e1d525f4c25125f1272622b861e8d0319f433b8681184d25fe252823c8cf719bc33e867b17e119d65f6867517d11d6e01c875a92a304d4982491f80ca040c8aa4905849a0c0413848ef82064762476cb1b08ae2c3a0b2c21f02c9238e38490f51193183c01a48bf886a3f5a45dc42f09b612f245bc64b236122a612990108eb703bc93a807284530674114404b809612a430c845a89ff0fc499e44bb8d6a184426486a888f7077c120444b807649ba219c20b236d07c602a80ac8293021408f820d20b9051e0288fe8824318f498b405b80ce01940a4814700b6048448f8c708243038c0688555094a019c48f8e3880b7016c03381490866051c090806903e200ec25284a7032e11ec26c844b2656393c7388d4d05324dac45d8e58889711ec25d844b09fe1d6a25dc0e301a2155425088c921da1d6a23dc19701ee129c252803b00ce038c0688069004e005c2a8875b1c9e39c423886170532391472c824d21ae1d943b887b906e6099c8b18d4c83e3089c02d8149028e048409c80e301a2019c0328027002e07c462081cf08f615443ad8c8508de390c2c4820288f704840a4806700ca07c462081cf044e016c09c83d71c864cac64243d78bc2080a0f8c0650292019c617805b028e4cac3ad8c850896254487688a880b705240a380e301a2016c22484a10aaa4d6a02dc433123e019c0328149028e048407180e101a201a402d802508f631d463883d718fe07c46428551097613642748c41190601040e7851b08624dac3b7879f102612f425f85c10d224d14637811d040e41a40d582fb078a0b2c63b41f180ca0524033806918ea10cc0a381210a2e4c444a880ff18e6011c126829918f20bd445b8c411a3e07c463783f50392241245bc9510242073c16a88b71c8511ee48f8067027200ec25284a7265639c47228e39269203dc86b87630eca1dc445f906100ce01a4727824d05ea445c23d83731a9a347c7188085023a4a9a1b9c1cf06e5232603389c9186907c61eb80d100ce019402d80171a3e02c40568c6f09e607c408e8c8318e210c4103905c87af03840338065004a021c041808518ee310463782df07ae0b0a45fc2991cb11d6e033935b0942129473341498866051c3ad84a1094a129c0a4932b1f5e1ccc090818d11dd1ef6387870b0b7d1ede2ee85908eb704840a3843302921edc0c5875a83b7076c057475b8eb616f409c80e301be03443ad85bf0aca16442ef85dd048215449b047b7829210cc0a38121265e1edc3ad85be8f6f04e406f80d100ca008c00b85650b22177c2ee85d7048222fc0e080af12fd1d6e032873326564d721cec55d0af105260a48121073a4cd40c688c8873b0e74090818b26810e76090818b11c505260908149031623b20a4c147094a048408d8433027201941ce891f24fe311439982990b7a16fc6518575029213cc9188cad011210c464e8147094a01940348c9f05ea10cc93f87330242046c023875a829301940348c9f05ea0344013801708e202c40578617059a071c64e8047049a099c3db87bd20c21e2c138934f029124c63e182708eb701940348c9f00b61a3c319875b193924463e19116873b04840a3843300821294032891109b2247c93f8299194612940328069193e03d402d88ed073a3272488c0270242051c21980410236005c2388617010612940348065123e327c93f8299193a328c12682f505aa099c3db9061254e11ec88b439d849a0bd49a98d1b0ee605ac1ce475b849a1d6a45cc5c10bdd1e1e14c862a8c03174c0e04563841203f4410455fa17e1f4c954453786c64932219c433024204e449844338866019499588ed19f512ee07180d109fa1542225c027002e140c7534433828e1294471878724710dce16a8096828f247c0a3423d847a12ac2568fb2847b3eac2578fac828f14dc090806b028e)) (q (ReplayFast.packedGroup 6 0x12e42bc84e31076212a9b9c55d0b8d4dbe0fe8201020a02c29a9c01d006611ba988c0510545287e5cd845117410eae1d38a1114260eac50f52b78116024406780dd256d28ae5b783e09443023401592fc874f0e9c5158a20a42f060c1ca44e587de485c2728faaa60f14ac26952178676485a72fc3ef25f20f8c10b81fc89cb177c2728e5f0ace06e42f393650ba9397e272846b08c611941f785df0e1a1d2438c873f0c4a160c384858d0b6e4d741a48e5f1fee3fb28dbc3e307ca023c5b751858aca45da8b1c0cf01b2091c8dd509981ae17ba72fc3ef0ab2080c0fe92af036a034401a4b6f868e0d2401a4559811a022c10044e587de177c72f85590ace24b40dc85e90bca16442ea932f230a4d3c8db84e50e861d2484c854f0ea21d345b68b9f176a290c5d28bcf090214f40b78e6a89cb0fbc81183e501aa1394469c24703fd15662ac86098b6e1d222acc34d07de16f438c88d30ab24d749a985df0b2205540a780dd0a5614bc7fb9163088d15661f785bd0e32182472f85590e064dbc3a186ef0ea21d346108b6d173e2ed49888bce94570ec41d183af145528865108b6ea5f307f41008105048d28861d28a44874f0e9c1d983b1144139be28781090aa918261f7870d06821034392932f07c206cc73782c50c124ab497c93069cdf4bfc07485a70bdd397e1f785df1cbe159c49681b90bce17942c885d5265e04e425b934f09a200cc22292fd065e1c049ba83530fda1f9c61088850fe64dcc9bb874907f21d0c9bc86ef0e9e4b945e24e5f87de177c72f8591029e432c97f8e6f26eb4dd49bb4e6f8bbe397c2c8813907de053c86592ff269e0d34610874926ee16dc19883530fce1fcc737937b0f3539be2a783f9044a4de42f7852b1cdd4dee29993539fda17bc8dd821f26a5397e1f785690ad61594983934f26de135411285ef031214946108e5f0e914de6607902f14d9397e9bb8e6f17920e8c72f4e6f8e9e28ec5db8ba3173a2ec425c853f02de39ba72fc56b0aca06143818bff182e303c53684b902de397c399862ca6ef2dfc3a78b68a6eb0e8c1d28a3aa6df15949b75373a0460f949b8c3130e894bfe1a0840d0e4a4bfc1cf536f8e0e1bfc1f1821f0bde4db62998744a6d703a42f753078ad61c1c37f83ef081a4cbc1f0821f11524c1a9b2c46526c310dc268535d8e1a0d1c3048708a0ff017c83f535b8d0e4b6a8b1c5df0e06182430391630b214d5633386630a62124a9a9c0e5044a408a9a7c70d0d724c0a9a2c71f06820fbc1f083e3115206cc0da9306a67b0ebc53453358d161cd2997c341081a0f8a996c341081a0f82995c035068e238a993c68d18f5215642d885520294c6e1c783e8a62f014c0565315845e0742988c5fb06624522983c183073d4c16029810701594bfe45483e0a5fb0f9c1f1831105894be61a08beaa5eb1c141f052eb80ae11c2974c75115a942e6304862a813742e404d52df8e4e1c22953c70b06821c7c38446f5a54e1bd2967c45525e24a9e9678870a5470e8494ec66d18f54a4e39e8510a06f178481b529183d20bb2947c289053d49fe4318824a4eb04fc2bd526f8e3a1c22932cc431a55498e30d91d9a3b221c2911c6310c5611a4911526186620d4292bd2cb06a947de39491f6a41702849055239909e1e740d1523186620e8c1a8522586620e8c1308350a43b110c97e520d86a647643f7520b82c208028fbc2850ccd4766426857e9c6f14f471b51d58a421342807c457201d46de21e852909a1469622a902aa2f3050491051778e461c228b7c5210aa9299e118822d14cd19ae393866aa2c7053c01a4887812200d40ad88869d673acc55649fb846227ea8aac03109ad220e2ee8467243921b6441886d0de9450e093815a8e931d243a7874b0ea2308a3a4d1430e921d1c5e4514397ae1d345e54b5b96b61d243a58b3696b72d6c3a88b3ea27b00c400f8160a25315b401a50c18a5a0c4c86050f790ba172a877c7210cd543b612d862aa1830b2c01984d6a14f4bfc26b50998d0e180c83150938d1a18c2834c7331949418e38d8660a0bf0a5c1775041806a0d2481fc56f0e1140ae2ae9205205615e280bc141027e27a2808c0e5048d3f3e24086409f5b11548074fab9f561d3c3a88b589f572cdc7b7c74d16793db6249866a98433db43a8874f18413db65e3874d17a53cbe1d192c69d73084c0754eb7827e05044fa4eb3845e28f2755d2610afd3a9e129830f059537a66f484191bd93a4e3a88b3c9cd3049c0b142458426091272cc32b05dd266633789989caf03ec98a47a785ee1e9a72ac20f20bd393e10790409c9b01848534433833a10ca1b9c0fd06e5391607d93269b3703cc9484d799b3635e2721c083260d38de22992e89c63040492b437b81f60dea717c22524d936ce07e90629b5f0bf48fb497f8a6a25fa48fc08b123d11ee109847a9b0b010c9a94d4d80c24db22f9c4a70be535262ec92ea97d71c3c97a46718ce22faa68fc0f522dd346e185929c993b084484c4c7381ea4692159c2fd056522be07e88ae915b146c45648a785fe229a452c1971149228e01c88a29177145445d4c41843e18024edc04126d527562f09178939f08540c149c1825a4c6a4dec0f9254526ae337924493430c5c94748a180be2282447c0ef111d266e31e898092a30cec620491b8d66489248bc21f12a1) (q (ReplayFast.packedGroup 6 0x14bc24a4bd986724bca5deccf11f0212847c149c3938632925d7d3810ba92df60a781b51cbd2de65db839d17552dd61cd8b6b82621c225b3c72b207d2d8e0a6803496bf079c39f4b57867a0cfc01a4b3f86862cfa1c0c3810e112cfe1a2803494ef29dc97c4b3ba5ce0d7c19e80349663055c1b04b2f8a7e3ef23bfc0630efd2ca638f8ae2962b04a40958708961f1adc39f4ae3868a0e5a53bc21903f92916199833116bd28e612381f8944309447274a1f87ea181435b82bd0d56287c0dc874307c9287e9a786050d6e0af435586af0a5a133c21b862e8b9306942e444ed89da1cfa4e4ca450e9e29da1a8d08306a10eb67338c7f094a39921d5c72d07560ed41d68b20938f10d424b4979874e0eac59f83a9165123b63398c2a8ab715742ad8c0a919315742ad8bae90e71b0c7e7486d87de10440d983e280b725841d0805a90bb016c4b04855881e4dc41f0483b92f20d4234ac69510ba172240ac56926a91fa630688c88faf183c13f86668ebf117c2c846f990da1f5a2afc2f30abd139627287488de74e343f3461f88ae11545ed44e58c3e1bcc2728bc30e9e3072379c4e50c3e1d343a88bcc8c3f1be42f28b310ebe20ec38584e525fe16dc30f8b1d178e2154603461f8b6e17e450f861f0fd22b8c58a88ed161e2bac2ae83a30662281c09f86f325a11fa62db861f143e3eac13087e9138e21cc3f8881516e9271e4e48bde8fd3271c5bc461f961648945fa8b4104c21fb43f4886f0c3d287e57f8ba3166e2eac5db8261102b115c4e4881510e11be63af870b09ca0fbc37c85df2539271e5a98bfb04c248c44bcd2cb0c3d1be6598875f10761c2c97f86f9163a2f1c6038c0d10ab2ff45ab8b7d182a115c13092310fde2056426839c8df32054598883b0e164bfc2fc86f90e9e455c58f48158e161d7c96747e988ae1fa237ccaff166e2ec45d58b6904c21be23f4c45517b11d7e41d870b18424bfc9bb8b311f561d7c3a78b1f04c248c43f6886f0c3e1fa42db8c0908aa4ca23f4cb311f5620ec3af874f163e09844e3870b25fe4ddc61085f90e3222d49cd91570df2287c604475f90761c2c97f8b3118422bfc5e4875f0bca16dc3f4938f0aba20523afcb311f5620ec57f826112f21c2c97f93770e3222d46108bb10df22eac50f875e902b4ec45ce46f9866217e42ad87170df220543f8886f06a24a8c961483b8e1613941f788550bbe1cfc35f88550ea21d3438589871842262c38c92ff0bf22db441d85b71f562ed41988717143e2efc2b0889b10ae40545214a1f8bbe06e42b38a210baa220c9d1483ba75616dc52181a503722ed441d8bbe90ab2cc49d492430ea21c2c97f885516d6290459d93731779215638592ff16624ea4921900f0ea2287c597885526f228c49b98b62943f2d9c51c8b35074a287a9d4d00f0e164b3e27283ef0bb64a7635f873ea4871d44812c74d1759403e3a8874d0e162eb497f8b6d201e2efc8128fab26e6290a812c74d0ea22eb48078bbf0aba30845cf92cf20470f0494e500f8e9a17843a8870b25fe2db44c581b90bca2ed452190230ab604e48129242981b2f1c58e8b5704c21c2c97f8b7d24621fbc4268bfd0bca30348078c0697bf187c2298bdea44b2d045d1922516e12dd69d48b468fd32eac5a38b7504c21fa433e8bdea76319f496753af875e2d1a5fdcbfb08a62f8a8abcb7f182e2d6460782610662158438b915724611d7e2fc8b69176e2ec45e48b37173a158438b8261066219f43af886925854eb690585eea757177c19d81571cbd4ea65878bab244a2dd29d3c82d10e14e961e08ff8a0470fbc0fe92f901ca085c81147d78bf21a5a16cc26105b21f5c1aa52aba5564bf29d1c4c716dd1fa691892cb25851e5e3f48796a41714cc3cd4a218bc2179c1f78a2125fa0f9c1f1801d004a00bc18892ad082203ac2b3920aa74300740178160a73f14ac2f753878a5a487426b42e980d60ba29b9c331074a4af295cd38726e549163399244a4c3177c0dc92b896cb09849304855973228cc57c8b6508aa04fc1d28854a73b08cc504538b90e220b425a501b8372397a42ac2611d5520ee2b0885520351bd68e4849a8b37115c37a44e58e9213942cd883b20432eac3a78c0897ff157481044e38a7e138a41dc59b0e1a4bfc598938b271e4d3c5ff9329184212e441d539b97624df63a78c0e90774ddc7d5833108a24dd41ce884b109e20ec3f884e306a614fc9be53998e9e29b25ffcbff0e9e2e8a9c7cbb70e9e305a9c5c4e50bca16ea994cb9d0e9e2f92598c3ef06764e3a2cdc59b0ea21d342728bac943f2d9c59a8a39143e0cc409f920c965f2cbc9bc8b308b37166c9a7938a8b371c342cd874925fe1d443a685e516da2ed47d593291485166e272934f0b364e629c5c7510e9a2f4c5d2938b177d4e663a8874d17a62e945df8bad27174de45cf459b87de0cec9c587510e9a4d3c27281b90bb64dbc99785e502722db45d68bb514861c5c0b792430ab6166a972c4b725c94e5e07385508ddf180c37753958a6617ba9c9c13103094e462b69176a71f0f041ac538da052171a9c5c15306bd4e2639a871d0b754e1e42d884907394e169b7938380aa08029a2c7010e694bfe1f78341081a4bfc996879b268a1f642d8c5b122ed4e0629584d0a6ff04fc818537d827e29b29bdc6030c594de62ae84510a7a) (ReplayFast.packedGroup 6 0x337c128808d192e022c62980db01b20b4c87382b3078a343248ac0d900520efc0c08c810782023c66f80cf01160a2c67682e519760b3c48a86191a1227449b1499d933a51824e8c0290032062c81e8c66933b27444ce866f13452746339867713a1518e4e9866f13c551864e6899f28bf19f44eb52238d72488aa2ec03300620d2aa2dc6b90c5147f601885711b7a47f2a2cc08f01221f3aa2bc107015d51561ef8708a8a7430c4474a238e8e290a508ca11144605044f354518ba63fb213ac24d04e9513e2fb904fa09e186aa26c24d28970bd488b50f789fa47e27e6c211180d1bde07d93aa819b040406646958d2a12e47e686f721ed1a5625c8694a87350e453654498e1e0fd48e6544787161c22a22c5a51fe9510e22185cf09ad510658a803497d71c3c1cb839b04422dd45f58182a87f4ab416252dd8d824b72a1ec6d70cc1459e00e9166a877014c05a54398e9e28eaa1bc6bb0c5509060858240a6ef14cc9bb5083843e420aa1ac7210dae198a439c67710e550ce02e805f00c632023efc20d040e31c2132c0f905e6093c01e82cf06421f7c132507b883e0bdc83d54318e721cec0ff50dda1ba435aa17d1910f3502c602680b0a8431adc15e83e507c21c140998c410d5d5046a109411039a39e2a16c7510a9950ae16a80f3214644563f09114a8531ae4318542789de014c91f54258bbe1642a11c3bb235d50860e79410a83f073c0e48d4ea7b318e49ec50c98c720c048645085a10a3caa751c087010a3a8a3edc51f0fb550760778076a83714cc370541986260b2aa0bc523093139f6229861a9aaf355c0e681c91ad9355e6ab81cf1cf9504ea098d369ba3374469554159bb2072c6f754139be2072c6ed4dd19ba2072c6f254119ad207246a94de19bee34f40e58de09d0b073c0e68e84a81f274c48e82611275503601e80748fc71ed43f1540b8f4206b2a04c02f02b5501e0168470a80b00e404b5403823e05d2a00cb1502b54ffe95682c2a7fb14ac2e99308a7f714ac9844c5998b2129c6e653f98b8207029fbc2d105e60c829fad2ad2025437686e8320a7e710c428d8486a7e300e403a53ef826206229f6c52126c14fae0df93e580364f929f4c03100361ad4359847087970cdc1e54dbd843e06fa4d7c223030d06660cc89ae98b736f40c88c5a935f089c4b789af13294f9e04380851aa1033617c80cca0ef093c16790768f9b34bc69487cd1a594f960188470a7c700cc018834b21e94f860c581931a612b6e40d8778959f2b3c4fc8233155d2ae655c867d15b53e060968f80a7bf013c0b053dd830e0614069917ea7b714a421e849aa7b3480c24393d7801a4f56009904aa7a74f4c119823113e14f4e51b822f154d4cde31a848b24fe1b3a6a6c603266d24466a68910a7a301fc14f53cf899647f29e6c12503094f2e28a854aa7931d4457c523b87824d141ac873b24754f1e39d862aa78b18342478666888b1c0c2ea8445270148e691c857ea78314ac26753418aaa1314287523ba4761cd299bc6890c550afe15f82b909c90276218851b00c6022410687850efa20d48468771097a42fc0d3809c818b04048854015819603140608014a1d3017487451ed8ca23f7a49ac4db0095249628d84310909231608e8207035922d616382c304b61aa2450c9db23da228206fc8b501c6037c06893c12682231412389350aaa4cdc4925341916a037c0688247268222d407180d1075e261c2aa933712c14f0e07c8076a78321749dfc75111694cde2a1933683a340740e8501b8bb6406a9dec6a509a1428607b8235214201d29ddc4a11f5d4ee60c6818b19614ede38286fd0735499e9338076a76b0f0463d523180d601a4033872924621c141cf521187da484297ad213057a4bd2909c6b724250dce02083729c8b145c7224e3185f238c26d7c20f1b5d4ec60c593b0a1831a9486050938d76424a915c6b92455247e112891e9b0b03cc6c24d498d6a3522962c6bb217139961f58e6484df0184137416780be059a139c2f504e5478604492c4a0df017c837479984164782377c05f0f31142e38d86ee8a13142c39c8508a7670d9448253b18412301a9d5c4ab007e01d29d4c7c70ed201cc0029116a3bb064472284a51ffa2264008800323b94e8e02b900d02b94e6e116902ca72f0fc41ac538f828242c29c6c3f10e7d42b608990aca05b157409e857b205a40d29bbc30d25354dc602a805703f1234e046808b11a54d3e04580910a1d46f604680910ba9141e92091bd0a0d4ca60bf839aa5ff023404580cf01b228e2979c6ff0e0204da968c8f113220ebc49d40b1820602c2967cfeb040525e660685d4875718c4315860708dd0e9e4bc83a7075547d607791f4a5871c1437e8398a547196c384529d85f61d52918c7290ccd2df65b78b7ca44b159c2b5903a96fb177c5be8034a0230354808515780ae058210bc21703f140fe2b684469e1f0fcc10181ff029a3c3a4cac96f194a26546304f5f88c615a42c84f5d8e4e40fa787c08d00693c367ae8f0d05aa36226c5cd791ebe362c16a8f0e91a7033c06c88d2981b02446065083844a0f8a80ac307061a1aaa807c30705850f2615683c89f9f034c9cb4f818436060a68fc0451a3d399619d835a982b087481d4c0d886e00d2605c3332579301e08d817497fb110c2674bfb87360e5c110818297bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc28d8431041a047c04e878120ba12e43d28095035923ce047808d07ca1cec39748e9802a26444aa80db011e00ac046866d13b20a24474895f07d20f9438293c691d3232c1fd86391995230e00a83bb004200b401480190056023433687190f3623a4397873b247646dc1a588c291d31e6ca2c80dd01b61b82465c08f011a337c6298c9691871c3406d802d003200ac15182890caa1cbc9bd87090d72160c23748b18c061c84333483b8116023c1724015877600523d4c0db01b2105a3d3c70118750eee067919c856734a430c8d34802b0acc00a83bb28c612f633688e6877719b447389d88567005415980db00560a24048808f097a1e9c6628cd10776335428d84310c6a0bfc36a89cd111a421c4eb867d090d1e9e06c80910052023c31c89cd13b2253c3d385930312517c474816f18ee320c64482fb0a3610c434986d524fe49723d3c639139a02440168019011e26dc2db899f08e6127c33e8cdd1a16344417d851b08621a4c99b44bd897a18e4a3044bd81b600ac14480d9005212f44ec894f0f4e26dc0c48c7502de23a23d3c02d003216dc4cf8473093e333225ec0db00560a2406c8029097a060463a44bd81b600ac144809119a210c428d808b18920234647808f198a018c06e80d90102047c106874319960bf41e384bd0b2617bc2e081af0f521e9441a8781098603cc07a8691198e475c66944bd811e33140468c8f19960f1c106811f097a023c662808d191e332c1e3802d00321e9c339849f13a626d466685b708e51e9e04789a5128a265c4ac89510b6e23544939373132512f60488cd10862146c0468c8f005a00640d787a30f52421c41a8485097a127c26c847119990eee662869319a90c7e0e582368293163423940158c660acc3368721122a00541dd814913a627744f1867d1162230c4aa89d3069a264418f87a7074620ea461c2850cce1c141cb48b1922a27744e9834d0c660364067808f011a0e844c8831f0f4e20ec1b1828511e2272c12382331942322c65388b1193d20ee4af80630122022c040808f011a255419891ab07f631446828c9518fa336c28d8431023e0ac4243881f0eae0114021883a8f4f023c046911e863f26444f180db019e0cb448e940f063e32d20a4c66d18f60d3431980db01b2033c04580290032023c04683bf030205241f283e90e7a0fbc1f68707237a08fc0ad832d1186242c3d38d791ad623ca3d3c8c31216024404682fd0f4e3264637821111951e9e461890b05fa0244045820f119631546778c690f4d232e461806301b2020428d84312112421c24585932759052606c8029077e060431980910102023c04688cb051624cc4888c9119c2336c0a48cc51966083c28d824d0602412a488c0910116023449c8c511a0a325463e8ccb197210c408f82fb04a2010c4884939812202341e38c8f193231bc28d843106de252c4a9867d219124ce4ad895d0cfa2562465c0d90052060431980630122020404688c3121624cc6748cef192631e417e820f078e146c2189089119624f4843816f091524ce31988c3121624e44d186ed126524e6251893381ba0364067808b011a091c2aa8d0718ae326c657820f03961e9a485c063019e0244040808f011a32446708cdb19ae146c218820f05ee4224843848709463f9c67143bb8cda0eec63d83c1126624e433e89268777274c4ee893b13c619f43198991137a0eec48549bd811a2fc44af80630122022c040808f12aa46ac1fd8c511a0a325463e8cdb0a3610c408f82b1090e207c3ab80431971242e19c80db019e19b41429397065a0a9a3efc99107d71d3c4f1422b811e02341f59234802b19b400a8c7b13a1005615989d1195a1c2c33689150e4218cc03180db01b2033c0458029011e02344858015077e105c115828b05ca06043a190630e061c1495583ef047e30c46488cd719ca1f7c17c89bc9863093c6468cc3196a1f7c17f89bd8dca4782485c22b0516230e06c808b118631344de81012102315a461c0f301ea03c46789081194508ae390822a82930364067808b011e312c07882471941005665684310a36018c06c808b0052023c046866d002a324462588c30e8619946728cb30516010c0c08cd718ee0be40a4422b8cda08aa461c3831861005665684310a3619b448a87210c660054115c6670e0a036c06c80cf011e02341df841720020cb4151401580c6036c06c808b0052023c0468383082e0a2c0c082e50456324c6268cb518f2010c169811f0292230c485816f002908ae045822b05a20b3c623422b81b200a40c083c5019e230c487890b0abe1394115816b047e31c2656c66d122a036c06c80cf0122022c0478c5519c232ec1c18cbd0516010c12782d3082e0b9467783c51186243c6cd822d09ca08fc6564cbb8cda30c63a1866493a3274c4f1867d134926766258cb305aa335a48ac7210c1650f2159c091011e19b46898cdf133a0acc48a87390e7a46244e889dd0d261d0c68c4915811a325c0478cdf1862036c0678721122a1d0c68189d113c60f1c39d895f24322644196891d063e33b2629c3c71a0527460468c97011e337c010802d0032340c8db83c712bd24560478cdf0122344c68c86610d26182c4ee42b38cda1c6c39a808f19be022c1df82b30516245467682e519760b3c46142b38c66023c66f8ccf1e561f0c8468cbb011e) (ReplayFast.packedGroup 6 0x4446938c5b1a56095412b803301ae30cc499849a8b6730cc28a85171a7234dc2d993da98b7021c0c8820905f622cc9a5851918b334cc62bc7431a7d31560c88c538302348a628c2f3059e451485f4489903a1e342448363071e0e0c6918d31032a05da244cfcb1f8634dc319864d0912129c69e4c4d8dd60c8a625c00f222d3126032810d01d5311e1b183c5081a34cc20d84049887021406080011a4a10048508c3b878a30c60e381be985b082c17b886697e3129c243910521b12d0e04382fd21112c968808d2c95d702f406485170a2a146469b8d391a7e02449ed93770dbe34ba570d0d71a512b1610c927a9527422453fc209040e348c6928a79825a432a502c223030527fe92986330ca249924f1c7431a65273617a89cc93bb109411d49d98a6634fa4ebc2cf1a59274e08591f1187e26dc01e89ca93a300f473d4825927a18f4412904d2631273614a8d2a939703ec03b49bd8c72445a4dbc4a5093a30fc89a8d34936b0b3c19149a59fea34da4d1c0872249267e696924d1a4926760098120932f040418184a50fb5265669a899389d24fb2367c6e50c6e0bd44c58087010a002c6968d25200e445c1ee8311059a1f2c16388110d221b3a4c5cc431a5125be294806b24e634b41289007059e34a24b2c20f0ba634923bdcd3b0c660bd44ae801500da0c6c3bd85170a3234dc69f806b0dbe349c08b918f1a664d5c69185b51fe92576000800b23811b7e31982190a5e01ac32e864b1a5634f417a80150dbe44440758d3b021630fc257895912b7511469c4959811214543bd488d84222704691487b92b238c437582f90c6a145c43d888d0da521ee3758635094621ec3a5868492b318d417c86eb0a2e1f7441786d292a32544697495390c61b4a4a8c2f90202129437585171a5200f403b876b0eda1f94422942d064d253e10287d09297048469b4945802a1b8c3728d3b1a5e0c2c44f493d8c7a10b428f848a8c930f441fa90128c8b1924322493b87ea027c1014939a8223752499c5a90b421c222d9c5af0b6640e2493c0f72139248e49182d3059e3512491cd4105a238fa48ec3f70e7d246648c891d14fe04fc53c491d827604f45704919940a27940a089fe922350446f5490f8836107ca088e0a9217396c0ce81951c69240e6168e1c9203240471184df1a75240627084db1a7123fe07d915b11a923ee0c8817691f304fc5a148f785f646d2479c0ef2569235626d93ca919742ec2a548c790421bbc0088484918727e4562813f15252306512823113cd20ee5928aeb04c22dea2e2c55d243e1712401c133037d1ffe0879046833325bc4ca819918ba063c6384559894a127468743eb803a00cc23943b582ae0fcc2ef855887631ae41d843b38116023c40143b18bba11949a7437986f2231c1bc83b512450de61d883b311a1005600a874b0e8e262a010c92d0042022c0168029003200ac0ae81610bb63c3a00ac0dd005a45a400a437585a60b446fd422b8d7a3f5200ac37910760dd4115866d002a4ed44af401586ea00548118990802b0de406d802b05120dd411591ab002a0364067841707d6408c4aa83fb11e2230c31c8e630322091c77843eb86ea0de433693b513b10de61ba866d0fbe0f0496d43778e021c143304375802a0dd44c8801507d60dd61ba84bd06f20ddc3ff83ef23750dde06c80290302033c0458019011a056c11f837700da232c0c681971c550de606c8029097a06041ba80db019e006420b88c102b608fc1bc80910116020404688f31a4a37746eb8ddb1b9e03bc01c82fd0416129c28d90e8918300a40458019011a2302465cc5b1b9d0dd60458029003202341ba88c18ffe07e445e81608fff03640678246847b19b4253823c86eb0364067823f06ea0de645e88dc86ef230446588d486eb0064014815b0122022c0468375055e44ac25388d5094e249c253896501b6022c01583af045a349c6f580ef00720efc73d86330c720a246f24375803200a40ad866d11ee23fc3ff88fb11ce23041d780d90052023c046818111f223cc19883530fce1fbc3f9884d06ea0fe41f483e50e0e1cf48de88bd120640c4480437580da0244336837706f203dc0c883751b92371c62c82fb0a361d521bcc091011637c469391f51be50dde38a837706f218e499f47ff878a036c06c802911ce060420b88f3078e1ffa479c08f1ba6379c4798dc08fff022c3ff8ded1b8a23ce0c888c091d3359c0e68e769197129c15748c380ba02440458081011e023479c8e911b063d347258f4b1e16093c0778039023e129c2189266917b037406c892d116316dc2f740958a364b6200ac015012a20ee33688e713b2278c33b89a4856307346b14015812a0054336860323ed025600a866d012a0ac4301943701b6033c19642b1819e036c158832d01290ac600a945901ba036c06c808f011a19b4a1b87050dfa1b8480084170e8902561dd8094855f39fca09409581b600ac04a82890cda0a8a04ac095002a19b415888b110761ea445e82af121d22f6301808f011a0a44315873b07ce4d144c842b1802a180c33687210cce0ac41488c7b07d50ac641d82af0e9e2462157c08b011e02764ce9281188e0b3c6264095802a5164048808b0102023c046866d0776230c45e895513ba264447488f32356257c46583fb192a336c6288d0519d231f415782ad0562)) (q (ReplayFast.packedGroup 6 0x34bc21e8d39011234ec28a8ac51a4e03f453f89ff1a512f6e8b9843d1a7210d469a802d0a5e2b146938065044644e469d8509120231d428a84a924a629fc3198bdb021a43ec62490fd1a560bc44d18d2c97b734ec69786ed17b508a68268be88447088c61f82291a6e039c0698fe9003e45a2662c4ab198745d469a4ca7a88a34da111d0eb1a76088c63ac0fb01fe31d2114c229194d32d624e9186845343ac69d8517045234ac03082050432349c07f8225043e34cc692830106de021484490a3196932f600f8fe89973106c2044cb5845234ac659c9051a5132b614e8d30993f0a646984c2fa55a0b2a111c2291a56081411182250432348c6998c2f1a4d08a664f8229195a30fc14893e1194d32b66568228992703f407c8c759a4e2b1461f4229845234c4148829318e908a6114878d044a34cc111821f1a4649ac64e4c7598ea34f2114c7630fba08a461f82951a7a0a346978ac51a4e32cc4578c929967039c06986ed0aaa34ea64bc2f9192d08a61148d3d051e32d46974c9581f2435a114ccb51a5e0a2c6948d31007a32cc11480791a4e129c10a8d371a46197464a8d3e996b03e45704cb380e601e407d84ad094e34ec69a8fe11a6d1fee07c841905ee437420082cd059e34b41e287d487732b14693842520ca1e543fd83b90e5b1cb42de4c758446089410c8d2318ea349a656c191194f088c6914ca38a3e14744ad8d36992b08941028d33060a32545628295051a0a446938d3d1a5e34c420f86e501fa0d9c8628326992b30fc64a8191193d325664a8c9f8432349a64acc3f1a660c1410280f718ea34f414782931a5e34c4694841f21ae0d9c85b4c7598ea34cc64f8c3f01ee34a401e90f1043e349263acc951a7e30fc699820501ca34bc17b8ca106c631d2650cc3f1a66107c17b80f71a5200f486e82cd059e34b41298fcb1f860b1469b86330d4a39ec69c4c95987e03dc6998c951a5e1b9445787e11937427c5704c95987e32546998c9b193f0d9c64c4c9b9a6603dc102907d101e102420d8c99851634c263ac0f7083e31d264bc6e5064d32561828c93844a34ca638d1fb1a6925be035801501d649cc1788315061634b46958d2f04a231c488b80f90f9620448bd869312de34e261ac5cf186a510a645c53109351b2e17f8d3f05e634bc15981768443129c06580bb05e201a400a84310d9618cc7e182891a5a00bc69482f3007a34bc03b8763103a12142c981891a4605dc8c7418984420622365c0bb0d9521fe01e8d28906f005405d82f1022a43ec44f85270a4234dc69f8d390c6a0a3461f86cb93a234a2341c2f7060a34bc69f81150a4e43ea273c517007a12bc4e5876d108a1dac43e8763105e207407d85331a7e1b8c31a925d0a961a0c3b3842d09ce20dc43f86cb0da60bfc90344038a6a0a54149828f0c9a30fc6988d2f1a5200f46458d37094a145c4e587630ed642a4404881d0f1a204c3f28533187e367c69783170dc21a4492f8d2d1f8624fc1b18d390862249426185c11926348c1c78d3308320bdc2018321078a0b343ea4c938b2630fc0ca90651a4a087c2f74c8b807a193429a85311fbe322c69a86910956272c3b190a91026497c696893f1a722404647c515085e12fa646c28f1a5d322e18b85310dc1322614682951a5e21ec69e4c8380c62b1469382090326145c07f8c891a560d9c20d8c8b191a1e543c8880f0ff61ecc5a183b7046a1014042878105ee320a202c1d50f561ff49078404991b2b14693820900c605cc004926b0f02023410f82f7060a34bc69f810d2155322e5628d2701fe064c10487b50be208ea644c367049a0c0413887c721463ff4844800902e5320e1468d2e98fb12b463cc495086a34d263ad07d101e1022638c0150c7218dc69b914d1a7d254e1e381ae891f34fc3758519020218cc17880e90b26123c691805f042209e4695830f1a5a254c95442798422017c1b7896b2112426c851800f04f125ae004800b12d531be375810105e20c541888d2b1a5a34a479590051369123e24790d098d30bc4184830b1a5634cc128879386de09e43c9930098b7169469b4c598412082c1bdcd23071e34ca159c0870cba34dc031864d1a7a03b406b80d301aa033c1598c3f021e042c6248d3b1a4e34bc28b86ed05e60b3c53f90428567093c32e8d370c9a34f431980ed01ae00f425380771cf61d8c3b2876b1a7242a41bd87b90fca34bc17982cf24be099c191869105661bb421b8d3b09d213421bdc1151a760dec28b85191a6e197469f437b8222349c08a8d3b01da00f4319808718b634dc1bd859318d20bf462c4b6b825e2daa634c05d1166219c691820704163494699838f24a9316e0888d27022a34ec06b803d010e19743288d3f1a7a0bfc25788b31396348c2da86330ec61dac830887d11f634ac32e86511a7e34f425786e30d0647ec15948fb849e0bec88b45b3a0a601da0bbc10d187e00f40888d27022a34ec07680d50412064462d8d2b02ee145428b85b31a7234dc14493db06c6164c039905511f505de076810d187e045469d81111a4e316c6958191041200f404380d701aa30cc6378d3718d20a241b1807311661d8c17e878d1a6605dc1c583910b261bd2637c1111a4e043461f81910412021c02e81151a7603b4252940d0ec6427c4338b4318b30bfc62c4c6981da043461f81151a76) (ReplayFast.packedGroup 6 0x34e2645c5b519151ca6018812f026210040968d25041e0214159807b1a56018424187810a261f1c1fc802f18661ca469b851b1a72311c3198f2b1a5a1a9417f4c478dc228de35089d18e821c22394cc330ca646c2241c0230052088c0768c7501d6149c69d4401804600a411183871a7e04b4692820f00f634ac0308085056610042419089210e1ca42c985ab1a6e18f49ea848a8e53120c01884971a6e26bc03d8d2b0c7a04b469280850566083c9a84483825e04b428f851d1a6e34e480593da8803088c20087270e52061a200c6331a7e04b4692820f07f201ec6958131025e0acc0178c330e12182c17f8d2d134604bc09680310a32147c69d8d3720163f5a17fc2cb263a0b1203dc2ff050a008c014822300f60e1e0768c7513a203aa03dc6571a6e018c0968d2505fe0e3c699820f070e34c4097813118660e4c3848363010a0acc6238d3f00f634ec28b8783101e100420c841b1a5e349c14689b71a5230fc01e90e88803083c159802f2276100469683c50d46506203dc12d1a4a0bfc1b1838f1a660e1c69886571a6e311c69f8063041e05fc04282b3004600a411190ad0a4e349c075841b021e30fc0ce8a3f146e120c240807a988f018c10780850566008c014802f0446147c3c1880f0fca1d6469d89d101d647c408a8d271a5e36cc20d91e9059a44ec1e282c31a591d6628f8c89187e2544252828f0eb218d469e465785fe04bc0988c3307261c240bf80310cae125a5f8c6570cbe1c225b3cc7513a3149469d49a19a7e147c0318479010a2b146688291052a349c6978d311a7a081c21280fd0f061f9464b43b9a536254217fc2230fa10ace17882b305fe34fc0178c4707721b5c144491b958a0a44146810f1a4e34bc69d93e10dda128c52748ffa7c20a4461f44759a7647c40878d27187e064425390d887730d141b182ff1a7e0acc62380bb186611d469782f305ee34b469986a3071e0e441c18b670e12348c69881351a4a23fc61f8ac51a4e4f841dc48ff832a20de43f90f088eb088c145828d051e34a461f8d3d086620dc69d42ff88ea34dc62380cb01760bc401786c1060a0be46998d2f05fe34e421888ff071e0e0c6918d31051a0a3c61f8d3d032a18d45f848ff9a6e0a243198cd1051e34a461f89d11a790bfe17c8d2f08ea0acc62382f1005e0bfc144828f12290bfe15982ff1a5a1a9c17c8d2f060a34cc62380bb18660d8c1a2838f07220e0c3848d231a6204d4692828d1a5230fc01e819521e111d61598c47186611d469c88ff1a7e0c1448d8d3291ff00c401789a10cba1a841a288fe923700a41788023044611d469c852901d6311c01782ff05f234b4697891b05121944145832b1a62338c161491b88ea34e429482b305fe34b43538c4718660d141c88b67050a1bd223acc47018e02ec08c847506c6246c699838f0706348c69887431a7e0be46978d29051a30fc0ca8945807a443c0b9491b868a0acc623803118660c1417e8d3f1a5a197435188ff96ce322a23ac4b70566311c17880310036008c014802f044630cc14489a10c16478c328865f1a7e246c35886b50d6e34f418282f9058634cc6978b6f128a227c14687091a7634a461f8fc7095e00f447f84751a690ace62382f1004600a411182b31a7e0bfc17c8d2d1a5e22a4694828f06560a3469e80eb187e20dc69d84e719d314bc69b42b38a66311c1788023005200bc11180eb19d20b2c69686e1056634a2674c02905e2008c6238031003630cc5b78ce90dc233be32a92a299d300c4014802300362dbc62381350e860fa698e88a907d1326e2c991fb1a6d311e6958c31860234cc1818c5690170c0c4ec4025805e088c6298633004a09fc6954025901631d4125802b004a088c1818c31010e02246968d39060e14a46948c4901d630fc0888d27222e0644830876321ad30c6181851918ea092c825480b8056009410482111a4e34cc2978d1a8d07146428f851d1a7634dc69c8091113d1026693820906c603b40678d2f044601b40c88117186234c41c18d330d06107c2048c9b101530c60c8820906c6088c212907d101e311c61881731ffa1da45704c318322082408c800324d630c48634433862e00f46988c7504460a3c69e8015095e10cc03b90fb0ec604441958809103a1e34693819d19d2348c1048ce50022337c0bb8d2d0faa311c7e14ce99a62349c61987431a66082c20d874119d20d8c62384090faa0bf46964ce9862e44b4017812f02624c8c1444ce59a4e34c41118209193a05cc6998363082e338e7328c7b074d3386108909f00be31d45a18d2d011e1d8c40e822300120044001811f10ce0c0417b8d2b1a5e0a3461f8cdf1f860a3c1458d291a7a34c4219836321f610140888d26886714c42738d36880b1da43fc8763101208440c8841b086610141db4cdf8c6619744488d3699bb0a3c69e4cdb8a320c148444cd78446091a49ac9350c66494a49ac2f5049a445c3e188170a621694929944522ea124c3258d391a6a10ac49a8d3c99ab18e414e8d3c99a30a6c1468664999734f42738d28993f327c663c28f1a55327e14d8c3f0c66145c63a8063044618f469f8533061a1b843a186911a66327c87e80eb1a5a02341288e4f1a49327e18080671a46084488e8c9e97b71494087855494ff021c16790428ddf1bbc24249ffa2e62f6c69e91390536))) (q (q (ReplayFast.packedGroup 6 0xb2c0de84d6835f480c9eb848a835706ac2058d3f06ee34ac03d8d23041a02143d18d3705660464011802904460c3424181af01d631240888115187e349c69d81910a2e252c83741af881627620d5c07b1a460ddc69581ab06de06ba0d5cd2f035606be699840b18ad06ae0d78c93081634fc1bb8d2b00f6348c10680850f4634dc02f82b3005e088c1b5877d1156121c0d588310b2634b41e2853305961a443528d39086222e4261436b8f4634dc03d8d23004600a411185130a2e03ac69d810f23e230fc9ab8d26835f324c2058d3f06ee34ac03d8d23041a1e8c69b82b3023200c40748319062634cc696836f078e0dac24381af0a36170469c86dd09ad102e1bb8d2b00f6348c10687a31a6e0acc31e851f08ea1b546978c9308160dbc4a98d328dab11d407487a31a6e0ddc695863d00f6348c106811904460c1c1858d2d1a6631a41e3836f0b26229c3e187a1117206ba23ac38700f6348c1bb8d2b0f4634dc28f820d0566021402f8783209a18f498c8d2888171e8c69b851f00f6348c10682b3010a0ddc695863d20e10e1e011802904460e1a1bbc0230052088c1bb8c75192634ec697830922250dde1bb840b00f6348c10680850f4634dc15984751a7e1b541878315061234b46998d2f090e0d9c6988293052234f461f863521c11b5623a8d3f010a01ec691820d056606941bb840b0f4634dc08c802f04460a241b183450eb2426c09b8d3b0b2615cc330c5250bdd11d6042807b1a46083415981a506ee102c08c802f04460c5c1448363068a426c09b85930ae64e52205c7a31a6e01ec6918023005200bc11185130a3e145c69f8d3b062e42b4889828901d6043c2048c3e86ef0694205831508ea01ec691820d010a1e8c69b805f0566198469f83771342147c1498c3f10ce34c46948763032a435a330c743081511d63d1807b1926120c697828f06ed102e2058d3d08ea324c6464475881634f4646807b1a4618cc699840b1a7a193469f847500be1e8c69b851f041a0acc042878310c6121c69681ab078a1b5475341ab80f6348c042820d02320acc02f877d0f421e640d591611a4d121e03d8d23010a083408c82b300be1df43d09193078e071c3cc82431a4d11d603d8d2306ce0a4c698440b9a6606943d18d3700f6348c0118029044619b41bb83170906102c289851701d634ec8f88475022a043c69387631a5e30fc3c690df03220d8c650440b80f61e8c0d2866d06ee0c5c24186331a4608340428d3700be0acc011802904461e0c3c28867101e209c3b186610a6603ac23a84a3090e10c469c8daf081634b41e286a51d4d198603d8d23041a02143d18d3705660d9c698829121c230fa1bbd2f306ee198438181368da71b94369495386160c446978d2d1926268a4a5c36f13c5222e69992731a591f4603d8d23004600a41119191022a34cc87d836f1a551e8e297803122d1195e8f68d3c8b874f0c00282708b6b2574838449b8222349c0c8905686d71e8c851825105ff0dbc138407b80f60bfc69f83131a5a03541868d2f063234cc0968d25078e324c1118d2920ee107c1238d2685ff01ec1b58d2f060e0c246968d2b05fe1f0c24d86331e55126e17f87c300f60dac69783091a560c1c6968251129601ec096812f01d200c4805849a85ff04b4692807b06d634bc1858d33060e34b41e383091a56094417f80e905660464018908d0f420adc0d786910d26170426b8d3886d716d469b836b0cae34aa2dac36b1a56170c61f805d025a349403d83151a660c3c69683c71926035408c82230a3e39540e385b5083e08fc69345c3825a349403d836b1a560c54699830f1a5a0f1c6998ac51a4e107c2dacc9320ee34a2200c03f18f10dae6518c9305fe04b46928085056601ec07480310446434469b863d20e20d8c3e842ff80f603a406a812d1a4a04c40978031004600a411180c9040e083c6938d33231e2b1468d83151a7e30fc6978d2b05fe34dc4cb90811a750bfe1118c3312de16d469e8647093501ee018836b00f6434469b407b880234fc014802304460dac07580ed05fe34cc03d8d2b025a3494159863d0a3e170a36ac6910da9170e4458d27040e170a445c0ed158a47c4394c9b70fb630fa2e1c08520e20d8c8af440185fe278a1b5cb6706d50dc68408d2686d7144c03d8d2b025a3494159836b040e349c299852f0a4a2b1469f8d371a7630fc31e89b70ea90dae289807b1a5601840968d25010a0acc00d87832112413484385331a7e0dc429485211a6e34ec31e899d01ae22441b54371825a349404282b30a2601ec69580610a6634fc844908701ae006c69c852f0a4a34dc69d863d0ece0dae7f48c3e85ff100429987290f4a1004241812d1a4a0fe403d8d2b026204bc0178c3306d618cc3298d3706e20bfc6964371841e0acc08c803104a20f1c4d18f2b035e146c3e185c11a72423426b8691056d0bfe36b82fe86d71ca43d28401090604b4692820f07f201ec6958131025e0464018802f188e0dac69c8c8b05fe3fcc69685c112a50dae0188401090604b469282b3041e01ec6958061025e04c46238729101a1e941fc8119005e30cc51082ff1a5a1d041e38e551b5e1c240d7840706e20dac2fa85c311161eb421181d69443018461986910e821c243518a209917018434886a5144328846964c479866322c69b8c470a36) (ReplayFast.packedGroup 6 0x106c6218cdb086634fa202c0ed022a34ec2578d2921b21d8c3c681111a4e0a2c6988363007a05dc8328d2d1a4a10141298d330656492a1c2d061103a0484009925c870314d417a8c9300ba18cc4ac895d1a72219c3bd85191a7a192c69f437b8c0a18ba0d7cd3d06ee34bc1bd8387052634ac0878c3f1a5200f417a80d50812349c64985270046088c6198733090e110469b81af070a18cc03b86e10d1e1d8c348860521520e0492f8d231a5a22cc261c93f0917022469c44418c963f7c45b86e10d1e1104359862e870b1ccc17a8c930046088c61981af0c661204370868f0c0a0e0469181911166435c00486688703060c0c085a30b5a0e020d7c24d05ea324c0118223222e41843b190d7032231546918385030634cc2c9820b035d121e011807b2196348a204c113070d0dee1bb8d2f1a6214d469e838723e2349c0878c3f0a4e0dec695840908eb0ee4691440986d2224a1dcc02321950dee6978d27033a109406a8c930c9a1b84694869121ae1f343b18fc310120d8c62c84090ff60dea1c3c5270aa90dde293836b822a1552159c023044641ca13ccc3f04ef03dc6938c751a76088c84042298d6e0bba05ed03b1a4901ee6938c3f032201ec4f180bd019201a40bcd34b1a5501ee0bc822300f606ae186911282f3008c0158019005a024400a8d391a7a146c69b864b262501ee6938c3f1a5e01ec289822301d605e46958743081234cc20f8c3f00f6064405e80cb194234f4694864d21ba3f0c4eb4179a6ae278a03dc317063234ac9ab8d32804730cc01887a31a6e06ac6928133026a008c289851f0a3634fc69c85d3146e135a011c1ab1a4a01ec69182b30232008c014822304ee05e41148d3f06d614cc07582791a7647c488c810f1a4e34bc61f81910ac509e60bc82291a7e0dac1c3827706ee34ac3d18d3700f6348c159811904f2349c10491dd035e208461f8cd527c109e63d18d37136e08a469f8ac5187e01ec69182b300be09dc0bc838706d6102c87c422982f2008c0d58d25045234bc88c8d3b0f4634dc1bb8d2b0c7a0e1c13b807b1a460acc0d782091a4e2b1439442298f4634dc1bb8d2b0c7a05e41c3827700f6348c1598023005206bc1048d27158a444461f89971a7505e613b83771a561e8c69b807b1a460acc1dc817908ea34fc31e82791a660c2c1888d2f1a5a31bc7958d3b0f96209c952893d1a723f6469a417981d209dc1bb8d2b0f4634dc03d8d23023202e463a8c931a7634bc3e8830d060e05e469f8d2d0f2a18f4114447584ee0ddc695807b1a460acc08c8319062634cc696821106de441a1dcc27706ee34ac0d58d2500f6348c15981190ba634e404483b908ea34fc18c8d33042243ca23ac3b9035634942e98d390b8209dc1bb8d2b0f4634dc03d8d23056618f413c90ff1a661a4c1888d2c877303a413b807b1a46046405c8c75192634ec69787d1061a0c1c0bc8d3f1a5a1e3c418847484ef0ddc69587a31a6e088c2c9827718ea324c1c38d3b1a5e03a43e8830d060e17bc69f8d2d0c7a2fa49a6847484ef1e8c69b807b1a46164c1bb8d2b035634941598023005209dc10482111a4e34cc5628743187e34fc1dc91111a7626dc3ed43b981aa03a47f681b7048909de1bb8d2b07720d8c13b8d330f4634dc24383771a5606ac69282b31346493469644878c7a315a1dcc2771a660ee462b427780f6348c1bb8d2b00be0acc1b78277077234fc1b59089214632ca1dcc3771a561e8c69b82b30c7a41c43d18d3706ee34ac31e86c1035634940188087011226046968d390a56174c26b86a721dd09de1bb8d2b035634943d18d37006203a413b8087011234b469c83130ba6135c69f86a70c7a43bc4c0427786ee34ac03d8d2300be0acc84490a304ee34fc1898b2484ef1e8c69b82b30c7a09da1bbc377061e34b418b8d3f010e0acc1848d2f192601ec691805f062a34cc1088785106a11d4844879101d2046411183b91a4e121c410889911fd121e2c985ee88eb06ac69287a31a6e17042e988ad1a710ee61bb8315062e03a406a81ab1a4a088c89181b7227d0dde0d58d25026a04cc03d8d23056604640178c33070e0ee41bb8d3f19de0dac14483632136102e10889e286ef0ee41bb83870f4634dc03d8d23081630fc8ee8d27081630fc3d18d37004600a44a8828f19964a6a1dcc377070e06ac69287a31a6e01ec69182b30b260ee40b684751a7e102c61f81911a4e120c69c80890eb111d603d8d23077205b41bb8535070e06ac692813502661e8c69b805f0566008c014802f044630cc677836b0a660a2443380eb0ec61d0c39283991a520a2c14889d3022d0ee61bb83870356349409a813300f6348c1598119005e30cc1dc8c3f158a349c104840b1a7e33bc1b5828906c641ba205c7a3191234da1dcc7a31a6e01ec691859306ee0e1c1598119005e11d420582090422349c69983b901ae335a1dcc7a31a6e1d0c69f802300520ee2241c52b28a111d60d58d250446022469c852b0ba617ba205c05f20de1e148868363104e001c144863311210dde1c381ab1a4a01ec69182b3004600a41118d3b2222149469380eb0412043c61f819106ee164c2f785d31a7202241e3c87f22190dde0d58d250f4634dc03d8d2305660464410877f0112128469c8d350ba63f621b5c1ab1a4a00c40178087011234b469c852d0d4a)) (q (ReplayFast.packedGroup 6 0x44dc693412185d211e401282751a560bd405d8c3f1926088c4cb8121094a145c69f87550c6609dc696808f062603ac0338d230816130c002c05d10ce422487490f90ec6428c00290d902de09c213bc2751a5602ec61f8025132e34fc4f182751a5609440438517017630fc252802505ea324c02e8023044609dc84490f92146164c138836f0ac509de28b80bb187e129401282751a560bd401182230422348c13b82710f9641843b193c3000e060c2c991c684ef08446918363129d09d6012831b017630fc13a83171a7e0d9469d8277061f254469b427786ca34ec13a83151a660c3c69682f101d2009405d8c3f04ee47b469a803f09560c9a13bc275062e34fc01283651a760c54699830f1a5a0bc464980bb187e34f42578d29010e017401e82cf049e01dc3b1876b21521f9492f90bf04ee0c841fe86c510cd0d9613a830f1a5a0c5c69f8025192602ec61f83651a7a1b94694909704ee1a4434987e11a72427c4c991e71a690d9613a830f1a5a0c5469983171a7e00941b28d370ca249041c28d3886cb09d41878d2d010e0c5469983171a7e0bc40128c93017630fc02e851f06ca100469c89931fb21a444b287831a521f4c92f440184ea0c54699830f1a5a0c5c69f8025070b324c18d8693052634c420c87cc86cb09d418a8d33061e34b41788025017630fc69a803f09420c9e64980bb187e0a4c03b8d311a521dac20c82cf197d09d613a82e99fce34ea13ac069004a088c13a8d3d002a03ac2978d3710f6276213ac2751a6e009418d80bb187e25442018d3e84ef0bcc4da42758ca2494a012c3271a7634bc13a806b04ee009469e822305320a3c6988d291a560ba43b1906111f64c646968d3f0a6243f2174c0bb187e31d4011822321ae065417443279a5e3f7413ac275064e155213ac3271a6e02ec61f82231a7631d425283651a5a023c87d82751a550d961b28d391a6e34ec0128d3d198e09dc05d8c3f210a1d9a1b2cd371a76145c05d8c3f094a31d419382770446024487d8d2b04ea4a74696427584ee009469e80bb187e088c87e80670532348c6988d2906d209d2193cd3704ee009407480e301ba34f405d8c3f04460a3c6948d2b007a14cc69f931920c21d8c13c91131a7509e625289ca84ef009469e82771a5609e469b863d1a7e06bc64f8d3a84f309e47ee8d3a84f314bc05d8c3f004a34f4694803d04ee34ac14c8d310c66088c7ef8d350956272c3b19061276634cc185827885d341cc69142b398aa349a143c24d007a272c13387bf0ed509e603580eb005a125213bccdd004b02ec61f8223002a009431982771a5601a42028d2924a634dc31a8d3f0356139a13bc025002a088c31b86391a7e34dc18682e8804b02ec61f802500ce01a40358d2304ee34ac69b84a704f20a1c4a6836f1a6634a401e80770ec60e1462b4287804a02ec61f806b1a6e129c0348d2b04ee0d8c694827584ea00f42d94279804a09e40358069197509e605d8c3f00d234ac0358d3700ce09dc691866d0046088c699923106020844220934b0a2e31541b88d3a804b0c9c69f80150cda02ec61f822306ca009469586650606144c0758279061634cc14382b31a4608441b78ca30b690a1e05d8c3f095a330a012c365064e34fc00a80bb187e088c87d80251a6e34a413b85ac804b0c2400a80230446227c24684911a76100401b8ff7050e0092200c0bb187e0c2400a8223113e34ec25786e313961dac43e872d0d090d9600a80bb187e100469584051a520d942d692531a6d16b605d8c3f007a39ec69c852109cf139c69d4401864e34fc05d8c3f04460c0c28990fd1a5a09e479590610ec6100469b851f0881100605d8c3f18fa02ec61f840100ed144e18180bb187e144c1b28ce90883129c3aa4365817609e2193c01504460c347f8430785f2422205dc4411a5e34a41468d2b04460c9c69e801500ca0c1c63a8d3b035634fc31b93190f8e203405c80bb052e34c45628d270b5a31241858d3306ca32e22d6cb67060d158e0c18d22860f1104697828d1a560c9c69e801504460c1c624880b064e34f400a8223088234bc1838c4913b20c9c69e80150446110469783071892144c1468d2b00c234a45628d270c6e4c648518a931a7a34ac31b86c10112260469c85290cc90c1e2208d2f051a34ac1938d3d158a349c178830d06160c1c69f8d331a5a18dc1058ca31345121e1b1847586de314a0cec19d037d0e1e0878386888311045ed8d3a888327fc69b84411a560a441dc8d231a6234a41938d3d002a019443d8c831a7e34cc48d918e888311d417a8c93064e34f45628d270412110469b851709464f62220cac51a4e082417a8061064e34f43768c930882121c3c187e5115e34cc3678d3f126a34a2243c51512b51106044895a864f2b1469383b91a46017c1048bdb1a7631d414d8295053a34bc6958d291a624f844e6842506d24d1c3e390a3209a3ff43da87e102e6110419380090a761e0a220cc9313b910ce1598d368813145c24e9152824334dc6958d29049a14cc69f899710f6048461f8d3d21462b143f08d271c6210946564405844605dc87d419d878a47a20bbc1111a4e05dc0ce8c9882ef34a401184051f8634b40bb912d1a45101666e81151a760444693828b1a6231641b18d2900ba03b40118223095e43643b1909f10121014691838f1a66) (q (ReplayFast.packedGroup 6 0x14dc138419d804a0ee469182091a4e47c405d8cc5187d05e601283b91a46082469391f101da02ec61f93ab21b234d44db91751a6d04861dc8d23004a03b405d8c3f010e021405f8d2d1a4a14dc82b40bd800a0ee4691802501da02ec61f81111a4e082482b8363001e021c042899e801f0ee469180250222349c10481151a7603b406b80bb187e017443390670ec6000c01f90d9104234d42528c9a800b0ee4691802501da02ec61f8d330422001469781111a4e06440bc83b91a4602ec61f8025000a34bc0888d27032234cc0768d29007a22cc03980090ec61e3464e8c98800b009407680bb187e01741dc8d231a66084405e908921461e4443387b10ec6001406b81771a6a0484695836f269641c42e182ff04ea18cc037800f04f22d2469b859322c9048605d8c3f10fe00141dc8d231a66084405d8c3f00ba009407680bd10ce1d8c0bb8d350046088c8338c551a4e47c40908d2882ef02ec61f803f02ed02f605e8d2882ef009407680bb187e008c111827700e647c415940bd811234e400483b91a4634cc01280bd1a4e05dc695836f120a1f1c8308ffd0ec62d244e98593134905de0128d33000a02f469391f1017630fc0438d2d00020ee469180ed1f8605dc0ca8d31052634f437684af084201da0bbc633017630fc00680090772348c108802501da435c4a2876306ce20744178d3119be0a4c69f86d31a7902f605d8c3f010a349400083b91a46084401280ed0046088c0c8841f0bfa435c0e38763037e20241e28406800b0ee46918d330422009407680bb187e0d8c0028d2b02ee00240ce8d351a5202f48f88d270322251205ec0891a72009469480851a4a002400083630772348c05d8535017a045c09087630f1a2d242c98482824302ec61f802501da035c03b89d3024106760bb800900020d8c1dc8d230422009407680bb187e06746978115022234ec69384ab03224ac403a419d82ee021469280891a72021c696800906c60ee46918211004a02ec61f802304460adc8f88d270322107c0b990bd0f2a071c407819c856f0c6c1b183b91a46009407680d7017630fc61985350956045c15b878d02e60654698837f07120ba43b5876d0fca21141498d3d0dda152c19184d9059a090c34c87d520361a9c5fe870885d302ec13b8c3e856f02ec61f876304ed05de1b183b91a46084401280ed017630fc02e886721121d8c3d8879104ea05dc13b8d3484eb0ee46918211004a03b405d8c3f00ba008c1118d3b23e204546938d2f21be107c3cc8d251876249a0bbc3b91a46084405d8c3f00ba009407688670ec6035c29a80bd022e34a401e89d321d2048669b84af0cad02f605e8024800b0ee46918d330422009407680bb187e4d2c1b183b91a4634cc108802501da035c05d8c3f0322349c8f881111a5e04840bb8d3523f634dc25280050002002c8d993c282ef00fc13b84ab21d21d8c005906104e1048605d8c3f004a0ee469181911a4e09ac699821101da008c11185930e5622ac1cf8d25068240ec2d280bb187e00948f883b91a4603b469b84a5000a174c24540bd817630fc1428176804b048469b852f024234dc01282751a560adc1748d23042234cc111820d1a4a0234035918f1a7e02f469d86eb24e634b417a8c93064e1dac3f289b51a510c9e19380bd1a76048469b80bb187e09dc63843278242316a15bc0bd1a760c9c0908d3700d6009413a8d2b05ea02ec61f8c930046088c15b8d2d06ca34d401f84ab04ee43a43b180890016418469c82710a520d8c93984751a650d960908d37086a0adc696808f017a34ec0908d3700d600941118365092a49cc07584931a660c4c2474365864e048469b802504ea34ac64985291a7202241b284970c66262a1b2c02504ea34ac17a8c93017630fc02e8327024234dc2948d3901121e1440880bd1a7614c469f86eb20860b3407482b71a5a30cc36886910b4216a4a1f42b7817a34ec19381211a6e009413a8d2b05ea02ec61f8c9300ba021c4d192a9211218cc431909f04ee34d421a9241236234e469f86930dd61b4213bc03f0956272a05ec327024234dc035802504ea34ac17a80bb187e324c02e82230a4602f40d7801501d60c4c696808704ee42244d1909f0c66479c7f08d3484ef02f40908d3700d6148c11181af002a03ac18c8d33041e223469240bd824234dc291806b017630fc01282751a56324c111837104ee49cc69680bd0c663f8469a803f056e20cc84f90a300e605ac88042b7824234dc29180bd0c66125421583651a7234fc111806b06e209dc9398d2d0d260c9c88184be8353082469340bd86ca34e469f81211a6e148c111806b06e209dc9398d2d0d2609d46958251064e009417a80231e561f0c8468831056e0f142a984d9098217040d480bc86e30d9469c8089024234dc291832700d6009413a8d2b05ea324c111837113460e044454371804a09d469582f519260d9469c8089017630fc02e8327024234dc11186331fc2505c69a803f0b56419c691819106e10e06193802504ea34ac17a8c930046088c243907084ef34cc105827686cb04846534327994634fc1748d230192048469b8025192602ec8ba85a51a6a0c9c69d807b0dbe4a52193c0bb187e00fc06481211a6e009413a8d2b0a2a12ac4e58d390ec60e049ed42e9824210ca0b5c3630046088c0b58c5284ef) (ReplayFast.packedGroup 6 0x48541e545ad848606622d0c6b526050dee359837a8b3b145c2a5458f808a116456d80988ac7177c10181f907de489229bce011d8e35fc7238f331e6a13744504529850a196c67790390695147630f8be108a62fda289c51723b9139e1048236898b169c4d744c3827604fc55244c1864e185480c801d02b50d46199835080ef147403b449b80ae44f423944918126248c71e82d51ca1123e04982d11e19122e8e4849289130074017815c890f0c548ca4475805e00cc9a9922308e5110634588e68867230c219813d0282286a219ca5d02762d2a210c5110bb2135c284440b9d7e358c1698ec884f309e428b91de880f07fc02981fc812b022404a4405825644a2201c3c1272d100690d819c87fb049c0e043b99e06137c6b9419f82760e940cf8797258d0d7e8e48496842f1ce439e8217246e0d7a012c0250d020ee433f867918490ee634083b918510f1e35a92f68773185c34088ec859300cc16182c9062612ea1c8c04501e2072c94281ac87130f7448b416d82da16721c2d21b0c590e0e22b861a8703119c3db437f87ea07f21b8c3f106bd0d9e1f8942286cb1444286843709ad0c9e018801f02b50c8e191813d027e2a52191cac702762d320cdc0910a564a6205ec0bd1b4235fc1678d94831f063c6e58e61033632120c7c18f18d6065470a418f831e063467d424184260902187c21f273d0c1e10f903a85d31bfc3838398856f1c3463142b39f0216f438f839884eb1af42a94253822a3f9a111c14104434aec2bf421788c611ac2c78b3a835f17640d4c7112719067635d862e82f305641af4177806a3f1c22f942482e70424056416b87de1c3c8e641218e0a1bf41cb40cb8d763532063c0fd060d02fe0e7907a817b02f47b182d31e3d02f616a82d11e2902ee10e821680f713bc91f801f23a901de2179286804b19d4338867b17e5008e02a8c0c801f1bec39f4009898a1ad48f1400589e64aba001c3b91a46000c0078d2b00f6001469982f706ce32646974005801e34ac1dc8d23017630fc0048d270322000c01280ed01aa008c11180051a5200f436580731a5a1d8c129878d00ee0a2c147926b19c9001603d8363001e34ac1dc8d23017630fc0048d270322000c065802501da34bc08b82f905e6001469f8d2d1a6e06bc7e182210cda18cc32d8d3913624c944ca407b801e34ac1dc8d23017630fc0048d270322000c01280ed0046088c03d8d2f022e0be417982f7000a34fc6968d331a6e06bc12984a721b201dc3b191471a4901ee0078d2b00060ee4691802500f634b43658d2880f701ec699800f1a560ee469180bb187e00246938191004a03b4011822304a601dc41b8d2480f7009408a8d3b0772348c05d8c3f0012349c0c880030196031c076830510fe34fc039876319c24cca03bc3dd253e492c81d85db1275003e61880028013000c01281111a5e0bdc69982f918ad001600182f71a660bcc69682f91a7e0bd469580cb018e0ee4691802501da035c05d8c3f186619747e5838307160e4469886f5032a164c57084890ec5000e01280d1000a003c69b8003024247c2001c005017601ec0128117001234e4693800f1a6e0ee46918c3f017a34ac00187630f1a41847fa92410b2618cc625889880130ee469180bb0a3a0022001cd27017a34ac1dc8d23017630fc0c8807b004a045c03b8005001e34dc076807302ee000c69a8fe1117e18cc2c993a91ffa226205ecd290772348c05d8c3f032201ec6978077004a03b406a822321ae1d8c3b590a90fca02f46968bed017e34ca05ec76b0fca1d8c417807b1a5e01dc002800f1a6e00940768fc31f9618cc3288d3f1a7a1b9419182cd11521a44366407b800a03241dc8d23004a03b406a80bb187e088c08a81110d0634ec6938d3f00f606446958743269634ca03bc00501920ee4691802501da02ec61f836300ee34ac24d800506c601dc69580bd0a6a003c69b802501a202ec08b81218b4a2baa05ec3b91a46009405d8c3f1a7647c408a8d27112634ba03dc00f1a6e146469f865d24a501de0078d37050a494a007c3b91a46009405d85170a3e34ec8f8800980f634fa002c00500ee34ac004800f004a0ee469180bb187e064469381111a5e0654698838301aa088c20b8d2923e203b402e8743048634fc3758a7f1a5a0f644a8901b201234da007c0bb187e0ee469181951a620e0c01280d5044606446938417022247c41068d2507b61d0c0b5830f1a7d00261dc8d23017a06a405e800500ee34ac004800f02420e2c0b58d37004a47c405d8c3f12a2315a0b5c3b91a4608346928c3324a647bc5f84121804a02f40bc876321520ee4691820d1a4a0014004800f1a5e0354111924d1a5a34a405fc24f18a102f60028009004a03b405d83c7187d00261dc8d23004a03b406a80bb187e088c0438085017e00040048d2d1a4a01cc1ee87630f1a45b40b94077817630fc1118d29049a009407680d5000a01dc3b1906104e20d8c0b590a9017a34bc6288d2d222e0ee46918121249a09bc1068d2482d734a412680770ec641841388005004a03b405d8c3f00ba05ac13a886680ef34a412680bb187e00f400283b91a46009407680d7186601cc03b8195032234c469391f1022209dc13c84af1a5e34d469b8d3d033a47ec21a8fdf0b2616843198ffb264249f44b54275810e02140058d2d1a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa4357831327fd1bee18886fa8ab325fc2ac8d16933b26745c585411719267629e8543171d265e35c84650bba4d9a4cac13526dd1bf637e862c87a33a9c45483d105dd264e1eb85e10e7614424c5c2e503a208a4753497992f207340e58df492f3000c0e48d7292bb023475c49119e0a36ec8f58e24819b1464066490f859e35da474c1d105dd231e6aa88e9121e2442377c10112b90036463800d0ddd25be04180891ab525ae042907e92cb173c2958bfc92bb03fc770495b9f8e16424acc561175115ce2b98571006921f6381887c92a7107c836454d8a321bac2a648e79e0e3bfc31e8ed289c71a3447342b588a6138a128c25105f60ad2372c6e519e61bac68e46e58dc61b9467842eb87da0af417548e9921e0fe420c88e91bd1254629693bc929f3c4c6be82d11e392536387915c928f28141cf493d80ca013ca204927871e0c52491c611099a1ac2482c32313fa050450e437586ea000a448d3770e8922360fc82030bb63052445c3f306c1222601d80f7032e01ca43fc3f106c120de04382f321110e0e22b91d907051bce19388888cf719cc2fb8e7c8afb15848a442238c2609720e8c3f5152215f40e892e9152217940e8857d11220fb41118b970cf60ebc537467b8cf604ec537467b9832069c85887e70fde1ff43d79003084640d2111c7510af907462be87510bca0fd41f683f10b6e1c742be889103a22b2c6028b9317c629941d788370446304a0e8c5b703a22a7c5c881410486057c51783af045a37ac1df8a4517fd07460e88ac11d6e27d41d7888a83a3069c33d81d1027629620e8ca59075e074233dc1a70aba19ec379938e8cf70ebc9cc457d9122241454885e507ea0fb443f8b87176e2aac5e58bc50e3a16dc5d5855d028215f45e1868d111a1cd22bec5f7173a19cc22a867b0af921fe2f283f511222414548887f17822aa45dd85b71752248c5dc8b9b0bee0504339845524c5248e43f85e507da0fd45488bc10b6e2ea438e8b8515522244111d0930d1a112439a83a1044521fe548887f0e9a2f5a43fc74d10fe16dc5d6487f91220fd41f6874d15661d3443f48c5845e40b2448c3f507e222444628b37151e08b450b48c5924e08bc1198a8c912323142f283f107ea0fb42db88910ea22cb4547892316a5224654688911655249e3a88a1292472d1c8168a1686cb1cf439d8364920b24143a443cb9e5e40cc1e5491ba04a2eaa482c93d1246246c4828947124e050409d894c924f1c9c493868b0b6e1cd44468baa924f249c44590b10fde1ebc81a822f129b16dc51a49278e4e249a4a3c905123624f449189470ea21c9c3458735074242c43f787af206a08b4a1c494b8e9e2dfa4a3c91b1246050409d85b70ea2296249ec3ed127a1d4449a493d970e1d345c449358e9e2e52491c3f107da248c59687511655249e1d093349247246c2f283f112462cdc2db8a13045e2242491c3f1123624142db8751142e4e6c5a3490592361c9c2f283f107da1a2c06585b70e6a0e844828923124e1d445c94927924e24d441b875117c524d63a88c12924f1d44602490587e20fb45c28b351736241441b8ba892471d445a9491b8bca0fd448d8aa90ea22b2a48dca9107ea246c491844115a9246e1f683f107ea2a4448d8751153e2a3c56a937513ea16dc6058ac092470fc41fa8a910ea2246e55a844115322a344f493730b6e2a92482c0cb177123fe21a88fb8bd61252476cd8520f22a12462c3f116b5230e10f81c291673a146ba81c91abd22ae00c9406914f2acc59e813b14852286014815a913f05fc09b47e381fa0c843f1823a912740e45f882850695224659a8a13205a2cca446c3a111174aec818487f82821574818884720522e240d385c683a342c411681d090fb04dc3f4444d81ee11321e5c3fb079521ee6fb93b91c7520de22a8222906b18143469436905f0a3c75382e485fb0c0417e8f368dab1b545e38ad1045a29aa410ca6d148608c44fe46fb8e021bec3838c2e831304bc0c446cf9b7a175218fc207063d16862d086ce85ff0c0417f455989461562408c4c723f9203e07993f6901b0fb4a1040c58a320312405c3b522c5202628d89de8ff7136c64747db8a2e32d20d7c6bd035d05e61f881788ebf17743af47d38c1650d23e8c0ef27e11f3601c941c8f971c9c9e247c78392231210dc08327cd071610d81c48f7f1a3491d47a3821243da3ccc34516e91e5e38d8f6c8f1f03cc92d47858e222f621bcc37925a110fe21a843f0b211e0e08291f883b704140ed430f8ba60c3a18fc0f1063d1dfe10694028ef70bd44de476b85a250123b3c055086e13cc23847598ba63fca3aac0f324b2025a396c6ff184d1ca64a38f968dbf05540a787e88dab1b54117823315611b564fd8a408da74e9c7df433787520fec19b46cf89ca1af498146cd9cfa114c9c54337866e40ba365c4f727011a6633d8fac8d0b0a0414286e08d07103c1f246818c0648aa33fc6bd243119ee959884a8cf317dc33986408ceb0c547e183e08ce31c1c1a08343037e25e2334cf671b560b447bc465d8e4a2fea32dc60b0c1e0b2a32bc58d0935052602b8148892312444918d428ca3180c96f462fa8ba47220cfc22f02de067a30fc2c104b917f602b858d201a05822e1d257135516d67658e490322332218ac31505110ef61de91ae8b67069c11683fb206a) (ReplayFast.packedGroup 6 0xd82634c64f09151fde1db914f0fee31dc8a38c90847b08f44fd4c6399a6333424e8cce8e8f1d1c25584a51e9d1d1e3a38f5498b700ec01c80028ab333ac24e8cec847b08f42ac4195832a31641d64027804e0eb262cc4ab094239aa62bc52f23f5310e3728d208d273edc7d886931ee11ca63948c43267633ea1adc58d08be0d6a62ac4650a9d314e1268c352895314635c894c98971c142234c498cee29c2366c53f0d99311e22a91d925e1300e29e8c0297cb307c607848117c9310e923849d19e930fe240889c89ff0c34370414980ae0524018815c82f313fc2c68178975f13fc61f836096c347644d24b53827a26d633789b495fb1c6c1e0933495f741a4658459b95fa2bec2ae859a92b3159c5a984370ba9244e18b87449193023c04582ec86e31c04a0c838d0e89085e464895882f3085c489817906e23d7c2358aca86b715341ad4b538ace2eba556c22f15fd2a96116819c94471d2c5114a6788c62b2a261d017098628d252fc155029e2c9213cc42d04f1271e5eb815c920b150c5854323920a0c8c52f496f8bda2d4a184c3090511100604f80ea85cf0b9c1778fc327a10676559823315a505e61f892e708020674382817891ff2ab45338eb3178515363838b60837700a40dd4101820215323b5c8ff138d1d7e077876a88eb00ac23a44438a56110a289c0f70a251bee2308aa48257161c0954607874a4b22230c60708c10f66042896e871b0f6437d4189871a06222b4c5690ebd07be0f7858b02bd30d617a942a8ce30d14338409580c60252139c24d04e530b6343872e84f3129413c448f8636123a23ac01d08e92b3607e8c2c8887110c61a42179226085a200c91308011a663898698955b2ab44fb8233159930fe02b918a97971af40518e58905f014c027882f053d0b2e17782ed06520b2a268cbc11796134261dd4190cc930ce22a845314a130c6053805896630fcc5984c298c1a4e42613c5550a113096383875f16c12e9e5c8836096c30cf45c88381159525664ac8ba6932b1ce43848b1513292ad61f7820294570cc45b041bb87da00c400d8a2b156a0ae40dd80ea82fb0d242b7817d037604da158cdd1283e0ac47394c198aba4afa609c3f323860d840a98aca981b05049064c0b8d7a25322f9c603084108f611e85f31a1212a468a4c0580ae05725ffd3e308dd2ff60928a0497ef0fd415b4bed81ae0cb2230c46128b52fa636d84ce97c72c540ae4be18c064cc421a935488431194a2d412b8256455a091c421024602b25eccacf045a08c45344bd7a0322c525e5c52b178113062609400916b22d43564bc18ace175c5dcc6cf024e17525cfc05504052e7638785670e112e6e0278590972f104c0754b9182b22e425c9ce61032233ea51bc341135228dc1f44b9182a200d25c7c14f00692e36092839a97171e645fd4b8587da4bd2379c6f32701172e9f2801683a7074c2e54b7da8361d125bac6b512992d8e36b8b6296df04dc1c0803496d708949b5841696cf0ca419580ea96c712ec249891496b708540c34b5780aa49225a9c5eb01d52d2e6a38e4105a6394a358c9670d612d1e5a38b499692137426d8da296933e442708da6968f36a47ce84df1f252cfe1798f36967717b481d4b35899649821a8c26106a12cce36b8fd085430a948c682a0965b0a9415080512319256ea2e848a8167041c0594017802e256a4aec01712b915ce00b857290fb005c43e4891802e224236fc0170dbd19c600b86708803005c200419b802e066a23ac01708e9101600b84048fd3005c3f44217802e085a595c01720e9008e00b80228357005c0d54177802e05da592c01724352bae00b904095c3005ca174a2b802e28aa56dc01726ed2b5600b8b7c95a3005c6064acb802e2d5a563c017167d2b0600b8b6e956b005c8db4ab1802e4caa552c0172445221e00b888691c7005c4714a9f802e4bba549c01725352a3e00b927294ff005c68d4a6f802e4802535c017231d03ae00b80ea806b005c01a4a65802e3f1a52ec88110ed27ee4fd89df173d27ee3a789fa948b18449c8445788ae291a520d32f146f3e041cc4a218d7a06a250dc9672425285e083850c93ff0b2ca0c83110e8927ee3a88be493bf1d344ef49f58972115c2ae839d21aa211a4f1c6c308ed277e3a78b9c93bb1c84243874493b32f943a88b9e801f0fb400749d78d4e0f9a05ac0b525c6014c2c849d3a02a46a24e6c6b509961d0c35649cb87de4d0a4dbc261133126364b38708930f0d2419d815a92f708c45254967802e44c24b0c40f128b1b743a24385802e0e1207cc0f91289233600b815316c521ce092818290bb2dac0c1474789423d4234cc5fb10e518fe216845882af128477e40e388aa17dc34c40e18bae48ca06fc5c1099d0346383859081731aeca244017a77e005a035c0b900e901a642585f72565019e0ab83f3284a1c1c1ad4065921633d200bc01701bd016e4858c7f004f064c654401780b60384068806900ca0a7c196887f0e8e26343df80d101c20cb446680170d7a18fa00bc97b12c221744c380e301a201ac0338065004e005c4b3855308e2114c29f92d3075918fe06880e1065a0fc44a6863e8e8f1d1c4c349b58bee0e0a4d2c5f70cde186a160c2c107cd268e02b9382801f1adc00792269343159c7e4499f8e120f7c9ff45598ab234749dd8fb292ff)) (q (ReplayFast.packedGroup 6 0x14ac90e831506ae1cfc35f8c8f053e17a45b343b581a2023c3a487bf0b76175c07085e927d62562068c08f13761c4412180d106ce0ce43928bbb0b6650ec3a487bf18f649442b9854f052a0a3c5be89fb0b76163413e89270e52055c0ca81171042294c1da87de8c431c9450283988b6726ec91680d18b7603449e6824313760564928854f13f616344848fe9032a055c3948821084e1f7a1dac42508362ef48d38a5681a316ec4dd85bd12121c6443f835d06c20cf439e831501a2051c14f8c97234e4eb2059c29f01660ed218dc15907590ad61f88bae811f023c2dd414b9fd231fa047c08f067e0ce40c2833d0e0a1c0438389bb069a15d42d98ba70bae322c49682430e760fc41ab80d10d9e00d418a844925c6299c59684b7006e01444fd854f0cda066464b829f14a606fc18d900f14e21ea435580ed0d821bc444a88970c4220e441582b5096a01cc3b290510296000c1698e088297052c6ae89908b67023c19c833d0e0226ec38885b3062a1abc0ac83570b161cfc35b89091fd231fc14f91a70f352426069909891a31d3c3efc74d14751ea61218821132227f2310c895112e21ac415862114c612c21dac199076a0edc4f345b38d5e2a440478339027216cc19e894506ae05644dd83ad86720cf434783ac8d5f023c19e87050e021c1c4dd887f12121c441b0873b0e7a25fc35580d10db64c22047c5bb011e2a240a88159134e149e38c8748851b1b34229890a811f16ec54489bb15221c440a8815915de0a343928bbb16a61974015808f019e0364519823f10e61f7c63d829513f622ac2938157032a20843a788d0851b2a240ac81510e220a3438c85850e12259c06c87a927590a365488a89027216cc4dd9397141e2bbca1d89bb06b205440ac896713761a3c35782a9054200941468fc301791abe39d80330d5e3f0c15046af8ff22fa43574aef951216341bd4a8986ba26ee1e087489287355ca0a800292274d244a1431585120c54489499192f23a0a4afcfd120921d124aac41716f925161bd8b91274524261619013128923c69fa90c10e8916ce48488f112be25544c885b31375283e5838af7141e2bbc54485b31631331635586ad0c22133a523ca53148d2e462318b9099331c44533918497530dd46fc440580ae1814a2c9353201a101464c4b038e461c441ae87070bca25fc2f593088873181435994590e22304c8e1843708721c044bf459b8e2205640a88ba88ae71c9432e9019171509961328af91602166c58143098ae60c22600c967180200d2661c15902a22d4a5f5c10f053d2eee392841305020e5a5d4c73d0e761ac430a80350e12161c9a74ba184663312358c73b08be4874358817323fd2d4e39289670e122fac13e8a64934f24b44d349dd8dae2772390c72119852aa65df8aa917422ea45a98bba998b08b454049a792ce2e720abd35f134e12ac0ab43e781ca0b141f34c3b9d4e30ea661c60b24e21f5433143e787c208741f34cbf96ce0a8a525c491031a027243dc87b149631b2524c5dd225d115e5248457149905262c6814894e340541964a6394c612045384a6788d6299a068c0d106b932ee7788f7d084a3e3265cc689187132d651e8ca7053d2cae39e873b0a22143c875810f165532ce3e0805100fa328a656d16f0a1d329e3e087ff0a21328e39e873b2682144251ed305065a04542884a33a3923fdc37a49b5947a28d45218a33136a28fa649cca519263b9a650cf691e4e0b4c6d64c9fa01e0a7a63fd1a118fe0c5c14f43ad85520a8464883ac993b15b49374c9b81624b3a625c707189531f63088c01859231f23a3c2ed03ee06a21dbc729076e1d1a184c4cd088d0aa6154830905491aa635a919f06261aa25eecc0117b932661bd86b315a225fa5d3c92d19162e9a64bc0e501a631fa649c4a11dd128c61298fe705520a7c06a92d692f725ec5184c9181aa0a225f6c0e917d9323e38883ad00fe043406a8368991b12548d8924101d222d2645c0310bae13343674c8981ca034c1964c8397b228fa63fc32d251d2c5e5068a8715ea2c4458f88c5162d248e3a1892298fb13248cf43ad9fd2013c1b0436985ca0bbc35b8c2e804f0eb43a38729004e0da4512874d145131e638e873498cb307422a8c0897eb114c22a8bf4832b1ca4013c195004d309e0458091019e037461347f78d6a4adc4b341938e8e1ca41d6836903261fda513c36f144d0ac6158836f1aa921ee43d81970322373252bcc6514ae12842558fa698cb3e9468084a51f450ed615789bf0942355c00183b5039637625f3ce191c3a128470f4903895612947bf490198ca31aa374c9011206386a1dacdef094237c2132c09d076a12ac2528f7f1ed6099479443b5813a2ef43748265129d0d6e018847280cf0ed41ad806697bb2fcc5ee854117cd293e2ef85e108d9292e9dc8c86856b282450682b51405291e5278a470a82292a52bcd03093a341a529ca5714da14fc5294c7798ee332262cc18d1cb90ede1b483ad875a316463c4193832a0eda013d35f004e064c63cd3591901295e29e854314ad1ac62ee850e8a4f154c2938b2b01ba1ac263bcf41094a3d12189c31305851fe635586ad0122259a3fbc3690fed0ede8a783b70ff21da48cc8d8d0956364a63acf091b020b4c79b4c639eea3dcc2508ce68e8f1d1c6314c718062007c0ae4c6fa316) (ReplayFast.packedGroup 6 0x9e01393a50e91009e3a48067078216dc0918489004e0d9c19c8bbb05861c4404787bf0bca31c40a489fb0e3a508c39d873d0a0e329c51e814d00a6052c4e3414d8b6e179428784b702a20534357874d170e2edc5558bab034e46920a8c5b70486169c0a8414b8272090c388815d17c605fc96187430d5a12dc0a5814d0e9a2edc2e28baa8297052c0b981518e9e2c5c04e875114da3194485414d975a2e245218ab3177e23145e4414b835e055c2128728804f1d2403383c10b6e048c244871d062a433c63887bf0292090c4fd8c7b011e052c1f886bd14420b9c0a9829b06ee22dc013414b8e92019c1e085b70246122438e87bf0e22052c1dc89c682971d2403383c10b6e048c244814d0e3a0c548678c710f7e052412189fb011e0d3435a85e5191a230c0a5804f0de20a7c1298195076e055c46081928297023c35a8749078231bc39e82b501aa32d2091c749078248b43a483c110fe019c38e808f06ba0d8419e85e502460ac42f585ed0f8225541b280d50aa9048e3a483c110fe019c38e83610bca1cf4047873b256e0d7419f8b3b067a0c543828707048627ec3888c7d180217ac4bf8495196623c414f92710b4e1d0c51889d303320a34071ca3b0e9a290a033c74907823fe404780e307e61d241e080670b75038e0718123029616ec3a4871f06720d9c1e087bf011e05445fd827d0b360ef20a5c74904ca048e2dd80e30e920f0445e82e302461cec0ac808f0bba28841ac833d0a9a20442b989090295048e3a483c10b0a1efc0a48159011e177451087190e22253465383570b361c243588257196a0a7c06a80e904a6048a171c08f0e920f04612835c81c716ec3a483c101c60ce404786b50e22177495b8cc30e92038c132c3c12459085e3a78aa5104106be5de89030ab1038e047874907821efc63d866d13f609941f88403181606bc19786af05c6085c0718bb523e62f3a171c5730d821d3c3a88c1f16fe30245f285f70e2a156c44e4265811e1c441328a490b750ad60568ca284cb023c3a487190d6a1c4413287070e0a0d5c4bf8091184a16ea146c28d1aaa1d3c4fe428d883a108c4e142658e7a1d2438c808f0e2216ec544815102b216143fb8708835327f40c0c74f13d1054e24487230e7a0c542f6874518de105c185804f053d05363e0930500a60a7c64880ac81a3007405640b38c221392047c9bb1ff202cc04783f3137603441b3939710fe1c1c380833d191e0dc418a829f0e8e0b8c1948b7d082e2fbc10e943081a3023c1f994230e9203443df808f07e61c4405986bf0e7e293c9a1930713760d841ac8153029a1c1c382833d056210140678fe881a31d243df808f07e61c4405986bf0e7e177c2dd40b384ca023c1f989bb01660d9c35b83b303020b9a059c08f07e6508c1328749011e0c6c0a685e5167626ec86782b513f631ec33681530272034439183f30e220d643838705067a0c541bd81a90e7207dc4bf84b711e21fe43a1846d0d5e02cc4da828d17922f3c71b8ba4851b1d3414685f7178902ce3a8874f01662fd46508b1e83531cfc0d481fe86f717b412381111fd60a7a18dc9bb1116023a15ac43906f5099606885ba835302c40bcd249053d034604789bb166102ce5ca8bc907f62dfa047c9bb1ff2023c2f280d1137602cc9cb833d0e0e21fc1f88367011e1c8c3888179056a0c544e38c8f053e00640c0c329065625ba0bcc87f272e0fc42db815902f20eb2068c0b30d6e0fc44dd9397011e21fc06885e3035103463d485b7063502ce047872313761c441a680b30e921efc63d85b713f611b4336854f12be034419c85e5084e50ec4e3848918e2013c30a8785126616c43968181051e0992213c9bb245a03463a4808f137616dc3df80b30e461c442f280d1138e12241dcc04f05610ed61dc8ef681a3023c3a488c3016626ec1218c7b0cda1efc4fd85b706ba0cf4158806d00fe308406883b50bf2109c5df8bad17924de45d244278e9a1b345d140d188da16cc3a787510a3a0342202c0350b4a111a158c723062a325c14f85eb09fe49e43a240b3811e17944dd80b3011e1d242db8c7b0bd648b486782b0816726ec04787df0e9231ec2f580b3219e1794158cc71092a04e433682431376023c202846d13f6153c391871105620ed44da8aa9032a013c5f185f5051a2e245d6883917910a363a6828d17450ac609c866d1376023c202846d13f6153c39187110302013c5f185f50b661d3c28e861b10e221342bf875118110606121842702ad02ce04785e5011e1c8c3ef89bb0e92230c2f58c7b04861c44059807f05360a541b0835d0e761c1c382833f12fe23c426786ab003e1b747f480d30302105c41582b10e9a290c5df8b89175a20e64628ab285632da457f8aab05621242415c8c70e9e1d4456940b393760d8439d808f0e461f7c4dd84051186090c23689fb0a9e1c441ae87070e0a0cf419f897f192e0c547f181810165101639187110c0a1acc1bd840516051f7e304808e8f5318141bd94591931109e21387288de33f0c64f46af876a16ce3a78751183915ce5b5879a86130c2401a44d18a8614fc55d40e38e9a2eac5d880e317890ed65e1874d179903464a18ad2811f1c4404780d10ae60ce439283b50b76134490e8bc08ae7034404789bb0e220ed43a487bf0e32090c2dd80210ace13442eb8bc10066))) (q (q (ReplayFast.packedGroup 6 0x336488d8cf880ef1d8c3b288130ee21f246d38da300ee362210ec443099229942ee871f0e1e117c32b8035158e1a649f48709078e2dd40bd840306ca0e6410e81dd022f198428681170c3d05ee1c7817b275915ae2ee870f00421a5c383856b14ca16142c186210e520164206850112391a5e1a7871f0e1e1a645ba83f7081a4a9c3cd92c30d461a5a34ccb7d0c2a511a264c15509911a5e1a08f81263519ee1a2901e8cf32c049ce8b1a8c8f1194a14401780b2005a229cc35268d0e4e1c984528c8b04dc4c646439fd2051c5cd461f8a5603aa0fdc70d03f518464bc8e8312f235746ef45b3956e134456945ad922239c22cdc21325151476395851c8aff1c2c1154439868a10e22b9ca5d0d2d008601087488ab70b4c7b0402189c6008435745598c460b8a2a6cc491499151638f86870e6912ce1168ac883f717840fd41d7a03a075a22bc50708ad10fe656854e86f3000c1ba82d51c0d069e3a6832280b70e8402d4069864e10fa010c02700d20de41d08c4500d20364067824701ba00a400c808d004e12cc0d3802111620582259c069019e00b40148019004e185c0ad88bd1fce2f7c7f489fb08e62374259451d868a4ca2259cbe71201114e42e901903050d3e19385688687177c0aa89a328490ace5949216855b159c9e785e910060aca111c34304fa4ab4111426b80fa03aa034c02707421d24034826b088231ec2db89fb0cda16c41a784530e9a1d3c61082ad166d114e3a6855a869f15fc2cd857308aa493c438884d18be3a4a156c13f188d09ae3a483a118f61a2c4fd866d00d2115c01385b1055a1d342ac85f70cf21124229864704d61d3c5db8b87178e2ec459b856106661b0c3898c3e84d70e8463d85bb0bba009c34585590bee49444fd84570e3e10742b380e10e9e2f1c5d8869904d621dc5dc888125c90ab6013874900d20e8422b8c7b0d1616c44fd861f0afe15cc2fb82ad0ea22efc3228b3c855b009c3a4871f00d20e8422b8c7b0d1616c4336861713f6187c2bf85730a9a184424085bb032a494420e89ff0e16179c3a88b89055a08ac5b382430b66229c408822f0c2a37c45ce882f158d0ab659e82ad160a0984788426b89021c4c0ca83a118f619b42b380e1110621cc0a78035098e111c2ea93b703c209ac28486430a6a21e44168857096505b638f870b0e061c1c5c540698e92009c1d08c7b0cda1a2c4fd816d0b6e16c42f2834f00d21d3c28e89a510e221343a68b7880d315fc2cd84550ea22efc59e806926fd0d3e2a2857282db05b42d889fb004e16b4358874d069e16663a78b36869f17dc1d78bb1176e1c4c2b0859910e2226c1a789aa8b3315842cc46798e9a19ec9278871105a21a443a871309023ef437386788b33215c2cc46b18b5a1d241d08c7b02da16c430b89fb0cda009c21386b108a61d3432346b1a49e21c4416874d0c8e2cbc33dcb4f075e2ec2323cba3075e2d022d6c16d0e920e8463d868b004e15163a68558884f31ec2dd85670d161c7c20e80270aae4f3c32b846708be3e042138ac7073606dc14a85ac82db009c3a485b10c3e0e8463d868b0ae617dc4fd866d0d2215fc3a88989130a2cf40b6844908a618442ab8bbf0ac215f42cc834f10a621ac922416d89021c4c2fb924f10d221c44288875105a05b433c86431f7a0c0c28c86d10a8a3c62322c57d06662e2230fcb51075e2ed2308cba5075e2d122d9ca95075e2aca2d8c8d10b61155e2ab8d4902123f9a184c0e102aa053c4b383088b63290c3a88a6c8b372eb41d78b4c8aff2d641d78bc88ae72f3c1d78b5c8ab74ebc5d54559978a4cf45aa454d88a61b4c33d45298e9e30aa28ec74d08aa2eaa211c7250845143e5ee8c2318062fca283c341081a4842264c467186112ee19c91c5245912267c093ce88af1c942068a3688871c941a083ef081a2902090c10713a6469c09044398ade227a054c0a9002d109e532870f006a263422f84bb09924a546254423881a26a220ec02f068609f45fd440580a211ca1e0c0ab07ea178446c83c103fd100e30987050e06029c0f381f5026e30021f9d0c30f990f1e38786b50ace2cd42658883279e06dc4b383c70e8225fa1f8d15520750f060939156877b459c9f2802287731b5c39043b7866628aa1c2c34707090ece0e883f6875b0cc4827439f94aa296c2288a4c872330cc22b43858c26187a1b8c25906e100ae00e802a82af0d140ab437b8e06110a1b3c02711250d962b48b6e86c314ac379435d804e14a2015c02b07090d66106896a86af081c1c8433fa59625d219ec45313f50c6e65b84a11e450b9ea2e921c855b2f4c1568b0485c71c0c52f9424856b0b5448c42b195c628141ca428d826600d2132d4532331097617b841f0fc5094639e82ee835f1914329823c834f022c0678a3882af1c940ab419383261c220cac72501ca10545be419384ba29920bfd4590295056620a8b9682af10540bd839e82a74404847825082a3182c36b87d30c8e43ba0a6c6bd014613cc356814b8dba1b6c0754123820e07e2059d2ad13fd023e382887c80cf3b1c72381911981009e0138afd0e9100ce4ee87d2804f1c4404787490782019c01383f30bc2234c60980330676327420180b280671d2401383f3077a1d241e08027011e178403383f311a6304c00f80330e3a1c44115912f0bda255406a8fe90561) (ReplayFast.packedGroup 6 0x22242da88731c05140e0898ecb09db081c1048e8f14f23922190c1131d960c8410484eb8b4e3922190d1751e82147c08a8f3b05f2043c664805d0212360401c808302263b2c076877d10ce1dc43ee910d06423c22267c9db1c050ca67658cc90b6a065c82c8e0285df296411889ee85971c648ca874485531c2c2d042878e4a251a13dc27b062905f610c928a822f134408b81d10c8e16ea08bc70d0d761344a148469286e1c143238c39258a133c06582cd0c2e1cfc5e588c905de13e428186fb06520bb41658fe9022e138c2df4117804e057c121867505520f0c2dd817d01d6045c1918287033b0674410432b8656320a143cde31bea379462e8df7095e0a1a08bc74f02be090c905876b07ba1d344ef811715550bbe39f850305dd1346346874882ff05fc37044cf87ea07ea264c52917a1075e09d8607045e075a263c4e90a9d12ee346846c874728741d18a428913174c9e04457839a010408e808500c6147c17c87810efa1e943b881ad0132170426c84ce88a71c0c3828136888f16348ab444392660d7a213ca4b06f30de45d4441d803a5022201c087232d0fe6371854a879b0e8463d43c796fa287c40643bd881a1d121d3c4a50737316c03a432181fa0b543e4822d06410e4e25d915686eb080c0ff812727bd0d6e39e873920bd0cae5678bd9045e2f120cec19d045e2a945e4431b8dbe5092184c021074d05de0bb849f095a32aa16fc26123350b6e4ad8492856703540698416855b192c94a4285807639ea13ec49d0b39099601f80750dee03dc768420189d613b20caca0d0e9a281a0bdd3d314c105e6243879a82ef3bd42538ca882db4c3c87141578406166c100414d80360d6a0a4d21d099d048e185879a824337d4657818d1c71045e4df8611094a0aba07cc499092e035c65e40a385ea114a00bc01700ef11043a4401793f6005c03b80a30b7a071c392841d13f6005c211802106c605b49288c7b029a16ec32b841502aa053c4398035276e111c29580f900fe1ffc14d81170bde170418489ff05ca0484187831b18ea2d2c78691011d0e1f0c106811f2815048601083631e8a3ddc7c98da91eca01147264117806a131c2f740f993f61ca41b5829e81471c9401085bd014649440278057053e1ca4054c37715c101de392841d13f6005c211802106c616f42dd870b02da494463d814d082a104c03b81c70bbe5094054807f053649ec32180511fb607e410180d712763e0432493b707361e64563926902ee2b4449185c10dc203e4523831b18ea2d2c3348f0d22020dd43e1818b10623ba44568eea81f300841b18f451eee38547928da91eca011c72640a9802e16f40b685bb00ee50942ef814d08261054928870b0e4a10744fd842301524f940c180f9022e01540f381790e7d045e010854f18ee153c0108363053e4a2c446819907ea1924523832d19f63c947b280ed11ed03e62ef92f907ea0a7c19691b9024502a60a6816d0e161c9420e857f0ad20e040bb8ac70cf60a7c1cd86b5024246e47c081f880ef005c2de814d082a05b438585bb0e4a1074054807701c2175c08b805127ca19c432e40778b7a31ec054829b00fe090c00b814d082a05b42dd84230042230c0a4893901f21ce439e858905de01da0a6c725056101de010807f0a9e1c2c4fd84230e4a0d8c159841327ea42647f480eb006e14ac03b8f451eee36a47268f6481f303e42dd41498b7a05b42dd85dd01f3242432140a9802e108c12185bd24a205b438585bb0e4a10744fd802101f2164405485e9022e4f9436781bf030606640d483bd1271045e1a78381006a2b1c33d8489073503e62ee85890a9e1ca2054c5bd002e05b438585bb0e4a107421185910152015407c9457053d03e602a8725069e141401a894d02ae19ec1fb82df029902a62dd80170b7a05b42c884231186090c92889fb004224e4054854f27ca270c32e88ff159e0cbc2fb80f92196066207cc9f30afa27c2054c4230e4a05b4385841d069e0e0456380351776055c33d86b516ea0fdc08b82db06562d9c0a5852b0d59028e193815b158e2e3203bc4d116922af200bc285050200842de870b0e3e01dc22b89fb24a231ec2dd8295051e005c2a7872927ca195c2c48583219603e4987824307ea2c3c1b4819514dd005e01082850b7a31ec14a85bb24a227ec38f870b050209f42bf834f002e05242c287290d3243ac2ab8660802f008414285bd0afe090c2dd84d918f60a543368457059a1c7c385828104fa005c22484670b062b1c34c87090bea02a42f485e7055a109c9e780eb07f227340d280a3055605ec47f861b10d21ff41e6821d945a1d44517417b994a09946b440a9918602a200bc5dd002d02a62338583006a2b1c0bd8136802f02a400b40778b7a31ec2dd8285050209f40108295051e1a3c4fd925100ee153c39493e50cae30f486580f9261e090c0e3844305863fb42f48a6f043a063c525831b863614f429f8b1e86372414586421d8a9e291c67d8f771b52123c3ad40f98042153c61e8363138606645238cfb1eee3c94730811b041203e203bd25113f61c7c387802109b217742b581c70992110c53282c3043a1edc3948c63029e43ac6008035072642045be8c93071603f490e86610baa1d0c0f08cff05f20c6c03b83c7121606442508e5c86370c6c790407785f201dc64a83c7989e)) (q (ReplayFast.packedGroup 6 0x1b41f98ecb22ea3d0419481071e76044c7a28517099e0174566876306ad15067a180891599140e080800d09bf04bc50244cf87e6003408087050e02034c61b885d0b690fce00681010e0a1c040698c37021633241f98f3f099e2174724818d1c0616342dd44cf87e63cfc06780d701aa2a4c79d80d314de36040858cc902020ab40898f450fa21d8c85484df09b213747a1843709124e047478691099e228c0e68e030252015c01a82591e12497c79b44df855a133c47943f381a6035406b8a6f1b02042c66480cf15263cec1f984cf85aa3c221f9c1131e8a13841f942798b8209e21fec1010e0a1c0438380d5186e0b3416883fc84f322ec7a1400d84f200340b8c5a51e8100360068f3f0206360402281131e8a13842c987db103e20c43b8817084f3164c0068f3f02263d1466485a51e8200fc13c400d82263d14006851722ea3d021fec99f1e6d0d5e6648321855a436a006c5930202044c7a280d3064216942d38f411c920ce40068cc91c8a3ff43bf926d1d1d003619c8f41055a03b4086810b1e763b2c104800d06770be41ab433982020ce408584cf1d950ce608080d301aa33240c68e030252015c2c6816106760ce420b43219e7a033c06b80d506423b2c5498f3b05ee0ff46c0810b199200e404182ad01da169c724821121d10c8679e859302020ab4076820b064233240868f3b05ee16942d38f411c920034267c18b1c06115e0138129088d0c8608983211e890ff60898f450206041466483939d960c862d285571e8105d60ba8e0282e3040c6c0810b1d96276c70180ed01a6026419081c7039617041fe8e8e820305c47a084cf1b0204041c98f3f02263d140868f3b055a115c7a486eb13b1115e03181131e8a145c270850302163b2c0868f3b01062b343b78372872704040858ecb021a3cec2678d810106044c7a281711e82145c03180ed01ae014426f84d909ba3d0c21b93fb091211bc2e08e8f0b1a081c70187c708ae1e947a4878107262cfa26fc101021a3cec2678d8102263d140b88f41055a3c246c28779108a031426f8f488203133c6c081711e82332408081131e8a145c15680ed0a821f322bec5930fb51506779876c8203133c6648d81055a15a426781131e8a033c06b80d502e23d041948ecb15263cec15688430202147e2a089d8820313642678d8102263d1426e8f4312ca0ab461b81011e922b0c4e843299b0233240898f450a2e0ab4076822706520a9c3d988430a3e3cfc2be8549063e136426e859b9d1e4ff47a1457d822617c47a2432181da034c4ed809910120c8228fc51709c2370a267c2ad020604146648ecb054e436c3b184cf0a3d155e2c985a70a26392228fc2ad13b1133e0b881051d96041c79d81131e8a3d0428b8063055a1bac7a4850307f3107c4b18acc872f041476581071e76040c66481131e8a3d0428b8063055a03b406b80d5007e26c403a86330ec61db484f8813108a0e5c3758f490e861b8479e869104162d0c3fd8f370d4a3d0a1cbc1131e8a20743ed8593020a3b2c0838f3b0a2e018c15680ed11aa3d0c1878e8f010a081c56680c7818e3cf41abc7431e910a9e765851f199105c606b8c370afa05c46c08103020e0a9a0b8cc3701ae15f47a391751e7e169415681131e8a03b4270859b1e7604440868ecb1992133c1ab8f4902e21d0437a43578a320fe20b8cf3f02263d14270809301a630dc32986590b3a14244848c7b0e8617042e88a91072e3a3c5fc93ef16e60d5c0b88e48899f3b2c4218841213e1dc42ab84ce8b3b173c484459b82263d1461b80d70afa3d1c15686ed13b115f62d28c6924a10fce15683f3111d0e4e26c84e112a210dc79f432980da089c15681131e8a034c843909f0fa216d40cb83291c06049443985930fb63cfc02b858d072515ae2e093088ad3427c3e6455780da0ab406987d10b6a16ac439452980be3922190ce0302ea3d0a156c1131e8a0c841568f47095245d479f42ad864214a42d282ac8a533d240898f450a320c8407680d701a645d4a2285a51e7e3d0c24984ab0112136c018801f19923fac086810320e63b2c79d8d811c920dcc17c805f041241aa190c1131e8a03b463b8f41021a040c08580630a2e127479d8d811d963cfc04183210ee2137c7a482f909da1df226fc10d1e76018c0898f450a2e042c76581031b02020c19085290edd0c86028837309b213747a18437064211bc2c68e0286e73614784432186e63c22089c109021e360466484df022646620bac1c703963a3c093860082270c847a4810f02263b2c08a855702ea169415682a68aaf082c28141759e821da43da87630f1a137c1908f49021e332402e81131d9604246c081151e7603b42ab851b1e8615a42c985a71c921dfc0ba8e8f023231043a181c722123cf22b4c743061e3cf4747841f2359155e3b180830a532b34281c7431e79137e0878cc902263b2c06985b5032e380c2d388728643043c66481091b0200e40898ecb01da0c8428192e109be01d428fc5b5032e169c5fe8e028a07043c66481091b02140c26f91988a07043c08980d701a6460c2da44df822a04246c081131d960c8479f87650ee23cec78483731b0a1f2470184df038e072c7a18e8f024e3102190d1751e82147c08a8f3b05f2043c664805d0212360401c808302263b2c07680d30642140c721909f221a) (q (ReplayFast.packedGroup 6 0x5720c4c00d048d02fe27780bf1b021dcc3ba87910f6a07040c48e8e838303c40038e03039e004c103916b063d06260038e03043e174c33085930b4e4ec472441758a4200342a940bf800e380c26c84ef13b63602002c0071c06004c00680bf083e09746c0823b059a00142a087b082c314ac9e0930b09b2360407a854882bb3cdc3af8f3a823f0834009878d0f3e219c832928305e20ffc1b183c5082e3cf2062c00d028d025e3e880ef234500e607f801300721f443b287690ee21ed404c9297063e13642cd4007800e3b2c00691ca800f003482380970026001c4bd89ea800f00348238cc9000e3cfc00981c7021a3d140628c731b01031606281c7001a014c0fa81e103ee3a3c042820713b23fa407f8013001a30dc664805d007e1bdc85087630ed21ed411b853b10ce0bc418e91cf1e7504360068fe6812f001c79f800d018a4b847ee8f44800f025c2dd800d028e001c009854f148e3d12003c161012e33240038f4509f6015c31d9156800f0e4c009811f1e82164c7228ffd01f6129428b816100ae025c003815d104e07ac3b687d11b01001e26c811f1e82015c04b8013001a24942428f43000e48f403a8d810eca04343b88e8f01321dfc0e382491c9105860b08097029a16fc0068c370e3a411c0ba8b1482c3025c2dd411f80ae025c61b9141023e3014094876b0c063d7458a871b0b71047e04b8057086a11bc8a085e125aa047c0069047012e015c8a0816102eb188c152416180ae450421a846f0d7230dc58a862b0c9e16a424b411f812e015c21a8c1302c104360ec8244818f142489387c0812f025c7a2858d1e7e27ec062c00d0956411c66440978a9e13642ba80130ffe16346648f3f007e025c0628f4125c218fc40d876d0fa2474c6c040c58a46448204bcf3f0ffe33240068ecb012e3f74970409781ee00fc00980750ec61d943c688170c7e11647a0842b0022148c24985930b562264724401380263d1404b91371d95004e00980971d96003411f809704323b2a009c013012e3b2c00681eb1c060314664818d1c92085412340c580fe004e04b8ecb0432004c04b928b1d95012e09284468027004c79f80971d9644d414f402381ea232c04c40139b0203d400684e10026127425584a91e8233247a38fe905363c2400f8f3b05aa361445b87771e921f9417c8c4c802736042708045089214d4009804b004603140488f430a1210bc22c80270aea00a400c892902c204fc70140c59992138402280f5012e3b2c06382771cae1db44228dbe8047004c6648d811036008a025c01319923cec6c0856909c21dcc1b940139b02043400f804f1e12380c0628f470c321384022811f0f762064025801308b9047e04b8ecb0ee6347c089c1c7039a090474740c589c2011414d8f3b1b0a1dcc3bc9087103221140628f49116e3d0431f836d0fb504360068fe8818f146456d8f488027004c09f8268812f003404b8cc9018e39240c590471c050406270858e818f025c664800d22fe432a04bc06d044e0a9a011c76d0f99003608082ad02263d1400683f31d9605d40118f3f021a33242678265007e1d8c3b2879f0ee2062474780971a3e428408f8d80812f003448480c71b020fcc76581891d1e07247018053020204a40118f3f021a133c1cb82ad0226332413287631026025c7a280cf0b8222ec7a1843d1596056a0c4c0231e7e0ab408983f3021a133c66482650ec6204c04b81011e8a034c09981c1188209e2063c0231e7e0ab408983f3021a133c66482650ec6204c04b8ecb02023d1406981cb018e3a3c7a181330382170445d410d812e0fcc765810101a6040c6c0810d0396073c7478e031006013c4c3410d80463cfc0898f4502063604270810d1e760ab468f8779108a03147a4874302263d140818d8100463cfc68f87750f6a043479d8097020200341f98ecb02ea1c1438080ed01a630dc79e841f154e08d442e82b11c9205bc54c409780463cfc1f98ecb055a044c7a281c7012e062408681031e763604a1884e11a3e40dc3bc8845018a3d243a18f3d083e2e620c4c0971d1e071c0118f3f020200341f98ecb02ea0ab40898f451992133c132803f18e61d8c8508d810f3e047e0838f3b083e242479e85c1031206b408f8e48812f071c0118f3f020200341f98ecb02ea1c143808707055a044c7a280ed01aa30dc04b8cc9099e01741328c73213e36040838397013e028479d899f25f63cdc7a18515106d025e0e380231e7e040400683f31d9605d43828701055a044c7a280ed01a630dc08681031e76360402284e11a3e0ff43ba87770ef21ed43f28845018a3d243a18f3d083e0bdc11c83250a762174294908a8047040400683f31d9605d415681131e8a03b40118cc9021a040c0288f3b1b02020c8ba8f4100c6145c190832908ae380c0fc804107fa025c3b783f910ce0cec79e432987e63b2c0118cc900a2040c6c08321021a003408082ad06520624724833913d50ca679d8ecb15463cf2190c10101a6071c0e581cf1d1e380c400858d1cd105d610582091e7a062472440c7839e05d2011c3f31d96140c724820900da133c02e810102263d1407691751e82145c19481071e760c8484f88371e6e09640638089010a3d0c74781330045031e03683f31d9645d47a08329020e3cec02e85031c9208240898f450a2e133c190909f018e) (ReplayFast.packedGroup 6 0xf220b0c7331c29057649a8b868297052c55c8ad6829719cc33b8ad88287130c546412d9dfe3be42508cb0823f052c50d4113a7c64baa035c06b14250436655818b190103fe2fd85730c8103ee7c18f871c1a0a1467840ef8e1a1942068c027164d0336210846507620b8a064c13d02762c8a062c07f208e07e2049c1ff080e042404940bf879a009c18440b1874628a2056cfc3062e0a24017825704aa06fc1f0873713a101e607880f31dc901d6029812703c2056a035c74f1439013619b87f51f8901262c6802709361a342df40139eb23eec31e8fb2801b3d6c31c8fb4800b00140868f44800b003479f80051992004625589fa801b45d4024400783a20ada002c06b000a3b2c02680071c06004c006913500fe36045a38509004e004450a81c7039a05047478a510426268423d864280d744e4024c0051d96012410a800503123b2a024c0051d9600340249123038e01fc0028ecb02863602024ce491e8201347a180071c06004c664803b009201d4035892480eb043463b40498092332405680051d96164c03a913718ed01d60028ecb0432001c701803b009a3d0c7a084310a36004c03c8f4501f601d43b1876d103a204c42293f3101212fc058854a80f33d040028ecb009a3d0c0098fef0a9e170427e88091b0220cc84f87d08093001c7018cc9007602b4724804d1e863d0428d80051d96004c79f92e10092164c05f8f451fde17044048833213e01e205fc0051d9608640268f430a36004c37b80fb0ec61db44d88813108a1fec45d88d501631b0c2e093951e910126024918700d7208c4138ffd0eda01ac60340ad9c9202b47a284d90a9d02b626c804d1e86001476584dd09b6360479f80550f06076c0e38e8f015a03ec89a8cc8815b14d40038e03009a3d0c7a0851b00c6001476580890026086489a8cc918ee00ec03a811f0ec5024e2808275247d00160268f430112024c7a080630a3627ec0868f45015a31dc24e84a31b0213b479f8f4705363cec78480051e7a247c7a484290199001607f804d1e8602240028543115e2b343ee40ad800e380c0e780108127494c62285a50b7901360268d8101263b2c0038e03039e004405f8174809b0134a228f40809b024c765804d09de3d1426c80071c06031479f8013015a3a3c0428207039202c4064852b0122003417880eb044a3cf418282fd05ee3d2479d86a505ba034416240c9800e380c0498ecb015a3a3c0e48207010a14ac02684ef1e8a13d426c80c51e7e0244009800d13aa07f41f780b105e203ac1128f3d060a0bf47a486a51fa102c624e851700c603fc41f874d20b502b602684f709ea30dc5af852b001a024410f80eb0ba63104461801b015a103c0dd404d8a5605d47a280931d96031479f80071c0601342c985a50b4e3d047248517093a461c7ff93b0809b04b40648cc901620b3447781c7009a05d47a2851700c6024c76580ff000e380c1878e8f06fe021408e82070bb617bc26982251e7a395479b86a525423d2479d83050dd6254a064c1751e8a145c0628f3f085a018c06480931d9603fc0038e03009212dc00986f713621d8c40e879f0fb61c4c1878e8f010a047410381c9114a06b489987531f82158419985ff204d03260628f3f093a04b2049c00d01263604064852109de1542064cf4501de032409641018b82135a064c013018a3cfc0648cc90dee1db44228763103a427c07d805d01de024c6c0800d0812044c72489cf020208540c3801b1d1e02140ae820f1e7a104c0cd415d8a2e031479f8091001a422417880eb0a5a3d2420186c905f23cdc13e8f3b09b24a82089c51701de004c0628f3f0192332437b909f01f60174006830f03363a3c1788085041a4222077c0c51e7e004c07787630dee032466440ef8b26031479f881d0fb605c2064c09300fe3602049c0071c06024c0648113002103262909120812705740498cc901de16946648593018a3cfc0038e0300263d04970839b0ec620743c691870192301c275415d800e380c2418e8f039a050e89b8010825b3fd47a040c5800e380c0628d810382072c00881cf039a3b2c2418e8e820304b44e740c580aa003427980af255e10dc23780b90ecd025e1fa8b0e808304740e49369226500e6077933880233d1407a80071c06010400980c5199200447a19277252d00460628cc900223d140038e030082004c0e08ff518ee025c01c8ecb0a3e001c00980f5012607047fa8f41074e1db44228517086e02440b0830f02b900e67a280110be200e2062c0c50021008e29e851e80233d1404980131e7e004424e8f410b4a3fd42848a5280233d1479f8d1f0ee61e248438013000e380c02080110aea15dc080814300463d040f5c5a50b75008e68f87731032421c3b784e10106018c011842d0fb6102422d87530e26097c3378335212104060038e03023604747248e8f13823e042be8f408023347c3b9878901ea01040808011028905762e0815d1d1d008e28b84e1093a008a0e0d44503823d140e5c4e902e907060e080c51991070607a81c11e82001c7018041086e164c00980750eda211427580131c8a3ff428b8091000e380c00685130efe3f347658e8f1e7a066c2448a6b061613647a4910b1e75070629a800d028e31da0aec0071c06073408e87630eca1e7c3b881ad000e380c0e6800d041e3cf42958a9f14fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac060c751120d02ae04080ab010a009c0df80b7055a0f2c0108948816f009c0df813b11c902ae3a88080814f009c4954081800202144bb88fd004e248434d88050f5e07244674001800201ee4c7874f13c10006013800107de1c2c03d85df05c101ee03d80a7004e020403d8751037e26e41539020814f1d4447240a1827e4082040c02700021c2c040407b80021c2c03d8973004e020616b89ca80f70004013892105ae05ac4b682a7119d000605b80ab0a56000438c870b010a021c060807b0f363a6c05080a70101028604380851d36086c34e86a103e6274c0a48e748103009c1738085010e086c04080c30bd21b2c9c081f3014239d4075830d02933a5c20f828881874e1ca2e8ff2814f00841df8e9880f702dc00080ab0182086c2958719004e1c2c0408225014e01ec2f29307214e3fcc0508b9728b901ee0428087016e000405580c10436029c03d8ea10e863a94112852b0e32009c38580810bde176c0618445014213dc07581f3061639d474b86eb0be22712061c37b0e1602140438709018600841be8e988187021c0428ea528ba121c746879713024f6c31e8e9c814f02ac00080b701821d0c04380851d4a1c6401380a701860b5c35540c3810a021c305861313024f6c74e863d0c6a3a3475183150526008474c40a78182086c29580270e1602042f282d70d56331430985e1225e029c60081f50b4e114a060c52b0e321c2c04280830faa257c35386a50f3608949fa8a8f12ca173c05085ef1a9e35842d7866b1336356205bc0ab0e32000438580b712be1a943cd838927e902de05581e90a561c6438581c7016e030c0608083010e174c187821f122e0714183926907e205242c991771a86049c34885e1225e1a8400181dd1b2e35949d8818b0f2a1e4443187b30da21d3427340ab804e000438580ab03ca0a140008719004e021404480871d3e257c188825b05ae22d212dc089010a021c74f8001050a404c12d82590faa3a5438c895f01561c2c34f8b3303e6274c7408ea90512109475689810e321c2c042808908861ccc75a86391d750a264c4874d12ed0a1600080ab0e32009c38580850112021c3cd82851d3e3ac44af83130d3e1f640f989d31d123a04754841f121a2484130897d0d1a43b2142c001015607a6013870b03cb079c0f482e081571c6438580890106021c6c883d912be02ac3cd89170d3e1f644bf40ab810602240438d9107b20b74926400183ca0a1400080850106021c055821f044a0f646a890c10f3502ae142871903ca000438580850106021c2bf80ab0a564c1c9e085ef006248740c48307004235446a990c106fa1e6a055c7190e160f6493489170e1202ac2f785b7004e0ac2055c0830112021c6c880e90a6614bc32d8db91b6226048ed86351b0e36dc7e1829301550796154828500021c2c0f287190a564c1c0a482bd05120f6c10d428981020bac15e8b85043614b414441e58002020c0f28003050a02240438d9107b20f7415e81b307b20fd438580850112020c0438027275a1e6c36082d70e7e077c6b882a511c2235c34a88ea854b0224041818b0b4e352a0f2c28500021c2c0448083010e0a946c883d907be0f7415e82b90366079438c93ad18522df20f2c2a500020f640f280890106021c6c882bb07ea1c2c04088cd05c30b5c39f42dd877e02aa152c285000214ac04084d305d60af410d828983662d9a142c3f5054902ae0108da680030fd43858027050a0004013828901560fd438580850112021c15885df28922c3c17093071d3d0ac60428089056226e40ae9021037e481442f869a85630b7415882ef8ea225ca158c08501120ac490242dd8ea225b2158c2b10ea22482158c861100e1a6c005c75112ad0006144809f014a02ac1fa82cd0e1602dc0058001018202040428089010e0b8c17793071d3e0b741588e891d52185c13387bb22290ac6040870b05120bbc15886ae85df027c1fa85e913960b842f383e5081e03aa158c08107ea029404f82e301561c2c0428089010e4c1c74f82e1289207cc15842e3a44e0af41a483e50822047a158c0850112021c9838e9f1d020b74754842912d225cc4b689f513050a260f483f50e160a2439f42ada4521a6a153c13f24410a9638593430513009c16b428585ae4d0a13ec0191141034613e80d1074a0ea47b7427d81a20e940df40d181a20ebc0108235039d03460108b210e9e034213cc06b2162087211cc239037d09de17083e48243244c0904189804e062207dc0fb1f1103f607b80fd19e509d61de80b284d31ce42c84265806a458c0ad425d9eea3e3420f8ee884af179460a42559fea3f5c284424981aa4332123c33f16c9032650880c9153604fc54542458e9a306a120c4fb0a9d0846180821106de1f1417f406980d2124a11fca7f112108ee337867313b108e6858815c846f1d446074123861a048a11ac74d16d9084e3a78c1e841f083c4f28a010462281a107cba1155a29ea032c2ef1469016e02d8064841b0fd439c929083ef0bcc127928883c3009c1e141db877e009c2db80168377180c0dd4177866226da096c177025900260048b62839f00849ba402b805e00aa004c6d90011073639d89948397197c1b341c982764c520e0c18d1ce106fe2cc8b5883771c6c3438be10c59066e1df8544831351745224175907a51520b8d2c125ba) (ReplayFast.packedGroup 6 0x23e301871b039a30b2012cc550e92009422082930a4a023a149c4570e91023e3a48313089e160c2ef8025002a1164382860f0fd21b7c2db837d09fa023c0c38365117206da0d8ca0d07ca2822047c7e903620a4c04744598e920c4c22785830cda009438d80150cce0b4c22c409d813a08c4044445988b61164158445b88be153a22cc5df006a04cc176913706fa13f40fc43138e9216dc2c485830a4a43ac26388b90626029a22bc5b7117d0c4e87584310cda1d24012871b21d626842a7845f04821e8c22780151fce094c06a8009129a0c4c22ac1bd05c10c4e013831305ca0fda228c8ff07ca0672227c4670a9d11164df8231055d09163818565102900961228c5500490916122836321d6005433687190156160c7ed844387520a8a21ecbcf04762f32122c245097a31545c0823b048a2e0c00a854f08ca076a122c27507ca153c232824485bf0d7c96582de82eb05d411d8b76886f096c7cf4433843222e2218c525117110be25889fa884b12d44fd442188fa27ea20dc47f13f5106624e89fa881f128c4fd44098a7227ea203c54713f501c603889fa80df01bc4fd4403895e27ea1ffc44f13f50ff625489fa87f3127c4fd43f38a8627ea1f8c48113f50f9633e89fa87c317042f143df8b8213520e1c5c103850f762e0903a814f175405343d98996029a1e6c4cd014d0e462f480a685a3179c05341bd837a029a0dcc1b9014d0a0e2b880a68503175c05340938e76024a058c021016109ee141827a815b087c05640938e72024a0e6c01b039902c606880b084f70a0413d42cf8c2e0e42044c2d10112363c1678d9c811302242ad43cb8e663ba2096c12d13f50f263a884c2878f411c2c885ba8763009c1d843c38ea20d320b8c6d511fe05c410743bd88ea0c5415143b185f211ca1d7ca810ea229ea1d4c2d306290e9e38c802705ce4e0219cc339236105c613090af0fda1f9c44287fd066605c2168cf111af60b4478d41b7836e029a1d2ca9109910e8e548850e87372a4455f439795222b72111c22306520d0460043938ace029a1c4c3410561038607080a686370c6c158437f88a227ea1bec02f0b950dee2f280a686e70904156436d9f123cd416a8dba86d3114c59243678a620b6a1afc26106a9052e0a589fa86bb3e2c7bd84251ddd0d5e38c802724a2110416d42518e7209420bbc9f10ac20d5a064ca1906460324219817712310d5e4f389f113ee27e41988717289d0d365da874d176107563de81d485cf1ef4173433f8f7a130219dc7bd17ad0ce63de862e83131ef40c441138f7a044a04bc7bd012d08063de8200866f1ef432242db8f7a0b6a111c7bd04450cd63de8b0e81671ef405941518f7a05420d7c7bd035d0ca63de898c83271ef40c943258f7a4872190c7bd06bd0c7e3de8368839b1ef40e6431d8f7a25fa18bc7bd133d072e3de81ca86271ef4617430f8f7a24f2186c7bd0cfd0c2e3de848a86131ef41ae43078f7a2fc2182c7bd19dd0bf63de8aea85f31ef49f142f78f7a4ffa0f9c7bd03e50bc63de918085df1ef48df42ed8f7a2c52175c7bd25550b8e3de939085c31ef455842dd8f7a4c0a16cc7bd22ed0b5e3de88e285a71ef481c42c18f7a4ab215ec7bd21e90aee3de8ffa85631ef438442ad8f7a1cfa154c7bd0b410a9e01380d0854b1ef490c4293842a07e2144c52300d10a1e2ec80a684571ef411541e98ee207a2142c46308d62b1a13ac67713f509be29f89fa84bb408475b81be84b712944fd4231894e27ea116c4ad13f5088625089fa843711544fd41e989b2276a0f2c2f50185075e78f8297198107061f68855078d047e14e862a814b0d1c160409f857a0fbc35b82ed07de022c04f80a505c606d40d9811e810f3c34043890f1b31004e0e08d1c801b003400941d5804e2ffa0e9d2432041072665d825d0832106c770400d801a18dc31a8f54838b28fc3a88a6883570efc00b417597661d3c6084167922e07e20aec2910375052681081bf02ba04fc11040c3818624c2000c001221903f6000826e81d700040b340c380021d5a060c0010ea502de4ce815c815706ac57040a7814e1d3c5df874d176d029e5df8751182d022616882d51e21021e786848f05a63c5a01fc03f23c902163939330810708cc810407981fa01e46ba40819446272203dc73b0a0a50c41018127088d0006000874b0511002e0af870f2801000600588cf004e0344000890d1242021c04180ab02760b644be807b01021eb43f5860709c62502040c00b119e009c4908083015604ec04281d480171d3c3a889c480030004040800b016e01ec05385b7010a020c044897712e2158442c822f119d022603d80a70b6e021404480830ea226cc2b081d3045a2392053c02700160004042808901060304497892111ea06fc053855d0462074a060c0270016000404280890156090c0af80c1135a40844b688db241208c409d87ab1b9e40a42e440c1a2f202de17789b88103030447e400b8016009c49b400b810602ac005808103ae233c3a88081801602ac042808312ee02043f787af016e0752040c0b71e5d002e040807b0e16000438c800b02ba25241f6932f265a10341a08507037a17440ba82b904ea1794143865516f9002e040800b069a0b5c03d870b07da486406187511281030e2e6932e8157000448380010ea223f2040c0010102)) (q (ReplayFast.packedGroup 6 0x9c7cb806308f601141c2807f212a049414d8da9052a3bb47308f251eee001410482f518a6106c2149044808b111c03786568053009c068804519f600a40c7804900963fd416384470cae0d7c037c7490e62188c176404b8092009c06880c31dda00a4022818f03de16ec121930f0b0a076421980a680931d2430493890e92009c06880c31dda0114014818f0c1201240f6930f227a07bc156804b26b6189c244404b8e92182401380d101863bb498780450052063c89e8657251a0e12014c749004e03440618eed042a00a4808930f14de36a49458f770c1201240e3871d008a33ec03780710b4616ac163804b1c2a0284075846d09b20aa4115809905ee1ddc7b287e50ea2203a075c749004e034402280290b5633ec346835e80531d2401380d101863bb410a804519f6060c5ad8029006204c41a2871f056216ec121930f09260d7c2ac81da8187009c068804519f6065c5c990cf1c29012601380d1008a33ec121815f1dda065c70a40458e92009c0688ac5033609fc70a804f231a3ddc03f8da9208e03b40248e610b7616347c9804508f61a2c14a80f9000a3c947cb824d18a60bd461a842d083603ac13840498e9218249c4802701a22b140cd827f1c2a013c8c68f7700fe36a482380ed01ae18249ef81290ade046489e8e6100be0a5402482bb000a3c947c98f97049a314c17a8043085a106c07580c283371d2401380d1158a3bb40928e150336182438e80a100fe08bc1198da90e6a0a5414d84850009066e2dd87491f02009c09280d1158a3bb41dd807f27ba076c0fc868d0336067419582751f3d049609293df0c1221cc069904684430db42d642038e9204b4336873307962bec1108ee682af0fd4101815720220c7a150c2a109c9123e810821b2042123c0df444b8e9249441f883cb1dfd0c8e191844a89570be4202435186a22a1a254c4191c25129e70a9253090d12964a182af07f2128e4598de089434c9c3a4449f85a2117a24ec21b16c1123e050920c891714bc45c4489892a0e1223ac7490dfa1cd2015c4750055121e630825b1c25121679290e51eed028605081be89071d3412e408f811e1d22240cc43032e037a23fcc450e9111f658d8ae515da2a0c0cf8b1286a32b6454a8351154102fe3a68a25017e091a11dc47d14e608ec53a447d87ca153223dcc7b0e9111962328a0288df008c1378b1e88cb2ba456f8b0b1612067c53e40a981521d22231cf2d1e6a1064798445f9cde153a144c60905111176154854e88b73e547d084191f3511660dc80a686bf0d7c7cc84031f2d115e101807b16ad113e1f683ef041d112e0138243033a057c6f54441850e029a041ce6d04b639c2032c91b0106019216fc2df25f910de1cd9151117110be3458748812323bc1ad408d811a02421e6c281079910061ec850c879b36f405343a59586029a1d1c3f104ea10ba1cfc3f11f650e6e9b688b8872f096c62c8e12870b0d0c163435f86be08c42078cfa86bf10dc67e4343802233d412d8f8e802310640088cf683c30784708431d8e0a1c0433185310f4d0c4e9c080a685bf0f9c9fc40139ce2195c7128013031644d4782426984d218c2167cc6b1c4a08c470f42c79f2633ec1108f96812302440534283827e0b7a052c3ef03720e4c1a185df07de06e414180a5171e4dba15fc7030e0a275c05342a787de0afc341428385060f3405342a187de202c2ef81b90726029c0528343079a2b52149c08b08010a36130861d06bd04be30186890c5103d69c98185025e0ac2079c0f501e63832142c2cf073d078663082211c25075e0eb8f3504b63cc20e5c1cb1dfa3c141188cae8397072c12d840f1961072e65584031dfd0436201840f0219070e5278ab481bf389470786eb1c5100360a380d718720a4406a8fdb08ca1cbc7ef86e101be0e941d1800c81bf0efc16540818386037c04041c3828e042c06983bb00fe118c23585df01be070c0fc82030ac61cec15890b90519070e1dd846308d6161c18782d30541064e2c6820281bf0eec2358291286e051c06a8c39058e064c14281e1028e035461c80d30b6e06ec4aa4081804e020406f8c7b08d6002c0a380d726ca042c069807f1fb6119405f81c317a902060a380d701be4d9408580d300fe3f6c232846b004e1a3414e862301022f5400582a70396070e14981c312720e6c1cb84b904de3e720e5c3bb08c611ac56081ca81bf051c06b83bb08d6118c01386050d66047c06f82950d1a0204153800506262b041c28a6505610c4e04082a708d6181400581470216034c8c6807f1fb6119414981c312720e6c1cb826f1e4a36a47bb874f21c90a4e04082a7028e042c06983bb00fe3f6c232839305620a14401893907360e5c262826f1c2a09fe730818b1dd9037e359860508ca118c2358027286e42e453282b115820c7406f828107ee0ab20c6ce1f1a2a39ac01d811b031a05143c587691112112c77e8f8320223f920e6d20b16fa039445c41cb8b060ac2047c08f0b06180c38d846508c611ac06592e30b6e0ac4065871b0cda2f8400a8ac10faa09fc01a81330c060bb49ad8291051645c41218445013a0eba047c0cb0b06180c38d82b1011e118c23580150cda2b042ef871b08c616dc616849317c21cec987931f0395023e2ef871b08ca118c23580150cda1f5c01a858d011e04cc9c2873b1859) (q (ReplayFast.packedGroup 6 0x7a41c240b1886e085201dc4c50075008e1f980231749015e1c29137040500ee25080b10076015c02fc74f0c12073202bc0b100ae02ec02f874f0ea2034205dc5bb0052153c154819080af149c23f85bb00ae2b1410c928b039d015e2dd80b1033e0794014805f028a009c23d852708fe015c14d84ab031223ec0e480bb0566411a05dc47b052a001403f829b005207241598fe901760c64188801b01ca116c04382e507ba18f40fc820f1dd102ee20b80bb032107260e4841904590626293801f03123fa42f681ef81aa255202bc5bb03ca00a402f81450a4e11fc013821302f20ce41a18057033207bc03542138a4e048c13d829e83df00a4293802702f20ce41a1848707d605341d883150032015414f85ed07ba17ac0fc8b67019107960a2852708fe43ac5ed8525086e0dac0e7c59f07520a7a0c8c74f046d05161bd85ba81a3009c0df8b7f183a0cc42478a6c80bf009c0f4403b8076017c058802700d61d440e7403b80be164c23d866d0a4e067c23f822f0076112c8088243226e086498782a914de01164aa84370d6a07ba01dc5930b76017c11784d90aea02c40cf83f108fe494472e8227008a384c08d88df1b4a01fc67b803b11121d948288145038e085a022c5930b76017c117847f24a2067c1f8847b0a4e02c401380450b0a309c1d480d1070a02a414f40d18b0a009c23d80450bba149c14d807f0ffe190c02781c900de0354069841716ea0aa419f405f88fe164c928819f07e211ec33680b1004e03442dd8e5d00be05a40b782130896062c11981911c2606fc5bf8b7b19ee01142e1829505363e3c131825f000a3dd41ff81e48427009c0688ac5226e33dc01483850b1a0e5a0cfc0b108fe1d4410940b188fe067c1a6825501c6182435780271f56246c10d85f708f619b401380d1027e0a0c24e8383160a02c41158ba4833f067c0714255978a1d345e7423587464e9c4d242158a9e0a1c35a83d9093d067e0cf81e3846a2da20cfc02701a2164c23f816f0a4e16ec9288e5d07e22f1459c8215033e00a4557854f21d6092489b845d0bbe05e44aa8437070e2dd41ec83930332078c0534115822a0cb211bc0270c1202c60588322845f153c5238028845b0d747b9841f1dcd08565e783f3178907ce23793c9161504d609a81330561028606080a1266105260138021029107be143840083db16cc01183f3157907a606880b100d60fcc0e741a7834e09720edc3f304b900ae268802a83b315541b58bea839b08dc1a641638a5e1c1c2cf830a80af015c0a68163038b11b415483b0838700a404c8f3483770e9c3a441ab839a1d220cdc3570e91048e0918748832f06ac3a440ab81561d220c7c1bb0e9105e6165874882c305e43a4415d89c61d22098c8350e9104a645e8748824b142c3a4411da4161d2208cd0630e9103de849874881e71e6c3a440eb877e1d22061c71f0e91030638d874881431a1c3a440998e661d22039cf591e0a39c42268fa8807b00a401e8e0d0132389403982911c0a37fc17a824d00fe000c07982d5007e401c3bd944d1c4e387c31982752482456437488ec80e701cc05080998e9200a41d0816080e71d2401480730e663892039c0730182026470f40c18cda11e4167807380520a447028dff049a00f470682f5053a389403f800301e60b548038e27007e51343bd8633252a387a01fc04305aa1f0c85187b90fc2099c1f28a84807b00a414c829701421d2401483bf135e00a41458e051bfe0a64712803d0ec641847e98e27049a372c17f8864807b1d240618029052e31ac6ff803d053238941df803f00e603041678e1d0c1247ec073930f030e0482061c029052e31ac07680f7239637d2060c029051638146ff824d052e31ac01e82991c4a00fc03982cf0b7638742d58593086a372c0908111261e40448e8895d092a385c6ef863306021e4a050c5a5059d0266635822d22ea387204ac15d0e9101c63a4828b037501be39d929280c71d2401487331a3900e63a480290e663ea41fc82311f4a44d468340298072009c058802900d61d340e7405d85ea0252024c99307ae01440a683eb0e762b44966403980ba090c3a4803900921a2c9298385158a0172024c7491f26017403180291f3e0fe41168f9719f601fc7f5801f08ea0a1463c82548073017403180491c2a44d467d803b0e9244d467d81c7005211ec346846d09b201bc01c8da880df14140f9405d80ba012470a802700c6097401483c900d501763a48eed00c60124013802900d6071c037844900ba01b403f80511b5207e48c69389034a3ddc336868d084a3c940e1882920f642d410e405d8e9201bc7768063009238540148cfb00ba36a49c4874901ee00ec346807308da07a43b2405d8e9201bc03193890e923bb467d80f700c63c9402e822b097501763a4868d00aa012470a803b00ba018c014846d149e11cc28282dd08560b241568f6500e6079c12787631d5e0474060406f838e018c2dd85931dda012470a80291f2601bc67d82c701ee16ac730820927621e443d990d280df1d24014807f13264e24346828480c711fc0378f970052018c1f881c480c7182401483c314c101263a4804900c601c496d806e80e31d240318027227a4b6c3a48063009231e424b406f8c124942031c74900921a2c929404b8e92411c34580d701f21254304913c8093) (ReplayFast.packedGroup 6 0x9c2938281072603841e3804f01aa05e40818165074a002a081c281089201dc293860924a202c40088393078e0354070804f0272067c1dd807f032e028400b8097029e0bdc194832f01321f9c3f986af067a06845748a0315e22c2457c83fb0205068613080bd07fa253a0cfc60924a202c400880170a4e06641408393072207bc1e341998a4e005c3048437044a06aa0cbcac5002e009c29385dd0a12144403782e70a561ad40808759072603840ff841d009e0cec44340b1802e149c304852521d6092405886e102f10656066854e821b265c2a74039821a00e4090410d8396244c086887a832302f4107409189a230e2001c0910005025604a800280e301c40014005800a123a006c00d000506360eb800282fb001414640c9800a03220bdc005048d047e08f800282e300144db416d800a08e20b1c00504f105661ad8002828b1e1c0014143800a4b1a088c005241904160028c0c8207001481740eb800a48e2061c0051d5502ee0028998814b0a4400140a1852e000a04ec28b000502660028352810f00141aa4085800a068a041c005034101de04c8002802710bc0098242809700f401cc039081e100c633403998da096c710402d805a0ff41fc8fa6805b3e942078fa280533d3c7a8840f1ea5004e00180130c1200a401c814d004e11b415480eb07d60d2c24d92ff226a030417880c10b3e00b41584039802644dc10c85a5006749ec00840138182004c0b680330b76177c9878219158a08f445c819b1fea058c22c4033802616ec2ef8033261e4044014916726c247ec2c1821902fa29bc45c80a703ba06e41568c3b05ca1afa009c003055203ac5ad85bb00664c3c80881c70052030489b8ac523960864115895f02f2066c0828111056610dc360823d05460e4c224858d0caa0c2409a8441096e012c009803900b3027405e4039941628240d884768027000c2dd858d01d62d6c213817b000616ec2c691370aea03ac5ad802707e6004c0c683e500722c0457983fb15d9012ea1c8427163a2c7c58d83e508ed00ce019822b05520ee2019c0330077169448a403380064c3c07585bb0bbe025c8e580330866033c052402d80061c14381930f202203ac060913702f208fc0d78655262100a600180cb01d644dc56282191972049412184e51a9a1ce435c81bb005218242d2859f010a004480683088053000c09280eb004e180c06085bb086e0d9c1c980a7014204d418440218106321a00cc3f10655005e07580028023000c04c823c800b0e84001c47b09a2000c00b802d029a432a001c1430096005c01683eb0032112423d866d0076030c010802700ee051420a840d02b203b400886570e8607640148003053e129c02c823f16ce041ca08840903f20d42001c143002207640b880170076009c32b8021000a00640a28159005a11b423d829b158a040c0248003090608da02cc03b00420014061829f047e2d9c807819901760162008c02d0b76064400b802d0076030c0a2838b05e2015415e807708f6104c1478295081a1dac1f5846d0042262c2cf82c30562021c30a86b500221ab20c8c7430289004626380290022062658f817b8ea22c120b8c02d0b75051601d8143005a11ec06180f307320ba49618395065e0d0414a828f04f61a142dd8017005a11b400c896f06f605140aec1d11795051600b803b00ee1dac016814d07d611b400c80c30042009c16182230d5201542638087005200445068b11257a2b9a0a1c02d0bd616ea05dc061007600841b180bb00b6081c1048e2c817700ec01083631ca63a647b3830306b1016e17d90a480b300ec01083631c663b548a58e788097005c016846d029a012c02bc21f07ba0aa49fc404b828a00b600c803b004e18240cb4019802e006401684a1025211ca00bc04b0c12005c094804a802f00ec013815d002d012e01d80c3004216ec025813900b607ac02b80bb044e153c124852506d615540848c27028605ec206838f0332167c16980590872262c925819480b300ec2dd804b0272016c0f580bb0a9e0924292836b0aaa0424613814302f61034013802100ae089c1c78199043a01ac1c580c304ae057402c898b03f20cdc0b8417b88f600ec06180f30b4e167c326839905a61b8402c83450682262c60041438b7600ec28e814321960e520a1c5bb00761474211805b03d602ec29285550212008402b8227009604e4013825703f2069a051c7510285016e2dd85a508f60a6c03f803b0042016c14a800480b72f6c01480a30832016a051cbdb005200ec01081891e423dcc0e3819080b700ec01083631eea3c8c0518da4809716ec23d803b004e016c5ed8029009605ec9ef82950a3905ee01d802109523842025c47b053601fc01d8021004e012c0bd405b8b7600ec010805b0b4a078202dc5bb08f6169426880272742057c01d8021033e015c05d82a90456092408a82c30a4a155402d8109032b021c0ca405b8492045401d82270b7600842aa8109010e19e42d3805b0436074a0e4c28504360dfc47c417b852a000c0024149869a05ec9e984b28023182401d802100220fcc0a48a06833f11b42a780ba83230bd403f8593007600841b193470f861dc43e48da51b4610644128029070e36aa001c03b00420d8c7058003014637f20c4c60900760084013815f046e076c70840d1888a128a05dc0270052)))) (q (q (ReplayFast.packedGroup 6 0x72c0088149033a0cac2c6800b07e209d45238fb2806701dc0068527002e0ea400481bd00520a0404680190c1231441518123015213fc5be81cb253e11440a4832b0daa0fc4349400f8c120a0400680a727b600241568029003201dc2938027002e1314007803306c2153c35982bf039608f415888ff033a0cac107858d00160cbc0b8806a806701dc10084f10479003e0138009061a003c1b040298502006400483ef054206e40ff82a707220b4414940198012182400980190486177c1f7930f08ba1264008858d005206e453b4029a61e182421940198032177c12140198216003484a81470b21003600486090dfe1c1c2c185850b02003400982430642397c22e81b30065003603b86ff0b0216141c985830e06182400b89af0032003403f80a5014218b433380450ac600a44d080d70a5612947f4814b006e10c406381ed1ce23c147ac8fb31b763e2471282211f72046c10480f1065609b402e404580ee1c0c37f8019002e003405286670b0618b4050807f0c1226bc2c2870700120394436821f082212941f1814b165607b48758e711eb208841b78fa880530e4c30488b880331bfc38386090a5e0c2a006c0770c12005c4d785850b060024008812d021a1174228819d10f62342004c00909a200242938071001a0024022802700e201841fb8c510a9e090c00b8609098a016c293801905b6072c008804d0052008451d8063144901c60228243002e1824262805b0a4e009c00c800905b60254a1c802926f5016e0228527004e005c304801900120b6c02d824300e602540928681019601c4599854f26f6072c04792e3032101ce022805b0486005c29380270c12006400482db00c20fdc628854f00e6072c006cc39033e0034312808080e70024022802700b601841fb8c510a9e149c00b860900320b6c0a4819d009a0cac1f9839e80c3005c00480190a4e04c4a1b86bb258a03dc0cc8703062a1624006808d072232fa02dc4d100110136022819d001209d41958603011e18b2022c009002e182405c84d1019a016c0308045148e02dc3a881f300e64df40268091184101ce5b8826f16fd018602d80170c1201844a58063a6fa05bc9cc40618ea2016e00b81e3001213440668023008a18241a6816f01c5008e0118ba304de2f22022c009004e005c05c84d1019a06543048527135e177c00c82db1cd639c41fc82311cce3214235858d001a1cec64d402d804e3eaa004c02700123eaa014c0770b1a002a00cc01701d2039c20b811c801700e4012887a801300a401380170a4e0be402d805108e2002c00986330c1226bc03f83bb231a051c2178045014a160c2c680d3056600243eb801926aa19940598437006a0d942fa86c105ca06dc0d2802d08a20184031807306f2102c2488d8b02760dbc54b407388fa0f9457a406385ca005c013860900c611f41f2818880c70ccc1bc840b0922362c1e7813b06de2a72030c2e5043a06c4199840b0922362c1e78a2680b7009c00b852700520be40058609085e01142c185890fae016c292854f21d6092412084e908ce10dc0bc82ad256e029c01a8133036e0c1465f83f680b7002c00b842f008a004c014858d0c1226bc01c85b08053002c00b85270c1210bc0148045047a43ac21b805b072603840b083090caa0bb202dc029001610bc022823d0cca0ddc15140458c1214bc0cd40298016009c00b842f002618cc2938609014201fc1dd80a50fa60064122831b016600b45ed8028805b0b9405e820f1aea3b4c7728c531d8d00a6293800b004e005c21780a50fa6091405983bb0c12006418d807f0142004c319802d08a20ff47688d731dc63b140148eda805b18242938027002e002c21780a500321f4c1dd807f0142004c319831b016611447668ed71d823b7c6b680299e560bcc127803e80331c14a2e93548017005c01385270c12494403b800b0032071c2ef80450a9e018c0cf80110d22025c0368ac5014201fc1dd80a5005201cc09c8585029e0554823832901a603b4159832f0696096421b809904961f9c3f787fd0ec202c411d802d010a020c105821105fe0dbc3e181750f4205a402d81ad241d016e030805b02a6108404440b18a9e3ebc05e81f280e7177c0b3859080c701142a785df002e18242629251004e149c08982f90b0611c41d4931100a2015409181571fca0cb401c82b30476291c0398062808b005c2938609016208ac2c1858d018a0ea497f82a3024602a41968c89020e011200cc00b002e01dc30484c524a2149c00c80b10b0616341d480c5017614941b582a28177090c01c81cb043a08ec47f814906560674199802107e202ec11a82091a2e3d5c1f98409080e03f451240c5802e149c304807f1fb6051c06a80d3008902c630492510162004403f8196803318249288017004e149c2a780190b1a16142c5827d064e10740cf8011061e0f1c02780d501a6450c0bc84370d42029a00cc01700ee009c2938019072603841d482f927ca11c48b383cd26220d2c09182b1158605e200cc54f00ee090c00580170c1213149288527086e034c10f8019028e47e401c80d1047605da00cc54f0486004403f894303da052c7d7400b80ee182492880170a4e11240588011158a01fc0cb800b086e034c10f80c5208e12940f6814b1e0a3ecc00c814880171124058860924a2004403f8197002e) (ReplayFast.packedGroup 6 0xd3c1c082e1005e2b0401f8017030e0d9445c8454804b00cc010800b00ee17cc00485dd061a00940078019039623fc0168451041e09840e18f3104b6330201fc033001a00a401087b70016030403b85f3001217741868381004e003c1a780250032037407480d7261a2fb4170814703e200bc0e582c5007d00ce006802900421edc00580770012177418683810c12009c007834f23f6037406b8bed1582051c18382a28043003401480330b22182462b8020806f00a400780770032291c0f6887b080626fa010c00d005200cc2c88449004a003c03b800b0c1218cc00c8009078a00dc045807f016a01548fc80cb03960b341f6833506fa515c3f480ed0ece23fc22886d503060464010887b28661b041048a470df211dc7d981c301f6093c28d855e806f003401480330b221124012800f00ee182401380190012010416683ed056e0cd49f288ab030600dc01c81cb00d6291c0a488ff08a21b547d98e710b5a17e42cb85950759010603b800b0086011448a8040808b002c304818f197222a2021c00d005200cc2c880250016030400c807700864f944558041006e182c0e58667013a00fa021c00f00ee002c3048019031e023c04e80bd014a083c0e54041801a00a40198591004a003c03b8019001218249f288ab0d7e060c1568037039600e447f802d08a2113c5238261038500de00580c1001a014402082d680670094007800b018218240138019001a002439c873d0502162409780370066004403f815900820ac4306860f0c160f7c16f801b1fd2005c06a82c5007e010c23281f30769010e03b801100fe006404480bd07f2103c77b404180ee002c05287a6807f003c03b8451032100ce0198280806f1624140802501420044019c6090915009603b80290016030400780270032003400483c50a9e092426c85dd061a0d3c1c087b7051204540b98fdb004a090403c92b705c22b0401782b10c160b1402c820f1bee3b947638d751dba011c04d81f6805300dc03b80190016163400780270052450c0278033025a00442c5807504fa002405589150a9e0a8c18688a900b2083a01bc00f004e00a48a1804f0b1a00cc875801080671824013800f064e45c2014c6090016009c03b80c1001e107413e83270b1a162c09c800d00661cec097802900d200fc3ff80a100fe0294187806f0f4e05442fa8313006e003c00488ff089e00b4228817c807f01dc0058609004e162c007802900d21634019873b025e00241f68019002204b447f844f005a098422f90eb08a20674a1388731982019c745874f22fa35fa014c58d00661cec00483ed001e162c06b9047262e10fc014403380160304006800900660d24176860b05d6302c2a7803f01ae411c014403f8012003400580c100660d24176860b05d6302c3048027001e0c9c2c583130a9e163403480110082411a01bc04d008900ce03b858b00120ab43048027001e10742c6801902b6013c029803300d20044096854f04920dac18686b5041e0b1402c4033801e009c0ad804f0a4a00a62c6852f0021003e00c80090bbe0fbc01481fd029e003a014c00b01821824004803301ce00a40da8036801f01dc00580270012003c019831d014a0d1c22e83ef02aa1634132848d002100ce00580c1005200243048033036a06cc01bc00f07b60e6a019c00900520aa41f7816b0bbe006430481ff1172034c208827725d9003e0058027018200241f791630bbe0064006831b0b1a2e7c16b400b806e002c01980a1001d00ce00687ff021e3f6c3db8550801f002c03f8609006e12640078077001200fc0a4832b0e2600cc1f88f311b6a3e1416a820f089e08a417286d50556067436180fe807f002c03f8609006e126400c805b00863b147718efd1ae6029401f4043801601fc30480370932006400483c5081e35bc7618ee10dde010c16a86ed014a3b3c13982f5049a07dc3c790071db23bec49f8f0080b7002c03f8609006e126400c80771dfe3b947638d75014a3b4c62983f100be0d32026c07f003201347628ee31dfa35cc01fced105ea093401f89bc809b01fc00c83fd081e35bc77a8ec31dc2010c16a858d0dda0294157875505ea3b3a022c01900ee18247828eff08323be40a3804181a622e201bc00f00160064006807700120f14304857501ae039c7f48147208e01fc07c8269003600dc1c080e103064fe4252854f03da052c01e8ebd1ce23c140c58040801f002c007800907de177c00c807f0325003e014800d0bbe002c30483c701a6035c45c400b8c1249443048017135e011403b800f002216342c48527001a00244cb846b1ebe4d74004812915aa002a022c609002e149c4d7800d075201dc00c800f03960044013804d033a0114005404d8b1a162400c8077001205ac1f784570545011603b800f0022163400c8609002e26bc01c823b004e01ac2c484490396002418682a9041e02fc47f400f801e18248758430806709d40ce400f85a21824140800d001e029c9ed84b7005201dc00b84c500160f643238077001a149c00b83a900520a040468019054602a40e58011033a0cac36a88ff08a211244f1400f8012003c1f6873b00520034140808d00ee18240de83d31882005c07980ad030a002c15180a9142e4682007c0290012182400781bd1882005c0c2925300162dd4019400ba4a6006403b86090a9e)) (q (ReplayFast.packedGroup 6 0x5200ec0010026002c2dd80050486009c0af8003002e149c202847300aa0344007852509f209041b582a5077a4c4401d88a90029006e00085270006004c0028243004e057c382843b05e2101402a80d1001e0004009800308761014013800502be090c293870505e2015406880170b76002c27c824104a60a941de931100760fa41e8801580b20eba009c0010006005c293802b0d72045c6a6831500263f6c12481150545004e00080170d7200140058027000611a42308009022e057c29380130e061c1430282eb0e7a4b542628368802700046a6802700560014121815f0b76149c0a2811f05fa072c06780d901b6037400a88dd033a05fc06f400b800216ec013800502be000c00b84c50766004400986b90016114c31540138002009c00b852700060be4002824302be16ec1d8840500aa1694068800e802313e41b9400f80020014013815f0096028c12e400b8002009c00b852705f200ac23486b9006a036406d94591a9a2552002c001000616ec00b80270a4e00141bd800b26e20714015800f0bd617b42d3801100260aa403d81fb25aa11846a6801b0df60b6409b860503ea255408082492599006e0008003000a002c9b880110026005c29381c5004e01ec382862a8027000400b8527038a2fdc01385fd03aa0fbc9b740118002005c2938003000a002c9b881c50e7217841d5400f804e15b42b7812b25fe00d2005c00104324a2c56280130b76005c293859f0885001600080030b760dec0028013202207740ef82ad00160aa423686b3001d002e10f80170a4e0f749f48954800b000410f80030b76149c00285eb0016015c1ee846d0ad6258404f86b30f9e1814917831680170004293814d0c0a04d2002c0010b76000c0028017004e149c00782a900160be43ac400f8002087c00180170a4e11b480683dd09ca2fdc0659437041a1c1492681c08017178403d850d03ce0ab2002c001043e005c01385270a9e092427483c106f60aa402b802f029a04d416186030f9e2552001c0010b76005c2938003226e153c12485250aaa04241bd80050bc20aa40bc800b00ae00c4093813507ae1cec22f86a10eb1002e00085bb002e149c001854f000a167c2f0837b0a4a1554084810f06d644dc013809303f2117c89e81010076110a002c0030a9e14942aa810f226e001400085bb0b4a04b4032821b285223fa002c00103a6000400185bb0a4a15542a79137004e3eac00294290d5e09840ae8001004e057c48c820f1bdd001600080271f56069c06140038002002c00285bb000601fc0508ac500da0dec2cf82d90bea003c0fc9431027218c44748019000216ec818884b109e21bc3f88011003a139401d801a803b005c01381bf028620ec043401b8d5e1d443a6821b087a186a008d031109e1fc43ce8017004e05b40b1874d010a020c7d583b72165003e00080050b76167c16c85a506f617ac005800300fe028456280270a4e057c252801b001e14240378325020200ec35382290021003e000815f001d006e00085bb0b3e002c00285a7004e057c09b800300fe2b142d284a507761bec007c1ed034e00f2005c001000a16ec00183bb00fe028400b8527034a087c005870306f6003c00d81271fd2035400e860501de50a44aa81b503a6009c2ae85c71f56216c424857b0af249d40a0837f13d9007600085bb06f601fc5628027003215742e3885b109215ec2bc81c90436012450c40198002074a007c00106f6087c56280270a4e4fe41ee83ef06ea2154128896f09ca01f44b3400b8a4e167c15840058002009c2dd8003014a01fc05085270e0a18b40048667001a003c00284b706f6002c079893f0022069409a805703a600042e281c92055004603f80a1158a12940fc814b017a0eba005c0010b761c140048003001e028403f8027014a149c333800d0c5a0cbc5628e2f0e8612940fc814b08c61d74473820f033a23fc0b88faa800b00042dd837b000216ec001807f0a121c14316832f000a00042dd800300fe1c14004903f001e028405285270cce00342f6800b0079003e00080270a4e0bb49ef400d8a4e07441728229071a0dc415c8b7c8017000409c87050c5a0eec03f8ac50b76005c0138527001617ac01680c903f204d41ee8ac112c209aa005c0010272005c013800b01923eaa005c52703f2139409a83dc801300040f540058002009c52380230ea2001435740038b4a0042000c609001a006400580c1001e00a401080d301ce000c00091fb09260c2c3db801f09be3f3c057821f006e048430881a88003008400580770012000464483ed013a1e9c84140018006008410280d30052003c03b8019001243ac00881cb08921624016819d003a0fb460582b7066a47e447f84510daa01e401982ab004a1be413186c10dca1b1c3628481000100ce001802121d60044069800f001200741f68c0b23f20b92012c077001e000c00c81cb0022162400483ed066a1b5415b88ff08920aac37c81c30dd6063200ec0770006006400580c1004243ac0e5802d0022112406980e50052003c00680090c1207c410780590582011416288ff08a2182c992826102f60e2407a85368007008407380d30052003c03b800b001a002430481471fd216443db801d003e000c052873d09261e9c48a83e6804300941dd800b0042003401487b7018200243048027001e) (q (ReplayFast.packedGroup 3 0x6040ce400f8002149c001800d001611b40028449004e014461c82ef065e00641ce88471f56308481481050222306409f89ec801b000400184490b7606941bd92b90031002e00085bb0b4a000400985bb06f6001412180270006112400d801d05c6002c03680a100fe029400c87cb073a0034425886f001e004411d814b027a03aa008c00102be37dc6ba8ee5056a3b1a007c19d11fe2694195400b8002002c00d85bb003a0b8c1978003002e004c0a6912d000a090c013815f0892072c01c806500d60414007400b800216ec00d8003003a17ac171800b000a090c013815f1fb613f427c824106d6004406882a507aa) (ReplayFast.packedGroup 1 0x77000216ec1bd8001000a009c2dd8003001a002c23683e1000e4b8c0078017201a44b42a7824302be00240e5803901a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33810 : (runProg 6 (evenMask 217) (s33810,get4 s33810 0) p33810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h64 h76 h82 h84 h96 h100 h108 h111 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s33810 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z703,(R (R Z4771 u76 76) u96 96),Z703,Z703⟩,⟨Z1574,(R Z5736 u112 112),Z1574,Z1574⟩,⟨(R u57 Z2524 57),(R Z7093 u82 82),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z194,Z3803,Z194,Z194⟩,⟨(R u84 Z948 84),(R Z4930 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1773,Z6757,Z1773,Z1773⟩,⟨Z2683,Z7301,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5241 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,Z6848,Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7473,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4451 u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1370,(R Z5496 u120 120),Z1370,Z1370⟩,⟨(R u108 Z2163 108),Z6961,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3386,Z7707,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z748 71),(R (R Z4800 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u64 Z1615 64),(R (R Z5847 u112 112) u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7156,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z288,Z3839,Z288,Z288⟩,⟨(R u84 (R Z1018 u82 82) 84),(R Z4976 u120 120),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨Z1822,Z6781,Z1822,Z1822⟩,⟨Z2757,Z7338,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z401 1),(R Z4263 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u20 20),(R Z5314 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),Z6883,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7523 u82 82),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z4503 u100 100) u120 120),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1394,(R Z5600 u96 96),Z1394,Z1394⟩,⟨(R u108 Z2217 108),Z6990,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3443,Z7762,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4834 u76 76) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1701 65),Z6714,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z7205 u82 82),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),(R Z3976 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,(R Z5014 u112 112),Z1067,Z1067⟩,⟨Z1895,(R Z6804 u82 82),Z1895,Z1895⟩,⟨Z2825,(R Z7403 u82 82),Z2825,Z2825⟩⟩,⟨⟨Z459,(R Z4319 u96 96),Z459,Z459⟩,⟨(R u121 Z1274 121),(R Z5366 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,(R Z6903 u82 82),Z2044,Z2044⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7590,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z647,(R Z4659 u112 112),Z647,Z647⟩,⟨(R u84 Z1435 84),(R Z5630 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,Z7041,Z2295,Z2295⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R (R Z4869 u76 76) u112 112),Z882,Z882⟩,⟨Z1744,Z6738,Z1744,Z1744⟩,⟨Z2660,Z7252,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),(R Z4019 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,Z5198,Z1112,Z1112⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,⟨(R Z2874 u120 120),Z7437,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4422 u96 96) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1340 u82 82),(R Z5428 u120 120),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u57 Z2095 57),Z6931,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,Z7636,Z3337,Z3337⟩⟩,⟨⟨Z683,(R Z4723 u120 120),Z683,Z683⟩,⟨(R Z1495 u125 125),(R (R Z5669 u100 100) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2394 126),Z7066,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),(R Z4778 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1578 u63 63),(R (R Z5771 u112 112) u120 120),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2542 121),Z7113,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4935,Z969,Z969⟩,⟨Z1790,Z6763,Z1790,Z1790⟩,⟨(R u84 Z2696 84),(R Z7314 u82 82),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z364 71),Z4116,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5259,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1972,Z6856,Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7491 u82 82),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z545,(R (R Z4459 u96 96) u120 120),Z545,Z545⟩,⟨Z1376,(R (R Z5518 u96 96) u120 120),Z1376,Z1376⟩,⟨(R u108 Z2173 108),Z6972,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3415,Z7725,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z761,(R (R Z4810 u76 76) u120 120),Z761,Z761⟩,⟨(R u64 Z1626 64),(R Z5860 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2607,Z7172,Z2607,Z2607⟩⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,⟨(R u84 (R Z1022 u82 82) 84),(R Z4983 u96 96),(R u84 (R Z1022 u82 82) 84),(R u84 (R Z1022 u82 82) 84)⟩,⟨Z1830,Z6785,Z1830,Z1830⟩,⟨(R Z2766 u125 125),Z7347,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4272,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),Z5325,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2016 71),(R Z6887 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),(R Z7539 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,(R Z4527 u112 112),Z615,Z615⟩,⟨Z1400,(R Z5609 u96 96),Z1400,Z1400⟩,⟨(R u108 Z2223 108),Z6996,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3449,Z7789,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4839 u76 76) u100 100),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1712,Z6718,Z1712,Z1712⟩,⟨Z2644,Z7217,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z315 7),(R Z3990 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,(R Z5022 u112 112),Z1074,Z1074⟩,⟨Z1903,Z6808,Z1903,Z1903⟩,⟨Z2832,Z7411,Z2832,Z2832⟩⟩,⟨⟨Z465,(R Z4343 u112 112),Z465,Z465⟩,⟨(R u121 Z1280 121),Z5376,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,Z6910,Z2052,Z2052⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7596,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z653,(R Z4666 u112 112),Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5635 u96 96) u112 112) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7047,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z888 u20 20),(R (R Z4884 u76 76) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1757,Z6742,Z1757,Z1757⟩,⟨Z2664,Z7272,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),(R Z4032 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u82 82),Z5211,(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z1951,Z6830,Z1951,Z1951⟩,⟨(R u64 Z2887 64),Z7446,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z497,(R Z4427 u96 96),Z497,Z497⟩,⟨Z1349,(R (R Z5436 u96 96) u112 112),Z1349,Z1349⟩,⟨(R u121 Z2117 121),Z6936,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z7652,Z3355,Z3355⟩⟩,⟨⟨Z687,(R (R Z4738 u76 76) u96 96),Z687,Z687⟩,⟨(R Z1499 u125 125),(R Z5693 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7071,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z4784 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),(R Z5808 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2550 121),Z7129,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1004 84),Z4946,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1808,Z6767,Z1808,Z1808⟩,⟨Z2719,Z7323,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z368 71),(R Z4226 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5274 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1976,Z6862,Z1976,Z1976⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7505 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,(R Z4464 u96 96),Z551,Z551⟩,⟨Z1385,(R Z5544 u112 112),Z1385,Z1385⟩,⟨Z2187,Z6976,Z2187,Z2187⟩,⟨Z3425,Z7742,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z774,(R (R (R Z4826 u76 76) u96 96) u100 100),Z774,Z774⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u82 82),Z7183,(R Z2612 u82 82),(R Z2612 u82 82)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1041,(R Z4987 u96 96),Z1041,Z1041⟩,⟨(R Z1839 u44 44),Z6791,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2771 u125 125),Z7364,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4286 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5341 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z6891,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 Z3105 108),(R Z7550 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z626,(R Z4594 u112 112),Z626,Z626⟩,⟨Z1407,(R (R Z5618 u96 96) u112 112),Z1407,Z1407⟩,⟨(R u111 Z2228 111),Z7016,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3469,Z7821,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4849 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z6722,Z1723,Z1723⟩,⟨Z2649,Z7227,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4000 u76 76) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,(R Z5038 u112 112),Z1079,Z1079⟩,⟨Z1920,Z6812,Z1920,Z1920⟩,⟨(R Z2849 u63 63),Z7418,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z476,(R Z4358 u120 120),Z476,Z476⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5387 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6920,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7607,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4684 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R Z5645 u96 96),Z1475,Z1475⟩,⟨(R u111 Z2334 111),Z7055,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3521⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,⟨(R Z938 u20 20),(R Z4889 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1761 u100 100),Z6749,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2668,Z7285,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z336 7),(R Z4044 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5224,Z1129,Z1129⟩,⟨Z1956,Z6834,Z1956,Z1956⟩,⟨(R Z2901 u54 54),Z7454,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z509,(R Z4435 u96 96),Z509,Z509⟩,⟨Z1359,(R Z5457 u112 112),Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z6940,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7671,Z3373,Z3373⟩⟩,⟨⟨Z692,(R Z4742 u76 76),Z692,Z692⟩,⟨(R u126 Z1544 126),(R Z5700 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u64 Z2474 64),Z7075,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u111 (R u71 Z740 71) 111),(R Z4793 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1611,(R Z5821 u112 112),Z1611,Z1611⟩,⟨Z2576,Z7145,Z2576,Z2576⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨(R u84 Z1014 84),(R Z4953 u96 96),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1816 u100 100),Z6773,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7333,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4244 u120 120),Z387,Z387⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z6868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7513 u82 82),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z558,(R (R Z4486 u100 100) u112 112),Z558,Z558⟩,⟨Z1390,(R (R Z5587 u96 96) u100 100),Z1390,Z1390⟩,⟨(R (R Z2210 u44 44) u47 47),Z6982,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3434,Z7752,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z782,(R (R Z4830 u76 76) u96 96),Z782,Z782⟩,⟨(R u65 Z1694 65),Z6422,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z7197,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R Z4997 u100 100),Z1051,Z1051⟩,⟨Z1879,(R Z6797 u82 82),Z1879,Z1879⟩,⟨(R u126 Z2815 126),Z7381,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,(R Z4304 u120 120),Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5347 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2036,Z6895,Z2036,Z2036⟩,⟨(R u126 Z3207 126),Z7569,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z635,(R Z4623 u112 112),Z635,Z635⟩,⟨(R Z1419 u20 20),(R Z5626 u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z7026,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3489,Z7835,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u65 Z854 65),(R (R Z4861 u76 76) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,Z6731,Z1734,Z1734⟩,⟨Z2656,Z7243,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4010 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5044 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,Z6819,Z1924,Z1924⟩,⟨Z2863,Z7427,Z2863,Z2863⟩⟩,⟨⟨Z486,(R Z4376 u100 100),Z486,Z486⟩,⟨(R Z1336 u82 82),(R (R Z5400 u112 112) u120 120),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2083,Z6925,Z2083,Z2083⟩,⟨Z3322,Z7625,Z3322,Z3322⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨Z1484,(R (R Z5656 u100 100) u112 112),Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z7060,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3533⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3791,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z943,Z4921,Z943,Z943⟩,⟨Z1765,Z6753,Z1765,Z1765⟩,⟨Z2674,Z7297,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5236 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1961,Z6842,Z1961,Z1961⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7466,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,(R (R Z4444 u96 96) u112 112),Z519,Z519⟩,⟨Z1364,(R Z5481 u112 112),Z1364,Z1364⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6950 u82 82),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3380,Z7696,Z3380,Z3380⟩⟩,⟨⟨Z699,(R Z4746 u76 76),Z699,Z699⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7083 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z704,(R Z4773 u76 76),Z704,Z704⟩,⟨(R Z1575 u63 63),(R Z5750 u120 120),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u121 Z2535 121),Z7097,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z4931,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1782,Z6758,Z1782,Z1782⟩,⟨(R Z2689 u20 20),Z7302,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5243 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z6849,Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z7474,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4455 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1372,(R Z5500 u120 120),Z1372,Z1372⟩,⟨(R u108 Z2164 108),Z6962,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3388,Z7713,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u111 (R u71 Z749 71) 111),(R Z4803 u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u64 Z1616 64),(R (R Z5850 u112 112) u120 120),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2589,Z7158,Z2589,Z2589⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨(R u84 (R Z1019 u82 82) 84),(R (R Z4979 u96 96) u100 100),(R u84 (R Z1019 u82 82) 84),(R u84 (R Z1019 u82 82) 84)⟩,⟨Z1824,Z6782,Z1824,Z1824⟩,⟨Z2758,Z7341,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z402 1),(R Z4264 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),Z5317,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),Z6884,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7524 u82 82),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z572 u44 44),(R (R Z4504 u100 100) u120 120),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1395,(R (R Z5601 u96 96) u112 112),Z1395,Z1395⟩,⟨(R u108 Z2219 108),Z6993,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3445,Z7769,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z4835 u76 76) u96 96) u120 120),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),Z6715,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,(R Z7208 u82 82),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z310 7),(R Z3984 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1070,Z5015,Z1070,Z1070⟩,⟨Z1897,(R Z6805 u82 82),Z1897,Z1897⟩,⟨Z2826,(R Z7404 u82 82),Z2826,Z2826⟩⟩,⟨⟨Z461,(R Z4322 u100 100),Z461,Z461⟩,⟨(R u121 Z1276 121),Z5367,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,Z6905,Z2047,Z2047⟩,⟨(R u127 (R u111 Z3257 111) 127),Z7591,(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z649,(R (R Z4662 u112 112) u120 120),Z649,Z649⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5632 u96 96) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2313,Z7043,Z2313,Z2313⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,(R Z4870 u76 76),Z884,Z884⟩,⟨Z1746,Z6739,Z1746,Z1746⟩,⟨Z2661,Z7258,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4022 u76 76) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R Z5201 u112 112),Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),Z6824,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2884,Z7439,Z2884,Z2884⟩⟩,⟨⟨Z491,(R (R Z4423 u96 96) u100 100),Z491,Z491⟩,⟨Z1341,(R (R Z5431 u96 96) u100 100),Z1341,Z1341⟩,⟨(R u57 Z2097 57),Z6933,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3351,Z7641,Z3351,Z3351⟩⟩,⟨⟨Z684,(R Z4724 u120 120),Z684,Z684⟩,⟨(R Z1496 u125 125),(R (R Z5680 u100 100) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2396 u112 112),(R Z7068 u82 82),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),(R Z4780 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1579 u63 63),(R Z5793 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),Z7118,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1001 84),Z4937,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,Z6764,Z1791,Z1791⟩,⟨(R u84 Z2701 84),(R Z7318 u82 82),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z365 71),Z4196,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5261 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1973,Z6857,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7492 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R (R Z4460 u96 96) u120 120),Z547,Z547⟩,⟨Z1378,(R Z5521 u100 100),Z1378,Z1378⟩,⟨(R u108 Z2175 108),Z6973,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3417,Z7733,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z764,(R Z4811 u76 76),Z764,Z764⟩,⟨Z1659,(R Z5866 u120 120),Z1659,Z1659⟩,⟨(R Z2608 u82 82),Z7173,(R Z2608 u82 82),(R Z2608 u82 82)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z1023,(R (R Z4984 u96 96) u112 112),Z1023,Z1023⟩,⟨Z1831,Z6786,Z1831,Z1831⟩,⟨(R Z2767 u125 125),Z7355,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4275,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5327 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6888,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3060 121),(R Z7541 u82 82),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z620,(R Z4543 u120 120),Z620,Z620⟩,⟨Z1401,(R (R Z5610 u96 96) u112 112),Z1401,Z1401⟩,⟨(R u108 Z2224 108),Z7000,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3451,Z7798,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R (R (R Z4842 u76 76) u100 100) u112 112),Z811,Z811⟩,⟨Z1713,Z6719,Z1713,Z1713⟩,⟨Z2645,Z7218,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),(R Z3996 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,(R Z5029 u112 112),Z1075,Z1075⟩,⟨Z1905,Z6809,Z1905,Z1905⟩,⟨(R Z2846 u63 63),Z7413,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z466,Z4348,Z466,Z466⟩,⟨Z1282,Z5377,Z1282,Z1282⟩,⟨Z2053,Z6911,Z2053,Z2053⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7598,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z654,(R Z4668 u112 112),Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5636 u96 96) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7048,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4885 u76 76) u112 112),Z917,Z917⟩,⟨Z1758,Z6743,Z1758,Z1758⟩,⟨Z2665,Z7273,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),(R Z4035 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z5215 u112 112),Z1126,Z1126⟩,⟨Z1952,Z6831,Z1952,Z1952⟩,⟨Z2888,Z7447,Z2888,Z2888⟩⟩,⟨⟨Z499,(R Z4430 u96 96),Z499,Z499⟩,⟨Z1352,(R Z5439 u96 96),Z1352,Z1352⟩,⟨(R u121 Z2119 121),Z6937,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z7660,Z3357,Z3357⟩⟩,⟨⟨Z689,(R (R Z4739 u76 76) u100 100),Z689,Z689⟩,⟨(R u126 Z1533 126),(R (R Z5695 u100 100) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z7072,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),(R (R Z4786 u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1597 127),(R Z5817 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2551 121),Z7130,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R u84 Z1005 84),Z4947,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1813 u100 100),Z6768,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2735,Z7325,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z369 71),(R Z4227 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5279,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6863,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7507 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z552,(R Z4476 u100 100),Z552,Z552⟩,⟨Z1387,(R Z5559 u112 112),Z1387,Z1387⟩,⟨Z2189,Z6977,Z2189,Z2189⟩,⟨Z3427,Z7743,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z777,(R (R Z4827 u76 76) u96 96),Z777,Z777⟩,⟨Z1680,Z6030,Z1680,Z1680⟩,⟨Z2613,Z7192,Z2613,Z2613⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨Z1044,(R (R Z4988 u96 96) u120 120),Z1044,Z1044⟩,⟨(R Z1843 u44 44),(R Z6794 u82 82),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u126 Z2803 126),Z7370,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4292,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5342 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6892,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u108 Z3117 108),(R Z7555 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z628,(R Z4595 u112 112),Z628,Z628⟩,⟨Z1410,(R Z5620 u96 96),Z1410,Z1410⟩,⟨(R u111 Z2232 111),Z7017,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3471,Z7825,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R (R Z4852 u76 76) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,Z6724,Z1724,Z1724⟩,⟨Z2651,Z7228,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4002 u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R (R Z5039 u112 112) u120 120),Z1082,Z1082⟩,⟨Z1921,Z6813,Z1921,Z1921⟩,⟨(R Z2850 u63 63),Z7421,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z483,(R Z4360 u120 120),Z483,Z483⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5390 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6922,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3317,Z7610,Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4688,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,(R (R Z5647 u96 96) u120 120),Z1476,Z1476⟩,⟨(R u111 Z2336 111),Z7056,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3524⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3783,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z4891 u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1762 u100 100),(R Z6750 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2669,Z7294,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),Z4056,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5229,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1957,Z6837,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7459,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z514,(R Z4439 u96 96),Z514,Z514⟩,⟨Z1361,Z5462,Z1361,Z1361⟩,⟨(R u121 Z2128 121),Z6941,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7689,Z3375,Z3375⟩⟩,⟨⟨Z693,(R Z4743 u76 76),Z693,Z693⟩,⟨(R u126 Z1545 126),(R (R Z5705 u100 100) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),Z7076,(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R Z4794 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1612,(R Z5838 u112 112),Z1612,Z1612⟩,⟨(R (R Z2581 u54 54) u58 58),Z7146,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨(R u84 Z1015 84),Z4956,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1817,Z6774,Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z7334,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4247,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5292 u112 112),Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6869,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z7515 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z560,(R (R Z4487 u100 100) u112 112),Z560,Z560⟩,⟨Z1391,(R (R Z5590 u96 96) u100 100),Z1391,Z1391⟩,⟨(R (R Z2212 u44 44) u47 47),Z6983,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3437,Z7753,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z783,(R (R (R Z4831 u76 76) u96 96) u112 112),Z783,Z783⟩,⟨(R u65 Z1695 65),Z6602,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7200,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),(R Z3947 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,(R Z5005 u112 112),Z1054,Z1054⟩,⟨Z1883,(R Z6799 u82 82),Z1883,Z1883⟩,⟨(R u126 Z2816 126),Z7386,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z452,Z4308,Z452,Z452⟩,⟨(R u121 Z1268 121),(R Z5348 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,Z6896,Z2038,Z2038⟩,⟨(R u126 Z3208 126),Z7578,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z637,Z4644,Z637,Z637⟩,⟨(R u84 Z1422 84),(R Z5627 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z7029,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨Z3491,Z7848,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u65 Z856 65),(R Z4862 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,Z6732,Z1735,Z1735⟩,⟨Z2657,Z7249,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R Z4011 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1104,(R Z5048 u120 120),Z1104,Z1104⟩,⟨Z1925,Z6820,Z1925,Z1925⟩,⟨(R u127 Z2865 127),Z7429,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z487 u76 76),Z4400,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1337,(R Z5401 u112 112),Z1337,Z1337⟩,⟨(R u57 Z2086 57),Z6926,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z7626,Z3325,Z3325⟩⟩,⟨⟨Z680,(R Z4711 u120 120),Z680,Z680⟩,⟨Z1485,(R (R Z5660 u100 100) u120 120),Z1485,Z1485⟩,⟨(R u126 Z2384 126),Z7061,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3534⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3795,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z944 84),(R Z4924 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1768,Z6754,Z1768,Z1768⟩,⟨Z2677,Z7298,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z5237 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1962,Z6843,Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z7468,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z531,(R Z4446 u96 96),Z531,Z531⟩,⟨Z1366,(R Z5488 u112 112),Z1366,Z1366⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6952 u82 82),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3382,Z7697,Z3382,Z3382⟩⟩,⟨⟨Z700,(R Z4747 u76 76),Z700,Z700⟩,⟨Z1554,(R Z5725 u112 112),Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z7084 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z705,(R Z4774 u76 76),Z705,Z705⟩,⟨(R Z1576 u63 63),(R Z5761 u112 112),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u121 Z2538 121),Z7102,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z4932,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1787,Z6759,Z1787,Z1787⟩,⟨(R Z2691 u20 20),Z7305,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4094 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R (R Z5244 u96 96) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z6850,Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7481,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4457 u96 96) u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1373,(R Z5513 u96 96),Z1373,Z1373⟩,⟨(R u108 Z2166 108),Z6964,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3390,Z7716,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u111 (R u71 Z751 71) 111),(R (R Z4806 u76 76) u112 112),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1623,(R Z5854 u120 120),Z1623,Z1623⟩,⟨Z2592,Z7165,Z2592,Z2592⟩⟩,⟨⟨Z290,Z3841,Z290,Z290⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4981 u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1825,Z6783,Z1825,Z1825⟩,⟨Z2761,Z7342,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),(R Z4266 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,(R Z5320 u112 112),Z1206,Z1206⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6885,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7526 u82 82),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z599,(R Z4508 u100 100),Z599,Z599⟩,⟨Z1397,(R (R Z5605 u96 96) u120 120),Z1397,Z1397⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6994,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,⟨Z3446,Z7771,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4836 u76 76) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u65 Z1704 65),Z6716,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2640,(R Z7210 u82 82),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z312 7),(R Z3986 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,Z5016,Z1072,Z1072⟩,⟨Z1900,Z6806,Z1900,Z1900⟩,⟨Z2828,(R Z7406 u82 82),Z2828,Z2828⟩⟩,⟨⟨Z462,(R Z4324 u100 100),Z462,Z462⟩,⟨(R u121 Z1277 121),(R Z5370 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2048,Z6906,Z2048,Z2048⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7592,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z651,(R (R Z4663 u112 112) u120 120),Z651,Z651⟩,⟨Z1447,(R (R Z5633 u96 96) u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7044,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z885 u20 20),(R (R Z4876 u76 76) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,Z6740,Z1755,Z1755⟩,⟨Z2662,Z7265,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4023 u76 76) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u82 82),Z5202,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6828,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2885,Z7442,Z2885,Z2885⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4424 u96 96) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1346,(R Z5432 u96 96),Z1346,Z1346⟩,⟨(R u121 Z2112 121),Z6934,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3352,Z7647,Z3352,Z3352⟩⟩,⟨⟨Z685,(R Z4734 u76 76),Z685,Z685⟩,⟨(R Z1497 u125 125),(R (R (R Z5690 u100 100) u112 112) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7069,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z716 7),(R (R Z4781 u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1592 127),(R Z5798 u112 112),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2547 121),Z7123,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3821,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4939 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1803,(R Z6765 u82 82),Z1803,Z1803⟩,⟨(R u84 Z2707 84),Z7320,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4203 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5265 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1974,Z6858,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7502 u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R Z4462 u96 96),Z548,Z548⟩,⟨Z1379,(R (R Z5529 u100 100) u120 120),Z1379,Z1379⟩,⟨(R u108 Z2177 108),Z6974,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3422,Z7734,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3658,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z770,(R (R Z4813 u76 76) u96 96),Z770,Z770⟩,⟨(R u1 Z1663 1),(R Z5869 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u82 82),Z7178,(R Z2610 u82 82),(R Z2610 u82 82)⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z1032,(R Z4985 u96 96),Z1032,Z1032⟩,⟨Z1834,Z6787,Z1834,Z1834⟩,⟨(R Z2769 u125 125),Z7356,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4276,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5333 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z7544 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z621,Z4559,Z621,Z621⟩,⟨Z1404,(R (R Z5614 u96 96) u120 120),Z1404,Z1404⟩,⟨(R u108 Z2225 108),Z7001,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3454,Z7801,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R (R Z4843 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,Z6720,Z1714,Z1714⟩,⟨Z2646,Z7220,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3998 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5036 u112 112),Z1076,Z1076⟩,⟨Z1914,Z6810,Z1914,Z1914⟩,⟨(R Z2847 u63 63),Z7415,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨Z1288,(R Z5379 u120 120),Z1288,Z1288⟩,⟨Z2055,Z6912,Z2055,Z2055⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7599,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z657,Z4676,Z657,Z657⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5640 u96 96) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u111 Z2325 111),Z7051,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z932,(R (R (R Z4886 u76 76) u112 112) u120 120),Z932,Z932⟩,⟨(R Z1759 u100 100),Z6746,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2666,Z7276,Z2666,Z2666⟩⟩,⟨⟨Z334,(R (R Z4038 u76 76) u120 120),Z334,Z334⟩,⟨(R Z1127 u82 82),Z5216,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z1953,Z6832,Z1953,Z1953⟩,⟨Z2897,Z7448,Z2897,Z2897⟩⟩,⟨⟨Z500,(R Z4431 u96 96),Z500,Z500⟩,⟨Z1355,(R (R Z5440 u96 96) u120 120),Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z6938,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,Z7662,Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4740 u76 76),Z690,Z690⟩,⟨(R u126 Z1535 126),(R Z5696 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7073,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3627,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z736 71),(R Z4788 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1598 127),(R Z5819 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2556,Z7132,Z2556,Z2556⟩⟩,⟨⟨Z265,Z3827,Z265,Z265⟩,⟨(R u84 Z1006 84),(R Z4949 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1814 u100 100),Z6770,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7326,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5285 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6864,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7510 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z554,(R Z4478 u100 100),Z554,Z554⟩,⟨Z1388,(R (R Z5569 u112 112) u120 120),Z1388,Z1388⟩,⟨Z2204,Z6980,Z2204,Z2204⟩,⟨Z3428,Z7747,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z779,(R (R Z4828 u76 76) u96 96),Z779,Z779⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,Z7194,Z2619,Z2619⟩⟩,⟨⟨Z298,(R Z3895 u76 76),Z298,Z298⟩,⟨Z1046,(R Z4989 u96 96),Z1046,Z1046⟩,⟨(R Z1844 u44 44),(R Z6795 u82 82),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 Z2806 126),Z7377,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4302 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5344 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,⟨(R Z3119 u128 128),(R Z7559 u82 82),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z631,Z4600,Z631,Z631⟩,⟨Z1413,(R (R Z5622 u96 96) u120 120),Z1413,Z1413⟩,⟨(R u111 Z2233 111),Z7020,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3472,Z7826,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),(R Z4853 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z6725,Z1726,Z1726⟩,⟨Z2652,Z7231,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4004 u76 76) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1088,(R Z5040 u112 112),Z1088,Z1088⟩,⟨Z1922,Z6817,Z1922,Z1922⟩,⟨(R Z2851 u63 63),Z7424,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z484,Z4364,Z484,Z484⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5398 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6923,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3318,Z7613,Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4699 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1478,(R Z5648 u96 96),Z1478,Z1478⟩,⟨(R Z2346 u125 125),Z7058,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3527⟩⟩,⟨⟨⟨Z163,Z3784,Z163,Z163⟩,⟨(R Z941 u20 20),(R (R Z4895 u76 76) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1763,Z6751,Z1763,Z1763⟩,⟨Z2671,Z7295,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4059,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5232 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1959,Z6840,Z1959,Z1959⟩,⟨(R u57 Z2941 57),Z7461,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z515,(R (R Z4442 u96 96) u112 112),Z515,Z515⟩,⟨Z1362,(R Z5466 u112 112),Z1362,Z1362⟩,⟨Z2136,Z6944,Z2136,Z2136⟩,⟨Z3376,Z7690,Z3376,Z3376⟩⟩,⟨⟨Z695,(R (R Z4744 u76 76) u112 112),Z695,Z695⟩,⟨(R u126 Z1546 126),(R Z5710 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R (R Z4796 u76 76) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1613 64),(R (R Z5840 u112 112) u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7147,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3835,Z271,Z271⟩,⟨(R u84 Z1016 84),Z4962,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1819,(R Z6779 u82 82),Z1819,Z1819⟩,⟨Z2748,Z7336,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,(R Z5294 u112 112),Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z6876,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z7517 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z563,(R Z4492 u100 100),Z563,Z563⟩,⟨Z1392,(R (R (R Z5591 u96 96) u100 100) u112 112),Z1392,Z1392⟩,⟨(R (R Z2214 u44 44) u47 47),Z6985,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3439,Z7754,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z784,(R (R Z4832 u76 76) u96 96),Z784,Z784⟩,⟨(R u65 Z1698 65),Z6634,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z7203 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3966,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,(R Z5009 u120 120),Z1058,Z1058⟩,⟨Z1893,(R Z6800 u82 82),Z1893,Z1893⟩,⟨(R u126 Z2818 126),Z7390,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z453,Z4316,Z453,Z453⟩,⟨(R u121 Z1270 121),(R (R Z5349 u96 96) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,Z6899,Z2041,Z2041⟩,⟨(R u126 Z3209 126),Z7588,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z644,(R Z4651 u112 112),Z644,Z644⟩,⟨Z1424,(R Z5628 u96 96),Z1424,Z1424⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z7037,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z859 u82 82),(R Z4863 u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1738,Z6733,Z1738,Z1738⟩,⟨Z2658,Z7250,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R Z4012 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5054 u120 120),Z1105,Z1105⟩,⟨Z1928,Z6821,Z1928,Z1928⟩,⟨(R u127 Z2866 127),Z7432,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4412 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1338 u82 82),(R Z5409 u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u57 Z2089 57),Z6927,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7633,Z3326,Z3326⟩⟩,⟨⟨Z681,Z4716,Z681,Z681⟩,⟨Z1487,(R Z5661 u100 100),Z1487,Z1487⟩,⟨(R u126 Z2391 126),Z7062,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3799,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z945 84),Z4926,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1770,Z6755,Z1770,Z1770⟩,⟨Z2678,Z7299,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z342 7),(R Z4071 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z5239 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,Z6846,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7469,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z532,(R Z4447 u96 96),Z532,Z532⟩,⟨Z1368,(R Z5490 u112 112),Z1368,Z1368⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6954 u82 82),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,Z7698,Z3384,Z3384⟩⟩,⟨⟨Z701,(R (R Z4748 u76 76) u120 120),Z701,Z701⟩,⟨Z1556,(R Z5734 u112 112),Z1556,Z1556⟩,⟨(R u57 Z2521 57),(R Z7085 u82 82),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z707 7),(R (R Z4777 u76 76) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1577 u63 63),(R Z5770 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2541 121),Z7107,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z4934 u120 120),Z958,Z958⟩,⟨Z1788,Z6762,Z1788,Z1788⟩,⟨Z2694,(R Z7310 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z363 71),(R Z4095 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),(R Z5245 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,Z6851,Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z7488,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4458 u96 96) u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1375,(R (R Z5514 u96 96) u112 112),Z1375,Z1375⟩,⟨Z2171,Z6965,Z2171,Z2171⟩,⟨Z3413,Z7718,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R Z4809 u76 76),Z758,Z758⟩,⟨(R u64 Z1625 64),Z5855,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2598,Z7166,Z2598,Z2598⟩⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,⟨(R u84 Z1021 84),(R Z4982 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1828,Z6784,Z1828,Z1828⟩,⟨Z2764,Z7346,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),(R Z4268 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z5324 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2013 71),Z6886,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),(R Z7531 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z609,(R Z4526 u112 112),Z609,Z609⟩,⟨Z1398,(R Z5608 u96 96),Z1398,Z1398⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6995,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,⟨Z3447,Z7777,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4838 u76 76) u100 100),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1706,(R Z6717 u82 82),Z1706,Z1706⟩,⟨Z2642,(R Z7213 u82 82),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),(R Z3988 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,(R Z5018 u120 120),Z1073,Z1073⟩,⟨Z1902,Z6807,Z1902,Z1902⟩,⟨Z2829,(R Z7409 u82 82),Z2829,Z2829⟩⟩,⟨⟨Z464,(R Z4342 u112 112),Z464,Z464⟩,⟨(R u121 Z1279 121),(R Z5375 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2049,Z6907,Z2049,Z2049⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7595,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z652,(R (R Z4664 u112 112) u120 120),Z652,Z652⟩,⟨Z1461,(R (R Z5634 u96 96) u112 112),Z1461,Z1461⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7046,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z4883 u76 76) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z6741,Z1756,Z1756⟩,⟨Z2663,Z7267,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),(R Z4030 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u82 82),(R Z5205 u120 120),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6829,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),Z7445,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z496,(R Z4426 u96 96),Z496,Z496⟩,⟨Z1347,(R Z5435 u96 96),Z1347,Z1347⟩,⟨(R u121 Z2115 121),Z6935,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7651,Z3353,Z3353⟩⟩,⟨⟨Z686,(R Z4736 u76 76),Z686,Z686⟩,⟨(R Z1498 u125 125),(R (R Z5691 u100 100) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7070,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z719 7),(R Z4782 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1594 127),(R (R Z5799 u112 112) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2548 121),Z7126,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1003 84),(R Z4945 u112 112),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1805,Z6766,Z1805,Z1805⟩,⟨(R (R Z2713 u100 100) u120 120),Z7322,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4204 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5270 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,Z6861,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7503 u82 82),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z549,(R Z4463 u96 96),Z549,Z549⟩,⟨Z1384,(R Z5539 u120 120),Z1384,Z1384⟩,⟨Z2180,Z6975,Z2180,Z2180⟩,⟨Z3424,Z7741,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z771,(R (R Z4819 u76 76) u112 112),Z771,Z771⟩,⟨(R u1 Z1666 1),Z5962,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u82 82),Z7181,(R Z2611 u82 82),(R Z2611 u82 82)⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1038,(R Z4986 u96 96),Z1038,Z1038⟩,⟨Z1837,Z6788,Z1837,Z1837⟩,⟨(R Z2770 u125 125),Z7357,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4283,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5340 u96 96) u100 100),Z1235,Z1235⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6890,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7547 u82 82),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨Z625,(R Z4562 u112 112),Z625,Z625⟩,⟨Z1406,(R Z5617 u96 96),Z1406,Z1406⟩,⟨(R u111 Z2226 111),Z7002,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3456,Z7810,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1715,Z6721,Z1715,Z1715⟩,⟨Z2647,Z7222,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3999 u76 76) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R Z5037 u112 112),Z1077,Z1077⟩,⟨Z1919,Z6811,Z1919,Z1919⟩,⟨Z2848,Z7416,Z2848,Z2848⟩⟩,⟨⟨Z473,Z4352,Z473,Z473⟩,⟨Z1290,(R Z5383 u112 112),Z1290,Z1290⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6919,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7605,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z663,(R Z4683 u120 120),Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5644 u96 96) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2332 111),Z7053,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3519⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,⟨Z935,(R (R Z4887 u76 76) u112 112),Z935,Z935⟩,⟨(R Z1760 u100 100),Z6748,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2667,Z7278,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z335 7),(R Z4042 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u82 82),Z5220,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨Z1954,Z6833,Z1954,Z1954⟩,⟨(R u64 Z2898 64),Z7453,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z503,(R Z4434 u96 96),Z503,Z503⟩,⟨Z1358,(R Z5441 u96 96),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z6939,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z7668,Z3372,Z3372⟩⟩,⟨⟨Z691,(R Z4741 u76 76),Z691,Z691⟩,⟨(R u126 Z1536 126),(R (R Z5699 u100 100) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R u111 Z2449 111) u112 112),Z7074,(R (R u111 Z2449 111) u112 112),(R (R u111 Z2449 111) u112 112)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z739 71),(R (R Z4792 u76 76) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),(R (R Z5820 u112 112) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2560,Z7140,Z2560,Z2560⟩⟩,⟨⟨Z268,Z3828,Z268,Z268⟩,⟨(R u84 Z1013 84),Z4952,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1815 u100 100),Z6772,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7332,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z386,(R Z4243 u120 120),Z386,Z386⟩,⟨(R u71 Z1174 71),(R Z5289 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6867,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z7512 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z557,(R Z4480 u100 100),Z557,Z557⟩,⟨Z1389,(R Z5570 u112 112),Z1389,Z1389⟩,⟨Z2209,Z6981,Z2209,Z2209⟩,⟨Z3433,Z7749,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z780,(R (R Z4829 u76 76) u96 96),Z780,Z780⟩,⟨(R u65 Z1692 65),Z6410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,Z7195,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),Z3899,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R (R Z4995 u100 100) u112 112),Z1049,Z1049⟩,⟨Z1871,(R Z6796 u82 82),Z1871,Z1871⟩,⟨(R u126 Z2807 126),Z7378,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z436,(R Z4303 u120 120),Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5345 u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2035,Z6894,Z2035,Z2035⟩,⟨(R u126 Z3206 126),Z7568,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z632,Z4604,Z632,Z632⟩,⟨(R Z1415 u20 20),(R (R Z5625 u96 96) u112 112),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u108 Z2271 108),Z7025,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3488,Z7832,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),(R (R Z4856 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,Z6726,Z1729,Z1729⟩,⟨Z2655,Z7241,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4007 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5042,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,Z6818,Z1923,Z1923⟩,⟨(R u127 Z2862 127),Z7426,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z485,(R Z4371 u96 96),Z485,Z485⟩,⟨Z1320,(R Z5399 u112 112),Z1320,Z1320⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6924,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3319,Z7616,Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4700 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,(R (R Z5650 u96 96) u120 120),Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z7059,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3786,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z4901 u76 76) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1764 u100 100),Z6752,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2672,Z7296,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z339 7),Z4060,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5233,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,Z6841,Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z7463,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,(R (R Z4443 u96 96) u112 112),Z518,Z518⟩,⟨Z1363,Z5475,Z1363,Z1363⟩,⟨Z2145,(R Z6949 u82 82),Z2145,Z2145⟩,⟨Z3378,Z7692,Z3378,Z3378⟩⟩,⟨⟨Z696,(R Z4745 u76 76),Z696,Z696⟩,⟨(R Z1547 u96 96),(R Z5714 u120 120),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u57 Z2509 57),Z7080,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u111 (R u71 Z746 71) 111),(R Z4797 u76 76),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1614,(R (R Z5844 u112 112) u120 120),Z1614,Z1614⟩,⟨(R (R Z2585 u54 54) u58 58),Z7153,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,⟨(R u84 (R Z1017 u82 82) 84),(R Z4972 u112 112),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1821,Z6780,Z1821,Z1821⟩,⟨Z2749,Z7337,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z398 1),(R Z4262 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5295 u112 112) u120 120),Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z6877,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R Z7520 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z569 u44 44),(R Z4496 u100 100),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1393,(R (R (R Z5595 u96 96) u100 100) u120 120),Z1393,Z1393⟩,⟨(R u111 (R u108 Z2216 108) 111),Z6987,(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,⟨Z3441,Z7761,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4833 u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2633,(R Z7204 u82 82),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z308 7),(R Z3974 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1064,Z5010,Z1064,Z1064⟩,⟨Z1894,(R Z6801 u82 82),Z1894,Z1894⟩,⟨(R Z2821 u120 120),(R Z7398 u82 82),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z456,(R Z4318 u96 96),Z456,Z456⟩,⟨(R u121 Z1271 121),(R Z5350 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z6900,Z2042,Z2042⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7589,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z646,(R Z4654 u112 112),Z646,Z646⟩,⟨(R u84 Z1429 84),(R (R Z5629 u96 96) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),Z7038,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R (R Z4865 u76 76) u120 120),Z873,Z873⟩,⟨Z1743,Z6735,Z1743,Z1743⟩,⟨Z2659,Z7251,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),(R Z4014 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,Z5197,Z1110,Z1110⟩,⟨Z1931,Z6822,Z1931,Z1931⟩,⟨(R u127 Z2869 127),Z7436,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z489 u76 76),Z4416,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1339 u82 82),(R Z5424 u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u57 Z2091 57),Z6930,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3327,Z7634,Z3327,Z3327⟩⟩,⟨⟨Z682,(R Z4722 u120 120),Z682,Z682⟩,⟨Z1490,(R (R Z5665 u100 100) u112 112),Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z7063,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3801,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z947 84),Z4927,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1771,Z6756,Z1771,Z1771⟩,⟨Z2680,Z7300,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),(R Z4072 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5240 u96 96) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1965,Z6847,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7472,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,(R Z4450 u96 96),Z535,Z535⟩,⟨Z1369,(R (R Z5491 u112 112) u120 120),Z1369,Z1369⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6957 u82 82),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3385,Z7705,Z3385,Z3385⟩⟩,⟨⟨Z702,(R Z4768 u76 76),Z702,Z702⟩,⟨Z1564,(R (R Z5735 u112 112) u120 120),Z1564,Z1564⟩,⟨(R u57 Z2522 57),(R Z7090 u82 82),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33810 ok33810)
