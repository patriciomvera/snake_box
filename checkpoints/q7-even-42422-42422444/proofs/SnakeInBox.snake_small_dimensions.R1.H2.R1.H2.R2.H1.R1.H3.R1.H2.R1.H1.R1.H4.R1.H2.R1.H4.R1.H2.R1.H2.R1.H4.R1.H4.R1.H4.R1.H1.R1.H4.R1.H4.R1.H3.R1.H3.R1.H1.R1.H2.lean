import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s19969 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053958869493825620) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 6272631656766815633428) (lf 26941055131661) (lf 26941055131661)) (lf 53332690034775) (lf 954848892238331932)) (node (node (lf 352267) (lf 1130485979774369812) (lf 352267) (lf 352267)) (node (lf 105015642742935) (lf 7305766428382346068006) (lf 105015642742935) (lf 105015642742935)) (lf 1859795) (lf 8053882891)) (node (node (lf 83417800140907063963435012) (lf 138001460478000) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15235342531) (lf 3195163) (lf 837755301054070812)) (node (node (lf 6375858207) (lf 7305649318299359805448) (lf 6375858207) (lf 6375858207)) (lf 1728595) (lf 3318163) (lf 98964503052340))) (node (node (node (lf 1204359) (lf 123153758847072) (lf 1204359) (lf 1204359)) (node (lf 4228243499) (lf 882786896194338836) (lf 4228243499) (lf 4228243499)) (lf 1859683) (lf 94566053412875)) (node (node (lf 6346382602072256233604) (lf 137998642053140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515703) (lf 891813886658396216) (lf 1515703) (lf 1515703)) (lf 8121147449) (lf 85769960259608)) (node (node (lf 84023517546408279848181766) (lf 1130514569895690302) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 117661100425350) (lf 3506477) (lf 1053928083168247836)) (node (node (lf 15235113123) (lf 7231979435594699227144) (lf 15235113123) (lf 15235113123)) (lf 14295916693) (lf 3285391) (lf 981884782781349942))) (node (node (node (lf 2483134469) (lf 1130485978969063432) (lf 2483134469) (lf 2483134469)) (node (lf 3959873587) (lf 7305739397988488773654) (lf 3959873587) (lf 3959873587)) (lf 1612353544697692198) (lf 100060390408203)) (node (node (lf 927837190414745734) (lf 1130496975293464602) (lf 927837190414745734) (lf 927837190414745734)) (lf 9224218816401005428890) (lf 3162371) (lf 102262634922008)) (node (node (lf 50031738707987) (lf 134705073340496) (lf 50031738707987) (lf 50031738707987)) (lf 14698504387) (lf 3391803) (lf 963864886713696300)) (node (node (lf 10847144907794593103878) (lf 7231790286609372577804) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 122609976533143) (lf 3416479) (lf 981886980193992762))) (node (node (node (lf 319495) (lf 1130514566271811592) (lf 319495) (lf 319495)) (node (lf 9002857885867424759972) (lf 8191183115727181119514) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 974899) (lf 9060679752)) (node (node (lf 5570224147) (lf 1130496976098770982) (lf 5570224147) (lf 5570224147)) (lf 12819292335) (lf 3293453) (lf 8053899288)) (node (node (lf 156132597465100) (lf 7231790284410349322248) (lf 156132597465100) (lf 156132597465100)) (lf 5302214727) (lf 3293515) (lf 98964100153396)) (node (node (lf 58827026571307) (lf 7010528436916257636364) (lf 58827026571307) (lf 58827026571307)) (lf 122610245001371) (lf 116557292929048) (lf 119855223881800)))) (node (node (node (node (lf 155659) (lf 117655798054998) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 765693303735009300) (lf 95119232770189) (lf 95119232770189)) (lf 123710025195735) (lf 85770967695388)) (node (node (lf 1400971) (lf 1103473178103300116) (lf 1400971) (lf 1400971)) (node (lf 7010591510958326464662) (lf 891803991053746214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2007253) (lf 9329115238)) (node (node (lf 810733704834072708) (lf 16442327088) (lf 810733704834072708) (lf 810733704834072708)) (lf 55531042054213) (lf 3490077) (lf 954848889755303964)) (node (node (lf 1843345) (lf 747672310303211528) (lf 1843345) (lf 1843345)) (lf 14430150867) (lf 3424613) (lf 8043618185729653817398))) (node (node (node (lf 1335435) (lf 1053965466563592288) (lf 1335435) (lf 1335435)) (node (lf 1433771) (lf 6272586621870053474326) (lf 1433771) (lf 1433771)) (lf 7181492323) (lf 837768496066019380)) (node (node (lf 385035) (lf 1130496975025029142) (lf 385035) (lf 385035)) (node (lf 1414164371814629418) (lf 8191246189211708604484) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2056379) (lf 94566456066072)) (node (node (lf 117657878806662) (lf 1103490773510832196) (lf 117657878806662) (lf 117657878806662)) (lf 40136939708425) (lf 3244337) (lf 8043600165833586163756)) (node (node (lf 55528894275619) (lf 7453376393276635529224) (lf 55528894275619) (lf 55528894275619)) (lf 9003002017000365523092) (lf 3424627) (lf 100064014663734))) (node (node (node (lf 10000343173) (lf 1130494775062216712) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 7305793441184017317910) (lf 12282388643) (lf 12282388643)) (lf 199018786078762) (lf 100064618807350)) (node (node (lf 5435957261) (lf 1130511268944838682) (lf 5435957261) (lf 5435957261)) (lf 12685107357) (lf 3252619) (lf 116554944118808)) (node (node (lf 102814874558611) (lf 6272523563778688778248) (lf 102814874558611) (lf 102814874558611)) (lf 8634058124478159274122) (lf 3522875) (lf 94566053871660)) (node (node (lf 12416508069) (lf 8191020978444014092300) (lf 12416508069) (lf 12416508069)) (lf 15101255893) (lf 100064618266635) (lf 1008908579568877626))) (node (node (node (lf 1368199) (lf 1130525561388253192) (lf 1368199) (lf 1368199)) (node (lf 34638441930791) (lf 7305658340891777351716) (lf 34638441930791) (lf 34638441930791)) (lf 1666396739890462770) (lf 116557561659476)) (node (node (lf 10403094675) (lf 1130514568285077542) (lf 10403094675) (lf 10403094675)) (lf 1564857) (lf 3260687) (lf 8456699928)) (node (node (lf 14832345243) (lf 6789077433839769534472) (lf 14832345243) (lf 14832345243)) (lf 14966972619) (lf 3293521) (lf 8634031088580233429044)) (node (node (lf 90068884478223274941366282) (lf 7305739392490930634764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224362949183415074970) (lf 123154362794008) (lf 8456536136)))) (node (node (node (node (lf 548899) (lf 1008926171754922074) (lf 548899) (lf 548899)) (node (lf 103365704237196) (lf 855765297221992468) (lf 103365704237196) (lf 103365704237196)) (lf 123160269373654) (lf 837764098019508268)) (node (node (lf 9887580933094851559428) (lf 134700106907668) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 101160438923312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8121147479) (lf 128651921178730)) (node (node (lf 954862087519248516) (lf 1103489673193881656) (lf 954862087519248516) (lf 954862087519248516)) (lf 1630279) (lf 3211559) (lf 963856090620674076)) (node (node (lf 2885984291) (lf 891787497708060680) (lf 2885984291) (lf 2885984291)) (lf 14430134467) (lf 3359079) (lf 837769594705231926))) (node (node (node (lf 1597603) (lf 8456700004) (lf 1597603) (lf 1597603)) (node (lf 1369121227842879504) (lf 738672805482364950) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 128658095751330) (lf 1008905281637974068)) (node (node (lf 1187975) (lf 1103489670912180246) (lf 1187975) (lf 1187975)) (lf 105016045559979) (lf 2007229) (lf 1053941275965161496)) (node (node (lf 31337759301653) (lf 1130525565414785092) (lf 31337759301653) (lf 31337759301653)) (lf 1663051) (lf 3391797) (lf 8043618180232095678508)) (node (node (lf 10773132750418740527108) (lf 5534689831825006821388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12618104422856248672278) (lf 3252619) (lf 100064014827574))) (node (node (node (lf 11074117765) (lf 1103483072902791176) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 8191246163922941165590) (lf 1482805) (lf 1482805)) (lf 15772246187) (lf 963872584167505978)) (node (node (lf 9731940489) (lf 1130525562596212762) (lf 9731940489) (lf 9731940489)) (lf 12685058221) (lf 3178761) (lf 116556688949272)) (node (node (lf 981870491076804746) (lf 7305541231908302716936) (lf 981870491076804746) (lf 981870491076804746)) (lf 14765605060) (lf 3547567) (lf 94566456688684)) (node (node (lf 1368201) (lf 7305586270103599759372) (lf 1368201) (lf 1368201)) (lf 1835220) (lf 85770966892568) (lf 1053944575440011322))) (node (node (node (lf 40133852274697) (lf 1130488178260787212) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 828752496758816804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2007251) (lf 119856096542810)) (node (node (lf 12013756563) (lf 138000118186026) (lf 12013756563) (lf 12013756563)) (lf 4765294659) (lf 3162391) (lf 810733701544968220)) (node (node (lf 14832345237) (lf 675614716265152520) (lf 14832345237) (lf 14832345237)) (lf 1827023) (lf 3473749) (lf 963869284760207412)) (node (node (lf 102816082649251) (lf 6272568606372032331796) (lf 102816082649251) (lf 102816082649251)) (lf 14832853149) (lf 9329115160) (lf 8456699976)))) (node (node (node (node (lf 1204357) (lf 1053962167626055770) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 828743700665794580) (lf 3288719403) (lf 3288719403)) (lf 1843297) (lf 981879286095626284)) (node (node (lf 9731940485) (lf 1130507970007253012) (lf 9731940485) (lf 9731940485)) (node (lf 66524279136309) (lf 7305766438277950718008) (lf 66524279136309) (lf 66524279136309)) (lf 8523800631) (lf 9329164408)) (node (node (lf 47832447000599) (lf 134702523088952) (lf 47832447000599) (lf 47832447000599)) (lf 98530627489893313900199942) (lf 3326247) (lf 85769960849436)) (node (node (lf 12013838499) (lf 7305739390291907379208) (lf 12013838499) (lf 12013838499)) (lf 186922681647172) (lf 3441003) (lf 954863185017077814))) (node (node (node (lf 1409359877) (lf 1130480481410842632) (lf 1409359877) (lf 1409359877)) (node (lf 167129056133136) (lf 7305676347593705472022) (lf 167129056133136) (lf 167129056133136)) (lf 195719848296484) (lf 98965375615028)) (node (node (lf 1695883) (lf 137998776270870) (lf 1695883) (lf 1695883)) (lf 105015911211163) (lf 1720444884563509310) (lf 1008906378532012056)) (node (node (lf 1269787) (lf 1103503967784779846) (lf 1269787) (lf 1269787)) (lf 12175328513094792527882) (lf 3522869) (lf 94566053642284)) (node (node (lf 810742502000967812) (lf 6272559594774731063308) (lf 810742502000967812) (lf 810742502000967812)) (lf 16577716439) (lf 3473785) (lf 954865383637680186))) (node (node (node (lf 13221798021) (lf 1103489669972656136) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 765696602269892634) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1925295) (lf 102262634921995)) (node (node (lf 1543675923) (lf 1130507971080994852) (lf 1543675923) (lf 1543675923)) (lf 11732412989545260630046) (lf 3326217) (lf 123153356161048)) (node (node (lf 1286173) (lf 6124985639985762959368) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 3293511) (lf 819754096281436212)) (node (node (lf 1515657) (lf 7010501415318493364236) (lf 1515657) (lf 1515657)) (lf 1558295504352788506) (lf 98965375057944) (lf 116556688949320))) (node (node (node (lf 9740205143287027277830) (lf 137998104920076) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101717107859607) (lf 6789167522324991524902) (lf 101717107859607) (lf 101717107859607)) (lf 2023635) (lf 123154631426144)) (node (node (lf 29139004497941) (lf 1130514568553513002) (lf 29139004497941) (lf 29139004497941)) (lf 14161584323) (lf 3293463) (lf 810733703289798684)) (node (node (lf 4228112411) (lf 7305604282303086018568) (lf 4228112411) (lf 4228112411)) (lf 1513254010252492816) (lf 3490135) (lf 1008905281033994292)) (node (node (lf 8633913990596238000266) (lf 675621313334919188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1810645) (lf 810733703893778460) (lf 116556286427220))))) (node (node (node (node (node (lf 155653) (lf 116556689244244) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 738671705970737172) (lf 24741897609229) (lf 24741897609229)) (lf 69825498701911) (lf 85770967482396)) (node (node (lf 614411) (lf 1103466581033435156) (lf 614411) (lf 614411)) (node (lf 135802505322663) (lf 7305793449980110340134) (lf 135802505322663) (lf 135802505322663)) (lf 1859763) (lf 9329115236)) (node (node (lf 83418980732527781374738436) (lf 134703462531120) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 14161633475) (lf 3277083) (lf 85769960620060)) (node (node (lf 1286289) (lf 6789149491433807593480) (lf 1286289) (lf 1286289)) (lf 5839167571) (lf 3514795) (lf 1053941276905127988))) (node (node (node (lf 1335431) (lf 123153356210272) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 891794095449096212) (lf 4228243495) (lf 4228243495)) (lf 6913040483) (lf 94567329103916)) (node (node (lf 253969) (lf 1130488178931875862) (lf 253969) (lf 253969)) (node (lf 1515701) (lf 909828285167910968) (lf 1515701) (lf 1515701)) (lf 206716307161144) (lf 85770362912792)) (node (node (lf 84023517546408279781031942) (lf 134702925742142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 117661570228358) (lf 3522861) (lf 85770363666460)) (node (node (lf 8338730055520019054755) (lf 7305766411889671651336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14832804037) (lf 3482023) (lf 1008906380142968886))) (node (node (node (lf 2483200005) (lf 1130488177992351752) (lf 2483200005) (lf 2483200005)) (node (lf 3959840787) (lf 828744800177422358) (lf 3959840787) (lf 3959840787)) (lf 1925227) (lf 981884783653765174)) (node (node (lf 1187857) (lf 137999044444186) (lf 1187857) (lf 1187857)) (lf 9224227823600260169882) (lf 3187075) (lf 102263037575192)) (node (node (lf 85231410240267290920763402) (lf 138003608223824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15772246211) (lf 3440955) (lf 981879284820557868)) (node (node (lf 12282290339) (lf 7305577262904345001996) (lf 12282290339) (lf 12282290339)) (lf 135804653068439) (lf 3359103) (lf 8634058113476532584506))) (node (node (node (lf 581639) (lf 134699301863432) (lf 581639) (lf 581639)) (node (lf 9002857885867424759956) (lf 7305793443383040573466) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 811091) (lf 9060728904)) (node (node (lf 3422773267) (lf 137999849750566) (lf 3422773267) (lf 3422773267)) (lf 105015844192430) (lf 3162383) (lf 8456552472)) (node (node (lf 10537361557) (lf 7305577260705321746440) (lf 10537361557) (lf 10537361557)) (lf 6375989323) (lf 3342667) (lf 98964502806580)) (node (node (lf 58827831877675) (lf 828739301008605196) (lf 58827831877675) (lf 58827831877675)) (lf 9224371956933029675210) (lf 116557561364504) (lf 123153356161096)))) (node (node (node (node (lf 286731) (lf 117655798071382) (lf 286731) (lf 286731)) (node (lf 103915460010125) (lf 6789167512429386874900) (lf 103915460010125) (lf 103915460010125)) (lf 123710025195727) (lf 85771236130844)) (node (node (lf 1663115) (lf 1130494775867523092) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 855777391849898026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2007221) (lf 128651921129578)) (node (node (lf 954848892909928580) (lf 16844980272) (lf 954848892909928580) (lf 954848892909928580)) (lf 14295802051) (lf 3522845) (lf 8634031075386093895708)) (node (node (lf 15033663632) (lf 765686706665242632) (lf 15033663632) (lf 15033663632)) (lf 14698586323) (lf 3457381) (lf 8264979114614571089974))) (node (node (node (lf 1597579) (lf 123153759010912) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 6789095455934860443670) (lf 12819226791) (lf 12819226791)) (lf 6913024067) (lf 954862086109429812)) (node (node (lf 385055) (lf 137998776008726) (lf 385055) (lf 385055)) (node (lf 1414164371814629402) (lf 999906875724660804) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 2056413) (lf 1008905279020367896)) (node (node (lf 963870385950048390) (lf 1130512371275055172) (lf 963870385950048390) (lf 963870385950048390)) (lf 44535120453641) (lf 3260721) (lf 8633895976193365557292)) (node (node (lf 29140078338053) (lf 891787498379329544) (lf 29140078338053) (lf 29140078338053)) (lf 1761367) (lf 3473779) (lf 100063612026934))) (node (node (node (lf 11074084997) (lf 1130496974085505032) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 882787995705966614) (lf 12282388627) (lf 12282388627)) (lf 1630361895557480490) (lf 100063611633675)) (node (node (lf 3288473609) (lf 1130512368456482842) (lf 3288473609) (lf 3288473609)) (lf 1548469) (lf 3318163) (lf 116555078336536)) (node (node (lf 120409073885339) (lf 630578717843881992) (lf 120409073885339) (lf 120409073885339)) (lf 14832722117) (lf 3211583) (lf 94566053888044)) (node (node (lf 1368229) (lf 6051207673089068548108) (lf 1368229) (lf 1368229)) (lf 15034138836) (lf 9060286475) (lf 102262635266106))) (node (node (node (lf 1630343) (lf 1103463281961631756) (lf 1630343) (lf 1630343)) (node (lf 34638441930775) (lf 7010528450110397169700) (lf 34638441930775) (lf 34638441930775)) (lf 2023669) (lf 981902375571374166)) (node (node (lf 10403111059) (lf 134701315129382) (lf 10403111059) (lf 10403111059)) (lf 1548473) (lf 3293455) (lf 774704905868115996)) (node (node (lf 86322065875085) (lf 7010438362724686807048) (lf 86322065875085) (lf 86322065875085)) (lf 1695947) (lf 3375445) (lf 954862085102796852)) (node (node (lf 90068884532267569981440010) (lf 828739302619283468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101305051) (lf 9328951320) (lf 8053899336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854821310554) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 7010591491709087449108) (lf 846771849111306380) (lf 846771849111306380)) (lf 123160269373646) (lf 954857688062918700)) (node (node (lf 9887652990688889487364) (lf 137998641790996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653868811560468630) (lf 891817184522125360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8121147447) (lf 128652189614186)) (node (node (lf 1237015) (lf 1103490772705525816) (lf 1237015) (lf 1237015)) (lf 56629748359235) (lf 3227943) (lf 981870488727535644)) (node (node (lf 2886000675) (lf 74772159791112) (lf 2886000675) (lf 2886000675)) (lf 14430134419) (lf 3408231) (lf 100063611781174))) (node (node (node (lf 7158066364012550996100) (lf 128650914381926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 167129056133164) (lf 7305649325995941199894) (lf 167129056133164) (lf 167129056133164)) (lf 195719848542276) (lf 98965375451188)) (node (node (lf 1433745) (lf 1130512368188047382) (lf 1433745) (lf 1433745)) (lf 105016045559963) (lf 1810621) (lf 98964099989528)) (node (node (lf 31337759301641) (lf 1130514570432561222) (lf 31337759301641) (lf 31337759301641)) (lf 58829979639883) (lf 3424565) (lf 8633913990591875072044)) (node (node (lf 11611185315) (lf 5682263784414951669772) (lf 11611185315) (lf 11611185315)) (lf 14967038163) (lf 3375481) (lf 981886979388538938))) (node (node (node (lf 13221601413) (lf 1130504670667014152) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112869924) (lf 6272631660065350516762) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 129207851638955) (lf 981886982677020730)) (node (node (lf 1187981) (lf 1130494776941264932) (lf 1187981) (lf 1187981)) (lf 12684992669) (lf 3211529) (lf 117656200593432)) (node (node (lf 981886983818403978) (lf 630578719991365640) (lf 981886983818403978) (lf 981886983818403978)) (lf 14765605004) (lf 3162439) (lf 8264961099116549947444)) (node (node (lf 12416491657) (lf 6051225687487578062860) (lf 12416491657) (lf 12416491657)) (lf 1794139) (lf 85771235328024) (lf 1053944575842664506))) (node (node (node (lf 9739988966106397196292) (lf 1130493675819008012) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101717107957927) (lf 882795692287361060) (lf 101717107957927) (lf 101717107957927)) (lf 2007219) (lf 123154362843232)) (node (node (lf 14161240211) (lf 1130507971483648042) (lf 14161240211) (lf 14161240211)) (lf 5033746499) (lf 3211543) (lf 810733701679185948)) (node (node (lf 12684861581) (lf 8191029983444245594120) (lf 12684861581) (lf 12684861581)) (lf 53331750412361) (lf 3490133) (lf 981883682867068980)) (node (node (lf 6862972516324592599178) (lf 6789077440436839301140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15101305045) (lf 9060728856) (lf 981901275053113428)))) (node (node (node (node (lf 1335429) (lf 1053962168028708954) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 8191183112428646236180) (lf 3288719399) (lf 3288719399)) (lf 6510338129) (lf 1008900883859898412)) (node (node (lf 11611021453) (lf 1103490770289606676) (lf 11611021453) (lf 11611021453)) (node (lf 66524279136281) (lf 855785089639366712) (lf 66524279136281) (lf 66524279136281)) (lf 7986798679) (lf 85768618082328)) (node (node (lf 84022336846697872777953286) (lf 1130525564609478712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 98531217821735768159698950) (lf 3195179) (lf 85770363502620)) (node (node (lf 15235063971) (lf 7453313342881852227592) (lf 15235063971) (lf 15235063971)) (lf 186922681647124) (lf 3457387) (lf 8265105215404137693238))) (node (node (node (lf 2483101701) (lf 1103463281693196296) (lf 2483101701) (lf 2483101701)) (node (lf 167129056116752) (lf 828744798566744086) (lf 167129056116752) (lf 167129056116752)) (lf 56631493189671) (lf 98965107228724)) (node (node (lf 1433735) (lf 1130525562327777302) (lf 1433735) (lf 1433735)) (lf 9224227824150620029098) (lf 1040505) (lf 100062269456408)) (node (node (lf 50031738724379) (lf 1130525565549002822) (lf 50031738724379) (lf 50031738724379)) (lf 12175328519692063694858) (lf 3359031) (lf 954857687056285740)) (node (node (lf 1368103) (lf 666609713886167052) (lf 1368103) (lf 1368103)) (lf 14967038103) (lf 3539321) (lf 8043744288718243676218))) (node (node (node (lf 1105927) (lf 1130511267736879112) (lf 1105927) (lf 1105927)) (node (lf 1387139475112755220) (lf 7010528444612839030810) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15705161902) (lf 102263910498362)) (node (node (lf 1812111379) (lf 1130514568150859812) (lf 1812111379) (lf 1812111379)) (lf 11732696719070564040734) (lf 3178765) (lf 123153758814232)) (node (node (lf 15944730714125) (lf 666607514862911496) (lf 15944730714125) (lf 15944730714125)) (lf 5436465227) (lf 3342663) (lf 819754096684089396)) (node (node (lf 101166211170440) (lf 6272640659568023879692) (lf 101166211170440) (lf 101166211170440)) (lf 122610379350219) (lf 100064886702104) (lf 117655797940296))) (node (node (node (lf 79174032212100) (lf 1130507969470382092) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 891803990382477350) (lf 135802102669479) (lf 135802102669479)) (lf 2023603) (lf 123154363039840)) (node (node (lf 46731190542357) (lf 138000118448170) (lf 46731190542357) (lf 46731190542357)) (lf 15235326147) (lf 3326231) (lf 819740902141902876)) (node (node (lf 6375596059) (lf 6272631650169745866760) (lf 6375596059) (lf 6375596059)) (lf 1513262256791076880) (lf 3359067) (lf 98964100382772)) (node (node (lf 8633913991695749628042) (lf 6272586620770541846548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14832803997) (lf 810733704162213916) (lf 116556689080404))))) (node (node (node (node (node (lf 286725) (lf 8634058128869695373398) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 6272640663966070390804) (lf 26941055082509) (lf 26941055082509)) (lf 52232909938767) (lf 85769960259595)) (node (node (lf 1155211) (lf 1130488178797658132) (lf 1155211) (lf 1155211)) (node (lf 135802505322647) (lf 882796791798988838) (lf 135802505322647) (lf 135802505322647)) (lf 1728691) (lf 9060728932)) (node (node (lf 117108525670533) (lf 138001997414448) (lf 117108525670533) (lf 117108525670533)) (lf 15235375299) (lf 3375389) (lf 85770363273244)) (node (node (lf 15100780689) (lf 7231871349203642138632) (lf 15100780689) (lf 15100780689)) (lf 6107603027) (lf 3375461) (lf 1053941277307781172))) (node (node (node (lf 1597575) (lf 123153758863456) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 8191246162823429537812) (lf 11745452199) (lf 11745452199)) (lf 7181475939) (lf 94567060717612)) (node (node (lf 385041) (lf 1130493676490096662) (lf 385041) (lf 385041)) (node (lf 1531963) (lf 7305793463174249873470) (lf 1531963) (lf 1531963)) (lf 2056427) (lf 1053936877918584856)) (node (node (lf 118209782145171) (lf 138001460625470) (lf 118209782145171) (lf 118209782145171)) (lf 963883583311200390) (lf 3178801) (lf 810742498980167724)) (node (node (lf 1351717) (lf 8191210127429340741640) (lf 1351717) (lf 1351717)) (lf 14832803989) (lf 3359091) (lf 1008906380545622070))) (node (node (node (lf 4630814725) (lf 1130493675550572552) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 8191183113528157863958) (lf 12282405043) (lf 12282405043)) (lf 58830516477995) (lf 1008906381149601846)) (node (node (lf 1140957193) (lf 1130504671874973722) (lf 1140957193) (lf 1140957193)) (lf 1548475) (lf 3195139) (lf 8053653528)) (node (node (lf 85232590957989897477251082) (lf 5460866824533992112136) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 15772377291) (lf 3473723) (lf 1008900882584829996)) (node (node (lf 12282355879) (lf 7453151215494289850380) (lf 12282355879) (lf 12282355879)) (lf 135804116066455) (lf 3383707) (lf 981886981401952314))) (node (node (node (lf 1122439) (lf 137997836746760) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424645268) (lf 882790194729222170) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 811059) (lf 116557293060180)) (node (node (lf 5570256915) (lf 1130507971215212582) (lf 5570256915) (lf 5570256915)) (lf 12819341497) (lf 3211535) (lf 128650914381848)) (node (node (lf 10537361549) (lf 666607517010395144) (lf 10537361549) (lf 10537361549)) (lf 6375989319) (lf 3178833) (lf 954862083760619572)) (node (node (lf 58827831894059) (lf 855760899175481356) (lf 58827831894059) (lf 58827831894059)) (lf 9224371956933029675162) (lf 117656804573208) (lf 123153758814280)))) (node (node (node (node (lf 286739) (lf 117656200724566) (lf 286739) (lf 286739)) (node (lf 103365704237220) (lf 7010528441314304147476) (lf 103365704237220) (lf 103365704237220)) (lf 122610245099727) (lf 810742500255236140)) (node (node (lf 1155085) (lf 1103475377126588436) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 828755795293700138) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523817079) (lf 128650914381835)) (node (node (lf 954862087519248530) (lf 138003608223792) (lf 954862087519248530) (lf 954862087519248530)) (lf 14295801989) (lf 3227941) (lf 954848890963263516)) (node (node (lf 1335331) (lf 828737101985349640) (lf 1335331) (lf 1335331)) (lf 14295916739) (lf 3506533) (lf 8633913996089433210934))) (node (node (node (lf 1335443) (lf 8053899364) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 7305604289999667413014) (lf 1433767) (lf 1433767)) (lf 15772442819) (lf 954862086377865268)) (node (node (lf 81605370723245044590002182) (lf 1130504671606538262) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814563866) (lf 999907975236288582) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 2056381) (lf 98962757812248)) (node (node (lf 117659959222406) (lf 134703328395332) (lf 117659959222406) (lf 117659959222406)) (lf 44535120437257) (lf 3309873) (lf 819749698234925100)) (node (node (lf 55528894341157) (lf 8191246156226359771144) (lf 55528894341157) (lf 55528894341157)) (lf 52232641372183) (lf 3506547) (lf 1053942376416755766))) (node (node (node (lf 13221568645) (lf 134699301601288) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 7453376400973216923670) (lf 12550824099) (lf 12550824099)) (lf 15772442827) (lf 100064887242806)) (node (node (lf 5435957257) (lf 1130514567479771162) (lf 5435957257) (lf 5435957257)) (lf 1548461) (lf 3350935) (lf 1053958868151468056)) (node (node (lf 120409073868947) (lf 6789032397843495747592) (lf 120409073868947) (lf 120409073868947)) (lf 13624713357) (lf 3309887) (lf 1053936878858616876)) (node (node (lf 12416508041) (lf 6272568601973985820684) (lf 12416508041) (lf 12416508041)) (lf 1753300) (lf 117656804573195) (lf 102263037919290))) (node (node (node (lf 1122313) (lf 1130484879725854732) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 855774093315014692) (lf 31339772698647) (lf 31339772698647)) (lf 2056437) (lf 117657073287254)) (node (node (lf 12013723795) (lf 137999850012710) (lf 12013723795) (lf 12013723795)) (lf 12752224440) (lf 3326223) (lf 774704906270769180)) (node (node (lf 103914386186389) (lf 7231799291609604079624) (lf 103914386186389) (lf 103914386186389)) (lf 14966972615) (lf 3391829) (lf 954862085505450036)) (node (node (lf 102815948431523) (lf 882782498147827724) (lf 102815948431523) (lf 102815948431523)) (lf 14832853205) (lf 9060532248) (lf 8456552520)))) (node (node (node (node (lf 1106053) (lf 119855223963738) (lf 1106053) (lf 1106053)) (node (lf 103365704188044) (lf 7231952420594004721684) (lf 103365704188044) (lf 103365704188044)) (lf 123160269340878) (lf 954857688331354156)) (node (node (lf 9887652997285959254020) (lf 1103483073708097556) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1515577) (lf 107757508788272) (lf 1515577) (lf 1515577)) (lf 8523800679) (lf 9060728952)) (node (node (lf 30238247673875) (lf 1130512370469748792) (lf 30238247673875) (lf 30238247673875)) (lf 56630687899719) (lf 3260711) (lf 1008892086491807772)) (node (node (lf 11208532131) (lf 7010591485112017682440) (lf 11208532131) (lf 11208532131)) (lf 14698569875) (lf 3359083) (lf 100064014434358))) (node (node (node (lf 1089541) (lf 8456700006) (lf 1089541) (lf 1089541)) (node (lf 1369121227842879504) (lf 7305658333195195957270) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 195719848542244) (lf 98965107179572)) (node (node (lf 1695889) (lf 1130514567211335702) (lf 1695889) (lf 1695889)) (lf 103916399648939) (lf 137455329837244) (lf 98964502642712)) (node (node (lf 31337759285257) (lf 134703462613062) (lf 31337759285257) (lf 31337759285257)) (lf 58829979607107) (lf 3473717) (lf 837764096744439852)) (node (node (lf 12148121765) (lf 6051198665889813790732) (lf 12148121765) (lf 12148121765)) (lf 14430134423) (lf 3408249) (lf 102262635036730))) (node (node (node (lf 11074183301) (lf 1103486371437723656) (lf 11074183301) (lf 11074183301)) (node (lf 1387139475112869908) (lf 738675004505620506) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1126029114627145898) (lf 1008908580441292858)) (node (node (lf 1187977) (lf 1130496975964553252) (lf 1187977) (lf 1187977)) (lf 1564735) (lf 3227913) (lf 119854821228568)) (node (node (lf 8043618171440365453450) (lf 5534689829625983565832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 120959836651660) (lf 3227975) (lf 819754094939258932)) (node (node (lf 1515685) (lf 6272586616372495335436) (lf 1515685) (lf 1515685)) (lf 52232909840411) (lf 94567328481304) (lf 102263038083130))) (node (node (node (lf 79791760533807327459983364) (lf 1130494775330652172) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015777091751) (lf 891802891542118436) (lf 105015777091751) (lf 105015777091751)) (lf 2056439) (lf 123154362990688)) (node (node (lf 7748434236364146507923) (lf 1130511270018580522) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13356277955) (lf 3227927) (lf 8633886960198017777692)) (node (node (lf 8117414155484147122316) (lf 6789095448238279049224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 53331750363153) (lf 3539285) (lf 981883683269722164)) (node (node (lf 8633859947400709554314) (lf 7010438369321756573716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1843421) (lf 8455913483) (lf 1008922872817385556)))) (node (node (node (node (lf 1597573) (lf 119855224127578) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 855765298430066708) (lf 4228259887) (lf 4228259887)) (lf 1843423) (lf 1053936880133685292)) (node (node (lf 11610988677) (lf 1130512368053829652) (lf 11610988677) (lf 11610988677)) (node (lf 66524279119897) (lf 7305793459875714990136) (lf 66524279119897) (lf 66524279119897)) (lf 7986667575) (lf 85768752300056)) (node (node (lf 84023517438318590189256710) (lf 1103490773108179006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 963883583311200390) (lf 3391789) (lf 85769960865820)) (node (node (lf 11476983971) (lf 828737103596027912) (lf 11476983971) (lf 11476983971)) (lf 1531270608053633044) (lf 3506539) (lf 963870384271835190))) (node (node (node (lf 4630585349) (lf 1130484879457419272) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 891795194289455126) (lf 3691421747) (lf 3691421747)) (lf 65427854647335) (lf 98964502642699)) (node (node (lf 1695879) (lf 1130493676758532122) (lf 1695879) (lf 1695879)) (lf 9224227824150620029082) (lf 1040481) (lf 100063611633688)) (node (node (lf 50029859659795) (lf 138002265931850) (lf 50029859659795) (lf 50029859659795)) (lf 99740291233317385788735498) (lf 3408183) (lf 954857687458938924)) (node (node (lf 56628540137507) (lf 6789068428839538032652) (lf 56628540137507) (lf 56628540137507)) (lf 14430036119) (lf 3187075) (lf 963872582892437562))) (node (node (node (lf 73735) (lf 1103490769484300296) (lf 73735) (lf 73735)) (node (lf 103916265447573) (lf 7305739400187512029210) (lf 103916265447573) (lf 103916265447573)) (lf 974947) (lf 102263037575179)) (node (node (lf 1812127763) (lf 134701180911652) (lf 1812127763) (lf 1812127763)) (lf 12819325111) (lf 3195149) (lf 8053882904)) (node (node (lf 156132597514260) (lf 6789068426640514777096) (lf 156132597514260) (lf 156132597514260)) (lf 5436465223) (lf 3457353) (lf 837768494790950964)) (node (node (lf 1400875) (lf 7305658327697637818380) (lf 1400875) (lf 1400875)) (lf 122610379350171) (lf 102263909990424) (lf 117656200593480))) (node (node (node (lf 106507) (lf 1130514566540247052) (lf 106507) (lf 106507)) (node (lf 105015642841255) (lf 7305739406784581795878) (lf 105015642841255) (lf 105015642841255)) (lf 2056403) (lf 123154631475296)) (node (node (lf 46732801155093) (lf 1130525563669954602) (lf 46732801155093) (lf 46732801155093)) (lf 13624729795) (lf 3408153) (lf 819740902544556060)) (node (node (lf 4228112407) (lf 738665108900970504) (lf 4228112407) (lf 4228112407)) (lf 12396644407632502259728) (lf 3391835) (lf 98964503035956)) (node (node (lf 1417261) (lf 693635709696950292) (lf 1417261) (lf 1417261)) (lf 1810589) (lf 837755301926486044) (lf 116556286443604))))) (node (node (node (node (node (lf 548869) (lf 1008923972731666518) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 747678907372978196) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 69825364451415) (lf 85771236081692)) (node (node (lf 1269899) (lf 1103472078591655956) (lf 1269899) (lf 1269899)) (node (lf 135801968320663) (lf 7453376409769309945894) (lf 135801968320663) (lf 135801968320663)) (lf 9224480056518695862450) (lf 8456536075)) (node (node (lf 117110136348821) (lf 138002265882672) (lf 117110136348821) (lf 117110136348821)) (lf 1613893) (lf 3440925) (lf 954848889621086236)) (node (node (lf 1843357) (lf 7305658325498614562824) (lf 1843357) (lf 1843357)) (lf 6107619411) (lf 3391845) (lf 98964503199796))) (node (node (node (lf 1204363) (lf 1053965466160939104) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 999880487445594132) (lf 12819226795) (lf 12819226795)) (lf 6778806339) (lf 819754097556504628)) (node (node (lf 647185) (lf 1130494776001740822) (lf 647185) (lf 647185)) (node (lf 34638576050203) (lf 891820483728162884) (lf 34638576050203) (lf 34638576050203)) (lf 2056411) (lf 94566053412888)) (node (node (lf 100065692762246) (lf 1130525565012131902) (lf 100065692762246) (lf 100065692762246)) (lf 44535120453701) (lf 3211569) (lf 810742499382820908)) (node (node (lf 29140078338083) (lf 8191237149027105013768) (lf 29140078338083) (lf 29140078338083)) (lf 14295802005) (lf 3391859) (lf 100063612010550))) (node (node (node (lf 9463472261) (lf 1103473177297993736) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 7305766419586253045782) (lf 12550856883) (lf 12550856883)) (lf 199018786078794) (lf 1008906381418037302)) (node (node (lf 3288473613) (lf 1130507970409906202) (lf 3288473613) (lf 3288473613)) (lf 12685107373) (lf 3227907) (lf 8456306712)) (node (node (lf 85232590957989897410068490) (lf 6051162634893771505672) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 129207314768067) (lf 3506491) (lf 1008900882987483180)) (node (node (lf 819750800901554310) (lf 666609716033650700) (lf 819750800901554310) (lf 819750800901554310)) (lf 9076798001593970114710) (lf 9059893259) (lf 981886981804605498))) (node (node (node (lf 1237127) (lf 1103503963624030216) (lf 1237127) (lf 1237127)) (node (lf 1499191) (lf 6272640672762163413028) (lf 1499191) (lf 1499191)) (lf 679987) (lf 116556286296075)) (node (node (lf 10134659219) (lf 1130512369261789222) (lf 10134659219) (lf 10134659219)) (lf 1564861) (lf 3244303) (lf 128651317035032)) (node (node (lf 12684861595) (lf 8191020976244990836744) (lf 12684861595) (lf 12684861595)) (lf 13893198023) (lf 3244369) (lf 954862083894837300)) (node (node (lf 90067113590792198824411146) (lf 76971183046668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 9224371956933029609626) (lf 119856096296984) (lf 8053882952)))) (node (node (node (node (lf 548883) (lf 1008926171352268890) (lf 548883) (lf 548883)) (node (lf 95119165653132) (lf 828743699055116308) (lf 95119165653132) (lf 95119165653132)) (lf 1008928926708973774) (lf 819749699509993516)) (node (node (lf 80999653353768227677749252) (lf 1130496974890811412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076626847213796245654) (lf 891813885987192880) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8121147495) (lf 128652189565034)) (node (node (lf 954862087049461892) (lf 1130507972423172152) (lf 954862087049461892) (lf 954862087049461892)) (lf 116561454579844) (lf 3162407) (lf 954848891365916700)) (node (node (lf 2617548835) (lf 882780298319101960) (lf 2617548835) (lf 2617548835)) (lf 14698602707) (lf 3539301) (lf 837769594302578742))) (node (node (node (lf 1597587) (lf 128650914381924) (lf 1597587) (lf 1597587)) (node (lf 1564847) (lf 6272631657866327261206) (lf 1564847) (lf 1564847)) (lf 15772442787) (lf 981883684142137396)) (node (node (lf 1187979) (lf 1130507970141470742) (lf 1187979) (lf 1187979)) (lf 1414162721943142426) (lf 2007261) (lf 98962892029976)) (node (node (lf 13745439023113) (lf 138001863278660) (lf 13745439023113) (lf 13745439023113)) (lf 1477224663142154308) (lf 3375413) (lf 819749698637578284)) (node (node (lf 55528894275589) (lf 999873890375827464) (lf 55528894275589) (lf 55528894275589)) (lf 12618104422856248672326) (lf 3539315) (lf 1053942376819408950))) (node (node (node (lf 10000375941) (lf 137997836484616) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 891795194960723990) (lf 12550824083) (lf 12550824083)) (lf 15772442795) (lf 954865384912748602)) (node (node (lf 5436219409) (lf 137999044706330) (lf 5436219409) (lf 5436219409)) (lf 1548445) (lf 3514795) (lf 116556286296088)) (node (node (lf 837755303000948874) (lf 7231754255613330292744) (lf 837755303000948874) (lf 837755303000948874)) (lf 14832722061) (lf 3350935) (lf 1053936879261270060)) (node (node (lf 1515687) (lf 675616913140924428) (lf 1515687) (lf 1515687)) (lf 1835222) (lf 123154362793995) (lf 102262635282490))) (node (node (node (lf 40133852209157) (lf 1130485979237498892) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638307581975) (lf 7305739405685070168100) (lf 34638307581975) (lf 34638307581975)) (lf 2007267) (lf 119854821228555)) (node (node (lf 14161207443) (lf 1130525563401519142) (lf 14161207443) (lf 14161207443)) (lf 1597507) (lf 3195157) (lf 6715425576528734748700)) (node (node (lf 10537312397) (lf 7305586267904576503816) (lf 10537312397) (lf 10537312397)) (lf 1695943) (lf 3424597) (lf 963869284357554228)) (node (node (lf 129205167038635) (lf 5682272796012252938260) (lf 129205167038635) (lf 129205167038635)) (lf 1810651) (lf 9060679704) (lf 128650914381896)))) (node (node (node (node (lf 1138821) (lf 119854821326938) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 7305739396888977145876) (lf 1433647) (lf 1433647)) (lf 122610177982670) (lf 963864887586111532)) (node (node (lf 95117487743109) (lf 1130504671472320532) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772813337) (lf 108857020432432) (lf 31339772813337) (lf 31339772813337)) (lf 8523800663) (lf 8456699915)) (node (node (lf 30238650343447) (lf 1130514569493037112) (lf 30238650343447) (lf 30238650343447)) (lf 56630687883331) (lf 3309863) (lf 1008892086894460956)) (node (node (lf 11476967587) (lf 7231952413996934955016) (lf 11476967587) (lf 11476967587)) (lf 1744981) (lf 3391851) (lf 954863184614424630))) (node (node (node (lf 872488965) (lf 128651317149802) (lf 872488965) (lf 872488965)) (node (lf 1369121227842879504) (lf 765694403246637078) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1603336999258325028) (lf 98964099989515)) (node (node (lf 1433739) (lf 134700241387542) (lf 1433739) (lf 1433739)) (lf 103916399583387) (lf 8523604031) (lf 100060390408216)) (node (node (lf 1261038683667218452) (lf 138001997496390) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 12175256455500754599946) (lf 3506485) (lf 837764097147093036)) (node (node (lf 11611185285) (lf 6124985642184786214924) (lf 11611185285) (lf 11611185285)) (lf 14967038151) (lf 3449251) (lf 102263037689914))) (node (node (node (lf 13221666949) (lf 1130507969201946632) (lf 13221666949) (lf 13221666949)) (node (lf 11363446580124630417428) (lf 6272640667264605274138) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1925327) (lf 1053944576446644282)) (node (node (lf 1204243) (lf 137999715532836) (lf 1204243) (lf 1204243)) (lf 69823216705591) (lf 3293449) (lf 119855223881752)) (node (node (lf 981886983751221386) (lf 6051198663690790535176) (lf 981886983751221386) (lf 981886983751221386)) (lf 14765555852) (lf 3260743) (lf 8633895980591412068404)) (node (node (lf 1351817) (lf 693631311650439180) (lf 1351817) (lf 1351817)) (lf 1558297154224275482) (lf 98965106622488) (lf 116556286296136))) (node (node (node (lf 9740205138888510980100) (lf 1130496974353940492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015777091735) (lf 765703199339659302) (lf 105015777091735) (lf 105015777091735)) (lf 2023651) (lf 123153356161035)) (node (node (lf 1220629) (lf 1130512369530224682) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 3277079) (lf 810733702887145500)) (node (node (lf 2080595991) (lf 7231817306008113594376) (lf 2080595991) (lf 2080595991)) (lf 12396644407632502259728) (lf 3359063) (lf 1008905280631341108)) (node (node (lf 8633913991695816810634) (lf 7453160227091591118868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 15101304989) (lf 774704907143184412) (lf 1008922873220038740)))) (node (node (node (node (lf 1138823) (lf 123153356193888) (lf 1138823) (lf 1138823)) (node (lf 3154468903) (lf 7305793440084505690132) (lf 3154468903) (lf 3154468903)) (lf 1843421) (lf 94567060668460)) (node (node (lf 11611119757) (lf 1130514567077117972) (lf 11611119757) (lf 11611119757)) (node (lf 12416639157) (lf 882806687403638840) (lf 12416639157) (lf 12416639157)) (lf 16577650871) (lf 1053928081825431576)) (node (node (lf 84023517546404981246148614) (lf 1130512370872401982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 113263053914246) (lf 3457325) (lf 1053928082765594652)) (node (node (lf 12013887651) (lf 8191183105831576469512) (lf 12013887651) (lf 12013887651)) (lf 186922681532436) (lf 3539307) (lf 981884782378696758))) (node (node (node (lf 1409392645) (lf 1103464381204840456) (lf 1409392645) (lf 1409392645)) (node (lf 3959857203) (lf 7010591492808599076886) (lf 3959857203) (lf 3959857203)) (lf 1612353544697692230) (lf 837769595577647158)) (node (node (lf 1695919) (lf 1130494776270176282) (lf 1695919) (lf 1695919)) (lf 9224227824150619963546) (lf 991329) (lf 100064014286872)) (node (node (lf 50031738740763) (lf 1130525565817438282) (lf 50031738740763) (lf 50031738740763)) (lf 14698537163) (lf 3359035) (lf 963864886311043116)) (node (node (lf 10846928735012479320070) (lf 7010429357724455305228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 16577650839) (lf 3219847) (lf 8265123232001670463546))) (node (node (node (lf 188423) (lf 1130512367248523272) (lf 188423) (lf 188423)) (node (lf 101716973625493) (lf 828746999200677914) (lf 101716973625493) (lf 101716973625493)) (lf 974931) (lf 8053653511)) (node (node (lf 3422740499) (lf 1130525563267301412) (lf 3422740499) (lf 3422740499)) (lf 12819325103) (lf 3244301) (lf 8456536088)) (node (node (lf 1279038238836817932) (lf 7010429355525432049672) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 6376005711) (lf 3195211) (lf 837768495193604148)) (node (node (lf 32438747504683) (lf 765688905688498188) (lf 32438747504683) (lf 32438747504683)) (lf 121510733373595) (lf 9060286488) (lf 119854821228616))) (node (node (node (lf 221195) (lf 137998105182220) (lf 221195) (lf 221195)) (node (lf 100617327796375) (lf 828753596270444582) (lf 100617327796375) (lf 100617327796375)) (lf 2056371) (lf 9060679780)) (node (node (lf 46732801187861) (lf 138001057775664) (lf 46732801187861) (lf 46732801187861)) (lf 14161600707) (lf 3522841) (lf 837755300651417628)) (node (node (lf 6375596055) (lf 6789140484234552836104) (lf 6375596055) (lf 6375596055)) (lf 1513262256791027728) (lf 3490139) (lf 98964100399156)) (node (node (lf 26941055131685) (lf 6789095454835348815892) (lf 26941055131685) (lf 26941055131685)) (lf 1826911) (lf 954848891969896476) (lf 1053958869091172436))))))
set_option maxRecDepth 524288 in
private def p19969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11e02380d100f52e260fe88c710ae2f8c43d80d102ca2e22277c4a709522f744638087163622bc0ab8b4901d221ec44c80c5025e2f8402e807309a616fc277810110f62f8e10089008203021c25384a902aa2264080815902a5055604384a7095205525f0c087094e12a401b803910f622640aac0e902d605525eec1dd17b612945ef81fd118608045ee887097bf0a84151875697bb12b4236847f094a23145e9888504c604d43584bdb845e12b4236847f094a2f3458d8bd7175a098c44988ab11fe04c43584bd9969221e25ebcb1b08fe11d4254822f175a0b8c1478b49039621ca5eac24105ae0aaa5e9c0d316292f4627785bf09a52b0656088428ad31d0c203873e814f12a411782e316420ba4263822f08fe11d42528267051e029c19bc36f08b5029e58d8b5711aa2e0c2b480a7019e23ec5b7836b06e223b44678943127a24dc58f82f307aa145c2c08561066d2dbe252845a91ab086410d88e08ad32e0c58d8b57046214a42d885130ad2235458f88bf094a116c5e5837117a123565c188e1037e063c0eb88d48ad308c429485b10a2613545c18b570ad22c7c0df884b11ee00145c680768ad308c429685810ad22e0c45f88e716de21225e8c17b11dd2dbe47684a706ba0cac58c837d02f6106447788a586e2104a263c22f094a12a417182670502116c1b78371039607445aa88a5047614a42d884c709ea2d4410c8bd096a3017c47e88f716de05fc5a84bd180be08bc252845b06e20dbc1b5808117962d6c0bf8b0f127621a446f893f01ae064401d8bcf85e6004a452cb551152086411988b9116614a445288410656018c2d8803b09aa01da5dcc36506c62ee25e6c0e9161d2eb62548bac84ef019c13b4bcb894a116c1ac8b1884ef09dc0934bb1847e2ec25dec0ad166e146a439cbbd10e621da5e4c4a7094a23e457188f6978f022411384a9094a07dc0fe8b4c978b02b45afcb5f163d2f0e2d88512978322a4447884b025e046a5dfc0cb018e20e25dec205040223525ddc5b109a92e860308ba0977323a457188e6976f017c0568b6102452ed625383ab075a105c4774bb3819e02b25d8c25316020aaa5d7c5c50a7d2eb615082e29757129c2528ae3126d2e9e0c98ba6975300fc5b44ba783d22e9628d8b65046921ce0ff8872974701245644ba1807201ca5cfc4a908fe11d4174828f05c52e762df84dc9737099c58f4b9989761f425cbc93716f6250a594c43508d22ca42c24b95815a138c261c4c31727149411c4b918b7e146a5afcb5f0a252dee1b68b7a90ff033c063887e971f138c2de84da971b0cac47d4b8b818e081411a4b89810a011c05044cd8ab602b426684ec970f139c0564b858b6215525c1c06100c6239a5c0c18d03f52dfe066890a96fb07ec4784b7b894e2dd25bcc02d03f52dde03084a9094a06fc58f818d11e2089c0fd4b758782105a58dc08716352dce179833896e32b8c49d4b6f81ae037458788c096db232c57188cc8993017c0658133015a138c27384c30992134427a8b6b80e6000c08d4b69811e08c45b3c4dd16cb16fc2934b5d96ba02b25b1c5b109e92d8627a8b5f8b62139a5aec4e915aa046a11bc2370997132c2964b5b96b223440bf88a296b305dc0bd88ba96af01fc04088c096ab033c0658864962b02140b78b1496a716f42784b1780e602b458b84d096a30eb409145038b42140a5a7c4a9094a06740fd4b4d8436018458c4b2d965a143a5a5c17702352d260b28b34968f00e409a8072968b099c56ec23115ba06fa5a1c5bd0a1d2d062df8500967f12b425484a5042208540448227167b065c0fd4b3b8b7a154a200c35d00c605ec05684e309ce130c26485650aaa0ddc2008318967302b42808b378b7e1392593c0ad164e13aa59ac4a9094e2cce0438152962711fc23a806700d20a3c5894b31823601cc597c4f1165b16f42684b2b8b7e13ba594c5c50b492c8625484a501122c82569c08b15a52c9e0df8b258996145a2cbc5c10b2d2c8e28b80ad099613aa58dc4a9094e2c6a590c22703ed2c7e0c981be963b10742094b1b81d6055a58cc231015a149458bc5bd09c52c5602780a0962712a405d82e2962302cc1714b0f8952129c586c08702ad2c06580853e961704ec0ae4b098b6a14c62e08530960b122c5824b0789360c541d74b05848a098a581c249006514ee2e2853a960317142974aff870a0e6a2d4c11904e115be2d484688a0f141c2db856e8af715ec2e2850495fb0f5c155857f0b06151a57dc5c50af52be62b585778b8a15da57bc25515eb14dc267c4cf0ae60e6a579c5070a6716dc2994af1870e0f5a577c02d005e10c2576c2cf09692bae11381f295d308940fa4ae7857a2b6c0448197044e07d2572c3f303152b8e045836705fa0d22570c48b05460b2c1304adf81ce042256ec50f0b7a1492160c4a9058e0b0256dc4a905812b6616684b495af02d40c545578aae2b562d084f6833706640cd8486863b01ac1b3831c95a70da41a44ad186e20302567c3f506a52b361ad837a959703540c54ac981aa01ee032807a958f0fd41ab4ac5894a12a43e94ac386ee154c2de8564958321841ea8868957f01ac17a831e957b0ff416984b4957711f423882cf15730ff425a4ab7845207da55ac19d03e5161e2e08586956711f42388ab187ea12d22e1c5c50b852abe0ce8225038d) (ReplayFast.packedGroup 6 0x19c5f98bff17d208bc1ea813f00fe12ac25384a517ce2fe45fec08b06d60d2406082f701a60d5a5fcc93d06be2ff25f3cbff00ce2fcc1ea813f17f22f9c1af8bf712792ffe09f83d500ce2fcc1b28bf900fe129c2528bfd01160dac1a482ef17fe085c1178bef12492ffe252807f027e0f541b28bfd0116129c1b584ab06920bdc1ab806717f52ff602e84a9124224f411780cd05c6099c14088e9178b087c5e24bf980ce12ac25384a517f2022c1b58bf7069223cc17b822f06ae2fee06980c097f301fc25284a911f2248449e8089044e2d3632b81f7019a23a40fe8b4d120d2fce1ea82a717e62f9c114833717ef12a404484a5045207ec01884a717eb0dac1a44337894a0cdc4994bf3854e04fc5bec36507aa01fc25584a7094a2fb4045836b069200c417782f706ae2df40698bef01822fc611488fa97db017425284a911f224f40448657045203345f64bef80fe1006066832b08012df625284a9042e08745be4bed83f60cac47481970446236c5efc0ad00762f7a276c4ed01592fae45d83d511692fa625384a5123e249c57183d512412f9e5e483d511f92f960568bdf89c616f4268807697b304bc08e4bd1875a22d25dcc0ad09c616f4268805d007a0ca403b4ba7869223e219ac221054e003c0088147066a07aa5d2c1ff04612e661d68bb6971f138c0564b8989aa16c429482389703001403b4b73972a2dc647f821d11e52db625384a506c60d945b64b6b8472241a5a7cb71127d2c8e59181c0967b17042d3c5a708d12cde5cf8926958b01745624b3186b62c62589c3b7123d2c2602e807888230eac20c8410958b00ec039490f8436230a47fc2210432240243ac037007221d40aa888a917b129c2528bb8915b017443885810a2e06fc0068005166121c602e84d709f22daa3d7c90104de22aa3c6c013015a2cdc2624769894a12a446b88f101122cf2399c067077604a22adc54f0ab51cae58482428e172e3c05646f589ca02b2366c8f1054e2402358c0890cad1a7e02e80c50d3d1a9609788968d3f023c03a8bbb09bd1a4e25f87e48d2302040f34657894a12a432b45418b82150232bc19d044a07ea30ec61d0d621da407d86f48c3b187407c80fd0e15187636680ff0d3d15f65f288368adb17042be44eb89d602b22b0c8c7163622ba277c8a3179a2202263c8ad163623120f4c5c10ad9077e11f8254820308fc15540d181a2077c0f484ef0202054e48084a7094a12a40ab8153169200b4074815910f6226403e80c7007e023c26e85bf0a4e08c410b821903f623ca080cb1b095a131c08082ed1692075410a44c788fe11d45c441e981a2077c463861d0202230c10e84ad05da131c4608b570ac2083445f81d30326210c0f480cb1749131e11484c68c3b131c0ef847f08ea0714150828a898f077c068861d098e22fa30ec4ef095a2d3c5ed8561918e12b4080820d0a7f07241764101894a12a40808732898f034427781df095a0bb415084c689df12b42528089010a084430e44c79186077c463821d01a213bc263850f0b7a149411880cf119d13be29f81df118e034425684a509520b5c137874f0d2213ba29fc1df118e034425684a509521ccc32b878d04de13be4518127005a07ec0ea820c898f018425284a9163e06fc5c088c083bf03440ef88c3098e22fc10d8061014e2cfc042822f094a12a41748b1301a60b8c060826706d623344678083019e2e9c11888c10a5207ec2d8818d0a2606fa263c0a7167e02141178b4f098d077e11784ad08fe11d425284a9010e2c6c3d78bcd161e2eb4016828f03f62d2426382110d4a22ac449813111fd04063a782d70e55034606884a509522e6456240d183fa11fc23a80d1164213bc0808b1b0f5e2f5c1478bd911e2080c0e588d6820307f40688b2111822fa40fe80d1164223040ef84ef045e040425488bd0a7e0b8c14088bf00c22c7c28b85810ac207f45908b5711822c4c11788c3040221c404280d301820d641b5836f119a2dcc465453f845e11fc23a84a905c6072c14744ef85d20342121c23f04a503460688901020203444638b1b115e07f43ab88f3048614fc2e2852f03fe080443d815511320364277823f04a60a545f1410181a2090c29f85c50a5e07f4256826704821a4c3d7875711e6040447282ed0392243c46c410184ce1ebc0fe875711e62c6c457826d0202243e0ff89008eaf021c25284a90ead0406487808703fa129425488d904a6074c42b8901020221ec10088f3032e07e2080c0cb17c22c6c4578155113203640978ba117a204025eec4bb0f051ebe254846c8d27099c06884a9118e11b611782e281a307f425284a901a211b413382d70d261a445f388c103f200b40ce88bf04de049c451475783f200b4587446d85aa12b417682a1094a2f743d74243894a090c16a80d1055e090411f8beb17be2c6c04384ad08da129c23f8475094a12a4146875704c603a40ab4beb83fa129425488c1156f022455b44c3963e130c2874bdb85420bb2068cbdb01a2075416a8be297d307fc4614bdb97b60b5c5f3c087094e1294254883702a6061c5f2c4bf10512f6e16a8bda97c712b41764bdb895a0bb458d8bdb094a0a845eec4bb0f592f6e23f8475094a1ebc5c4c2a10519090e15582ad0486090411f84ef83ba13bc5c48bdb1086011c43882011185034646181ff1179)) (q (ReplayFast.packedGroup 6 0x65c58a88e51202236410d8bde962b0cac03f805d169a02b427185bd0aca106c1be4877865601fc02e823591fe0cda01bc0b500fe017447888f3043a02b427185bd09a2149403b8235006e00e40fe8877162a223a5f7c36f126d2fb61b88942801f0c6400782f3024622d23dfc4a709521f1c3df84030f752f1648f88f7178a24ea5f5c17902f6249a5e7c21f163d2f1615384b70f8d2eae2df855e969f129c252835f06b62d3a5bec147000601da589c05d09ca139c2df85b10a02155418c8179003e01fc00782f3028e0a9c5f6401f90e2007a561c0ad16c204721bbc21708b5007e1bb801f066b12945b5401f9586007c2538377082e0cd45894ac395860ddc19a84a5124a2dae117845a959b02b427184e70b7a16c42688555179e0c62561c4a7003e0ddc2098419082e0eac19a892f86560d7402e8b6f045e2b0c18c82ef05e6143c49048f585020b8a287c4a7094a0dfe045834886ef0dc400f433590e20cd41bb808b094e129400f836906920bdc571892b0826106449b803d00ba0cb403b84d50b62159c1bf437786ee007c19a836911ea12941ae8b6b0823022c25384a506d20d2417b82ef005e0094110807f00ba23b44978193007a0ca403b84d10b7a13042878013163e0374133812711710dde253801f066a0da42098419082e0eac04584a506920bdc1778ae311ea08840bc807f00ba02b427184e70b7a16c42b28555082224ac5d5832d06ed104602e841106320ca44974335803e129c19a8359082e2df456683b712652b3600f833516fa0d6c2538359082e0edc49b4335866a23d4110801f094e0dc420b83ab16fe2f1456688df12662dec45a4acd894e007c1b884130832105c1d588f5044201fc0bc805d015a138c2de856507fe2f1446f8acd17d32e5c45c48df82f201fc46f4bcf800e01da5b5c22d08b50cd647a822100fe05e402e80ad09c616f42928b6b11ea088403f817900ba02b427385b10aaa13942df851b0a02138c2de85650a4a007c19a84110472242a208c05d094e0cac18c841106ed23d600f8bcf11ea2fdc5f3c33117922e361ae88fa91eb2fdc25383690826106404584a506920bdc1778331179223d45c683290aa616f42b2837711f52f3e498801e971b0174253841707562e3418c4bc5894e239c1b68bb9876e105a498c37112622dfe1168b6e9263129c1b88417169a24c41db8b7e970309bc4564b7f96fa24cc1ad893696fb0d841ae893c969b087411188e292630dc40bc807f00ba129405684e70b6215544988b4d127e23da5a6c4a706e2105c1d5817900fe2dec59b88e111be22a259bc4a5127f08a422d4931894e0dc420b83ab00ba12945f682f306320cac5f8845a91bf03741378bb690e3032c5bf452d806e024a09ec05d163d007e25384a5003e04f40458ae306d60d2449d82f7126200f4194894300fe0174066835d16de085c117892702f22f9209ec01f127e01fc02e8943019a0d6c09e8217045e24344938179172904f65b7801f127e250c066805d095202e41b7893b05e60cac296892705c6099c09e88fd10e202ac5ac828111de130c48648718656007c49f80cd00fe0174438835b066d21c610c890c827b12a417182671286033403f805d094a195c0fd88ef031a065c46f803b00ee13442de84c1002604f45e2452d803e0dbc49d832b01720d6c066807f00ba05e425588fd04420cde056833709c512ae02e84a50952195c0fd88ef032e088c5ef88de8283032c0628878803f007c10b80bf016e0f540bd807f00ba129c252814115c60d2417782f70956242c49b892f01960d945dc44ab82f601fc02e80cd06be2fbc056892b09c60cb419bc5bd0aca0de20a0c05d127a241c066835f1729007e5b7801f02820f540bd807f09520d641b7836b126624845fc893d05c62fac066826701ba0eb45db8219120d05061ea817b094a116c03f84a5095202e41ac836b127a2d3447c401f97e60504110887107aa05ec00f807f00ba12945f5893d01ba03341af80ad09c613942de85bf09a2140428d814308b624f406680b9016a0dbc499832b0a5a12ac0f3414187aa05ec03f84a7094a050419b891781160dac012834890e3019c00f833704422fcc252845b00fe0f5449e80cd02f601741af80ad09ce16c42aa84e50b7e146c28084e30b7a134403380b9016a0dbc499832b0a5a079c255814301ae003c18c83ab025114b602e8b808957056425581fd080202840298350880312ac1a9433787aa05ec03f814117ee2df45e44141927a0d7c5f68336803f04fc0a08be7003e10041178bcf124d100645d84a9179e249c1718267166e0ba4358890d123623f40658133043221c42c0852d0471007e00f807f094e129448b808b06d60d241778bfd042e08bc492840117d12ff648b8bf386d62dba48bc01f07aa2f9c09f807f09522fac490893d045e0b8c1af8267173e0ba43588907122e23e45d3c2190991007e1ea84a7094a12a41538bf30046007c01280bb017a07ec5d34be7828204fc254806717ce2f3c493822f05c60a04477822f09520b8c133805d0956129c2528943019a2f145fe893e978b250c03f835b17fe2f1447e4bff92860d6c03f8bc712192f3e03f84a509520a9c47e80890cae08a45fb81fb11de24fc0c681970446237c01d894300ba1294066835b015a139422d85bf06de13145e7893a97cf) (q (ReplayFast.packedGroup 6 0x2b41ad833686fb007c03680b9010e2c6c0a084a70952055c0748b6f04522d3402e833511c221d4453888b11de020409788bd162d0cd600f806d0172021c58d8141094e12a40ab802101d200bc5a6831f11660cd444e40b9969a003c25388cd11962ee400780831186032c02e803711a22db45ca406d803e2dfc00f806d163608ec0a084a70952021c0ab80e9169a2dbc11480b911d222d444f833584de04bc456423b801e129c58e803682832d240a040b985e60d840418b4d094e12a4043815701d2035c58d805d015a138c27284e70b7a16fc2d884d1098a13d428980b90476229c4458bb517b108ee25384a9010e055c07480d7163601740c98013007222041378b1e8173129c254808702ae03a458d888f11520cd4470406d803e003c466800f1186129c58e800f06c2020c10e80cb00ba00dc5ca401f801e017425384a5095202e405f835906e20dbc438803704762c6c0ab802d01d207ec19d801f126622cc44e8083007204bc58b401f895202fc05c84a70476055c0168b1b017a01b400f433b91fe2dc4478406d88fe11d40e381cf0519007e25480bf094a02e4253823b02ae00b40fd80e901ae2c6c0078371006e21c41ac805d169a01b404080ad09c616f42688337003e23a445a8335113d0cde43888ed1172228419ac12f1741007e1ac8b4d001e0dc401b8871003d08ee0078371006e21c41b783591186233446788cb043a007a11ac081176d01b61ac80bf0172017403680e511c222a4041826f015a2d845e041e584462382072c00f094e129425488cd11f22de40ab403782fa060445d8b1b11a1007e041832b00ba0cda007c871006e003c252835916d5003e072803706b2003c00f84a708fe11d425284a9124a2dfc15388ed03ca24dc571893d06c62fa45cb826f05261e220f2c03706b22dfc007836106ca24f4208894281cb00dc07188f3171a2f241988363126223f2071c359166d00de01b80e3001e12a411782e301ca08640f2826700fe23b41408b7f11722fbc5f680dd02ee2e620f2c0e301ca086401b84a9028b08bc1718267027b017426140e5806e08bc071800f09520b8c133805d094a23ec0448657164207ec47681fd031a086c56e4037806e1ac400780e500fe01745b980e2806f003c01b80e582f2249201bc03711fe0794071403781c6003c25284a911da23ec4928223011208a40fb817903fa00da071c90b001f007c253847f08ea1294254800f06b20d741ad8b4f16fe0cd40728ae316f6248447480e3126103961ae835b06b2007c25384a50952247c499808b06922fdc5f382f7054e24ac19687b281c70a4c45a82a704de1e2201bc07f00ba2c62007c00f00fe04e42548037045e0b8c133807901c61ac45bf827505020dc41b7891516b622cc5d388f681c701e419a84a9045e0b8c133807f00ba0dc41b788e71276086c0bd8bc7015a2d7c47b4079920a0dbc19a4037801e007c25384a9006e1ac45bf837106de2f1201bc00f006e129c03c80e302f205dc5f5891f16ea22ba071c00f006e01e400f807f00ba129c25280e3123e23945718b370436248447980ad09ca16fc22d85010abe02dc0598b1903fa08040ff887b11b2014405081590676078c0a240e3801e00dc10e81e480f301fc02e837106de2fac473891f04462e5201bc01f00fe017425384a509522404482817915c60dbc59b890716fe23c43668b4d0f861f1c05684450f82139424a85bf087e14042c981470b82039407185a6801f003c2528b6b001e2dfc253803702f22fac20b8413075610644974037801e0cac03f805d094a04f447f80ad09c6139427385bd0b7e16c426885010aaa144c01b82a711ca2c7c03b807904ce001c22d831901760eac08c812d115d04f609e8235169a086c4724235827a079603f805d172904f648088f117ee24c458a890c806f007c03f805d16f9003e01b80bf09520dc40078beb11ea2d62007c36b06e200dc35880bf06560c4400f805d094e11d425284a908fa04f4171826704ea0a041e38235001e086411d880503ca1eea007c32b00fe017405684e70b62155427a800f04760df448d84c911750df62558bd0847724341d688aa846b0c4447e88f911520bcc5a883ad09f6156c18c413d865601fc02e823506d60dc401b86b10656007c03f805d094e23cc47e88f1043a02b42718b130b7a15941be84030fc100de05f805d09520dc401b80ab02f62fac477890d05c6099c09e84c311f904f605f80b9094a12a40fd81f7031a07f456e403786e202fc03f805d095200dc1718267027a23bc486821b015a2d7c5bb413d8476077409e88d5043e238a09ec23b017e12a401b82e304ce0dac03f805d015a139c2d8851310ee12ac09e88e8895701fc02e80ad09ce16c42aa84e50b7e157c27185bd0aca0cac00f82f3067a0c641d58bcb03c60df420c87be847712a405f803706d602e4195807f00ba129425581fb03ee00b40cb81fd16ee154c10d88d3007601dc26a85b10a5208ea2a9c0bf017a0174483876905e600ec03b84d10b7a154c18c83ab075a04a44554b77894a02fc05c84a9095607dc0fe805d015a139c2d88513163221de05f84a905c6099c05c8b7711c512ae02e88f111c2086c5ca403786e202fc05c832b003e01fc25384a9006e249c25588fd054e1eca01bc0bf01720cac03f805d094a12a443b803703f6) (ReplayFast.packedGroup 6 0x48e02f8122823f017c08f412180be048208dc05f0235024603e809083d702040f5433d81060cf2286c5b70add142e2db85888a13170428e45018b62143227fc5bd171d11562de845489f715442a444f78aa214e227ac5510a4513c62a8850a89df154427f44e98b0615fa273c5830af113962c1857289c7160c28444e18b46166a26ec5a30ab913562d1858a8957171425544c78b8a1652262c5c50b21004e2df801288d316bc23444c38b5a11a2260c5ab08d112ae2d284688027131400944558982004a222c2a702f2088416c441180c22f3a201c0dd00be2d2a200c22f17590fa60448ae887cf022457541c780d2071a0fdc08903f507ce04481f283eb02240fa43e581122ad20fcc08903f10af625482bc87c7129c1f243a9894a11521bec4a707cd0d2625383e88677129c1f1431f80d60c7a096c0670259028604280a08257019c095412980ce04a219bc4890751098e245826284cb122c132426189160982161c4a905850afe25482be857712a415d4151810e05420a7c087029d0c860358320864701ac191431d85fa0c7219ac04d15910cce0348aae864b003c4344279801e219211dc00f10bd087e007885a8417003c42941f7801e213a0f3c00f10950796007884883c3003c42241d3801e21020e6c00f107907060078838831b003c4214157801e215a0a9c20b0969051621680328283168c28f412797122e82072c2cd041902e60338126815b2d9428d404b80962b22051c41d031502560358324811f16042a6407989660bb2021c26d115900de2a78562803f12b417680371636003c00f88611242241c45a81cd03a62d3402f88e911b609bc0c781bf0a2e16042708b49166a21f40ac807d018e0814020808e803f04e40688b1b010e12b423f8475010601e40e681d30526028c5a48b35042a05640b18757003e02b40218873030e054c04184a702fa21fc58c835906c60ccc20988ef04de1ca2021c01f0146020c471889310f2235c47887af0086080c0c781bf0a2e16042708094815b22ac437888110e6031c5d44079801e215c0418b3502c605645a48b1b001e213c4208bbf107220f410e805f02fa00fc056808f09ba16fc272807910c902b600781fd04021d5c42540a380be01844534037801e12b401b80ad0146210a056c037001e12b405680a310ad02b601b84ad014602b415380370d6212b4072853f001e213c25684a70952211410680b8823b01a413c812681cb003c19b8ac0815b00dc358800f095a212c051c1cd05d901465de81ea806f00dc25380a2806f01444668083118e22fc5a688cf118e00dc461806111a202b427185bd0a4a033c11c405180a212b4176800f03b2215a071c1ff163102e60ff873080db01840e04051895a12940288089045212a40fb81fb032e08540698023169a05e403f80e301820dbc5c180b900da12a411484a5011207dc0fe8b55163102e6007884f00db07645f14051801e01440368860815b033c1af80ac815313a4056405180da0142051c371163901e61ad8bb280db011c2004051969a05e403f800f10922194425884f00c2033c1ad82a7032602b427285bf0a02146c0f381fd040207fc41c8845010a01445e980d3107a028406d81590285007e00f8221043e239200fc1e511e5003e00f800f0d6201e45a48b3f0152003c00f8079010e08ac0348b3509520b8c0c180c106e20a0403688ab02fe243203cc01f001e12a411582e3050201b419b8b5a801f003c19a801e801f01b405180ab003e003c02e84a5095222fc461807901122c8411381fb03fa0b8c0c68b4480f3003c03680a30156007c2548145118101b603c811d00f2022c25384a5095201b40ab802f069202fc0a0406d80f2003c45f88c3043601b203cc871003e02e4254822b05c60a0435880e504762cd45e6815916922cfc19d807901532f5c05340798152007c00780d1112623c443c8079121600e409781e106561a7a19dc8ab043222a211dc00f1182086446140e5803e02e4254822b00d20174253823b010e2cd40ab8bcd01ae060c0608359067602b4040808301c90cee00f84a904560b8c13a826700ba138c27385bd0b62134427a833b023604cc352433b803e12a411582e3050209d4007805d09de2d1c263423b803e02e4254822b05c60a0413a82670d62003c5ab88c51146230c11d84c8817321c400f80b9042e0cec58d8b9e8677003c48788be8173007c05c8335845e050658d8b9f003d02e600788c3119a22fc05c835b119d02e600788cd0106007c02e84a9015a2f1c27388c10b6208bc2898b9b05c5007e00784a7094a12a400f88c7010e055c01780b917ea248205cc00f003e158446384a70952021c0ab80e9113204bc0a08be1010602e447286b1067608ec19a817f124e0cde1b88b7e866b017458b423b86b22dfa05cc083001e007c2b088c7094e12a4043815701d222640978b3502b205045f08ba109a616fc26e8b49012221ea00fc01f017204761b58b7e8173007c00780b9006e0da411d40b9803e2d34036c4a5094e2b8c007805d06d62fdc287802f05ee2c3c46488c311962d5c01e8329019601dc26885bd09c602b41ae88ce803f007c5bf801f0476007c03680b9010e2c6c0a084a70952055c0748b6f0452035c5a6805d06fa105c1d5833511c2229c44588e9010204bc08e84f109ee16f42d084d109d2)))) (q (q (ReplayFast.packedGroup 6 0x117e22f846115ed182e1c7833b05fa0f1a300c3090f7d0d561a283548bfb0b4c04f82108bef109421a85d98f86163a05bc0b70cf1175604580850056005c3054463897619f205bc4b3016d0ec62728398841f0ff41a940b7841e02dc17182ec84e30fd433c420f90f20a5410783b10bb2223c30782a30bee09c41fd846284e318342ea8241004e005c04480870c2a043c07e82550a5e14dc29d84e504e218041cd45f7854618342ea8241052a17dc30a8611113917de2fe84638bc61864151860d0baa021c2fb846301f204ec4f781190c2e12fc1e4861a8c23022c0438381070a0d2430c460b861e0d52300c3850c2e12fc44045fd830e21fa2eec4350bb7135429a45d98762223c30845d3847a03e412a4595847a0952231c027002e0a8c08443b1841e21e42e9863f09260a540458027002e022415185dd0c5208f423181090bfa03e412a852f0a6e15dc27284bf0caa165432785e30ca60f243288119070e0ec44f889f707aa22aa2cac08b073620e41c286510b2a194a231c18708c5174e10788790ba6061c32382a305d2176404280890bb618040e7860b040a273413789da8c1728dc1378a768c0302140448a8b040a27822edc2a305d2176404485db039e18022edc1fd002e00a40dc45d983fa021400b80290bb20a9c45181b910f917660fe80170052176a2e9c2a303fa083c3168879002e00a4174860b0bb2174c2edc8990372227a2e9c027002e0424042813b054e174c4df820114211766057818b05d60ba401380170212022404385d90c4e176c07c888d13f604ec32185e787d612d22ecc027002e04240428089010e22b409d88a70ba626e410285d88ba7174c2f185e701f218ba2ecc5d9141a280413781c9140922b64ea8a2914b2296c137820514ae072452948ab810a021c4d9820113f9229e042808913be056c50448a3840607fc4f24899810a021c10181ff13ad21f64ec820114d919e6045808506a519c621284348c5b02dc04582e3003d18065358a2f04de299a2fdc42503c61122138c24104e1178e045808707da22622ecc67105d227d22e9c5d30bf6176407f85e28bf703ec07c862c8ba7174c2fd80fd0c0109c624e811904e219c64f882a713dd19b624e85a8841f196c10788a30c0e04ec338866d07d619e2336c65b041e228c303813b0ce21934045808710fa0df41a4866d07fe0e041c58669114e17c2454c53709ca20e2453c49d023203ec1d88af90735228e3268241059e0a540458085004e005c04382a30be218e4174801f114605d408784890969228e1fd83f10cd219c4450c385113b03f457b489389ee15d2107c8930c0e0a8c31c889d041e188c44f81ad0d05227e0428089010e274c529820114a922761518017005206e4167869891330e2c1a4420f810a02241074893912605640428027002e022404382a30be2042431c80f9136627f410089fa9127188c447c2cd0d33021404482108cf319e425e8698911713842a24881811618642ca861a90ff12fc30d460b8976182a3c4c48b0f1121f6045808710f70e3c1a44879804e02e2323c4bf0c8d1496292827088c712fc32a43af88ba118c1d7419f833e0684243445580c2063c22a487786fe0fbc088487581060d8c27f4873844606045c341b1831e06c2438c2b9029d21be50c832d142921a61b7832290cb065c0f9486185d22a4a394c38f0e51217e212843689bf034c4e342fb85f6137a42dc089044e030242bc05f1585214e02c8032909f0b34348c09b042102b610c8231015a1a42425c0eb025521261db836d06450bf61b382fc908b0ae41f3484382e212d2420c2dd048e0aea41ec423086920e61c1839a900b13142c247c788462ca2283c3f3096904461c783e281d303a40a7410d82220064086415f8a0e057a17ec2fd063d1f0e27b82528f830d142ca47bf83d2161c219846307311eee1c583368f67127c1e347af893e0a323c4c2cb09691da658081de8eaf0fbc1a2833a8e630fc4394c14b07c5041608283368d9b0b1c25a46a585ce12d20c2c18501811a7e271865781fe057a2e2c4f5040d17065d785048b7f07bc15d45bd847e0aba2dbc0830102112e212844a8b630e141ec45af810a2fea2d6c3ef069116ae1bf82f7158d031606680c50196279a2d3c5a712d606044b945a782fa05fc4d245a581d602e22d1c40d071e0cea2d0c0eb029d046e135811a8b3705f4137811a8b2b0e3c1f58409067516460a78b3301e60cea2c5c07f00c2088c0bc8b26828b10bc0a245898862121a2c1c3fb09690c0618082ff090d16062ad831880a3020411082a700a115fe1fa83508af3063c5628573965a06fa2b7c0670181158e15381790285158622b80c08abf0be4187455d845e2b42093c21b024d155617a83b706da02522a9c23f055115461d681228a9f0bd404a454d87f212d22a4cbbb00ed14fe255852e8a730dbc060417382e60282273c4e709850bee5dd8072846f08dc26b42f985f60be4243440380e62cbc201452d843208e2292c53b0a5d0a4610d80c7008208142924289851211ec148452580fa2da2291c061164504f610d813c8a3f088c46f451d87f62b9228dc4a915cd145e03e852c8a27003c560407780ba01da039c05d00e501d602e8074828701fc0a141bf80c206fa049c07d0125051e03f81468673020c19c431980c60c6218dc0630635) (ReplayFast.packedGroup 6 0x6ae15185d0822b0fbc1a940e180d60194007899901c204520b3c0b1002a082405041638102064c009411580d60194033896f01b2058c4d5806500d6019c4b782e9134605f403489871322086c1378115019e059c5db851f00fa25e40b2895082cf193c032806b10ba08ec05e835f06b626b44d4841307b612d20b1c06500d6019c4b780d9030e0456034806b00ca261c033896f0162008405189ad05d205fc4c889a31356086c067826f06be147c5db89790b9217340d5814e821700840b382b3029d0386070841f00d601944cc885d04761f0a070c3ab079d037e1e883cf018b0fe41c48336801f003c0de806b00ca0c4c08a83ff00ce003c03281bd04ba037c05882e90b4e062c0b7816302b2193c035806907a20f3c1d083c708f60af40ea810b06ca097c1b98231018a03821b9c953064e253a12fc98f064e264a118c07d00b6086c063843b1631042e035806900ca261c4c889510522260206fc00f037a0454035806506e6037c08582310476097c4b142318462042c06f825f04b90dce00781bd063701ac03283139332265c193899c8217008400a83f307ee042c12ec0650d362592118c3ff017a01ac0338065004a008423e8475094e074c2878b0f078e0eb4289866a81bf0194010801509161224087883a818b0c9c4c4400f81be0cb4062800f037a01ac51185170462097212fc5e5096908c60108015074a042c1fb83d08127081404940df818a003c0de811500d62a7450f892901be179455840df80d62a9c1af80cd079e0eac03580691506019c52480b103160ba40b18374818b03142ef81bd06520cac0338a4b00e20314118832b065204541b281bd00d205fc1d685cd03aa2a145398a95031e037a118c32b037a01ac43e40c586560ca40de8a2106560ca40de8a9f04620cac19481bd00d22a1454f83ab004200541e4810b021e097c539818f022a0cac19481bd00ce292c0bf8069150a0d940b1816f14ca031454a807f01bf037c1898522837b009400a83730ca9037e10d80cb00b619145c3806f170a037c18d800d037a2eda32ac655004a005418783a300ca07340d387c28deb063c0df46738aea13dc12d465580d6019438583a70ca7257450b832b14311916065821b09fe215c268800300e518c605e80250a1e17a6174801e8a2f24d4196892885f7032c035806914d2277401d820505f6145a2f2c021002a19522e7c2cd042910ee05d8065004607f40f9843b128e07fc4a4443b840208144bd41a7804a0054244830e822b10ec08a8065004a00542e781a7135e0c9c1b989a6834f10740d343af875e10fa2e7c43b00ca01ac0d3841d135910ee0d3806b08760cb4194841d155910ee0d38115083a009400a843b06560dcc555443b80d6009400a8aa906e70e9c187423183aa226453941a7834e0f420d5c49f0bc9069e4208115834e0454035806514461a6c44d81cd07a20e8c32841a7822a01ac20e8a24822b04541b981a7065601a403389f91432281c17482a1143a09bc32241a7822a0cac20e8a26822b01944b38373083a0194033895512ba016c2e785e912ca0d7421d86530dea13ac26586730626256c0ea89570b9e016c15082a30462191431881a70356045237ac065019e256a329c06700ca25540be82e912bd10f620e83ce8877019403489590436256a1b9c41906e509760108015096a1e2432940e180d2019412e898481bf086c02d86f509d6148c0098b25087a10ec06f80e1037e12ac08a85b3094617ba44cc0b100d22a140c5816f152a056414889ec90830e9424488410ca122061118b808d2b12f434a487f897617ca43ecaa110f30ca454f470b804a00541874375954a147c531437387a2122442080b10316193c2c142e5813e0d5a12ec3a707a105b6193832b06e60dd405e80650e16265c4d383d10826019442c806712da01a44c2884107160fb419b83cf075605b44bb851f13420b9425a416d80ca21640108015096a09740b681088e17009400a830f0e16210605e8065094e104c192470b87461c2c24487c385d612d23c6c1ad08711c2e193832b09120dcc1ba80b100d2019c032805b00420054105898312d2265c1d383a312ba1f0c3c68617096a0b3416780a1029e25344ba803f02b602440bb870a8f87019403e8083129a0d344cd47bf8b8e215a3c6c21b13191d9636489988867108c219470787062c1a378c32d14911b26195832d15391a6e035869b06560cb450f469b80d601944b1832712c1045608b81150f1914fe29f82528bb3176441e467d826a04bc5214679874a12d232ac25d0ca70b3c0844651896a193e05882cf031517e64cf8a45025e286a2e8c5f90ba117b644981de8bcb091c14945df8bda177c18a85e489cf126c2738b068a47086c29140438266010a323c1fb03ea091c2b3c2c7057915262a485668c870dbc18f463f814218be1648ab88c5b0f540a3412382ee0374091462980be05fc275462781a605940504305860a121a30dc17d0245168e1f7833f0b45131e263852e8bff0b1442045e189ee16ec25145d78bae178434d80fd0e0d178607c80ff0d91175e35686f101f61d922e8c5d10bc203fc2eb45f98c3617e407e85fe8c3703ec07c862a8c33019c09480270181185e25482c5096918561c48611893e121a12bc309073e15c42ba84d509ee10dc23282568c1f0c24306c4250865)) (q (ReplayFast.packedGroup 6 0xe5c04585630c06182430984bb035a0f943ff46138cca1c5a304c6130e2d180e31587168ac70cc43b688010e7a1fec22ac1ad073d0c1611e825284630fbc19f834f011608c433a84f1060a158c37584550ded158e27884bb058a185c0c486090e2913c61ba862c88ab06b438f83e586620e7e21286f0860b180c38b423187de0cfc1a7808b060a03fc1cf83e50c4a1d340d6823107de1eb430b823d08e2195412c42318d1620dc25e85ff0462209a1f2c4bb097e1a143a781ad07ca0a7437341b1824e06c21cfc34f060a03fc1f7833f011611543128563035a13c41cf839b060e0e04233835707c60964046869a8c3f0c243f145638d9a187c38b44f18ae215d426a84f10ac6217a1f2c0ff04b60f9429b830709c60d5c04681608c4b0fbc19f808b0ce619fc38b445581fe0fbc19f808b066212ec25f8685084a189422a81ad0de3111c385859888ab0fbc397861708aa11c432ac53707c6138c32a4625884a12fc25d833f011618940d686f10e17142c21a46f18662166437846258c4a1c2c3a346858d0a1c5c410456382c20c1c0468356860b10ec1f7833f01160cc418284250e52111c2cf84f102b20fbc30b847107c604e42b1815c8e5312ec25f863b0ef21c5e162861703121c5623980c105be08a415d470b8bfe08c60c482308de3112c0ee85fe860b1df425d877a86070c0c18246cd8ea212f43a246bf8a6e1a7e27181608d3704e434f853686e712fc1b9467d89761df233dc471096919d60a5861708e20f8a1bac4bf06e919ce41884bd103d19ae162824705ba0af232ac13902b919462ed82588c9f16342c784f709ca0964233839c8c7f13941cf4397872e12f425f88028c6312f4413462d8e4612f438a46158f0e12f43bb44c389ba054c1a7c4dd0c290b0627184c282a70b1c254820d04220dac1a7815306fe11cc0178151058118561f7833f058e12a456c847305760b7c22d45178a2e16c22f2c4a90d9904161fc830d0209177e15082888ba31664285860c88f7108c23d40d1903604ec06845cd817e0dfa087c02f003a043a2e4c0f704a9171e1b5837f05ee0b922e2cb010aa516e6272858c8b4f16d429881e904aa119c1cd459b90de25722bdc0ff01fa1a8a2bcc393090d158e37b80fb0d65148e1c981250f65145e2bd86568a0311ac25a44dd86d624fa0c2c2270309134e2de8b01048511ee18a843e88ab0a642ca443b97ba1e121f4c8210976207a1f2c673073d0f6e0ce822503f50e8619f893e872f1fd425d87f686eb12ec38b437389761de21aac4bb0d690d3624684930eb50cbe254863e80a305e4028413d80c221ca049c0cb027901060208092863705ec316431387de0d5217dc4890c29046e0be811a85cb0ff417242b387ea1752148c22d038d02f61f88728817701fc04188cd01022fdc4604025894a02ec0338025094e02f41bf8069173e007a12fc22507c9097603f80810b7908ee1b8823184520302103c1ad040d06f62db81ad0b8a167a0d8c247051505ce06981728357121414741a78936124424b883482db063c11181be82cf0e2c1f141638d7e1ad414c86e882870b8c1628ada824f06741f44103832a071a070c1ef0419036e02980a0809b013403d40d987f20cda00ac47108d60f1a007c00f002a036406d80e10792061c0d540e18c620f3424483f30f85036e1e783d101ee02c41c4833707f6062a06cc01501b202c40c5864f0c62069c55c40d9802a0fd40d386310f8501c628881be80730f840a84015801e00e4032807100ce00544b4832b0cf900560078039025e0c6c06c80650072003c097820b10a2267400a807106ba01a44c183f5083a061c4cf825f02fe253430b823113190366058818b07fa036200ac70b0746019401c800f025e2144105801500462b643c481b881b3019401c800f025e21441058650807301c4007806700ca00e44b480d9133a0d7406d817f075a2634032806712d201a44c1821b019e1efa06dc03900ca01c44ce899f083a05b402dc675097619ea01cc039019601c41958a908073003c01c807309a6038402d800f00e20cac0d38b9d007200841a5834d13d602440ac815b01b6297a02dc00f00e20cac0338a4301b201a453f84d31656134401c805b1546020c179845502c629c4546870b072e0e8c081815902ce0d4a070c07106520cac54f40db8c2e053a038c07101b601ac54740db81c2003c033806b00e229040978aa1019a01a40938a7c80e306f40d3800f01c201ac032823b00ce075412e812f00e2293c51e8a3305d2291c0d889d104be050c0b280db145906c6033806b00d204bc51a80390162016c03e82050522056407c80a303622944280835f10e5050e033806b00d228d410d80650476069c527805b04be05940a18a2d0a0601fc0bc80a906b60d34526425f816200540c580a1083e2b620a1c06700d601a451a821b0176016c011815902ca28b403f81790ac6050c51c82a5069a07cc52681fd16610976070800f00d606f401c806704ba033403984d116a60acc12f8a3d01b2166c43042b380d6075401c806914f6019c0358069146a03342e3805b00e613441748a81043a05f427f835b05f60d34543425f819a049a12ec0e100d606f42f7830700d22a2454b832f0436032c26e85b903aa128c53a84930af106f6070800f037a04bc43f85ee837b01ac03386f1149d) (q (ReplayFast.packedGroup 6 0x228e20a83eb0691228604580890751227e1d58128913b25244bd820513150936019814d0499215e19f840b06751b6642b86d89137061c1e8489989120f3243fc3e1081d21f606680cb121121ce25d87fa88cb1194129486f89761c3a430c0ff0e05215e25e86e890871acc0d686dc8e1b1c3407e86f6908302e4415c02d038d20a632183c6904308fc40dc1e3055d203615182ec8b071224169858281d303a42d6480785aa0aa2234c469006508de11b8ac49007122425383ed09691ffe28782f7003d163623c858c8fef08a40fd47f58d06188c0d686388fcb00b408447e389761b7a3e1cb3503191efe11184fe85570904155479b810201fc4ea40ad832207fc05640e381020864071478b80a6028413c8aec8f0b03ac0944783859a0bb23aac04703b51d3e1a285ac8e8b03fc2ca437986b60de2398c05903711cbe17082ec8e530a7c5824717819e0d7c58c46b9884a135427086b90869184602c86108e2b01745f2470b8112089406046f186c20bcc18c403981d600e22a8c17f0aa1059e1f681668dcf032c03b469595e6057202dc6e70d2a016a373c4bf00b51b3611f84aa8d77091457046b98d0a06940ee820c8b7f0b1c2df46ad8452067c32343e987e20fa2070c2c701c1010606380408c8b0fac32240e781ce04a2355c05f16b91a6e1678842859309a40b64075865a00f403a40238592008a33ac0ff03bd0b4616884b48cc32c2c57981de8ca3021c0458348851f049414744698c4e15e2146c48308ee0a321fbc2cf07ed0e4624f8390834f069c2344645881204420e0c4c70891029e0fb80a703810b2625482c907ed18460458644871f0e3c30840a79642029c10081e68c8b0bdc0194227844e07ea1dcc3b90e49143e287801e87731d740f1878287670ecc1dc819a8af3127c2bc4631875211640f946278492189a1dfc52316060bea1dac3bf076a121a316c0b3016a116a313c24b006517fe03086448b57127c1c9824b090d168e1c38407160d083e04f820e8b1b1214145453f894a12d228dc23f047a1e2a028c19300a111a6247880c87ef0fdc25a444785be0302206c75b05361ad21f4c14b06910e063a581ad0efd0c2e2128446857b003c33041f1847a19fa0d8c425035a08f434d4149830e008e01182bd07d1049e2c6875505361ab2083c6ab04a5008e3738022817b06b4328885e804714cc2678425017a041c15e8149004612ec1cb86750e8e0cbc1c281ad08d6049c0d887a509261ae2093c0bd100e124429f87a50bfe049c3134023884a02f408382bd0296008c33581f10c5a0e0425d86b90f49041e08384bb057a1aec3bc430586160cda083c2bd059202f40838776857b12fc05e8489065d068616e8bda80470b2415e814b0a3616ac56d81270045041e08382a304c502f633986e7060a1d1435d8777035a209c212882b072e05242d18631017a1b343d140bd847a126423484f704b203f436c40238592052c56d81a1017a10340c18022860b0c14373c473065d0c160a484bd060a1ec4366c5ff024e0cbc23581b10c4d0c162d185c7097a1aec0c28397060a1ba22d1c2c902962b6c2d581a1024e146c15e8183065e008c23885a303e11aee245832e8ba3174434246b9847a0a6425585b3094514fe11e82990a7d0f5e1eb852e8d57176c42f4149859200b40a4469b89561614338468b847a0a5c07e82548d0b109422441f187e2052c39881f1069119fe0d685f68b7314c427e430386d60c0c1bf439d873a16e43064305847a0a5c4504301835a0c1204ac301012919d640884bb0b8d0e461c884868ccb0cc4183835087af2bec1eb465585361aaa31fc5b5094518c640783850fe907c61b484148047008c0d181f101810af604380290b55093615e82bf011209320a4c1490b550936126824f006518be043808502e918b624884930f3517be33086490bde0a5c007462b85320a7435c4163853a058a2e4c38108ce172419b462785ba091c312c129052506c616e85ff093e0a840d8461f809e028230ac46504b1171e40784bd1039054e29981528b572b6c15e822703e9163614c829d0d7514ce24483f90c2d142e24182ba89bb14cc285825902b210da118c08d158d056618380f7066d054e0ac823102a616ac1cb41538b8e13740a943b187060c2430783b10b19180e0e381da89870ba44de4173897e20820acc15902e6130c30184bb030e1c7a309c0fd0735180e0c38720898705cc2674399870a0c241cc432f895218ba0b9c23109860cbc1b581728b57061c301457d8fe2115625e87e2865f0614198832f0d9a1154339432f897612fc41084550e8d06161b9861482e7245c045837f0b5600740698173065e189c050847315b6061415e456380b20c3a261c4c309ba17f2267c57d097618c20acc231099e184c0ac8563097612f430188268ac7133c118861302b220dc25f86031051133e11881590c26180c3128563099e12f43668673035a187c1f244cf8462056430986030c4a158c07f881d0d9a19cc0d68425086a0e14267858c8c4b158c0ac82310c26180c25f84bb10421d1c0d683e506121f92309c1590985180e1b586028ac705641188563098605641b586030c29182607d86b48c070dfc00e85ab031202822b1c08b097612fc3bc83f506d61ca212bc29704ad0f9607f864f10bd0d3e31f858c846308c41f7833f069e) (ReplayFast.packedGroup 6 0x2d045c381eb028e0d8422183d306fe2712028c037016603ac4d98021004e05ec0bc89c90aba26fa01bc027004200dc06080c300a226fc04789b700c203ac4d9807f01de03b4052802f10da21ac0fa8443059227140548403090e113c45989b904ce04940c984110a222f0c5c88bab170e07ac09f8142815300dc435886d01d603b40778051137e07d416489c5004e008406080c31366029406b828501520b8c15289bb0472149c5a0831b13920f0c32342c9889a1144054848683eb00dc0288b6b137d050e221833d06420bcc4e140a9850a050a01bc08f136e0a1c01b89b906b201444df806101d626cc03f80a501ae0dc41b589c9138a05ec05484eb0a062c9418d8411054a099c171403781d626cc01b817b06e2272201bc359011e26dc03080eb136601fc05280a909da140c01b835901ae00b41b7837106d6270c4e489c507aa0c6c179837680a3023c4db806101d626cc03f80ed014a035c01682d502f20a1c164850300a20d641b7837106d613b44e189c9138a00dc1ea831b05e60a9c16c833c80a30b24281828701d626cc0bc82d5011e26dc07780ed01ae00bc0168403078a01444e284cd03ea2b4c4dc83d30a71014601783c50782270c14380eb136601fc0528179011e26dc03080ed01de100c276803705e6116c030886d10d6110c19e83d3082e121c2278050882f0f0c20b43c5850e03ac4d9807f014a05e404789b700c200bc07680ef080613b401b82c90a060b5406b802d10da21ac4e4852b138a0f5418d82a7137207d42278443090e0cf417989c3078a0c82295c9b3099a0dfc1f783e2899b0184221845100a301444dc440390da21ac20189c906ca0d8c4e189c5088b0c8442586f288070f0419789c287830f0419042c9814a0a1c29582c885b3110c4dc81f583f6159c0fa408f811e0a1e06689c6811f100c4e1806301d626cc4158281137e05e407680ef10da21ac143848704ce01fc05289c706ba13ac0478179014a00b422282d913720a9422787f6880720ac092802f06410dde19e82a50bbd029610b802d099a071c125826706ee1334052886d10d626ec10c821d137226fc2278281050609d424389b1137a03cc4d985290266100c01d81cb13690dde266821701ae00b41bb836f06e20dac4e389c3139227140e38267117a1ab44d883ad0aa2155c37846ad805a133410b81c710da21ac07580ef050e0a044df86ad0f09191e3238395082d212e1b5844d10ed1e1611089b8819b033429444cd899a26da30cc2fd138914a6032894486470c8c4e142c9847226ea119c3ad087a2722032c1d1138608cc03289be83a3190c00e8ac880cb074403289b6846707444db81d7136a26ec30c858b138d07fe06789c680cb075c4da81d9137a0b245e185291376088c0ff89b90452022406a8065138e162c06041ff83ae26d40ff82328c330354032822f0182005c03d4579845e190c1b7802b018114e615381468a5b0edc4e444f993620a044df447784322e921e5c21903fe08da1e3c3ab075a18621c7c5491289047e115886d10d600b4078811f0af2071a08fc0d7005e00b40898087075608ac034886d10d611dc0e3826704ea0e3c4de89b9078e047c27c84cb0c86148c2ae80c30a5a26ea1e3c9b1026625141e580d50a720f1a1c7c27d0456067415c81fb089e0e3c2bc8b0c82432d4c1998267050209d44d889bd02660482323c4511146105a320c9bd039226d22efc44303f50c0e116819d08a20c0c32381f511821fda2d2c08104422e1a1adc35d06b6270c18e89c4899b086c4dd440f85f2214a01ac06910da21ac5628073136a00d40ca803d00660be44e043cb866a270442489c301aa271c193835d05e2018c0328ac9002e006439989b103b207444dd89bd136e15741e580cf081e09b44df85df063219040be84cc881f086c207458b831e086c067837106d627244e2808306ba018c45e858b0ab22e145928b87037e05fc0bd8267136216944d94549917a018c4dd80cf007601dc2688b3b168615244db821b031e06fc133837106d627244e288750de205fc0bd83ab1362212c4d94549917a26ec067803b00ee134459d835906e20dac4e489c501061bc41d583ad136221043c28281136626fc0bc8548918f035426f8945117a00ec4614619825626c22c5c36107961bc2207c1d1136d0f2e1d588c70796162c4d843cb875603541d689c9066a1074051840f07960fec3dd458b81aa1e1409686191366099c1178229045a26ec4df89b9136e271c06781930b15231e1d5837113920eb44d8812900322b22461c0cd00ed22f61958327117a2512460c3df0bc922fe18e89c2917b0cd44e048bb83ae2512197c35d138d00e643588bb137e05e40be89b313620f8401c80eb065e2c3245dc86d10d61a9245cc32b138d22d605c80eb025a26cc0bd8769877627221f3c76902010ac615882d307cd20a61c488288f5f12ec101c4bf0e8d0806100820303fe273a100c9cb040228c2384c57b0da11bce1e284868d3b189c3d74549843a1c521bcc0cd0a920de217bc2f7061d182634e870901fa1bca2bdc57b0c121be2459c483089e050a457c789059e0432317caf504b10b0e1fd862e857f022c0448087057e0b0c2598485069122b61c280fb0735118e25f84629157080c1008a02914f0214044889d913a229c4a381ff1295229e100820312f9))))) (q (q (q (ReplayFast.packedGroup 6 0x270401080811372067404189c5005602c430889b500fe26cc0048267000e26c405a803d09a22d4c30d83ab0a9e270c2a889c9083a03c201ec02b016a00f2047c9bb0056137c01580c31712019406689448087001c4d8817d0056030c032894500ba13fc2688077008603344e0407789be00aa021c007136205f4032894500ba00ac06184ff09a2099c05a80b1015e0084436886b137613244de827304f600dc4da803d918e2afc4e14037832a103a008c267000e26c44df817d0056030c05a8065128a137c4dd8011006e27042a789c3065603ac000800b0ae61b9a01bc03d019a0cb438a84d100162d0c0df40118056001c4d881bb137e05f406180210756127c28f829313661214123814f161a0fc400883b70c15004603289450056137c00389b10186270c3d9832b01d60f840214007806e03cc052800709a22d0c59d89bb00ee26dc10d8037075600841dd89c906ca0c64008808f037d029603288b91289001e01080b9137601dc4db80370756099c3b4821b00ca2514015836509be22f405680a9000e160428c4077937600dc1d5802b018601944a2805d004202e414089bf043a01dc4e180bf09a21ccc4e48365014a137c45e8acd000202b205fc077138626ec0328945004202e414089bf043a09fc01b849f0056030c02e886d10d6072c4da873313920d9405280e310ea26e418189c480ef0ef401bc021025100ae0108037138602fc015836d139205fc4d8810b025100ae01b89c3017e00ac4d8817d137e05dc4d9808700d605fc2ae89c88057042c4e38037138626ec01589b7043601944a280210256099c08b84d1168606fc002831d0a9e271403b89c0822f042c4e38037138601944a280cd0a9e2702085c0bf006e270c08589b102fe14b2085c03701e70ef44e140bf938e02fc01b89c3137600ac4db821b00ca25140ff80f3138200f4196871501061862079c03713860bd401b89c3063e01944a2805d137607fc01589b7043600dc4e18367138a0db44e488751725033601e832d118502fe05f89c906be271a05fc0371092270a01bc9c7062226ec01589b7043601944a281ff006e0cac1ae80bf1372022411480c100ce26c406685cb01d7017427f8b870e2a2b342688bc3000a2c2408c81be819b05f407589be817f00ac4dd8311006e008405f89bf045e033407589b10ade021c4d9817b0e662722075c22f004221b4435817702fe26cc4e480870182042c25a816907ba0542066c02b136e064c040835d00ca251419589bb043607fc02e802109fe2e1c56684d117860eac58481bf0232033205fc02b136e064c040835d00ca251419589bb043607fc02e8021017e2e1c5668bc3075606fc13780cd825226c205fc35d00ca251419589bb005626dc10d802102fa26c405f81bf0a322d0c26886e7000e04a41d58580817f05f44d88267116900ae11689c70056270c4dd81cb136a01944a2803b015a135c26581ff08ee26e40348065128a1524385402b86de00aa056c32b118501de1968378805701ac060802b063d00de4e189b7006e02b44da40378436018c066835900420dac1b889c51392020c17988bd006e13ac27f8b87164a13445c28319078e099c03b88ba806f00840bf89b100ca00dc4a286f10ab2156c59284d9011e01da056c0bf0b160e3a052c17f030213e2047c2670171010e04189c480730bd43214037913e008604789c3065e00840138043139203cc1b880c109be03cc0568287028603ac4db808f138600dc4d8805f014a019445e894513762b3401c85590ab62c9426c80a9022e2c2201cc08f138622f402189c900ca251401b89b1014a017c0a180f3050e02b456686f10632271417889c1069600e2079c287028603ac4db80371362029406b822f045226fc4dc817d04de08d2075c22d0086272407589b301e600dc4d880a501ae0084013802d050e050c0568371038e03041338bb702fa26fc08f81890829050e02189c9027f0eac21e40f186d221fa021c13f01e2099c0168043136e08ac0e340f1808626dc09f822b006e26c40bf808f13860eb407589b301e603c405280d7005a21b44358287176e020404189b9138a0ae41ed81c708a60a0c243413f850e26fc04789c301ae00dc4d8813f0aa22d8c02189b702fe0eb402f80a5176e16944dc8225015904fe02189b7006e26c413581cf1379010e02189ba815b03ac4d9802f005a020404189b9015a2712021c52903fe03ac4d9802f005a010c04080831372271411480ad86d611440fd814d06fd010e01b89b1014a05fc02189bd011e270c1d680d7015a2eda077c3ab046503ae4e389bb050e00dc4d8817700fe023c4e1805f014a0d745ca408f805e023c18f40ad84de0ba44df408f811e099c01b89b1005a02fc0e389b704de09b426189be811f00dc4d880a501ae00bc047835906da0d9c4e489c5138e05fc04180cd176e0eac190408f805e0c7a03bc08f00ed02a6373808f800a06fa028c26f037d00de05280d7005e21b443580eb01da03bc4d9807f006e01441178229045a26ec4df89b9136e07fc1538061011e270c1e089c9088a271418d83631671023e01b822d136e023c11489b9137608bc4df841104d226f407589b3054e07fc0ea80ad1369023e01b822d136e018407589b3045e26fc11489b9054e064c4dd81ff00a202fc03f80a501ae00bc2888bc31722) (ReplayFast.packedGroup 6 0x10740b342c98d261c143ec82d105aa1b1c07d82d90ec61d1429b84e5059220e43ee42c98592040a16cc2cb10190b4638287d9079a0b2415586c70a8e03ec271815c859304e409d86450fc10af60c382bb89761a4a158c7550b9d0a9e25d8794850f12ec3f441f9833e07e208fc331023d0a1609d83d685070e241e7420184021d82058c2d301610a0602681da840306b439c400f801e0802064c00f0191088e0078222836f003c0db40ab801e02aa01ec00f007909fe007857884fb003c3084005801e001213dc00f0d390936007824c84eb003c2234273801e0efa137c00f0c4d09b6007885a84d7003c2d74269801e1572060c00f018100ce0078032847716441be4195870a03f40ca861281c706b407f8aff0ae215d426a84f701c508ce14e82990d6d057e45680fb02bd051607e8297035502c604f821280d7003c3a7814d0eae0d1415c80ab0aba026408a406983de142c0054067890e003c0a2405b90c21f5a012c3ef068a1d5c1be8abb072a053a007c05b001e019c01284bb053617ca012c06704ce009411a823280cf08ec3248067001e0a54034828905ce003c0c38295004a02c4051806b048f2264558423b801e009425d85f3053a18ec11ac48b05962ac2119c5ef0c69003e15e84bb001e198a117c3ed0f7508b6204860a82570b4c04f821480d701ac034806702561eca115c5850b1e2ebc27a84f7004105ce25d81728193021c06040c7818e27ac06789e2818f031c0648a90845312f44184225858e0aea0bcc49102f1088e1c8846882670dac005413182662654098895e826704bc0998a12843327d451f813512d50806044823a83ff1cac25141fb891215320fac2c5057507ce455800083d71c9c14e86a8839f0fac205837c8393020410c8b86838f0d4c06d8350834710bc0d141bf8bc2077a020c21d00822d9c5c541bb8af61c2438780f90ed9009e0138108824b0f2408640f5824a03d2081c67515e6040a0dbc1b3036e00ca0d5c5ed15fd069e0d3870d01f603e43b541a78d9e1a8407f86b2833b088c1108a78832b224c12c4193829e1912088c3bb0b4204420bec14f069105e6249848d0f3901961fa806482db0fe418240a7967e029a0b4c3eb10ad054603e879a828f0da42094143891a069a09fc2f505fe0cda095c479035504863b28aa0823f04e41a4411b859e200a08bc2410cd9043e24485068217108c21f410381fe0572079c4350bb603c202bc3a700ad023e0478201139903c611f825881df0b5c39a40eb84822cf2074c1ad0b0e14c4071c615086903360d680bf8b0e14c42328434815b0024240874e815705141d440a9806a10c4577801b021102961c5834501d20cda04ac49b0aee13141d7405780ae043c187408f811a08045178205146d01de304807701f603fc35740778d9603e43b3407580a6157a039c44911160aa2037c2cd100501b607c8297026e16e42ca406588d611d456c4051806208a40f94043885e002201ec4590ac100ee18680d8806f0a7c1764035805e0074084402b805627e4521813512e100ae015896502662862015c131025e2672010c23f035a20840f1820702b60962008c4a707de122c168400d827216f2005c1ef075100261a283a8800f0d7c0c084fe800b08bc060400385961ca2000c001137608744df82191372086c4db80ab000e26c403289450006270c00284d101de0482002c02b09be01944a289bb0006270c1958001043626dc00389b101862c2446381330c81000e000821d137e08644dc821b136e02ac00389b10056030c05a80af00ca2514010886d10d60ccc13a827d050626f404a8133075600d409084d0800300ac000832f1386137c1ad835f0a5900060048007136201944a280050006002c26b84cb09a22cec00389b102fe27240bb89b3001200044db89bb0042003413e82830022270c01b89b5007626e40ce8871108a0ac410a403b8056030c23b40378056137c05880af00ca2514010886d10d600dc4e0832d05e204fc18c4011800e26c40bf8849139100360158003000e26c40bb89b3001200044db89bb018602cc0328945004200344dc83cb020626d2006c18310e1000e0048001136e003400389b10056030c032894500ba2c5c001803b0d5626d4133803c801b0084436886b0102020c03f89b9138a26cc15c8b0d07be1a92000c00900ca251400389b10002001609984c2800300ac06189bb171200ac0618065128a01cc00580010009002e01580071362137c0bf89c9018601944a280751612270445e8555138500164dd8007136200ac06180b500ca251402e84ff170e2c5c2ff84d1178600141d58b0900da0c541914009937600ac0618065128a017400389b1137e05f40048b8717862d8c27f84d1016a023c4e0800b136e09bc44080a900a201dc037800d015a186c4e183ab0a9d002e0088065128a002c01d89b5007b065401580b3038d002e00389b1137e05f4032894500ba00ac061800909fe134404789c1162e04cc4de81c9007a26d2004c9bf000e26c401580b100ca251401080810106002400589b9138a010c4da81970c22270404784d116a62d0c02889b7039226f4099811a811f00ac0328945019a137a021c083138a002400389b1137e00ac02189b704de05b428a8b4315aa134430d88c7075622fa021c01101020ccc4dc4011937e00444db8043011e)) (q (ReplayFast.packedGroup 6 0x1b5c1c387c70dc503a635a83f3071603a42c986c708f61b8a0acc1b5097612fc0c2829d0db5015602a81b881d3161c07481590f1907de19881c681eb0e4c07a41f188fe11cc55e41b3859a1cbc060417b844e0f6c1454179852a099c0da8179059a05ec0c382350f060f24086800502c60ac40d981d7044e12ec0dd8093839a2ac4448883b1112024c446417b852a05ec07285cf02560d720bdc2cd03ae0f440fd817d060218b404f818a82f30c7414a82350f0621a41e6806f911e0b340fe806f03f605f45998b3f017618b40b1804704d22e0c3e18279064a07dc0f2817b03e1058e0e583db01c9041600384da80d306d40b18069097e18ac1b8406982f201a4167818303f62aec082833d00f6082c174801f06d61ffa19ec3fd01b205bc1ab417782ee28ac0bf8a6082ef05dc0bd8a44857b033c065899c856707543c142a788ea14020f8c21b0e2d05e61e88163830e01a60da84bb02c601a2075c2c5031205a41ac40d184e20fd41534069836a12ec0f8806901a20b3429983f9091212fc1ba84b510061f2459a82b3102103460f8853301a205e403480eb0f5d05e625d806906d1047e08f844a80d307c41fc848901a212ec0bc82cd0632179413282bd067a08f424985f7034a0fe4212806901ca14d426081dd0b920c1c2e8433d89120c6459a82cd04ca0fe42f287910dfa0acc3d042bd966a1be43af8775056704ec0c681d9118905e60f88179057907c60f8834706e607c60f882bd01a212ec3cc823d0cfe0acc39e41f1857a034425d83490dfa0acc37681f10df90af6068834d07ea128c10985b4856706ec2ca80690a6903ae33f84bf0a35034625d80eb05660fe415e87210a6612243e984cf059a2b6413280d0857b0acc07582cd02f90ace07582bd067a12ec40083490e4104ce25283f505662b64239846f02650cf625d81ff06790db61f782a7868a0a9c01e42bd81d610ec0c281ff911e0d0a075c0eb057a0ddc07581798a6612ec1e4817903fe128c2da80cd0e6e1d041b686a881d70ddc21d837309760d343ad863f0a661d7c2c3837d0eea0f243b8838701d6108c3c0437d8a660294183837988661e021bbc37909760ddc37683490e790dde25d80cd0b6a0df41bb83490f310df606685b506ee1bf21bcc4bb069a1db425185b50c021d8a15ec4bb040606b415e41ff8dda1be4380817903fd01ae3e083cc80d30b3435c400b868a002c034848100d504ce0f785bf0266213c13a4005911e1e0c22b8189000908ae115867086ef124c25143718caa1d4a15ec4bf057a08f42ec882486df04ec3e1436d81f212440df41ff835a07fa1b4c4bf0ef10cf625f84f1072e0cf41a44347836a12ec0dd8347072d0d9e33e829d0fc5038e35186d101c61b5a1b1c3b1087500be1c5802e85eb12cc17a4361897606ea1aec78315ae034c136435b8912129418c435984ea0bb2045c08701160df2116c3870d99044624f83eb022208b21a7c2a10f0509ee2f1811104f50d2e1828ad708b50b7616e8226845b0fac11642898512053c3228128869303fc1a3c45f0b4e128a1a1c18900790cf63bc82990f49058e0b1840c865f2a6454d832b1329019e252806685f30be40cd858884c70c541314323886e217c211883285b307cc50042a385462282055c033068e02aa165c42308810a8e2408650811f023c097889c84330bf43218031054504c6098821884c7108c21f880508690146216805104c50a8e216863084cb129c2f3417d894a07ea017c02f07da0d1c0be426386860ea2130c4bd104506d615181b5009606d41658264836b098415181b484c30b2c130848b156109861518323036b0b2c23f826304c206d45e980a705b10c8e1e883f90f110c7e1958a40861f00bc187431d830e0f3a143c2870fcd0c6e2b4875086330fcc56c42659746099215dc2bb0af90c46537832b14e10c16059818a8603029c176412182420c0443c899c81f703ec181c309069e183a180c6c9064e265a109c5870b2e1834332830a81130fe424485e4810b0224042821285ff123c251425384a6118425142f795a6054a17ac4ad115d05ce0b98672857f0a5c2e94069858e01a20b6c38d02d902961f780a4849b0afc1264237819608da179c04704290bc6120881a85cb03e433042e38a6e03e434f42c987f20d4a15ec4bb097e1e92153c09b06a50a1657785aa846b0b140d040e781ce0a2205ac0b508250126024833680eb0d4403a835284030a140ef411989761c6a036c38301fe18ba02cc12b041e0b9402c82f680b701b43f88793054e115438187b504821fc416b84990fce016c10087df00de0f2436287390fb6046411a8761052e149418042358f6a016c38182010fbe129c1f987888403090416b813b07921f6c203838715f9016e381824105ae1f5c15e87df046a1d8402d82c90e72080412c852f175e2f542a9813903ba078c05687ee859308d43b082c905a30a5c36242c9857a1f7c1f582cd094e12d423882350ec20b5c24c87450a5e170c5d78bd502720f8c1ff84b8846b0af43ef84a704690af6120849902760e145ea85430a1a108c3f542a780da1fc40c3845480db01b4153829b055712ec36341679622062a036c4bb054e0af43db82c90d26059c16a870507921b1c3ee811905b201b43b141678e0a1edc12083c90d8e1f74336853d0a820aac09c813b0fc2) (q (ReplayFast.packedGroup 6 0xa5c105840102ad0026036815d0e3a06d43bf882d0702002441981170ffa0f9418487ea822f002441981b5105a1d2c00187ab0efe0fcc1e4880b022e205c08f85330f9d045e24e8387036100260bd87cf036a20b41c080030f561dfc11e815d0e3a045c40b813b032e002438e411782f61f3c0da877f02ba000c3d587c1022d065e34a825882f706d441683810efe0574162817d0ffa015c00187ab0dc2095c3f5411790161b8438e8297057e14bc29d811705ae20d20aec18700d9047e3a581e30efe08f41c58425070213742a18599023e0bc2001c06d030e000a004c0f90dc1000e0da8003094a08d43e780250efe0024166815d102e07ec3fe805703550576004800300cb1a241b64009846a1f3c3bf823f105a000c38e80250702090c2978baf0012077412f84d3055204e409d82d5102e0fbc1a2874f10f611e424283950c49002600182350f9e00940328817015a002409c85a117620b54150828c80cb009411a87cf0e3a090c29b84e30dc208d43e7813b01f20572001c025046a1f3c41981b5000620b43a581e30efe0e0434284c70485000e38e81b50efe000c16682350f9e00940728211034a1b8404682e30485000e41982350f9e0774001877f00ca0b542a9854509c21a144164065846a05ec41a84bd1046019455b417b846a0f6c15082ed0b1a1e0c25684b103f1039e13585ce80070f6c1228003053e1aec0cb817b044e127c0734223836a1dfa109c025052e1e5a102c1b50ec107ce2eb8069034d023e23682ec80d703fc0354001811e000416c401b80361f920f5c2710685071608a8acf0169070e0128233004a0b443c941c18b8a077a0d1c53103d2068a0d9c2d700e5068e12a84670c2506560f181c103bd05963ee84bb0fb503be25d80ef0e59058e10d86f4827f06b409f415f87ea084a09fc1b50eb104d600c830e805f00bc19040f592ea297c1958a5c818327a44a6832b13d5018e02e80631331028642186a6809301241738247079d01261e683cf07e60a843c1818703120bb4162834302c500a603d804d009100960da8029004a17ac319829d0d0500960da802480df09bc0198223166a01ba04ac361034d021e24f80c0804b021c012809500521dec14a82cd030e1e0c11a86dd0e320b543e580f902c90256014881f005208a2012c025010f00a41b3406f849603d2012c02900de00940c383c9046a1dec3e5823f0e321fe407f87490dba043408888131666065409d89fd040a057a012c23500521f2c03781870e3220243bd87e7105a126c04387f9070603fc1cd856b0aee1b34383842907fe20bc41885a3004a204a043c29500de0fcc11a8187068618b4085809505c20282037c02902e501ae327843880af1ff407f871c806b1cec07f86ea800300040f98205141100be01a813e805306d4035802f010e19ac32d85f100521a3c44784250c721fd431180f302b203dc07e86070cd20b3c1614029911e06d431c85f1015e005c01487f50c4606e4450842101e601ec09a88a6805f06d40358295005e08d40c38057034e068c3c1818904fe01ba0d1c02f030e06d40358057034e0d0c0e1829500d600bc02b8187036a069c1a183f3046a06240b1c0a1012903c60ac86a0812b0fcc07481c702361732049c6eb01f21a9a02bc295005e08d40da8267012a0b343c1818903660dac002816300a20ac402382090afe015c0494095852a00bc0da806b01e20d0c21d809503861dac1818760812b06d421d8761012a0c0c3b54095836a1d8403c82350eba061c37b8787079202843b787730efe0c545858407012a1412078c02f030e08d403580f10e6a1bfc0d683430fa2068c3dc83e506121ed20d1c23507921ef411a87d5092e1ed413187ce81e30a54017806b034603c4170818707ea042a0e1c2e1030e0fcc08540f1830e070c0f580f10a6a14dc26a84e306460714183823102c107ae0d687390e760c0c3a641c380f208fc11a8187036a0f2405081c301e214d429b84d509c60714585883d102d071641e871c838706b41c087390e7e0c6c3a18423070e139a0d1c343005d05960b280f1034a0854106808d03ba05842e0855282cb14bc29b8baf09c6154c0b081dd011a0842017c02f07a10306125828e805f00bc03582950181046e01a816c81830d2c24482cf07f6060c17682e10182046c0fd836b06a6083c1a888a502ca011c3c583250a26106c4074051842208540cb82dc805f0a540d18235005e0fe4244853f059a086424483f90a7e0b3402884a5060a2b5c135841305920d5c226830d04e60f3a017c53307161d3c1fc84a5091200bc0a78019079e1a9413d41a389120fec167853e81431e0c0c481b5033603040e28289005a006405081b905022b1a0cdc40b067e08ea0bcc4a50492070c0cd819f034505660d6822a821718b4074c0c101c70dac0e3406d84c220d2035c06d04e201aa036c46300d706d40748179021601ac25d806d053a1be43ba876d115a15c426a876306120de2036c4bb06aa038c0f5406b821605640358235022101ae0ac80e900da0a7425d87710eda01ac1b1876280db042c074817906aa12ec0f586a30da21b4c0d6806d046a08fc361410b830e0562074c0e9053a05641f983c909761dc4248834308761d8c3c08213062a164c08540e9897608d40bc815903d61ad40d686c3047e12841e486d301d2) (ReplayFast.packedGroup 6 0xccc0a880010e2e00aa017c021094a017a010c04b0042061c1e882cf000a082c0fd402186960084002804b005e082c1e4802784e20122010c0050096009c017805700e6283c043800512ba032c02e83d104ce082c20f841d079a2b6450c8a1b07560a14088814f006a27fc03b89f3026e0ef427e86530a1214c42a082870e061ed43f780210ec1021e002895d019601741e882670416107c20e83cd15b2286450d83ab050a053c4ff807713e604dc1de84ef0976194c2dd82ff0fd901de1af817f02462d8c0e48ab7141501ce00281a700ee18742eb848f094616d40af83d080af122444a8067030e0252017c0050096009c039802f091207cc44a402f80e6016c05b80050096009c10580870312015c042841f083a0af456c802b0bf20d7c04583c9005e048406d80c100fa03a410b8239099618a418f8968811707cc2cd80390ca5015e105805701722bbc07683b4810f01cc1a54085941e28ec097898c80e70014025820b00bf061c167804d83f60f42013c20b004e0134173805f030e05c4027c04f00cf12241e8404f809e013202fc1fb021901361768783059e006c02a829103b5009e105804d00be0bb434d82f5002e01241e4834a802f005c013404d8912013202fc20b0d4a05c4086862d0a39013e10586a4809b226c086404b808e03545d1804d158e037a002c005052e0a6c039400580960a74001804b052a013c0c3811f01f20a7409680250f4e108c02f84a9058a019c08780050f2e03ec3d64067852a009432680e280bf00943d3878f00ce0b3402f4067804a0a54047405f803203ca027c04b053a022c01284bd0f61012e0938072808b01a40b94033808a00cc2c180250542012c1054033804a06d41e4803305422b2c1054033808a0214019849f0712122417d82f901520312022c2cd010a0114019820d042a011c02780250542082a027c49f0712122417d819f02da10c2022c045059a019a022c04f059a0bcc1d3803304ce0eac0f0821f03a6011402f808705de08540aa80bb031a048c06e84f30026063c0c881e50d62079a043c0250416129c0438ad30bd1021e24f8828809f0b340278214810b11fc16681fa806705740194067891219e2019c033071200ea029c2a106b900ce02984831142014c124824b02da00ca029c4a500a6019c1e482cd0542173c106858306b9019e15081cb010d014e25282fb085a0b340298699036d014e0ae849f059a0e24244808500ce173c04b80530a3a0cda0aec2cd09120e9429f40358e6a1bac39280350cc21d0a0adc895112e12d2049c0930e49018603087be80f72e8c06a803b00f5053609987610f6a0b943ef414b8ce206d40d6803c827f1b0425d86c282670aac3624031893600c2092c35b0265045e2448318822b0dcc3bb410b862225fa052c38b045e0c4c052816b0e9d03d60128068815b06b4121853509c217ea045c08b00e5026e25d87a881330b340d0408b804a0a5c3d1401980321cb203ac2cd0a7d01b612d8259004a08f435e404380160bda01ec3550d65008e11a80688023030407a815b0ca5003e04c83568017003c00583ef068a0a8c0568043075201b4240803d067602640e2400b8016003c00883ef0a66185c2ea847303ea0b7c0854011829600440114019827e1e9a008c4b108e62b6a007c00f068a0e82007c00f07de129c25a82b70b5a0e2c23c82b500e9003e08a847107d2002c1f780d3038d002e163800b00220854106809b001d004600883ef058e129c25a800b0032082408a401988e60b1c34c8211044a026c134401180160b1c1f784a707c20cfc00884b5058e11cc2b38adb04da026c092401180160d0419f83e107de0b1c0168019049e093456d826d013608541ab84a7022d002e1f7808b00160fbc25382c70cf60cea005c00b0022054a092c2c7042208541ab81ed04f901ce0da80730ef5038e1fa82c503120bb40c380e304e901ce03982c5024a06d431c8295030a06240c382ed05be0fd4074407380e606d431c8343030901ce01281b50eb21e1c3ae82d70482049421d83b9084a01ca092c14d052a061c08f8783059a06d43bd8025156607fc0478b6b02d210ec35c85330ee615c44568124829b06d40c24127804a01a40934145804a01a435e412d83861d82092c2130ed5047e08f8297053606d437b411f804a1bec14e81b50ddd02c60fa8183029d00261fe82d3013e00240584031862e10ac21f401d806200740dc411783f6158a070c4290157078c12081b280cb06d40924057836a0124096404f809e05bc0da8ade801b08fc0d6867103c617dc2c28295175e201c176400982ea07740064003906a098403287cf0156000c15c80e108ae20cc004836b02ba06d43bf84a9059a043c0e787fd00ae205c57f81170ae1000e07084571066002403287cf036a1dfc0ae80030f5608f416680e5034a14cc02b82590a6a045e35c882c81c31a2400480650f9e02ac166827516d607bc34840ab836a00243c180030dc21dfc03287cf09520b343d581d5105a1fac07080e51066077435c85d10a6a0c2415f87fd0b061c72036c14d0155019603681b50efe019440b87fd00061eac0a286e080db002408b835b00d901960048065022f088c41981170ffa20b43f580030f56183c2c784f70d161b8208bc009059a000c3d581fb07f211f441a82d70c5a06d437080290efe)))) (q (q (ReplayFast.packedGroup 6 0x1d0c0d68713000e0fcc30b80030f8a108c01780f2802f06d43b980158976008a003c01503b2001a00ac043000e00540e88912802b001c0058919064e0cd44884007800e10740334007800e00540218850802b001c44c804b107e0ef442e8863002a2164193800a802b001c025883f10c6219c1af804709120f4409a841904ee0dec08e88550aca211c0c08016800f2264025848900ba21f400a80430076002c195832d009a04d401c80311272240c1e8827706be106448e800706f500ee1de8935001625041b280431232242443e8489065224b409a811d04ee02e4475892304ce00ec5e1816303aa2372026c3bd0099005645b8015001600e419688b0800f159410e8006809b24a4496832b10b1012e44c84af0226005417e803906a1011e43e80cf1099010e2458041800a049c006403192320cac4894013892e0b5c2d4400b80160a1c03480370265002e0098235040a01043c987f10932002c3ef823d00621f5c1c284ab0ad6184c0994041850e108c0014031802600c416384a9021e0aea018c739050e06d43b081ad0f2608f43f884990026002c3ef80030a661f5c1c287c68027016c0da802500160aec0a681870e05002e102800b004a004c39c8287057600c43da80ad03d61fba018c2350017002c02d40138062002c1f7804100b6004c02182bb03362dac1a7404385a6027c02881f1054e17f409483db052500c6009800b00b600cc02c800b03260aea009c00b0f6a016c0da8761047e009402087ef050e17dc0d2812b0026059408882ba802701043f8800b0f6a016c0da8761047e009414387ef000612542fb81a9035e0e5406b82670cbe0aec0b4815f0b26116c1658031042e004a020c0d10af900fe3e581ad0eb900f6005814702a5003e01284bb008200fc0078033059a0a840c3841f036a01940dd815a801f0a840da84bb000200f4354800f0dbd00fe25f84bb007e1d1c0088172807f010425f8025097600cc1cb84a3036a045401f86da808300940a184a2801f06b4007403f81fa117a009c01300e1005e00b8060800f005c003403b802e04f2009c017002500de0da803585420002010c2a1004100be07c800c805b00140064023836a1b5c40e8001054201a440a401d81fa068a00dc1b50079003636c8187001a006c37281b5007a17c4350801d004604fc25482c50dba10940168ab303f61b3c2e78099011a1af411e86bf04aa0a5407586e90daa12641c282c102c100b600d86e50dba00740da803d0d4e0284036853509aa052a011c6a100461a9c36e801b0dca06d40ac803c80470a9400e83f5001a006c0da81fd059a008c086802d04ca221c2e7820d11220f6c444821b046e011c41d402d854a1a8436a813b005a2b645998882805b2cd44424023859a1a840068022803b1a84006801b0dca06d401e81a70dba007409f81590d4e0b34011c1fb10061b54179836e803b06d4016400d836a00740c381a7001a1224011813e801b06d401e823f001a0b3455983f5003a03dc00d86e50dba10940d286a1034e036440184dd060e1ba436a8543020e04ec5ea8144803b007409f84a9001a0b340fd86cf07ea1b740d2801b0dca002c36a8385073e19941ce401d80361b9436e8425034a06d4079803c801b007409f86a70dba006c37281b5007a0034078401d836a00f4353801b0dca1b7400e800d005b14cc0d3401d836a00f411a86bd047a007400d80430d4e1b7437280bd060e15fa006c2cf0292003409f4023895206d430b83f707e6069a00dc1eb0db1002607b8008802f00b400b807f0102006c0348023004a12ec32e84d3036a18f2016c017005a069435d801709760a8400085f4805b01a400dc01b002d00ae0f5843a803712ec34340178d0200ac34680170b6e167c2ce84fb003618841668035005e196433384a9022d006e016801a8057006c01b862100fa020401582c50cb209742a28141040e1a02015c0370c4200ec252802b0c0a005c03f808300fa12d413283f30cde145c333403b80fa02042458489096218dc3338681005e14841034037802e0b341ad8667005e151c01a81250cb100d6166807f0102097415682af0c6e0b5412080370c9500be0158605002e01fc041807d09c613a432b85b10c6e19bc2458264805b01f404081bc8057061c00b401b836a18da00bc697097a19da008c4bf036a045407a81ad00d203342da800f804a128c129845d0bb90006000800f058a12a4026400f800a00042548235058a061c087810d03e6107c0ad4001804207ac002802f00420004008806700ea0f4410c84a50036005c02483a7014a003c30f8356801f003c05a85230211006e01780210002019c1e88ad7060a0f3c24f838902f2062c13580af007605b4164844d00dd00462528acb031602bc02483d1006608641d18121057500061e8800100f22c4428e4001804200bc565806700ea0004059801100360154301401180020084017805b07a22b2c033807504320a0c2528337079e02cc00286a501a60cbc060801103b6042c420804101090046002865301a6030401f807d065e030c059806303961cc4432819d005a06641d980b1017217e4008802b020a0242000c005004200bc1e88acb00ce01d410c828300c602dc027833701b62b5c18280a302ce03242b785f902ee04c4042821d000221940a880c70056001c5c9400183b6) (q (ReplayFast.packedGroup 5 0x56004872280230024392400f80121bea003c4cf001206d421d800f0fa2001c00a81870e3e01040178660800f00441668007099d004600481b508761d3400981ad001e1f4400882430a6a135441e8002802306d4020400f8012003c00e8826801f002425e88368013006c00481b5002e0f24013800907e60a84007847d041606240144009801221cc0088187003500460088009001e0d2408c401d87ea00c200dc00902e5003e00782990023002425d8044801f009404d800981ea0022005c0230b050026008801b04a200ac00484a9058e002c01d803d041e0072005c0110112002600483ef0022129c01a40098056006c034800f0b6a15b42a085310b66099c0088015004200240058047070e109421384bb0e4204ec57885bd02020f64202818104420b6c19c8bab0a95002e00d8069001e16d429880210a820044004800b006600e425d8710807312ec00d8069001e16d429881df01f2004401986d2801701a400785b50a62006c01081df0a82004400481e9001600541cc886f01f212ec3684021805601a400d8251004204fa015c069001e16d400d802b034a02fa015c4a5002201a402185cf01ca00e4029401b80d20a840da80010035004625d804900d2003c2da8025036a012c00880cd0055012e0da8069054200043544049897601240088202809301a4007815f0b69011e248822c808b06d43be40238256075c0ea82cf05da027c053401382e6061c023804d0f9620c438c80130ff203fc011801502760e140258045096e0802011c1730e32004c3fc804d0f96011c12880231012191402081390205008e023825100821c6402380130ff203fc02680230f95004e0248013002901260238251008201343e58719001a03e40ef852f15f605cc418813b07ce0f2425b8af11011004e0238251008201343e58719001a03e40ef852f0a7605cc11f88310d06129c1e48809002601243d3404d858a12a401d8172809700b436e4047836a1dea022c0ff07cd010e1fa80348013090c0ef81a50011001e00382648077001c5584039800e2af201ac00715b100c60038616805b06d4002401d868e061200bc1b500d2005c1b3802d09761ea436f87fb0926007431f402d8976001c03487a909261b7c02283f3036a0d9c00b86170f9a061c38d80f9037d005e0da80690cf9005600a85c7030e005400b4023915219d200bc017036a00d40064017802e008c00a88130b8e1c4c3f9802d0e8606b40358309001500b6389879f036a0b3401687450a6a07fc35c8818804700540038017036a1c4c3cf88130062171c01683f30bca008c00687c501f2000416b81c103ba075407240318b8e) (ReplayFast.packedGroup 3 0x2ac1508024801f001c0da800d005a005407c8037001e08f400580090cfe00a200ac1b5001a00540058029006e001c001802501c214cc0134015803603e400a401d81de008a009c01d004d00060da8000801706d400980410086002c59f809d05d22b24105400b8026010c0c3800b036a1e0c04a810d03b20732009c3d10017002c0da82cd0026043c006800105d2007c1b5811b0a1d004e00981b5001a0ba4000401380160c141598ad701cd002600480128057002401f40298012024a006c00900190066004801880070024001402780121d72012c0090eb1008e0048750804300243c7401b80121e1a00bc0090e59))) (q (ReplayFast.packedGroup 2 0xb5c00d400183d6001c005800d036a000c008801b0002002400a8012800706240f58007030e06d4005800d000a003c00b80030b2a14d427083f503ee008a00bc0370019000e001801707ea003c214819500620082011c30b0011003e0078187036a0252007c187003e0bac0be800e803f00040064015884a) (q (ReplayFast.packedGroup 1 0xc00083ce800b00041e84003803e07540da80170712007c299800b05d60ba40fd807b000a000c0ab400583f601ec0f040038032002400e81ad0056) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19969 : (runProg 6 (evenMask 217) (s19969,get4 s19969 0) p19969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h64 h76 h79 h80 h84 h96 h100 h102 h104 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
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
  have u128 := (R u64 Z3264 64)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s19969 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5785 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,Z7083,Z1079,Z1079⟩,Z2402,Z4084⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z6104,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1384,Z7598,Z1384,Z1384⟩,(R u121 Z2961 121),(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z461,(R Z6500 u88 88),Z461,Z461⟩,(R u65 Z1701 65),Z3443,(R Z4978 u127 127)⟩,⟨⟨(R u7 Z725 7),Z6799,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2083,Z3756,(R (R Z5411 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5842 u114 114) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),(R Z7147 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2507,(R Z4247 u124 124)⟩,⟨⟨Z294,(R Z6152 u104 104),Z294,Z294⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z7749 u104 104),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u64 Z3078 64),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨Z518,Z6580,Z518,Z518⟩,(R (R Z1815 u100 100) u115 115),Z3533,(R Z5053 u127 127)⟩,⟨⟨(R u65 Z856 65),Z6848,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 Z2166 108),Z3823,(R Z5487 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5964,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1248 57),Z7250,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2635 u52 52) u55 55),(R Z4323 u100 100)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z6248,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,Z1498,Z3317,(R (R Z4824 u76 76) u124 124)⟩,⟨⟨Z618,(R Z6678 u104 104),Z618,Z618⟩,(R u102 Z1902 102),Z3591,(R Z5284 u127 127)⟩,⟨⟨(R Z940 u20 20),Z6893,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2233,Z3875,(R Z5561 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6008,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1336,Z7359,Z1336,Z1336⟩,(R u57 Z2941 57),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u1 Z402 1),Z6404,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u96 Z1584 96),Z3378,(R (R (R Z4896 u76 76) u115 115) u124 124)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z6740,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R u7 Z1990 7),Z3668,(R (R Z5361 u100 100) u124 124)⟩,⟨⟨Z1027,Z6973,Z1027,Z1027⟩,Z2336,(R Z4010 u76 76),(R (R Z5686 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5805 u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R Z7107 u88 88),Z1108,Z1108⟩,Z2428,(R Z4118 u127 127)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z6118,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1388,(R Z7613 u104 104),Z1388,Z1388⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R Z487 u76 76),(R (R Z6514 u88 88) u104 104),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1726,Z3456,(R Z5016 u115 115)⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z6813 u104 104),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,(R u121 Z2112 121),Z3778,Z5423⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5849 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z7176,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u57 Z2518 57),Z4260⟩,⟨⟨(R u7 Z309 7),Z6188,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7800,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4783 u76 76) u127 127)⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z6602,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,Z1822,Z3547,Z5214⟩,⟨⟨Z873,Z6863,Z873,Z873⟩,Z2187,Z3837,(R (R Z5498 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5980,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),Z7265,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4362 u124 124)⟩,⟨⟨(R u7 Z338 7),Z6264,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u126 Z1536 126),Z3322,(R (R Z4862 u76 76) u114 114)⟩,⟨⟨Z631,Z6719,Z631,Z631⟩,Z1923,Z3596,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u84 Z998 84),Z6898,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u108 Z2269 108),Z3915,(R Z5571 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1346,Z7494,Z1346,Z1346⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4584 u124 124)⟩,⟨⟨(R u65 Z418 65),Z6428,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u96 (R u80 Z1638 80) 96),Z3386,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩,⟨⟨(R u80 Z682 80),Z6754,(R u80 Z682 80),(R u80 Z682 80)⟩,(R u71 Z2018 71),Z3694,Z5378⟩,⟨⟨Z1046,Z6994,Z1046,Z1046⟩,Z2346,(R Z4022 u76 76),(R (R (R Z5697 u100 100) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5822 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z7119 u88 88),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R (R Z2450 u79 79) u127 127),Z4200⟩,⟨⟨(R Z269 u38 38),(R Z6126 u88 88),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1392,(R (R Z7692 u88 88) u104 104),Z1392,Z1392⟩,(R u57 Z3021 57),(R Z4718 u127 127)⟩,⟨⟨(R Z492 u76 76),Z6538,(R Z492 u76 76),(R Z492 u76 76)⟩,Z1765,Z3500,(R Z5028 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z6832 u88 88),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2123 121),Z3784,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z7204 u88 88),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R (R Z2556 u114 114) u115 115),Z4286⟩,⟨⟨(R u71 Z319 71),Z6202,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1475,(R u126 Z3206 126),(R Z4795 u76 76)⟩,⟨⟨Z549,Z6620,Z549,Z549⟩,Z1871,Z3564,Z5227⟩,⟨⟨(R Z885 u20 20),Z6884,(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2212 u44 44),Z3854,(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5990,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1288,Z7275,Z1288,Z1288⟩,(R u119 Z2761 119),Z4388⟩,⟨⟨(R u71 Z361 71),Z6284,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1544 126),Z3351,(R (R Z4867 u76 76) u127 127)⟩,⟨⟨(R Z647 u79 79),Z6724,(R Z647 u79 79),(R Z647 u79 79)⟩,(R (R (R u102 Z1971 102) u104 104) u118 118),Z3620,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z6910,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R Z3974 u76 76),(R Z5582 u124 124)⟩⟩,⟨⟨⟨Z159,Z6040,Z159,Z159⟩,⟨Z1364,(R Z7526 u104 104),Z1364,Z1364⟩,(R u121 Z2952 121),(R Z4644 u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z6452 u88 88),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u1 Z1663 1),Z3422,(R Z4946 u114 114)⟩,⟨⟨(R u80 Z691 80),(R Z6759 u104 104),(R u80 Z691 80),(R u80 Z691 80)⟩,(R u119 (R u71 Z2023 71) 119),Z3712,(R Z5389 u127 127)⟩,⟨⟨Z1060,Z7041,Z1060,Z1060⟩,(R u126 Z2384 126),(R (R Z4044 u76 76) u124 124),(R (R (R Z5707 u100 100) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5833 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z7132 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2454,Z4224⟩,⟨⟨(R u102 Z286 102),Z6136,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1398,Z7734,Z1398,Z1398⟩,(R u57 Z3031 57),(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z503,(R Z6550 u104 104),Z503,Z503⟩,Z1787,Z3506,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6841,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3805,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5956,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z7231,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z6216 u104 104),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1487,(R (R Z3237 u55 55) u61 61),(R Z4806 u76 76)⟩,⟨⟨Z599,Z6642,Z599,Z599⟩,(R Z1894 u38 38),Z3570,(R (R Z5256 u100 100) u124 124)⟩,⟨⟨(R Z915 u114 114),Z6889,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u108 Z2221 108),Z3862,(R Z5549 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5998,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7332 u88 88),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u120 (R u119 Z2855 119) 120),(R Z4415 u124 124)⟩,⟨⟨(R u1 Z389 1),Z6368,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1574 u32 32),Z3359,(R (R Z4887 u76 76) u124 124)⟩,⟨⟨Z652,Z6735,Z652,Z652⟩,Z1977,Z3649,(R Z5325 u124 124)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z6950,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R Z2320 u46 46) u61 61),(R Z3988 u76 76),(R (R Z5671 u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z6060 u88 88),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1375,Z7568,Z1375,Z1375⟩,(R u121 Z2956 121),(R Z4668 u124 124)⟩,⟨⟨Z452,Z6472,Z452,Z452⟩,(R u65 Z1694 65),Z3428,(R Z4951 u127 127)⟩,⟨⟨(R u7 Z719 7),Z6772,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2053 u38 38) u56 56),Z3722,(R Z5402 u127 127)⟩,⟨⟨Z1074,(R Z7048 u104 104),Z1074,Z1074⟩,(R u126 (R u102 Z2391 102) 126),Z4058,(R (R Z5777 u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5788 u124 124) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R Z7084 u88 88),Z1082,Z1082⟩,Z2407,(R Z4098 u114 114)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z6106,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1385,Z7605,Z1385,Z1385⟩,(R u121 Z2962 121),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z462,(R Z6506 u88 88),Z462,Z462⟩,(R u65 Z1703 65),Z3446,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z6808,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,(R u57 Z2086 57),Z3763,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5845 u115 115) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),(R Z7153 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2509 57),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z304 7),Z6172,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z7754 u104 104),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R Z4750 u76 76) u127 127)⟩,⟨⟨Z519,(R Z6582 u104 104),Z519,Z519⟩,(R (R Z1816 u100 100) u115 115),Z3534,(R (R Z5056 u124 124) u127 127)⟩,⟨⟨Z859,Z6849,Z859,Z859⟩,(R u108 Z2173 108),Z3830,(R Z5492 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5968,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1254 57),(R Z7252 u104 104),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2719,Z4340⟩,⟨⟨Z334,(R Z6252 u88 88),Z334,Z334⟩,Z1499,Z3318,(R (R Z4825 u76 76) u127 127)⟩,⟨⟨Z620,(R Z6680 u104 104),Z620,Z620⟩,(R u102 Z1903 102),Z3593,(R Z5290 u124 124)⟩,⟨⟨(R u84 Z945 84),Z6894,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2234,Z3880,Z5562⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6010 u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1337,Z7370,Z1337,Z1337⟩,(R u57 Z2945 57),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u1 Z404 1),(R Z6408 u88 88),(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1605 u79 79) u127 127),Z3382,(R (R (R Z4897 u76 76) u115 115) u127 127)⟩,⟨⟨(R u80 Z679 80),Z6741,(R u80 Z679 80),(R u80 Z679 80)⟩,(R u7 Z1992 7),Z3670,(R (R Z5362 u100 100) u127 127)⟩,⟨⟨Z1032,(R Z6982 u88 88),Z1032,Z1032⟩,Z2342,(R Z4012 u76 76),(R (R Z5691 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5809 u115 115) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1119,Z7108,Z1119,Z1119⟩,Z2429,(R Z4120 u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6120,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,(R Z7634 u88 88),Z1389,Z1389⟩,(R u126 (R u121 Z2998 121) 126),(R Z4714 u124 124)⟩,⟨⟨(R Z488 u76 76),(R (R Z6516 u88 88) u104 104),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u102 Z1743 102),Z3458,Z5017⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z6818 u88 88),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,(R u121 Z2115 121),Z3780,Z5424⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5852 u124 124) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),Z7178,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2521 57),Z4274⟩,⟨⟨(R u7 Z314 7),(R Z6192 u88 88),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7809 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z3198 126),(R Z4792 u76 76)⟩,⟨⟨(R Z543 u76 76),Z6604,(R Z543 u76 76),(R Z543 u76 76)⟩,Z1825,Z3548,Z5218⟩,⟨⟨Z881,(R Z6864 u104 104),Z881,Z881⟩,Z2189,Z3839,(R (R Z5501 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5984,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R Z7267 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2744 u54 54) u61 61),(R Z4363 u124 124)⟩,⟨⟨(R u7 Z340 7),Z6268,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 (R u96 Z1539 96) 126),Z3326,(R (R Z4863 u76 76) u115 115)⟩,⟨⟨Z635,(R Z6720 u88 88),Z635,Z635⟩,(R u102 Z1955 102),Z3608,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z6903,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z3927 u100 100),(R (R Z5575 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6030,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1347,Z7503,Z1347,Z1347⟩,(R u121 Z2949 121),Z4590⟩,⟨⟨(R u65 Z424 65),(R Z6430 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 (R u80 Z1644 80) 96),Z3388,(R Z4935 u124 124)⟩,⟨⟨Z683,Z6755,Z683,Z683⟩,(R u119 (R u71 Z2019 71) 119),Z3707,(R Z5380 u124 124)⟩,⟨⟨Z1049,(R Z6996 u104 104),Z1049,Z1049⟩,(R u126 Z2377 126),(R (R Z4028 u76 76) u114 114),(R (R (R Z5700 u100 100) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5826 u114 114) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1127 u118 118),Z7128,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2451 u79 79) u127 127),Z4214⟩,⟨⟨(R Z270 u38 38),(R Z6128 u88 88),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1393,(R Z7698 u88 88),Z1393,Z1393⟩,(R u57 Z3022 57),(R Z4720 u127 127)⟩,⟨⟨Z493,Z6542,Z493,Z493⟩,Z1768,Z3501,(R Z5034 u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R Z6834 u88 88) u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2125 121),Z3786,(R (R Z5452 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5864 u115 115) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1204 u20 20) u32 32) u56 56),Z7208,(R (R (R Z1204 u20 20) u32 32) u56 56),(R (R (R Z1204 u20 20) u32 32) u56 56)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4292 u114 114)⟩,⟨⟨(R u71 Z321 71),Z6208,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1476,(R u126 Z3209 126),(R (R Z4797 u76 76) u124 124)⟩,⟨⟨Z554,Z6632,Z554,Z554⟩,Z1885,Z3566,Z5231⟩,⟨⟨(R u84 Z891 84),Z6885,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u108 Z2216 108),Z3858,(R Z5524 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7308,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2764,Z4392⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z6352,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u126 Z1546 126),Z3352,(R (R Z4875 u76 76) u127 127)⟩,⟨⟨(R Z649 u79 79),(R Z6726 u104 104),(R Z649 u79 79),(R Z649 u79 79)⟩,(R (R (R u102 Z1974 102) u104 104) u118 118),Z3642,Z5320⟩,⟨⟨(R u84 Z1010 84),Z6918,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2295,(R Z3976 u76 76),(R Z5583 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6048,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1369,(R Z7541 u104 104),Z1369,Z1369⟩,(R u121 Z2953 121),(R Z4654 u115 115)⟩,⟨⟨(R u65 Z431 65),Z6460,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1672 1),Z3424,(R Z4947 u115 115)⟩,⟨⟨(R u80 Z692 80),Z6761,(R u80 Z692 80),(R u80 Z692 80)⟩,Z2035,Z3713,(R Z5395 u124 124)⟩,⟨⟨Z1070,Z7043,Z1070,Z1070⟩,(R u126 Z2386 126),(R (R Z4046 u76 76) u127 127),(R Z5766 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5834 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z7134,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u64 Z2462 64),Z4228⟩,⟨⟨(R u102 Z289 102),Z6142,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1404,(R Z7736 u104 104),Z1404,Z1404⟩,(R u57 Z3032 57),(R (R Z4745 u76 76) u114 114)⟩,⟨⟨Z514,Z6560,Z514,Z514⟩,Z1791,Z3519,(R (R Z5046 u114 114) u127 127)⟩,⟨⟨(R u65 Z847 65),Z6842,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3806,Z5474⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5958,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z7238 u88 88),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,Z2629,(R Z4310 u127 127)⟩,⟨⟨(R u71 Z328 71),Z6224,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1495,(R u64 (R u62 Z3265 62) 64),(R (R Z4807 u76 76) u114 114)⟩,⟨⟨Z609,Z6644,Z609,Z609⟩,(R Z1895 u38 38),Z3572,(R Z5275 u124 124)⟩,⟨⟨Z917,(R Z6890 u88 88),Z917,Z917⟩,(R u108 Z2222 108),Z3864,Z5551⟩⟩,⟨⟨⟨Z88,Z6000,Z88,Z88⟩,⟨(R (R Z1314 u30 30) u58 58),Z7334,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R (R u119 (R Z2877 u115 115) 119) u127 127),(R Z4416 u124 124)⟩,⟨⟨(R u1 Z392 1),Z6380,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1578 u32 32),Z3372,(R (R Z4888 u76 76) u127 127)⟩,⟨⟨Z657,(R Z6737 u88 88),Z657,Z657⟩,(R u7 Z1981 7),Z3651,(R Z5326 u127 127)⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z6959,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,Z2323,(R Z3992 u76 76),(R (R Z5678 u100 100) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6068,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1376,(R Z7581 u88 88),Z1376,Z1376⟩,(R u121 Z2957 121),(R Z4670 u127 127)⟩,⟨⟨Z453,(R Z6476 u104 104),Z453,Z453⟩,(R u65 Z1695 65),Z3430,(R Z4964 u124 124)⟩,⟨⟨(R u7 Z720 7),Z6794,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2054 u38 38) u56 56),Z3733,(R (R Z5406 u114 114) u124 124)⟩,⟨⟨Z1075,Z7056,Z1075,Z1075⟩,(R u126 Z2393 126),Z4060,(R (R Z5778 u114 114) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5792,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z7095,Z1088,Z1088⟩,Z2412,(R Z4115 u124 124)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z6108,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1386,(R Z7607 u104 104),Z1386,Z1386⟩,(R u121 Z2963 121),(R (R Z4690 u114 114) u127 127)⟩,⟨⟨Z484,(R Z6508 u88 88),Z484,Z484⟩,(R u65 Z1704 65),Z3451,(R (R Z5001 u100 100) u127 127)⟩,⟨⟨(R u80 Z799 80),Z6810,(R u80 Z799 80),(R u80 Z799 80)⟩,(R u57 Z2089 57),Z3775,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5846 u115 115) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),Z7155,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2512 57),(R Z4250 u127 127)⟩,⟨⟨(R u7 Z305 7),Z6180,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1447,Z7769,Z1447,Z1447⟩,(R u126 (R u121 Z3155 121) 126),(R Z4780 u76 76)⟩,⟨⟨Z535,(R Z6584 u104 104),Z535,Z535⟩,(R Z1817 u115 115),Z3545,(R Z5206 u124 124)⟩,⟨⟨Z864,Z6853,Z864,Z864⟩,(R u108 Z2175 108),Z3833,(R Z5493 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5976,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1265 121),Z7254,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2738,Z4342⟩,⟨⟨(R u7 Z335 7),Z6256,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u126 (R u96 Z1530 96) 126),Z3319,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨Z623,Z6713,Z623,Z623⟩,(R u102 Z1905 102),Z3594,(R Z5296 u124 124)⟩,⟨⟨(R u84 Z948 84),Z6895,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2235,Z3881,(R Z5564 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6012 u104 104),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1340,(R Z7372 u104 104),Z1340,Z1340⟩,(R u57 Z2946 57),(R Z4566 u114 114)⟩,⟨⟨(R u1 Z405 1),Z6416,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u96 Z1633 96),Z3384,(R (R Z4899 u76 76) u124 124)⟩,⟨⟨(R u80 Z680 80),(R Z6743 u104 104),(R u80 Z680 80),(R u80 Z680 80)⟩,(R u7 Z1995 7),Z3689,(R Z5376 u114 114)⟩,⟨⟨Z1038,(R Z6983 u88 88),Z1038,Z1038⟩,Z2344,(R Z4014 u76 76),(R (R Z5692 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5810 u115 115) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z7109,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,Z2438,Z4192⟩,⟨⟨Z247,Z6122,Z247,Z247⟩,⟨Z1390,(R Z7647 u104 104),Z1390,Z1390⟩,(R u57 Z3019 57),(R Z4715 u124 124)⟩,⟨⟨(R Z489 u76 76),(R Z6524 u88 88),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u102 Z1756 102),Z3491,(R Z5019 u124 124)⟩,⟨⟨Z811,(R Z6829 u88 88),Z811,Z811⟩,(R u121 Z2117 121),Z3782,Z5427⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z7181,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R u121 Z2550 121),Z4276⟩,⟨⟨(R u7 Z317 7),Z6196,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7824 u104 104),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u126 Z3199 126),(R (R Z4793 u76 76) u114 114)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z6610 u104 104),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,Z1831,Z3550,(R Z5220 u124 124)⟩,⟨⟨Z882,Z6866,Z882,Z882⟩,Z2207,Z3840,(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5986 u88 88),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),Z7272,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u119 Z2757 119),(R Z4364 u124 124)⟩,⟨⟨(R u7 Z341 7),Z6272,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 (R u96 Z1541 96) 126),Z3328,(R Z4864 u76 76)⟩,⟨⟨Z644,Z6721,Z644,Z644⟩,(R u102 Z1957 102),Z3611,(R Z5308 u124 124)⟩,⟨⟨(R u84 Z1004 84),Z6905,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z3939,(R (R Z5576 u114 114) u127 127)⟩⟩,⟨⟨⟨Z141,Z6032,Z141,Z141⟩,⟨Z1349,(R Z7513 u88 88),Z1349,Z1349⟩,(R u121 Z2950 121),(R Z4616 u124 124)⟩,⟨⟨(R u65 Z427 65),(R Z6432 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u96 (R Z1654 u88 88) 96) u128 128),Z3390,(R Z4936 u127 127)⟩,⟨⟨Z684,Z6756,Z684,Z684⟩,(R u71 Z2021 71),Z3708,(R Z5381 u127 127)⟩,⟨⟨Z1054,(R Z7011 u104 104),Z1054,Z1054⟩,(R u126 Z2380 126),(R (R Z4030 u76 76) u115 115),(R (R (R Z5701 u100 100) u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5827 u114 114) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z7129,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R (R Z2452 u79 79) u127 127),Z4216⟩,⟨⟨(R Z272 u38 38),Z6130,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1394,(R (R Z7707 u88 88) u104 104),Z1394,Z1394⟩,(R u57 Z3029 57),(R (R Z4730 u124 124) u127 127)⟩,⟨⟨Z496,Z6544,Z496,Z496⟩,Z1773,Z3503,(R Z5040 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6839,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2128 121),Z3801,(R (R Z5453 u100 100) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5868 u115 115) u124 124) u127 127),Z35,Z35⟩,⟨(R (R Z1205 u20 20) u56 56),Z7220,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4306 u124 124)⟩,⟨⟨(R u71 Z322 71),Z6212,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1478,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z4798 u76 76) u127 127)⟩,⟨⟨Z560,(R Z6634 u104 104),Z560,Z560⟩,Z1888,Z3568,(R Z5233 u124 124)⟩,⟨⟨(R u84 Z901 84),Z6887,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u108 Z2219 108),Z3859,(R (R Z5530 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5994,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7309 u88 88),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2770 u118 118),Z4396⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z6356,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1553,Z3353,(R (R Z4881 u76 76) u124 124)⟩,⟨⟨Z650,Z6731,Z650,Z650⟩,(R (R u102 Z1975 102) u118 118),Z3645,(R Z5321 u114 114)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z6920,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2310,(R Z3984 u76 76),(R (R Z5586 u124 124) u127 127)⟩⟩,⟨⟨⟨Z163,Z6052,Z163,Z163⟩,⟨Z1372,(R Z7547 u104 104),Z1372,Z1372⟩,(R u121 Z2954 121),(R Z4666 u124 124)⟩,⟨⟨Z436,Z6464,Z436,Z436⟩,(R u65 Z1689 65),Z3425,Z4948⟩,⟨⟨Z703,Z6769,Z703,Z703⟩,Z2048,Z3715,(R Z5396 u127 127)⟩,⟨⟨Z1072,Z7044,Z1072,Z1072⟩,(R u126 (R u102 Z2388 102) 126),(R (R Z4047 u76 76) u127 127),(R Z5772 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5837 u124 124) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z7140 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u80 Z2487 80) 108),Z4240⟩,⟨⟨(R u102 Z292 102),Z6144,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1410,Z7741,Z1410,Z1410⟩,(R u57 Z3034 57),(R (R Z4746 u76 76) u115 115)⟩,⟨⟨Z515,Z6574,Z515,Z515⟩,(R Z1813 u100 100),Z3528,(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z6843 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2161 u46 46) u58 58),Z3808,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5960,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1239 57),(R Z7241 u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2633,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z329 71),Z6240,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1496,(R u64 (R u62 Z3267 62) 64),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨Z612,(R Z6656 u104 104),Z612,Z612⟩,Z1897,Z3574,(R Z5276 u127 127)⟩,⟨⟨Z932,Z6891,Z932,Z932⟩,(R u108 Z2224 108),Z3866,(R Z5557 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1326,Z7355,Z1326,Z1326⟩,(R u57 Z2939 57),(R Z4419 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z6382 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 Z1580 96),Z3373,(R (R (R Z4892 u76 76) u114 114) u124 124)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z6738,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u7 Z1984 7),Z3656,(R Z5338 u124 124)⟩,⟨⟨Z1023,Z6964,Z1023,Z1023⟩,Z2325,(R Z3996 u76 76),(R (R Z5679 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6080,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1378,Z7590,Z1378,Z1378⟩,(R u121 Z2959 121),(R Z4672 u127 127)⟩,⟨⟨Z456,Z6484,Z456,Z456⟩,(R u65 Z1698 65),Z3433,(R Z4965 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z6795 u88 88),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2055 u56 56),Z3735,(R (R Z5407 u114 114) u127 127)⟩,⟨⟨Z1076,(R Z7057 u88 88),Z1076,Z1076⟩,(R u126 (R u102 Z2394 102) 126),Z4068,(R (R Z5781 u115 115) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5801 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7102 u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2413,(R Z4116 u124 124)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6114,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1387,Z7612,Z1387,Z1387⟩,(R u121 Z2964 121),(R (R Z4691 u114 114) u127 127)⟩,⟨⟨Z485,(R Z6512 u88 88),Z485,Z485⟩,Z1712,Z3454,(R Z5015 u114 114)⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z6811,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,(R u57 Z2095 57),Z3776,(R (R Z5417 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5848 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z7164 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2515 57),Z4256⟩,⟨⟨(R u7 Z306 7),Z6184,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1461,(R Z7798 u104 104),Z1461,Z1461⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z6592,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,Z1819,Z3546,(R Z5207 u127 127)⟩,⟨⟨Z869,Z6860,Z869,Z869⟩,(R u108 Z2177 108),Z3835,(R (R Z5497 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5978,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),Z7258,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z4344⟩,⟨⟨(R u7 Z337 7),Z6260,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u126 Z1535 126),Z3321,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩,⟨⟨Z625,Z6717,Z625,Z625⟩,Z1914,Z3595,(R Z5297 u127 127)⟩,⟨⟨(R Z969 u115 115),(R Z6896 u104 104),(R Z969 u115 115),(R Z969 u115 115)⟩,Z2241,(R Z3895 u76 76),(R Z5565 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1341,Z7489,Z1341,Z1341⟩,(R u57 Z2947 57),(R Z4583 u124 124)⟩,⟨⟨(R u65 Z415 65),Z6424,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u96 (R u80 Z1635 80) 96),Z3385,(R (R Z4900 u76 76) u127 127)⟩,⟨⟨(R u80 Z681 80),Z6745,(R u80 Z681 80),(R u80 Z681 80)⟩,(R u71 Z2016 71),Z3691,(R Z5377 u115 115)⟩,⟨⟨Z1044,(R (R Z6987 u88 88) u104 104),Z1044,Z1044⟩,Z2345,(R Z4020 u76 76),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5821 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z7118 u88 88),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R Z2449 u79 79),Z4196⟩,⟨⟨Z268,Z6124,Z268,Z268⟩,⟨Z1391,(R Z7690 u88 88),Z1391,Z1391⟩,(R u57 Z3020 57),(R Z4716 u124 124)⟩,⟨⟨(R Z490 u76 76),Z6536,(R Z490 u76 76),(R Z490 u76 76)⟩,(R (R Z1762 u100 100) u114 114),Z3498,(R Z5020 u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6831 u88 88),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2121 121),Z3783,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5858 u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z7203,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R u121 Z2551 121),Z4284⟩,⟨⟨(R u71 Z318 71),Z6200,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1472 u30 30) u61 61),(R u126 Z3205 126),(R (R Z4794 u76 76) u115 115)⟩,⟨⟨Z548,(R Z6612 u104 104),Z548,Z548⟩,(R (R Z1839 u44 44) u52 52),Z3563,(R Z5221 u127 127)⟩,⟨⟨Z884,(R Z6875 u104 104),Z884,Z884⟩,(R Z2210 u44 44),Z3841,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5988 u88 88),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),(R Z7273 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u119 Z2758 119),Z4384⟩,⟨⟨(R u7 Z344 7),(R Z6276 u104 104),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 (R u96 Z1542 96) 126),Z3337,(R (R Z4866 u76 76) u124 124)⟩,⟨⟨(R Z646 u79 79),Z6723,(R Z646 u79 79),(R Z646 u79 79)⟩,(R u102 Z1959 102),Z3613,(R Z5309 u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z6906 u88 88),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z3947,(R (R Z5579 u115 115) u124 124)⟩⟩,⟨⟨⟨Z156,Z6036,Z156,Z156⟩,⟨Z1358,Z7524,Z1358,Z1358⟩,(R u121 Z2951 121),(R Z4643 u124 124)⟩,⟨⟨(R u65 Z428 65),Z6440,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1659,Z3413,Z4937⟩,⟨⟨(R u80 Z689 80),Z6757,(R u80 Z689 80),(R u80 Z689 80)⟩,(R u119 (R u71 Z2022 71) 119),Z3710,(R Z5388 u124 124)⟩,⟨⟨Z1058,Z7037,Z1058,Z1058⟩,(R u126 (R u102 Z2382 102) 126),(R (R Z4042 u76 76) u124 124),(R (R Z5703 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5830 u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,Z7130,Z1129,Z1129⟩,(R (R Z2453 u79 79) u127 127),Z4220⟩,⟨⟨Z285,Z6132,Z285,Z285⟩,⟨Z1397,(R (R Z7713 u88 88) u104 104),Z1397,Z1397⟩,(R u57 Z3030 57),(R (R Z4731 u124 124) u127 127)⟩,⟨⟨Z499,Z6548,Z499,Z499⟩,Z1779,Z3505,(R Z5041 u127 127)⟩,⟨⟨(R u65 Z843 65),Z6840,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2136,Z3803,(R Z5471 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5871 u124 124) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z7227 u88 88),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R (R Z2585 u54 54) u58 58),(R Z4307 u124 124)⟩,⟨⟨(R u71 Z325 71),(R Z6214 u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1481,(R u64 Z3221 64),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z6636 u104 104),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,(R Z1893 u38 38),Z3569,(R Z5234 u127 127)⟩,⟨⟨(R u84 Z902 84),Z6888,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u108 Z2220 108),Z3861,(R (R Z5531 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5996,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1312 u58 58),Z7320,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u120 (R u119 Z2854 119) 120),Z4406⟩,⟨⟨Z387,(R Z6360 u88 88),Z387,Z387⟩,Z1566,Z3357,(R (R Z4882 u76 76) u127 127)⟩,⟨⟨(R Z651 u79 79),Z6734,(R Z651 u79 79),(R Z651 u79 79)⟩,(R (R (R u102 Z1976 102) u104 104) u118 118),Z3647,Z5323⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z6921 u88 88),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R (R Z2318 u46 46) u61 61),(R Z3986 u76 76),(R (R Z5670 u100 100) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6056,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1373,(R Z7567 u88 88),Z1373,Z1373⟩,(R u121 Z2955 121),(R Z4667 u124 124)⟩,⟨⟨Z440,Z6468,Z440,Z440⟩,(R u65 Z1692 65),Z3427,(R Z4950 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6771,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2052 u38 38),Z3716,(R Z5401 u124 124)⟩,⟨⟨Z1073,Z7047,Z1073,Z1073⟩,(R u126 Z2390 126),Z4056,(R Z5773 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5841 u114 114) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1141 7),Z7145,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 (R u80 Z2493 80) 108),(R Z4246 u124 124)⟩,⟨⟨(R u102 Z293 102),Z6148,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u96 Z1421 96),(R Z7743 u104 104),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u121 Z3060 121),(R Z4747 u76 76)⟩,⟨⟨Z517,Z6576,Z517,Z517⟩,(R (R Z1814 u100 100) u115 115),Z3531,(R Z5052 u124 124)⟩,⟨⟨(R u65 Z854 65),Z6845,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3809,(R Z5486 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5962,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1242 57),Z7248,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2634 u52 52) u55 55),Z4316⟩,⟨⟨(R u71 Z332 71),Z6244,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1497,(R u64 (R u62 Z3276 62) 64),(R (R Z4812 u76 76) u127 127)⟩,⟨⟨Z615,Z6664,Z615,Z615⟩,(R u102 Z1899 102),Z3589,(R Z5283 u124 124)⟩,⟨⟨(R Z938 u20 20),Z6892,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u108 Z2225 108),Z3868,Z5559⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1328,(R Z7357 u104 104),Z1328,Z1328⟩,(R u57 Z2940 57),(R (R Z4505 u100 100) u124 124)⟩,⟨⟨(R u1 Z401 1),Z6392,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u96 Z1581 96),Z3375,(R (R (R Z4893 u76 76) u114 114) u127 127)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6739,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u7 Z1986 7),Z3663,(R Z5339 u127 127)⟩,⟨⟨Z1025,(R Z6971 u88 88),Z1025,Z1025⟩,Z2330,(R (R Z4002 u76 76) u100 100),(R (R Z5685 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6084 u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1381,(R Z7592 u104 104),Z1381,Z1381⟩,(R u121 Z2960 121),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z459,(R Z6496 u88 88),Z459,Z459⟩,(R u65 Z1700 65),Z3439,(R Z4977 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6796,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2056 u38 38) u56 56),Z3739,(R (R Z5410 u115 115) u124 124)⟩,⟨⟨Z1077,Z7058,Z1077,Z1077⟩,Z2401,Z4082,(R Z5784 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19969 ok19969)
