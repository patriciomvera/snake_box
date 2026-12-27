import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s15580 : Store4 := (node (node (node (node (node (lf 155653) (lf 105015642742935) (lf 66528037642343) (lf 128657088397396)) (node (lf 5436088337) (lf 1613893) (lf 2007267) (lf 7822239236948668891180)) (node (lf 2886000675) (lf 15705145547) (lf 3293467) (lf 7969660049559096819724)) (node (lf 8707655931444491223180) (lf 14564368585) (lf 3473755) (lf 8707655931444491223180))) (node (node (lf 4630585349) (lf 105015911276699) (lf 131407411765419) (lf 8486322014807327686684)) (node (lf 14161207443) (lf 8412670172896167502018) (lf 974903) (lf 8855392018564662329398)) (node (lf 94569074278532) (lf 8707854109071898083468) (lf 3522861) (lf 675621310113693716)) (node (lf 11879702695) (lf 14765719760) (lf 3285391) (lf 11879702695))) (node (node (lf 109960827576452) (lf 1432179320012783646) (lf 8855504637150434525356) (lf 109963377180726)) (node (lf 1237138) (lf 48933166964805) (lf 2007277) (lf 630578716770140168)) (node (lf 126456052433063) (lf 16174948557) (lf 3473723) (lf 693636812966674454)) (node (lf 16174686383) (lf 1603338648727339044) (lf 1277980) (lf 16174686383))) (node (node (lf 918828892453707908) (lf 104466222612656) (lf 7584211049) (lf 116561923440716)) (node (lf 990895282651873428) (lf 99135754527527676485877828) (lf 3293449) (lf 891787499989942280)) (node (lf 26941055131685) (lf 119311307530437) (lf 3244369) (lf 765702103586127908)) (node (lf 169328549183508) (lf 61029808136231) (lf 128654404042796) (lf 169328549183508)))) (node (node (node (lf 548883) (lf 9076653869361651925142) (lf 62129454227529) (lf 136354877866086)) (node (lf 11879456905) (lf 55531042086981) (lf 2023603) (lf 8855337969871575646252)) (node (lf 15235063971) (lf 44535388921925) (lf 3293473) (lf 7305604284502109274124)) (node (lf 1433647) (lf 136354006204616) (lf 3375461) (lf 1433647))) (node (node (lf 11074117765) (lf 855787295844155546) (lf 1071986469458493610) (lf 8855337961075482624028)) (node (lf 1220629) (lf 8412670172896167501956) (lf 2023655) (lf 8855392020763685584954)) (node (lf 1026915284114751620) (lf 5302214727) (lf 3260721) (lf 7969687075554907602964)) (node (lf 12819226795) (lf 15504023779) (lf 3359091) (lf 12819226795))) (node (node (lf 1155085) (lf 12819325103) (lf 110620845065368920025317422) (lf 131953610063926)) (node (lf 10404224882845128286226) (lf 57729796874311) (lf 134156258083004) (lf 7010438362724686807048)) (node (lf 10994520702001000833058) (lf 14027399313) (lf 3309887) (lf 7969759136447480545306)) (node (lf 1080961229026328720) (lf 130307497681061) (lf 1490998) (lf 1080961229026328720))) (node (node (lf 647199) (lf 12617973936) (lf 62129454063665) (lf 125358553464916)) (node (lf 2214846491) (lf 114912455614601) (lf 3162383) (lf 5682263784414951669772)) (node (lf 1351106279510458404) (lf 9003002018649834406036) (lf 3391829) (lf 972867686445547556)) (node (lf 34638441930775) (lf 135805726941383) (lf 136351656640566) (lf 34638441930775)))) (node (node (node (lf 1597573) (lf 16711622839) (lf 13282196226605860044872) (lf 109961632350236)) (node (lf 1204243) (lf 125908377182403) (lf 1108019663920054450) (lf 9150539918246993887276)) (node (lf 12013887651) (lf 114912724082885) (lf 3227943) (lf 7969759128750899150860)) (node (lf 7449485359) (lf 1810645) (lf 3539301) (lf 7449485359))) (node (node (lf 13221798021) (lf 12685107373) (lf 15906726093) (lf 109962706092076)) (node (lf 85771907383428) (lf 12027736546106405347394) (lf 8121032793) (lf 8855491107652069310536)) (node (lf 1324114368627269666) (lf 62127843418185) (lf 3391797) (lf 7969822183543728963604)) (node (lf 16040583343) (lf 15772475619) (lf 3375481) (lf 16040583343))) (node (node (lf 95118293082253) (lf 1564847) (lf 16175194347) (lf 131953878499386)) (node (lf 102265051635858) (lf 57729259986953) (lf 991345) (lf 6272586614173472079880)) (node (lf 129205167038635) (lf 14295916739) (lf 3227975) (lf 7969822186842263846938)) (node (lf 3959873587) (lf 1099008066820260004) (lf 1736788) (lf 3959873587))) (node (node (lf 1425552) (lf 13356277955) (lf 132507124990128) (lf 128658162139236)) (node (lf 4228112411) (lf 119311039013001) (lf 3293455) (lf 6272559594774731063308)) (node (lf 103915460059301) (lf 188024407916614) (lf 3539285) (lf 972874283515314224)) (node (lf 93696104730989123407855638) (lf 1108016365720846534) (lf 131953878499386) (lf 93696104730989123407855638)))) (node (node (node (lf 106663500726404) (lf 1414164371814629418) (lf 1630363545429098538) (lf 6715389547731715719196)) (node (lf 10403094675) (lf 125908377247941) (lf 8121147495) (lf 8855274924974350483510)) (node (lf 6778363941) (lf 8707854109071898132676) (lf 3162411) (lf 7969822179145682452492)) (node (lf 4228243495) (lf 14832803997) (lf 3391851) (lf 4228243495))) (node (node (lf 1188989885118226436) (lf 12684992669) (lf 16175177901) (lf 126455380754476)) (node (lf 116558702747780) (lf 15436677319) (lf 13872496543862660726840) (lf 1103483073708097556)) (node (lf 127005875364007) (lf 12396716465226405969936) (lf 3359031) (lf 6789095455934860443670)) (node (lf 11216124826914795126800) (lf 57731139264581) (lf 3187075) (lf 11216124826914795126800))) (node (node (lf 774704907479523460) (lf 12819341497) (lf 16040943791) (lf 126457259802696)) (node (lf 18143888236557) (lf 57730333810761) (lf 3178761) (lf 7305604282303086018568)) (node (lf 1053944579064430763) (lf 186922882998340) (lf 3195211) (lf 972862188887408666)) (node (lf 12550824099) (lf 1892455) (lf 1966192) (lf 12550824099))) (node (node (lf 2214731785) (lf 13624729795) (lf 974899) (lf 131956831289446)) (node (lf 158331889221648) (lf 7181279307) (lf 3277079) (lf 7231790286609372577804)) (node (lf 103915460010125) (lf 8120901717) (lf 3277145) (lf 103915460010125)) (node (lf 105015777091735) (lf 1108016365720617126) (lf 131954818023496) (lf 105015777091735))))) (node (node (node (node (lf 286725) (lf 135802505322663) (lf 62129454243913) (lf 131955623329876)) (node (lf 5436219409) (lf 46734412161093) (lf 2007219) (lf 8855256905078282829868)) (node (lf 11208532131) (lf 128656552321218) (lf 3178785) (lf 666609717644263436)) (node (lf 8707709976289488486540) (lf 16711885013) (lf 3490139) (lf 8707709976289488486540))) (node (node (lf 11074084997) (lf 105015911211163) (lf 129207851638955) (lf 8855256896282189807644)) (node (lf 12013756563) (lf 7822338331541218279556) (lf 2040055) (lf 9150539923744552026166)) (node (lf 125355869642914) (lf 5436465227) (lf 3178801) (lf 6272586620770541846548)) (node (lf 12819243183) (lf 6913040483) (lf 3309935) (lf 12819243183))) (node (node (lf 109960827576452) (lf 1432179319744348190) (lf 1957999) (lf 125356540198966)) (node (lf 1491095) (lf 57729259987013) (lf 1941725) (lf 5682263782215928414216)) (node (lf 1035927981531652258) (lf 14027432081) (lf 3506491) (lf 891797393312579610)) (node (lf 11879686289) (lf 1603336999258325028) (lf 94568469331996) (lf 11879686289))) (node (node (lf 385041) (lf 12752224440) (lf 62129856913489) (lf 125358016593996)) (node (lf 990895282651873420) (lf 114912455614661) (lf 3326217) (lf 7969903241739952013320)) (node (lf 26941055131661) (lf 117112149942421) (lf 3293521) (lf 7969786163542802956324)) (node (lf 169328146415636) (lf 131407143526599) (lf 131952938975276) (lf 169328146415636)))) (node (node (node (lf 548899) (lf 9076653868811560468630) (lf 66527500738633) (lf 131957099724906)) (node (lf 14026940553) (lf 125907571876035) (lf 1859795) (lf 8855355984270085161004)) (node (lf 11476983971) (lf 42336231399437) (lf 3195173) (lf 891789696731185164)) (node (lf 3288719403) (lf 2834506) (lf 3391845) (lf 3288719403))) (node (node (lf 13221601413) (lf 846779546229620890) (lf 1071985919098699946) (lf 7822338307344378200092)) (node (lf 5704491029) (lf 1630279) (lf 2023607) (lf 8855491099955487916090)) (node (lf 125355869642884) (lf 7449731147) (lf 3309873) (lf 693635713455046676)) (node (lf 16040452267) (lf 15772459235) (lf 3424627) (lf 16040452267))) (node (node (lf 24740957888517) (lf 1564859) (lf 13503521126143666798638) (lf 109963645616186)) (node (lf 102814874558611) (lf 44535120453641) (lf 2023663) (lf 675614717875765256)) (node (lf 10994736874783114616866) (lf 132505178546321) (lf 3350935) (lf 7969786158045244817434)) (node (lf 1466419) (lf 125909316706469) (lf 1523770) (lf 1466419))) (node (node (lf 647215) (lf 1597507) (lf 132507192107185) (lf 126458065109076)) (node (lf 2214846487) (lf 119310502125705) (lf 3211535) (lf 666609712812425228)) (node (lf 1351104630041640972) (lf 9003002017000365523092) (lf 3424597) (lf 7969786166841337839658)) (node (lf 31339772698647) (lf 135805726941351) (lf 109963645616186) (lf 31339772698647)))) (node (node (node (lf 1335443) (lf 16644513974) (lf 1925227) (lf 125354795368476)) (node (lf 1543675923) (lf 117111747322053) (lf 2040053) (lf 8634112148975479734316)) (node (lf 15235113123) (lf 121510062301387) (lf 3260711) (lf 765688909446594572)) (node (lf 3154468903) (lf 1810637) (lf 3309929) (lf 3154468903))) (node (node (lf 1122313) (lf 12685107357) (lf 15906726061) (lf 112161729380396)) (node (lf 116558702747794) (lf 13423403202) (lf 8121032761) (lf 8855491114249139077204)) (node (lf 1324114369164197927) (lf 12396576851988690042896) (lf 3473717) (lf 828743702276407316)) (node (lf 8781505959783715651750) (lf 15504007363) (lf 3408249) (lf 8781505959783715651750))) (node (node (lf 112710479126669) (lf 12819325111) (lf 16175194343) (lf 112163608428616)) (node (lf 12483518610) (lf 57729796874309) (lf 3187075) (lf 6493947543058389352456)) (node (lf 102816082649251) (lf 14295916691) (lf 3293511) (lf 7305766421785276301338)) (node (lf 12550856883) (lf 1099004218327990436) (lf 1867876) (lf 12550856883))) (node (node (lf 1187857) (lf 13624713411) (lf 1085498367919390896) (lf 131956697071716)) (node (lf 4228112407) (lf 936859236700815496) (lf 3326223) (lf 6493920523659648335884)) (node (lf 97318390243469) (lf 188024407916566) (lf 3359063) (lf 972881980096708670)) (node (lf 105015777091763) (lf 1108016365720846502) (lf 112163608428616) (lf 105015777091763)))) (node (node (node (lf 1089541) (lf 1414162721943142426) (lf 1630361895557480490) (lf 8633850931400998748188)) (node (lf 14161191059) (lf 117111747289221) (lf 991351) (lf 8486403093894271664182)) (node (lf 10773348923200854310916) (lf 8117504253868195217548) (lf 3195179) (lf 828739304229896204)) (node (lf 7449468967) (lf 14832738461) (lf 3457387) (lf 7449468967))) (node (node (lf 145140366778372) (lf 1564735) (lf 15906676941) (lf 128654404042796)) (node (lf 1237015) (lf 15436669122) (lf 136905708437720) (lf 134702523285560)) (node (lf 100067236438178) (lf 14027432137) (lf 3408183) (lf 7010456384819777716246)) (node (lf 11216124826914795126800) (lf 55531981545509) (lf 3219847) (lf 11216124826914795126800))) (node (node (lf 918820095555379332) (lf 12819341489) (lf 16040911023) (lf 128656283091016)) (node (lf 15944730714125) (lf 48933703852041) (lf 3211529) (lf 7969687068957837836296)) (node (lf 1053944578930204834) (lf 186922882998292) (lf 3457357) (lf 972878680487821344)) (node (lf 12550824083) (lf 61029942616135) (lf 2031736) (lf 12550824083))) (node (node (lf 3288473609) (lf 14161600707) (lf 811059) (lf 136354877866086)) (node (lf 1335331) (lf 12175328513094859710530) (lf 3293463) (lf 7305577262904345001996)) (node (lf 130303739076749) (lf 8120901705) (lf 3359067) (lf 130303739076749)) (node (lf 135802505339063) (lf 9076870067985174806694) (lf 136352864600136) (lf 135802505339063))))) (node (node (node (node (lf 548869) (lf 135801968320663) (lf 66527500755017) (lf 136353669906516)) (node (lf 11879456909) (lf 55530505183301) (lf 2023651) (lf 7527109346167288709164)) (node (lf 11476967587) (lf 15705137346) (lf 3244321) (lf 8781316788803793485836)) (node (lf 8707709974640019669132) (lf 136903762026697) (lf 3318163) (lf 8707709974640019669132))) (node (node (lf 13221568645) (lf 855787295844221098) (lf 1071986469458690250) (lf 8855274910680699322396)) (node (lf 14161240211) (lf 8412634141899923931268) (lf 16712130791) (lf 8855337977568157040698)) (node (lf 1026915284114751620) (lf 5436465223) (lf 3211569) (lf 7305604288900155785236)) (node (lf 16040468655) (lf 7181475939) (lf 3342703) (lf 16040468655))) (node (node (lf 13422895236) (lf 11732412989545260630046) (lf 62129856929895) (lf 126456051843126)) (node (lf 1269787) (lf 40136939708425) (lf 1941693) (lf 7674512142180183867400)) (node (lf 1400875) (lf 132505178579089) (lf 3244351) (lf 6272631660065350516762)) (node (lf 16174686381) (lf 1603338648727093284) (lf 131951865233436) (lf 16174686381))) (node (node (lf 647185) (lf 12752224432) (lf 62129856913457) (lf 126457528238156)) (node (lf 8117414155484147122316) (lf 119310502125765) (lf 3260685) (lf 972852293282758664)) (node (lf 24741897609229) (lf 119311307415701) (lf 3342673) (lf 792723701350400036)) (node (lf 169328549068820) (lf 131407143526567) (lf 109963377180726) (lf 169328549068820)))) (node (node (node (lf 1204357) (lf 1515577) (lf 66528037642313) (lf 136355146301546)) (node (lf 14027202705) (lf 117111747289283) (lf 1859763) (lf 8634031084182186917932)) (node (lf 12013854883) (lf 44535388872717) (lf 3162407) (lf 7969732107153134878732)) (node (lf 3288719399) (lf 2834458) (lf 3457381) (lf 3288719399))) (node (node (lf 11074183301) (lf 855786745484361882) (lf 16175177963) (lf 8855392004271011168284)) (node (lf 117108525670547) (lf 5302198343) (lf 16577781943) (lf 8486457146985404858440)) (node (lf 1368103) (lf 7449731143) (lf 3326257) (lf 891794094777696276)) (node (lf 12819226791) (lf 15369789635) (lf 3506547) (lf 12819226791))) (node (node (lf 42334217805837) (lf 12819292335) (lf 13503521126143398363182) (lf 125356808634426)) (node (lf 10470252690) (lf 57730333745223) (lf 1958079) (lf 693629111553441800)) (node (lf 10994736881380318601250) (lf 16174948497) (lf 3547567) (lf 7010591495007622332442)) (node (lf 450611) (lf 130307497435301) (lf 1638472) (lf 450611))) (node (node (lf 1216014783430770704) (lf 4765294659) (lf 132507057660081) (lf 131955623329876)) (node (lf 4228128799) (lf 114912455598217) (lf 3244303) (lf 6051198665889813790732)) (node (lf 97318390292645) (lf 9003002018649834291348) (lf 3473749) (lf 792726999885283370)) (node (lf 34638307581975) (lf 131407143297191) (lf 116560715481146) (lf 34638307581975)))) (node (node (node (lf 1597587) (lf 1531963) (lf 61030076604459) (lf 126454307012636)) (node (lf 1812127763) (lf 125908377215173) (lf 2007269) (lf 8855491092258906521644)) (node (lf 8338730055520019054755) (lf 121510062301381) (lf 3309863) (lf 7969786150348663422988)) (node (lf 4228243499) (lf 1810589) (lf 3342697) (lf 4228243499))) (node (node (lf 145136608681988) (lf 1548461) (lf 16175177957) (lf 116559775957036)) (node (lf 116558232961156) (lf 126457260597442) (lf 8120901689) (lf 9150639019429028773972)) (node (lf 10847144912193109418018) (lf 101553901283135817486237712) (lf 3506485) (lf 7674755343157132083220)) (node (lf 1450033) (lf 15772442819) (lf 3449251) (lf 1450033))) (node (node (lf 112711552868493) (lf 12819325103) (lf 16175194287) (lf 116561655005256)) (node (lf 1286173) (lf 44535120437257) (lf 3318163) (lf 6789095448238279049224)) (node (lf 837765199746654370) (lf 116562394103954) (lf 3342663) (lf 7969849208440028119066)) (node (lf 12282388643) (lf 9003074083391570215076) (lf 1884262) (lf 12282388643))) (node (node (lf 2214731789) (lf 14161584323) (lf 132507124760752) (lf 136354743648356)) (node (lf 1297054836638056464) (lf 972888033719779464) (lf 3162391) (lf 6789068428839538032652)) (node (lf 130304007577765) (lf 1777753) (lf 3424599) (lf 130304007577765)) (node (lf 101717107957927) (lf 1071983720075411622) (lf 116561655005256) (lf 101717107957927)))) (node (node (node (lf 872488965) (lf 105016045559979) (lf 131407411962059) (lf 8855211860285916020764)) (node (lf 10403111059) (lf 125907840311429) (lf 8121147447) (lf 8855337975369133785142)) (node (lf 125905692565667) (lf 8707800064226900869260) (lf 3309867) (lf 972854492306014220)) (node (lf 7449600047) (lf 1810649) (lf 3162479) (lf 7449600047))) (node (node (lf 145140366835721) (lf 11732412989545260630046) (lf 15906676909) (lf 131952938975276)) (node (lf 1252030385236402194) (lf 1646665) (lf 136905708437688) (lf 5460866824533992112136)) (node (lf 126455515504802) (lf 132505178579145) (lf 3359035) (lf 7305604289999667413014)) (node (lf 1369155862660497424) (lf 57731139018789) (lf 3416479) (lf 1369155862660497424))) (node (node (lf 918828891648401540) (lf 12819308721) (lf 1080995317913796782) (lf 131954818023496)) (node (lf 18143888187405) (lf 57729796874249) (lf 3227913) (lf 693629116385280008)) (node (lf 1053944579064422562) (lf 186922681532436) (lf 3178833) (lf 101162049536032)) (node (lf 837769598262853778) (lf 61029942616103) (lf 109962706092076) (lf 837769598262853778))) (node (node (lf 5435957257) (lf 15235342531) (lf 203417570787378) (lf 131957099724906)) (node (lf 2617548835) (lf 129206375243971) (lf 3326231) (lf 7453151215494289850380)) (node (lf 6936768500368374268044) (lf 66526426865737) (lf 3391835) (lf 6936768500368374268044)) (node (lf 135802102669479) (lf 62129454243941) (lf 116561923440716) (lf 135802102669479))))) (node (node (node (node (lf 286739) (lf 9076653869361651925158) (lf 66528037642341) (lf 131956831289446)) (node (lf 14026940557) (lf 55531042054213) (lf 2023635) (lf 8633913990591875072044)) (node (lf 12013838499) (lf 1679437) (lf 3277089) (lf 6051225687487578062860)) (node (lf 8707709976289488437388) (lf 16711885001) (lf 3514795) (lf 8707709976289488437388))) (node (node (lf 10000375941) (lf 855787295844221082) (lf 1071986469458690218) (lf 8486403079600620503068)) (node (lf 7748434236364146507923) (lf 8412670170696942895236) (lf 16712130743) (lf 7822338323837052616762)) (node (lf 125355399856260) (lf 7449747535) (lf 3244337) (lf 7674539170375017906196)) (node (lf 11745452199) (lf 7181492323) (lf 3482023) (lf 11745452199))) (node (node (lf 13422952585) (lf 12819325111) (lf 13503521126143666995246) (lf 128655075131446)) (node (lf 3959660571) (lf 48933703852103) (lf 1810621) (lf 5682272789415183171592)) (node (lf 58827831877675) (lf 16174948553) (lf 3277119) (lf 7969732114849716273178)) (node (lf 16174686353) (lf 130307497681093) (lf 1409068) (lf 16174686353))) (node (node (lf 385055) (lf 12752191664) (lf 62129856716849) (lf 131955086458956)) (node (lf 990895282651824268) (lf 110514274869385) (lf 3293453) (lf 5534689831825006821388)) (node (lf 26941055082509) (lf 9003002018649834406084) (lf 3375445) (lf 828752498369429540)) (node (lf 1499191) (lf 127008828350631) (lf 131953610063926) (lf 1499191)))) (node (node (node (lf 1335429) (lf 8120639543) (lf 13282160193960349040712) (lf 100066027552796)) (node (lf 936845489248239752) (lf 125907840311491) (lf 1728691) (lf 8855392013067104190508)) (node (lf 15235080355) (lf 1495239061920104516) (lf 3211559) (lf 738667311682322444)) (node (lf 4228259887) (lf 23220273178) (lf 3506533) (lf 4228259887))) (node (node (lf 13221666949) (lf 1548475) (lf 15906726117) (lf 8855491083462813499420)) (node (lf 117108525670533) (lf 6912811079) (lf 2039929) (lf 8855392028460266979400)) (node (lf 1324087980348203042) (lf 1712209) (lf 3375413) (lf 6493992585651732906004)) (node (lf 16040452263) (lf 15369789603) (lf 3252619) (lf 16040452263))) (node (node (lf 9887652997286160605188) (lf 1564855) (lf 13503516619794991923246) (lf 126456320278586)) (node (lf 12483526811) (lf 48933166964745) (lf 16510730430) (lf 6051225685288554807304)) (node (lf 102815948431523) (lf 1080978823225868432) (lf 3162439) (lf 7305739400187512029210)) (node (lf 483379) (lf 1099008066820260036) (lf 1671244) (lf 483379))) (node (node (lf 1433745) (lf 5033746499) (lf 132507124990160) (lf 126459138850916)) (node (lf 2080595991) (lf 119310502109321) (lf 3260687) (lf 6124985642184786214924)) (node (lf 97318390292621) (lf 5973270551) (lf 3490133) (lf 972870984980430890)) (node (lf 93696104730989123407855654) (lf 135805189808295) (lf 128655343566906) (lf 93696104730989123407855654)))) (node (node (node (lf 1597603) (lf 34638576050203) (lf 1630363545429098570) (lf 131951865233436)) (node (lf 10134659219) (lf 125907571875973) (lf 2007253) (lf 7822257256844736544822)) (node (lf 1351717) (lf 130306155323589) (lf 3326247) (lf 792710507210866700)) (node (lf 7449468971) (lf 14832804045) (lf 3359083) (lf 7449468971))) (node (node (lf 1188989885118226436) (lf 1548445) (lf 16175177933) (lf 125355869110316)) (node (lf 954848892909928580) (lf 126457260597442) (lf 66527500640313) (lf 1103463281961631756)) (node (lf 127005875298467) (lf 12396716465226540187664) (lf 3522869) (lf 972858890352525332)) (node (lf 1369121227842879504) (lf 1876069) (lf 3539321) (lf 1369121227842879504))) (node (node (lf 112711552966797) (lf 12819292335) (lf 16040943847) (lf 125357748158536)) (node (lf 18143888236565) (lf 57729259970569) (lf 3383707) (lf 7010456377123196321800)) (node (lf 1053937981860438178) (lf 1744981) (lf 3408201) (lf 855768598575562778)) (node (lf 12282388627) (lf 1099008066820014244) (lf 1917034) (lf 12282388627))) (node (node (lf 3288473613) (lf 15235326147) (lf 132506990543024) (lf 128658296356966)) (node (lf 158331889238032) (lf 1663051) (lf 3227927) (lf 7010429357724455305228)) (node (lf 130304007577741) (lf 5973385289) (lf 3227993) (lf 130304007577741)) (node (lf 105015777091751) (lf 1108012517094375590) (lf 125357748158536) (lf 105015777091751)))) (node (node (node (lf 2483101701) (lf 105015911276715) (lf 131407411962027) (lf 6863008536317934354460)) (node (lf 12013723795) (lf 125908377182341) (lf 974951) (lf 8855355989767643299894)) (node (lf 125905692565637) (lf 8707854109071898132620) (lf 3457325) (lf 5682272796012252938260)) (node (lf 11879702699) (lf 1777873) (lf 3244399) (lf 11879702699))) (node (node (lf 9664798852) (lf 1432179320012849182) (lf 15906480301) (lf 102266795671606)) (node (lf 12215050386) (lf 44535120453701) (lf 1121531563521802424) (lf 5682227753418909384712)) (node (lf 126456052375714) (lf 114912724066449) (lf 3391803) (lf 7969687076654419230742)) (node (lf 11879702701) (lf 1603338648727339076) (lf 3383707) (lf 11879702701))) (node (node (lf 918828892453732493) (lf 12685090993) (lf 1974385) (lf 136352864600136)) (node (lf 846763051944411276) (lf 57730333745161) (lf 3260681) (lf 7969885227341442498568)) (node (lf 1417261) (lf 1531272257522401300) (lf 3211601) (lf 7969759141945038684196)) (node (lf 169328549183524) (lf 57731273252903) (lf 116559775957036) (lf 169328549183524))) (node (node (lf 3288604689) (lf 14161633475) (lf 2023669) (lf 136355548954736)) (node (lf 2885984291) (lf 13691871426) (lf 3277083) (lf 7674512144379207122956)) (node (lf 8707709976289488486564) (lf 1549304248486494280) (lf 3440987) (lf 8707709976289488486564)) (node (lf 105015642841255) (lf 66527500755045) (lf 126458065109076) (lf 105015642841255))))))
set_option maxRecDepth 524288 in
private def p15580 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa8400882a890f314dc0ef48778ad20d6243ac29506d921ce1a383a090e3122c1e883cf006209d4151486f87561092436c0af06d521ae1d783ad003121a611884c890cf07141324865835205c2431c1510449156e2ad858090c3073c10d485f820a055a42ec25110b60704239485b869a01c220dc3a508352166195858690af1314263831890ab09c417282b280b700ac02d485386020c14139879490a309bc16888488fb3008403d87d8909f0ec42124549831e1524278484d872a039a425c021058a2126158881b006d07a60f480bc882303cc0f680bc85b30b6425b84108a4b058407f852485e30bc402343e9803e00e21f1c3e307d21242423c547048109f61cc84c884f709f413d84908a37065410b851a908b05ec1514821904205a2421c0150575210600e8034907f097c264483d83ce030a41dc565066d20e610b824081eb03d4401483787560f3a214c42d08a210a2236c46d099120d60d1881e906700c4151483183d61f7a417c13100160ac2416c0d50f3d20ae13882b2902309c41514807802e0a923f9c49309911fb6009800d02411f8e2d0852e830309b4158417d830213140be433d867a11da292c18b0a4a052a3ebc4f50fbd1e7626e803c8b7f13842ddc52b036d05ee13b8275092105e60bd81788b7300d43eb87de8a7314e429745b5846e038a2d7c097018116b63f982b08b5703ac3f145a9831e06f22d3c02d0f39169607587ec8b470c94408459d8b6a16aa2bac5b50ae915de2d785768b0f16e4403454d8b72167229bc54d0a6d14862a685208adf161c2b7459b8b4e166a2adc5a70ab516362d3858c8b4316fc2d445978b7e165a2a5c54b0b4916562a585948acb152c2b245858b0a168a2c9c5850b2515e62d085788a0f1684283450b8b76142a23ec5ad08f916a62d4847c904b01e4412423d842e03c40ca823c8fbf02543ef4385894a0e121e8c49507a10da624b8368879f12541e743d7892a0f5a1e9c49507a50f5624a83d486db125c1b64367892e0d9a1b5c49706d520a613c82b282f305e42644827836201c2412c0f50069208e21884c8904314cc28fc5a70a3d037e11b80de8f9f063c03f81b68a9309142a2c5850a9114460cc80f1042e1f3c12285110b5e151228dc51b029913be011804280db13bc036468585f21a123d2c0230f49207e046807089ef003c01f44ed80da13b42d784f7101202f240ec34708ed206e2a784d8826704cc0364819811a205a2acc5bb0ab1205e0cf807089d301b427485b909b200e400187d0902b06840384813868211da28ac1ed0a2904961db812490230b2c158480d901a01b2407c34500e12036276880b89ba00e2279c4f300d920260f3813a900f13a403647d18fa204c2402c50301ed200e00f80348fdb01e40c685148fb700843ecc2d7006d145626a85850a2a04bc00380030fb1135627084fb0fd904ce26a81328a8f16842a3451d8b0a14720fcc09703f115562a585548f7f1efc3ed4801820a0482275c4eb00d903d63f480f48fc3040c3f047ff805a040c09045bd842e052229fc5bd0a7d139e28e858509cd1f9604281730fc91ff60d0813a8ff706843e1457d8b7a15f2278c4f100d915a62de85688ff3073c0f047db839e077a28dc06d0fb6146a28cc5b90a311fde2d785108fd3141426ec5af09b914f62df853c8a4b146c29281b88fab11f43ea85888fcb00a402c450d8b76146a26ac7e90a21134e286851509a6135426c85530fc91fd6276806c8fcb1f9401c45518b5e15423f9c5150b0a154a3f8c10102611fbe33e81470ca11fb601a8001017906ee0dd806c8a4b16ec29247e78fce01b23f5c5af09ed1fa62d784ec8fcf13bc27c80bc837713c40dd852b89aa14aa3f2c005056113d62dc84f48fc7007c03c87c7806a01b43e384d88fc306b40fb813a89ff168427f47df81de02f23eec5b90a19153e2dc854e8fb716ec27547d9817a00d43ebc4f50b7213623eac5bf0b511f4e26a85148b3316f42cc41f983f202fa3e8c51500da1354278412b83520562091c123001e04aa3e7c101025d1f3604e80d28f9706dc3e4c06d0a461f1e2dc84e88f8b06b43e1c10302751f0600880170241010601280408977114c267410d821a043c248438589260e1425d432180a60c823dfc5b30a6316f429844bf894e124c10884be8f7b042400c45398b7e14e22d5c5ab08f915ae2da856a8f77128c26747b9894612f624984bc8af7128c3da44d789ae15ec1c54583868211ba2a1c5830b0e150a3dbc3590716159e2b385bf0af51ed624984ba8ae70e3423e857f0b6a16aa1b8c3710ace16fc2b947b3844e08a40ec81568383071c0e080708f63044c0d581568f5f08dc26447ad835205523d5c1a702ad1ea61bb83588f4f003400a82a282e304140b881548f4b022401f47a384f20bfa3d0c27906091e7e04b80b08f3b02c400981268f3714342dc85228f3308d426444f98b4213e2084c107021212423cbc1a500e1026e04d8354863f0e4c18f479587260c823c9c493094612fa3c8c2730f210ad6171827105690bb617482b48083022c17680408f230c4417f478f85d20aca3c6c2370f170e6c2644789835605623c3c10b02a9162e2de858a8f0b10fc3c1c39309911e0617c838e8eff0fb43ba477d81360294070477b869201c23bcc0a501991dde1a8835300311dd608581a70285) (q (ReplayFast.packedGroup 6 0x8cc12588d304c5009e11983950fe6009c47e8440804f120c2c7823303a6076c0ec848d0912009c11082650ffa0e541c387bb034a11740e48053109a02d4008893292af110426443c387860d6249bc4a5123d009e1198395004d0e1e1c388b091fb092c132846b0f75224e0658233072a089c1258265044a067c0ab800f002e0d5449b88fd112602d407348fd818a0c1442e8281071a15fc2b583590c091f563ea88fc926f124c25187b1099d095612a8937044921761ca88210636014c0384821868601c22c0c5810f0116c60e082688b4311a40dd43b9893a0ee20a2c1450446098c132820d036a20840ef447d88a621721dcc1cd041e168423e83b90b62077c1de84b891a70834469458f886e1e2a1aec85106b9156e0e0826486e70dcc1c643c38b1e0f0a187c55b061d167626b8588819708cc00980ca8b370734250859c8aeb0314070456d823222d21b9c57506e5159e1c7841b8b02105a115c2f905120d642b3856d018a166c20d822a8f4b11dc3d282f292ab09ec15d43c585120d642c783c4804f038407180270169254e0d7804e92a30f3c018812091f30ea447c494f85ee0a0418c494d83ee089214bc29707a5089e125822692970ea41e94949886a1b324a3c43507ad25160078017054519ae33584050ca9250e20685d892831ecc112493f844a09940cf8085039124f611987b30032032e065892a925b08cc48c80cb0466030449647b383b2076c00c4227844e12243d9493b8496098a49cc19f02ad1ece12587b3045224de0d584ce925b074c12984ab125a082a3d8c2250f621242457c495115d24d609b893385660fda498c273060515d62ba857e925f0684238492d8f560892495c22b044e06a40ab4929841e190a190c39b0641249e1a083008837051420d489f913e0d7a492c3750af5248e0e681de915722ac0f24921888611ba48fc3870f6912f610684bc923b0d1c237491b845e24660e98247044d245e14483588307074c0c14105820a0572433c23510cd245613f830490db1014337429b872e0a6c4364913846a1fca488c0990161150e2a1821a90c3031c430433f867e01c22c7c56f0b1d243e25483fa820b044c08283d0921b0274066490b8b6615a41ad4909875212941f843f987f216ca2b3c38f0ace0d62483c20f0b91238e471835e920b042c0d3815c9207084c131490187fa21e2272c07d09c9232e1ca88ca800f063c003451b81e2146a444c083111107a607981e8867b10dc19e45a980fe16a2456c39111590166042805891ff027406048fd87fa21fa437c42f10dd05c60d481708f63107c3d84787834e1e1a47dc11902d523e625e87b507e60fc40d681f710aa1f0c1e948f7870e15ea47ac24f019123ce0d08140824f004c00681269093040c09f43ab875610bc1e84087810e017a3e7c1610f9d134e42484d2826b040409a48f187220da2475c40911d523be32f84010cb123b632b88eb881a19d2143c289050e194a3d5c10b0f550bf621883b505fa1092405c3f507e2081405f416f834204f202cc16f0056016227fc3e109fd087607e880a82e308740b848e986aa1242473c48b06d516960f685a491cb08cc06648e38ae214dc0f248e1893612e246fc1010fa1237645583c48fe3064c3f8474381d603da385c53111511c2625c85a10b611b361d483d08d83066428a43f98a6207921fac3f9090a0fd206bc0d70e86036c38540d781ba035c38446bf8d7e1b0406d86cc8d7f037406b86be9093002c001884891b7133410548d9886a0f3a46bc235038a09a246ac43d0f31084625382110979212e136884a91a71f8c0ef487990f221fa468c8510ff1233e1d483f6919b108421183f0901706343e844d389a604c22dec15d02ae074c28ec231044d140607e84ff833604c2272c3330293202c2b040c98956133a027c10d0275001e10b8163009e032400080070291013e28084ff0a3a13942de8003009d1e2e119878a8293062c0a44135832604d2465c23901c6213404c80d28b03166c2c048c990a60c7a2cbc5970a5d231e060820a918b08bc44043b98a5e14dc2d085b7077212e2461c22f09910bd615d82f491830e941df48a188f2228245fc4c504c922f607180e1004e017245dc3a9079d22e61d285890b2e105a45bc28b052e0062030c02b00c122d61d283c110f321e42c848b38762115c21544bb895212ea3c9c3830f2522c619d83a088fb11f42b78358915f10d426448ad87020d9a455c58d0a6522a60e681e0914f0cac452c44d0b0a13c2451c3a507811c8e0a387228e430be41c5471f8e3e1b9c06c872091430d6c44fc1e110a314dc2b84541828e086c20c859b0a8114e6194885083e312740e8820f03c214e40f8489d834e042c09e489b8342225244cc02b00b919863348661050a1952088c1110226124244bc18b09e12256081813c912702140b7805c9123088c068488f833e05b4082815487870e941e1414982c60522273c02d0169052602784e70291112e20a844a911b06a403840958862109a049c093012a1ba2445c0310031060e1d984ad092101560e18235087e01540c1414b831603fc0b0814a9113119c0de4887813a02fa442c2230f59220e0bb808500b9220612381d3044921fe1d183c090fb0e4426440b981320342059c0b9001a02ca43dc48b079d0aa621e84c8823b0ebc08e83d08543) (ReplayFast.packedGroup 6 0xa36017849707220dcc02582bd12c2035406c81f1051a0c5c05842cd869e0b3c16686dc869f1b6c1688758862f0e7c15e809705660ab603a824101d603dc282850709ba09641b782ad0eaa1d2c0c7806c84b3210436c42418d8e1cfc167873c83e3097c0dbc4c9062e02ee236808d069d012e02584c506a60d9406c807512c20d5c05d81b704ca09a40fc81f10d8e1cfc2ee84df0af20dfc258874083e30d4c01780d5122106de03a896106a600bc05d83730096131406c80d5011a06dc2ee84df1222141c07b80ed03e2097436741f183e2098a0dbc08d036e07c60d18070836f07c40db80b90f3e1b1a0dbc215036d07c636b86c9013a02c20dbc0ed01ee14242a282410312207a05dc37306a60d9401780d512c2244407580bb01b201d42fd80f70a0a13742ee836f02b21b62025c37307220d4c1b2802f01b2035403a8961092e0d5c46180b90992012c171882d0bf606dc3a1850509ba17741b786d8836f036406a80750bf61b1c3a085dd09be141c2bc80f706fe03b425b82590e71012e025839100ea258406c835306ca035424b88c301721e642648373005e037425a85dd09be141c07b80ed01d609640db81f10e9a12dc3ab41b781b206da0f8c4e50bd620840f8824d0bc9096612c86cf8f3e1cea25ac04b0722258406c835306ca035424b88c301721e6401786db0c6212d4369816302ce1b4440086ce896b125c41f84b48dab09bc19482b0896b12d436a404b872225841a980d5092e230c05c8799009517de0b181670da2219436741b780ea1b6c00e803709be1384283852b01ee019c076875504b61d2c0db816302ce1d2443287468bbb007401b404b86ca00bc06c80d500ea02c400980970bf60d5c27285dd06fe0a64025857912b217dc26f8119006e1b3a2fdc0750db61cfc00e80eb0fd203da1a9c37306a60e7c47844e58be601342ee435380ea258406e80d901aa01241a987790d86007401b84df0a0e1d0c060871e86e70e441d0838107060dcc2fd896101b203741c883a110aa0d944b5849707020e0c1b984e501aa01244b244e5918603741d0885501b2259c4b585fa86e7258406e839107420d941c0885501b2125c1b988c30f32259c39287270d8625ac192801d0bba0134272496781aa033a1b9c39107420d941c0837510aa258406e80d901aa01d402489650d8625ac00e80370936137c1b985070e85259626280cf019a092c4b3801303b608944b6893912c925b600a800d086210bc152496b8e4a1c9c16586c292d3205c462821292cf10f421f8967054a00540664967801a03324b2c08f02a609924b0c391004a258404583a1070201123e4c1910f9222224b0c39112c1258e0c581bc92c30094020804305de0e82178c08b05e1257e08581a702751d6e13c82ba8b2b0f7428085170b2a103a3a8c4c508ed1cc60d781408e331c643ad80dd01b21cc405c8750915302ac454495d88a60fc24adc32306692566018812892a304dc09047f388621fca49fc0310b1d24f604580709277069c038415985c620aa089c15902aa044c212492d88a211c2493c451084d155e2b4855680f701ec01c47e98fd200da481c4ab042523f61cc87ae91f310e40e2847090c708c443148e791ce0f52429c29511750c061808437124e214a46ec3ed08d522260c88888870f0e4c1c3411d887a04722a4c0ed0a9103d603c80f4863b129447c431b863a130c18d45ad87c216b427f48d3838606fc03848cb87ea0fcc1d982b288b712a422d84ce912710d423ec47d0975217605587f8909b07042d884c508e51dae01782a28147028c066476384a201c23afc251099e069445f4715845e24ea0c2c187030a06fc0ae4711884e1e1c1fd470d890e12240534077875a0a441e7400780ee001a35ac3eb09211a8e11b884c81c7039c071809909cd1a460eb80d28b2f0ebc3004169828e05a220cc597083116de29b85b709710d46148835106d51836306876b0e2a05943b1460d8c1a05840b387108c1b1c340b1875e8c17067c0ac4605833e0552300c43507a1041e246810712a1163e13980188ae7084c46b456b892a132213fc27f05fd159e25684a10921146e0508490894307540eb801888d706bc09e4441805e02d21e1c1010a3501460388051119509261ca84c882a709240384145872a1e62065c02706ea0e540a983a10682032c01383750af605121dcc3790c010e3630283770bf5088646e81de804f0e540138497046613241c6822108810e360a9892d0719054e1ca8497046613241d0831706ce123c1258152871b0e0c0a2429b8aca0cd20a9c395046608941c681530356133c243836705360a3449e438d872a20841d0422b874a105a0ecc40b080e1972013c221004d0516119824b1205009e0a2802709a2182a0a2c2210289032e0e980ca828b009c1d28233044e126c0628145039615ca0a2c23304960994113892d004e1344112819f02ae005c0a2822b03b21a7c182868310ba046414083c2828b1a3c35081cd02320512065c0cb046623141238265033e055c49f800f016a2132110c2330496156a0ecc3a50771009e1ca82331126120c24480270992092c132846b099d009e449802709060e541198957091207641198227049609942678443034a183406283a50ace0e3417b857f0ad60d64140885c83b3074c0e586910d6a1a8c08c83a50942))) (q (ReplayFast.packedGroup 6 0xf6421085390df91b3e23281bc843f01c444681ad03461bc4377821f0de5177608586f102061bb40cb8705104e16ee0cb870503161bcc07f83e88b2b16541ec87308b2b018c2ca86f30ff616ec3764595831615da28cc0891029142e23187028a0b205437942ed85d2043417644db85d21bfa188c6ed06e21652139c2bd05ae0adc13886f883771194381408383421bcc0d787050312020c19384671149052e07580ed02371b9c10086f681ff0fb437d870300e601bc07f86bd011619d437f86eb0de60c94234818b02c217740dd40ff81fe045c1f686fb0e060f64039801f05a200e429c84d909b6138437e85190a0a142c29586f3031605840a5811b0372104c1b8846904e61bfc18883028a0b023437f8505064a0c9c37d83ed0e09141637580730a0a065436745ab840202fc28dc09f0a3514162d585870dce03a407686e90dee080444343e9811a1bfc36a807301121af404686ff0dd61b44377806f07d21bec282813c87d31bac04486bd01d6023437f807305960fa426c84dd0b0e17dc367c1970d9d1b5619183250da71bf43ad86fa8da303ac0c985ab0d820c9c367c30d0ded1b0e3818469036a0cbc04782eb0d851b2e15e80730dfe022c364c03d0d7911263bd84490af30c9c37f444983220af43bd86ff08ce0cdc2bc84488d8f022c37f80890de60bac38184690d87176423b84c310e519ee1ee87028ceb0224038423f83ce0854129823f0ded034606a80d08cdf03b40c785868bf70b44158881b007917de0ca87f48bd706340c986f310321bc22f2c2790f1d177e0bd888a8bbb03ac07486e70b8723fc37445bf87be1c0a2ddc01f0a7116b6193870489ef040c376810f09ed167e37886ed0de605f40b08636821f043c08586f1022e0224379817d02c2167c173870307a60dc431b459f802e0aca226c08308d20cda005c08b00160af4277400b8e0611940cd832d07c2002c2cf844c80170f8419685510fee0ac400584fe8b3b1be42a5c3111261145e2d686f10fe2145c2a5859d089116b611186eb01d61f34373421f87ba1fc428b854b043e16762098415088f1e8437e421f88ca0f740c6844682e311941ee818d0fa213c410e81bb01f604042c286ed02be1bc42248171110a1eb4209821f125515e62c285628a2b1454373457792be1bc22afc5090e05156644e86f08a132224164846701060c9441d852c861b1334382430b88c6119437f88350de50c262ef80ab0b8505260a4873506161bfa0a4c30d06121bf203ec07d029212da283c8dd07da141600b82ba858f0c94163833689cb004415b42fb861212dc20a855f0ab20bea05bc413060900be01780b6896f0c244ad44b58ba202ac2e0444b832e112a23dc237016511b60448046816b00bc04b80b4883710b42bd8451073e11ba1fec48b090e25721dfc37906b50ef614a887b11590e2e1c8838110e90dfe17c841b07150dce0b281630e5d0366244848d07e1035e06b80d886e31bb41de86f886cb15441584357899a0fc20eec017002a07721a9c43b079d0d3e1cc831d846e22ba18bc47b03bd0b7e1a58476859f020c3e442cd895a082a10dc1cf028e086a13ec497047209f2160c1ad009d0aae1258260843308ec10c41e9855607a2156c78707e50a960078806851b10f43e0425b887a0f4212cc31d0f7509061cb829906cd08a6254845707e507f62df880283f30e5406641f1874a0a241df82f90b3907a61b883588147054411480a3044906de1cc836a82830e0c3da40d981b21bea086c0110085036639680d90e4903e637c86ef0df60cb407e826d058216b206ec0750cea19fc1fe867a81731344339407580ea19cc200866e80eb0ffc20386788097050409e81fd0219007600e85c100ea0e4402583650742012424b80ad046e16d426481b7117e092c069407581ba007403a80f90a0a137405c839100960d941d08961057a0a5417185dd01f214142bb839110e615442ec8357057a07a42e9840707fa0dfc36f86d50dc507a636586e506de1b8206ec39100960d943c883a0817316bc025c01d00921a8c2e0401d81aa036406e804b057a007441581e9054a02e439482cf0e4907a61b9801d12c2035406c80dd0d860e7c05cc391055900760f4824b092e0e441b9804b057a258406a81e906ca07c401781f9046a1e7c00e40b182221eb200ec0d5017200bc06c80750162004c3d68241003a09643a5874902c6062c2df803484b30af416f82cf0e8201d43a1850509ba20ac12c424180ea1b1c36986d10e8617dc0c585bb0a1107e61c8836501aa02e424b837300960af403a896101b207a40f8826903f2090407580f70a0a13744158841059a1b62120c73f0d8e0b7c3a041f184b606da0f4c04b12c207c4131822f051a03541b2802f057a20ac05880d50172036403a8091012e090407580f7062e14143a787530fd607a218bc0eb01b2035403a804901ee14143f5836f0e3207a43aa428d80960af406e80d912c220ac14680d507220a94156c77906d10a961cf8372851b1b0c39282d10e5507c602582bd06e6037406c80d512c20e441cf81f106d220ac3bc87250d860b3c39441f1892e0e441b9804b057a03540f88265045e02e406a849707220dcc02582bd12c203640f88265005e08d4262839f051a0a9405887ed07a20ab41d482b4855b025c15642a5805e0af415280150161) (q (ReplayFast.packedGroup 6 0x2dc0368705035e1bbc04e86e903621bdc0d586f1042e04040d286f300fe03fc00280150a1e1fdc28687f5029a0ca42098204813f02dc0368705035e1bbc0d586f1034a1bcc03f81b10dee027437480a1013e1adc1ec83e3056e1bea036c0b700da1bcc0cf81a10de21bbc092850f032a0f643f84195824a143c05b806d0de60684377819f0de2040442184ff0df5049604e86e9016e01b437981a30dee067c378821703421bbc0808005002a14340a68413053501b6050809f002a1adc09286ef00da1bec0aa82ba80db027437480b7024a1bbc0d686f7034e1bc410b80ff00fe0014196884700d9056603f83e1043a1bb42af800b0dfd049603f8005002a00340098195064e0cb419583030dfe1bec37e83d9056605642f282bd0df21af438184650fb20c44270852b0b2606e4207815f0249065603f80ff000a13c429581950dee1bac0dd85a8832b01fc0b8870281ff027419f86e88187087c38140b78dd6067437d80c30dfa0654382807100e6005407f80b701260804379841308920aca05bc09d0dd203a407f80c30dfa0654382807100e6001400a84f10b0a02dc22740ff832a1c1407f867b0ddd06760ca870500e201cc07f86ef013a1ba400283e1065a0672061c1950e0a01c403980ff0dde027437480050656030c37d83e1033b1bac074819c81870654382807100e6030c37b809d0dd2001400a82bb07b21c0c18588a7067f03a4375419d907a04ca0cac6db0187030c11f809d0dd208ec07f86ef0142027c00986b7033a0f641f186fb056e065437842b781e2001400a8101042e237c3f883290a1e1bf42868305082605320cac195083e0ada0cec015018608fc04e86e9000a03c407f86ef013e0284038833f033a151c11d80130786065441c86f087871adc20984cb0922107c1e186f0867f1adc15d86fb064a1bfc19f83290df90cfe1a6833e833b030c11f809d0dd203c4050809f000a1adc036819d064a0c8c37d86fd07c61d6a0cec015013e028406184df013a1ba4078800501fe1bbc11f806d00e214a4289823b00261adc37f881f0de606f422f819d0df60ca437e833f07b21fc4378842103290cfe22e841d056f132c248419d8d6e0f8c36582b6818708fc382819d0606005415d86fb018603fc37783e1013a1ba400280f103ce04ca181c32d06561b4a17bc75b0df906760ce84ad01850676382809d0dd203c411d80ff0dde028404f8005002a004c35b8491076206543788101042e06740a6829b882a081618286fc84030054193832d06061bfc37d833f05650676002850d09d60cb419584470df506560ae851d02ad03fe04e86e90142027c00286b7032a079c102820109221bdc078819d0df604a428383b10e0a03fc482832d0de208fc2788545047908fe0398070833b065404f80a10d6e0814248801307ce04f20aac3e707de1242031c6ff01161af4168803c800b018c382800508ae08fc0c48129802604f2031c005047e06240098443033a065c37b86f100c604ec09e884f0866091c0aa4063847e0624009813b000a065c3788423033a1bdc2218063047e0624009820307e204f2031c23f06ca1c140ce86f7031208fc009813b03120644379881f0dfe04a437e823f00d6019c0318091002a079c10086e7056602f415e87a309fa142c183829a8253001411f818900260bdc26a86f702520d9438281970de21eb4219884f02790d9600a836489ab08fc00a819d0e0a0d961f682ba825304a435e823f0312005403886dd0d8e1c141f682b682530d9411f82010dce079c03381890122005405e84f909be04a403886cb056504a60338365047e080437381e7012202f427c84df05ee004c09488dd0e0904a6002800d0026110c0cb886f0de2054401b81290da10d9611f8189032b004c09d4005847e0624009813b047e001438281970de224140ce82530ded03fe0eb809d04020d92002c23f00d6018c0c48015001a004c35b807109aa0574378818b032a1bcc37b86750d7a04f41ec83e507da03fc38186fb0dda1fec0f38567040217ec05286e7000a16e437444d5831208fc00a800d00261adc3d984d5027a141e1f286b489ab005400687b3047e029426683658a3a1eac116423f8dde066437b819b0619034606086e681270c9c40f86fe80671bac0398033011e03ac0f384d50a8a08fc04980bd09f2137c01e86d70e05024e07580910002024c0688824801303cc04086e3006e136426e854f09ea02f400483650e0a141c37d83250b4617dc1ec8558806f020436c80368dc703cc04080050002007c05e86ed09fa1fac44d855507b2168c37d83ed0e0a0d96193819d0fe90cbe37c86fb04da0c9415e80810dc61c14375832f011219d440a881703461bbc37886f707c203b41b285f6865f0cbc17946e3865e0694370c67505e50ce604083390df60c9416384670e0a133437b80ed0cde201219cc2bd01021c0c2348339060e1e8a199c081065e1bf40a4832306651b7e0d286748be7022c023410d8e060acc13c82710df2043437f831b02920b4c2f9410d8566022c08646dd8312064433a86f28db7133437b46d985ba1c0a040c0810dd50fce1d8842107e51b5e16b82d10df21bec1f682b480ff01fc37546cf83221b3a368c01f0dd914e61c8836a83fb1af437b818f00f21f0c376801f03fa057c0b086f102161dfc3ba81570df6) (ReplayFast.packedGroup 6 0x1bbc02385190de5011e07486ef09ee1bac07f86f701da011c37f83270219011e04582e9008d043616786fe81ff1bac0d6893d02761bfc0a58327059d03a638186dd0dd603fc03480ed01d21bdc374830b0a2d03fe38186dd01fe1bcc03f846501ee001429385230fee216409885010dfa03ec37682790046006207fc6dd0112205c33a86f103461bdc07f81ed00761b9a07fc7f10a26151c0028511048a1ba410a80d281ef01fc0de40ef831a0c9416483df089a15842a887f7105d02f637580e90b8501160118044814f0c9415f818080fb027c37982bb00fa1c0416d8081002e09ac13882790df21bf4191889d08d61bc4382846705f501f642a86d90df21d6c01086fd0e06027c379846900f9027e40a809191e6226c376801f0dd6023437f8073029600d426e889d0daa1bc42fb83e9023501e603f879c80db1b9c079851480cb1af403c86ea807700140604039857a0b5c41586f8806f068401b86fb027a0f6413682c5004200e4382809305621554271803a80730f64381806500721bfa032c081064a17ea01bc1a1027607dc37a81ff027a12b41ec80050d6e237413d81550e0a1c0c28c809306161af440f80190dfe006c04082dd006e138427185930aca0b6420783350e020edc18380650df20bfc0a4406585ca0d84150406392761bc426c854d00e220540d786f30e0a1194195844a806700cc01cc1a5103d00ce37586bd0de600e403880630dde133401986bd007207f438140638b4a1b6a01cc1af03621bbc2d286f6800b005403686e700721bec002832d06520c9438286fd0dfe0bfc3758821067606bc0d281b10dde1bcc37b85f30b4a1af2002c0390df601b4373836f0e0203fc03686e7026a019437780910dee00e437d85bf00ca1bbc03186e9000a004c46f87d10de203f411188850dda223c0af87cb0de5024601c86fb00da1b9c03286ef03da16fc002806502661bba032c065000a0684379807f00da1b9c0d686f701e6161c28186eb01e603da032c06d0dce08fc0028091002604d4276406380ca027c38280630dde01b437380ef00721bec0028091034a08fc038808d0dfe0c9405e87e680cb01b437380630dde01940f680a680cb1bcc03280a78dee027c186406580ca01fc03186ef00da1b9c0778005014e13c42a28242814f00e437d806d0dce0c9403886ff01161af42d286ea80cb01fc04f870500c61bbc03686e700721bec00a81b103561bdc37881ed00ca0ca437e84590609027e03186ef00da1b9c07780390df600141f0832d014e04a4379807f013e07b408686f68253029c01c86fb00c61bbc03686e703461bdc0f6836f013e1c0407fc081073e1bfa053c23f00721bec19680630dde01b437380ef000a13c43e980a70de6056427f86bd016f000c3e340a780da1b9c03186ef013e07ac37a81ed04ba1bda04fc0390df60cb403686e701de001403186ef07c204ca031c01300c6027c03f816f0de5027e03180a7002602dc0d381ad03421bc437b86f3013e019205bc0630251029e01c86fb00da1b9c009832d064a1c1437f81af103e050c038808b00661af2031c0390df6004c03181ad047e04ec0f380a7065a0c32053c06d0dce03bc00280910fcd018e031870280cb085c2a486ea80c71bdc06280390df601b43738065035e08fc053832500e21bfc031808d01161bac26c86f309ea1f7c0f381fc814f01b401c80c500ca06bc11f83d90dce03bc37d800509e213cc2c385450aaa136405b807100c60b24158826f0dfa08f412286f1042a108448240658e1a03641f8848b014d00e603686e7026a03fc377806d0dce00e40f686f703d61bd4032807b84ba1bca032c07b0d7a019442183d9000a005403f82b3057a13a2086c1a303521bcc378807f11bd03fe03288430072079c03686e700260fb43fe895f02761c1438186f30de206b4232807f0dee03cc44b852b12c501ee42183d90072079c03686e700261bac07580ff0dee07b4377807b02760ba404186fe81ff01ec03686e70dd603ac03282e90d8e1bfc3818071010206c40d181ad0e0a1bcc0b886ee80f70034022406580ca01ec37b406580ca1af4034884307b200e40f3806d0dce005400981ed0dde04ec041878f0dfd01ee03286bd002a01ec03881b10e0a1e3c2bc407b8d8e0432032c07b00ca005401e82bd056501ee01c806d0dce01ec37f83270e0a03fc37780bd83da1b6a03dc015056600e4381807b0de60d24270852b09b21f740328843017a1bbc1f686cf0e0902f642183d9007201b437381ed0fe21bdc44686f080f701b43738835011a1bdc40a81ed0ddd00e600a82b3057a02f427c84df025e1af401c86ef00f61bcc03f803c824b0b8c38187db0df103fe19383650e0901ee0098125034203fa01cc12f0d7a02f427c84df09f61f4c15e800500f600e43798065024904be05e84fd0aca0af417482e705d61bac37f86f90e020ccc19c86f3024a1b7c2d64039857a0014097803880f701ec097c003025d02f603686e7017a04d607586ea817b01b437380910179049603686e7012204940d281a10346067c38286ef0dee1bc438183dd026a1f4c27d8410824b01b43738005012201c403986eb01d61f9a07fc0930e0a0fb409e40b78026202204fc1e7027d01b600a809f00da0aec37d406d816e01b438281af0dde03fc0d586f1020200142df813081ff)))) (q (q (ReplayFast.packedGroup 6 0x1cc037800b0d7a023404986ff0e0a00dc37784cd0d821bda01bc0350df6002c35e83270e0a0fb403e403580761b9c0058325065a00cc37f4003806a00dc37c400180761b9c09a80030dde00ec373802100e6002c35e87c70002007c3f386ed03ce00e2012c22301a5000e012802100e6002c35e85870fea1f1c26c87f7000600f409882bd055e0f6415c86fa8073040c010806f027500d608185de80430084012c03b026a1b9a010c0410dfe00d401c803f0dde063400586bd00fe009437c802105aa2032012c035004a1bec01c803f0dde063403f82710fea009437d82b300161af401c82bd00f1010601a80250df600e401f86ef031a002c35e807f00821c0c03881ab0de2010c3fa88df09ba0f643ec82b50df1010e02080710362010a020c70300821bf438280250df600e401f86ef031a01fc23283dd043e229c021c6f701da1baa020c0250df61d6c01f80250df601c401c81b50e0a01040d986f70dde063400586bd00fe001403680bf095a0fcc3d04041804a030c37d4035804a1bec01c803f0dde063400586bd00fe00ec03686f7111a1bc402386ff0082010c38282b50df2008401a84d90e061f741ee87f0808f00e401f86ef031a01fc00586bd007601b437b8327104e1c12021c0250df60104382832b0dfa00e401f86ef031a01fc00586bd007601b437b888d0de20f643f888290fba13640924041807200fc377818d00fe002c35e803b00da209c37b4025800a00940348040804b002c35e803900fe00fc377818d0b7e0094381404181820102019c0330e09010601c803f0dde063400586bd00fe010438283e1065a02dc3e840418dce010437f800b0065010601c803f0dde063400586bd00fe0b2c19285bf09a500fe03881af0e0a00e401f86ff035a1bdc00586bd000a157c37d807d07b204e405f86e701e6020a01fc071007200fc0d787050376069c37881ad0dee01fc02080430a46258a021c07f0cde1baa020c1af0e0a06b437b800b0d7a0cb437d82e300861c0a01fc071034e1bc40d78705007201fc00586bd0e06119402086ed0a4a00fc20984150a4e1bf426e854b0fb21be2020c03900e206bc382870308ca002c35e81ad0dee00140818041127e010e37c87d909c214ac2d486ea8083040c01c800b0d7a01c40d386f1035e1c1400286fd082a018c3ec86f90062006413882770df610ac168865a807f062c02340398de61c0c00586bd00720f64020803907ba1e5c38240398f2e002c35e803f102a1bbc1fa88170de201943f887dd09b200f400580390d7900fe00586bd007e010604f86ee807f1e5c382800b0d7a066c40b86f100ca1fc43ee84d9007e1bec1968024807f002c35e827300161b22012c2d109a5002e00580430de5002e02086fb000a0204012800b0e0a1c0c23480d1035e01c2012c03f00161c1405e86ef07d60f9438180890de6022c37f846900821bec16483250dd61adc01286e7089a158c29585a90b561bda012c0bd0dde1c0c04486f301161bfc23480410df60b241928073007e0f64375800501d611342b085630aba154429582b1014e16a413786f90dee161c37e80250bba163a05ec0410df603a4381403f80821bec381803f0dde02f4074c08901161bcc07786fe817b00fc0058705017a03443cb86f281a31bbc038870300821bec1ef800b0e0a1bac0d581b10de21bdc3f8879b0b5102f602086fb0e06001402186f308d2020637f82f10e020dbc068404380161b7c382403f80161c1437581af0e622274235889502961bc400786ed007e010437d870300e6022404586f30dfe062c0b083250b41010600587050dbe1bcc020808b0dfe010c36182b880871c0c00587050dbe1bcc020808b0dfe11a403f800507b20fb4377818d0086149c29687f70aca04c407d80fd0dda008c00c827104f21be437e82d3096d010e00587050dbe1bcc38183ed0dde0634020808b0dfe11a407b404180161c1436f86f30e061bac0388189035e06ac0d886ef0de21bdc080804107b204c43fb85270f9e16a4376846909b613ba020c6eb00161c140d886f701da1b7c3798703031201fc02086ff08d216a4291858706460bda005c703000a002c1ec83dd07b61bbc37d889d0de2010437f8081064e118c05e86ed0046040c44a801900de09ac138827900861be437e82bd05f502f6381800b07b61bec1ee86ef07b202f4037810f027902f6381800b07b20f6c37d80410dfe118c193808107ba1bbc44e86f1032e010c15e83370ac614ac40a86f3008f05840dc404389ca010a020c08b05d9002e02380bd0dfe0104178870101d2002c07c86ec801702f437f80470df60cb438180410df20b0c13682b10aa61f4c07486ef0116002c37988170fe21bc2074c0e9008e1bec1968703017a1bfc02086f9058609b4158855501161bac44e86f1032e03fc0a584f300fe141207fc89d0de223cc42486f302fa1bb40b0863881d3011c37d832d0e0602f437f80410df20b0c13682b10aa2110c375800507ea03a4011810300320ecc1f8880b095a1b9c3fd895f0f8a03ac37986f10dee01fc2fb40e98886011c1fa80bd0dfe0104045894b12761c0c05e86ff00820dc404588150b3d02f602386fb0e061424379846d017a1c0402386fb0e06142437982ef065d02f602386fb0e06118c040832d058e15941b786e7017a1b74279404781d2) (q (ReplayFast.packedGroup 6 0x18a01fc4ab02cd0026407803f08ee002403540c984ae115406442458522091213dc3a912960f3c14680ec84f30a641a94277872a1eba139c273081a18c432d81470c9509ce3f7863c84df0de4336426d92861732135c40d06fa19b20d0c5d50802176202dc06f00b504f609e81a102fd097e262826284a7094c25788ef0cb9094e20684050cf108a61d484ad12960a7c1488935045103b624a83cf098603b2122c3a9053e08a206bc0d705a20b2435f86c4848704f4235892e848310d446c883307a108fe14c887b0481040e21a810308d623e40904231807e08d418a88ae842f12ac44087ab042d08761d3837e83270de42ff41558ad20552049c24f01250176006805c8127087411880ef068e23d4049855b04be1d42077c0ef032603bc32b423d83a6091c01d423181a2087201dc91b118a243401d422d84ae089a114c4970eee159a113c34b00e108962628470844710dc2c140ed81da0daa110c11b043f1dec1d0421d8172101c2ec421783a6094c10588ff018208b400985bc841302140b74205841e1a6a101c437102508060a38184822304440ad41ff921a082a058c451085a02c20fec57f0f0107b647a8455038207ae42d847683cf08dc127855a83c7125c47e418585f2031c2a1838e8163010c058818483bb0e0c2bd41db88ba133a0ecc4cf034a09920ebc05300e21d8c3af89030049039606980e4838f034c2da41bd84a201420ddc21302dd06e61fb893303ba01ea087c48b091e043a020c4ab1236010406641b38ef203340ed87b0816f207c05b41b1810a017a04fc2f90cb5022604f8089019506a62b783be83470e8c24f87d4820302ac1078100831f071421b8451034611cc3cc834506261d8c0c78424834f0d0401f41a388a210dc23f8481038a010c07e84730352203a0cec39306820e820cdc3b10e2106661a0843708a211ba0a6c4930299065e11b839b0fe5053611a87848227044c4514135897204d42d983bb10ed044e0a68590816306a4089827f01610616214818501f906561d2837e83270ffc32c4191885a11442378181084a20d40c7c4850085063617c82890af60dd43db418b89a21aba0c4c119120106161da82fe830310b4496417d8a3603020b8c1cf00f105be11b826882db084c38a4167849e082a0b1c1410706121c4784161887a09f20acc3b108ae243a0aac37906b1007e2c485910a7a148429b801e81b31234244848f07ee254c06c4103875e040c1e8414d8a4205a20a5c14b03b223b4339414b8cfe23ac32f4149854e0a8c21d86cc81e3024405580f0807300dc01c80d282870e441b6413f846a099204dc363013504e61d3844506fd00e601c822c826b1efc25c4133849608bc112413181561712097c3730001037e3e680de8253092c002408b818e022a092c3770f52155c170411b84ae116a087c07b07f504362db87f88217115c42740db8c3e02ac34b400781b6001a017c7a7005d0406468835a803717c42e2801b0c0503c642881e28083075c02040a38462028a065c3b70195009e1db8026800f03c400340bd872202f207fc3b1045103f6216892681f710bc41b40f9846a061207bc08d071903d610785da81e708bc11340ef881621b2076c02d0f7903ae21c827c81d3071c06ac43505bd034622988f48187129448488cf0d9a06bc3e140bf826e045205ec38306d102de1ca83a0814f02a42ba409f887e21a204ec49710f9024e0e084cd04cd0246055835e811f046443f408d86f60de42fa408b85f2160420b408988621e2a041c22f0555020608c858b0a620c5c1e0407d851201f203fc48d03ae075445b88d880fb073c110407987fe21e2039c07300f2198a03dc27b056501e633080730506195a039c2870cc101b605588e280d70c1418d406988a223d2033c02d00520392032c4331225018e43583d2808f10dc3c1404388a2133a020c91b118a091c04e889d041500fe21c81c508ed00f61d4829680771eac166403991ca0892001c0030e2e1c3c0b08712806f074c3484035890e123c1044033892a0aa2012c23704c5008617c830f0e41007e0e781190436051c47d80db03c5006e05588d106bd002e21e83d480130214014805d0f1a1f92002c23704c9000e001876d02ca1d92001c16702c61d82000c00303ce00d4377803b0dce000401080050ff61bb42dd8576800b000c0f380350dde002c35e800100d6008403986f3011e06440c580330e0a1bc437d87030eea16541ec83eb0dfa212c466859c800700ec373800b0d7a00040108073000a000c379818b031e00cc37886f70df61c0c168803d004a13643eb86e8800700d4377800100761b9c010800b0d7a001435b809100121bdc00d86f10b76065c37687050ff6040c1f581ff0005006e00486f7006a1bbc01d86e700161af40108073000a042c01286e90b72006c00f86ed02da0482004c021011a1bfc01a86ef00761b9c00580090d7900d600586bd0dd600040338005031a06640c986f30dee1bc401a86e90446224444780d501ea1bb201ac03b0dce00d437a8001004217ac37f800b0d7a01cc41884f909be1b6401e40358002066437b818d00f500ce000818f0dee062c37881910e0a063437786b707da1dfc0ff820312a90006000800b006e008404780330dfa00d437d8349105100ce01d86e700160cac0194037800201a401d86e70042) (ReplayFast.packedGroup 6 0x743ae40ed834a1172072c283024903662c585991182253c11540a58526029206bc4c7098a239a06ac3911161031624a8239087a0922060c399115d02be0988602814b0cec456891510ad02261cd808880370eb400d40a18326182204fc3790bd9026e268826e81330e5435180990b69003e268800e812f1df41aa400f801e176203fc43b047d00a6014861680db073434c4067852a251a01bc48301b1003e0078009095e084c01a84c50b6100d61a38036804f13342ad400f8b9a003c1298027006a0d3c0334035801212bc2b9800f004e019c0368035086a07341c88405092e003c33b86390c2a199446182010c9d01b620280090c8900d621a83410532080c3ca87e5128d009e0078253004e01fc007866b00da025c01a81cd041e1264308865b11520e9c3f1409780da003c004869b040a189c45485350ade12c4055835a812702ac44f407f84720e544578067801e03ba013c4b1001e094c036806700fe08cc1ca8027115e195a03fc00f0cd60024007806700da01fc1ff80350cae1254107822f008e184432988a9013e135c297407f8d3608143568627005302ac01488a880db12c4007825300ce003c0368395046622bc077406d80da003c335406d880a019c00780090c8a083c0e6840501de185424a84350156227c14188c307261992033c4b1001e094c0778073001e01b401a820f0cd6019c308406d801e19ac12980ef00121014322806d0c2a01ce1ca831c80db193c1be8100806b0024320401987221e62007c5cd0032003c1c8849711aa00d200cc0190012013e257816c803300240078019009e01b424b8391046e255c03984b30752126c25781cd095206e40968025047607bc29d853103c202a41a882b306ad0096109802480e7103400c80090c9101b600c804f081a0024324867d0cce09cc328861703a20612027c019081a102c007867300930ea413c40358032103420586728033114c25d82510382216c23a400f801e0ea400c80350092195400783a9003200d4024843d092a0024258814500d90126206826b0cda096c08b843d079e0a040048649039a03c430b8495028900d600c8035031600d400c840d0cd900d625884d100e608dc00c80350952003c24a80090d621a74344820f009e0e543d7811701421d7c491885f0a6614bc28f853d00921a9412587c1128101260a3821b02d6031402485b480e7006401a800900db134434e8629041e019e05588a90a6a15bc1ad4035806a08dc2548019001e0ea424a80090966013c08b83950142132421d80670506238c05486a31106001413481290fc206e2033c40d0ccd013e254849512961b3421d804f04e203640bd404f82921dac01fc02b0d4500d6004800f0032103425983a9006a045c01f89230a6a15bc027806700da1712033c2830ccd013e1a9804585020d6201fc62300da0a0414183530d3d00d64a586cd050210ec0178061006a0734098889e806b1a0c311869f009a02ac00040199126003e0078018805b21740558029835214d2007c47d086e13042e6837b081600240078669093a12ec2548453119606b4039804f03d20ff200cc4af0295003e3218009812612ac004800f085e01a407d8295015e094a007c00901260064007843d0779003e0498009003200b4127803500520a5425584950fda1f041de83c9001e123c076402d8126002400c824f10a600d4052802d071500d601482951296093c01a4029852a10d4449807f128e01dc15d87a5045a035200cc0090956024c24a8067005210f408e811f00ee02bc25080190eee094c2488243079600fc04b85388053024c25580090136094c05784c500ce0f3426183a90f8224cc3ff836d073e1fb413d848f092a01ec3d5888101a604dc090802901ca011426885f901ae185a057c3a900ee0f3c49981370489026e0338093095610d43f681070192224c060824f015d019e04980090452094c21a81ec806f070423b402391fe00dc105401b851e0d4a008c89d0279003e255809a8013093c00d84ab01261254007800901c21fb43e0812106aa0422004c00904a60044018802305ea0aec1cf82f2801f006c04984950752003c03380e191a604fa033c7ed0f820d542b3400f8012006c049811f075200c41e784c5098612ac006811b099e115c00781570072019c48c849500220d5424881cb022e097c10681f504ca24cc0da822106ea13440ef85330a6a147c2b780e10d661aa40b4868e81c304c41ad40a5895610f43f687c10242128409b88c6814300a401680e6813705f4035401b8012006c0d04035875612ac1eb84c503b2076a00dc24f012612541d48103007a252c145856705021b3426284c300120d5404d80a50142038448c8035041a08841ba84d10035059e1d488cf04e224ca081c00904d9035644984ab092a2554064810300e2089c37080d48207125425583cb00fe12440648893015e028406040af912a082a004c09302ce024c05780c900d2224c21a84ab092a093c00488710212090c081824110ce1f02081c48d118e219c3f64009801200c414782310942040c3f688c6801310d424a88d9075a0022057c093015e059e06480e900e102be0498947086a1804064806900e20d3423b808506020c7c3d380c1019212ac038834d012610d42378893075e090c24688da80d712ac0ed84cf035e082a031c0ad015e))) (q (ReplayFast.packedGroup 6 0x84c10480028053000400b800b03ce000400b800b095e08dc10985b0802f12bc004800f0022037403a84a908ae0ec44af84cf024a109c26082c08017005c12780e10015005e00b800b000202e401484d10c92194430b86670056001c33e83a5018e166c0fe402b8c2e19b4144810c805312bc4698028802f002c00b801d849e219a00bc00b095e15ca009c24b10cd002e00b8013001600e400ac8f50082115c00a400b802e23d42218013095e01a4015800b023218cc0ca863a80170324068806911ea110c02180810b6600f445a8479039e12e41ba809f003a002a01ec5ef039e00f2021c043116a03bc0e7868480871a1c0b886928077031c0a38744802f004c0278017007300e41c880cf0202020408c85b309a2238432886170cce0dd402680c7010e1c1a01cc10102321344336865100fa199a00bc4af0072013c01d80130b8e04642b68017007b01e433b403b839a073c31f4017802e060412e8766803b0e4410f4017808611fc00b4015849e074c01d80408027000400e80b8801b08bc12580f300520334009800d002a24e44a040398242114c42d8213109900762578001003a00ac31b864d0cc619c430981cf040100be1bc87088057092c25d8041038200a61098082803b000405c801183820602003c49701f5000e017815300b5000600e80030002001c36684c312960a2c14a803d075208dc24a80970acd001e001800700020a5403140078002031400e824f0002000c1d5801d000e12ac47a81a501da017421a860101d2251c2cb8243091a226410580b501bd001e0028001803a093c0018007000200444a4809a802300041d5801d095e23d422183b901420874049400180060074000839107020044126821e8023000c0008007852a22b4247838b1296019c1d5801d0b5e01aa000c01d049e001c21e86cd000206fc0e283ab02620072003c01d049e00041d5801d026e001c47a81a508ba252c3668281098a098c10680fe800f001c000801d092a10d44a486010b2e12342428243040e0e7441f4007800206c400183ab003a04dc003860b0055001e462891b1272067c00981f9043d00061d5801d000210f411a800702fe04fc12681048003000c059812d0756007409b824f0956099413384c5045e083436688e103b616cc037853f0afa134402f80af000200a42e2812f011a013406b4003803a000c0a280c900170dd425780f70722216c1d04007846a0182001c3ab003a1254001800b046e093c47a81a5000e03040b0845d0392017400880850072098a003c00300161254257800680e725a438a4007846e0e54003405d846e085a01cc399046e09742da80e7015a00e202dc0d300ba00fa017c395046e22f2005c003003a002c0e1879711e9002e00583a900060eac00e823d0c1600bc02d82451295016e00e83ab001608f4001860b036204dc25783890055002e00e83ab0016000a015c0b30ede1da438e873702ca0c22005c8f5038203b2003c3890175000e039801d00060ea41d58495000e10f411a817f030e002c015887d128a0a8c02d82750305001e0018007129600741d484ad075608f4083802f0489001e00e83ab000604dc25780b3095a08f4083824f0712033c36684c3010e001a017c1d5017d004625687ab0f12043c0884003805e000c0b08003005e0eac00e8237073205bc00281f3048e07ec0fb812b0ad60044031c3d30916018c0db4011892a0a7c1e3811480070eac00e80110756007409b80ab049e12ac47a81db00de06ac02f8003020102ae21a801d019207aa008c43d046a05fc0558011090a096a055c43d07ae047402d4011918a053c21e822f048e074c00880f8805f00bc039c01d049e001201fc3950132071a017c4af003a00bc01f80b300e610f426183ab026e12541e9848b090a04441c48737010e18341844073898a01861238264807f0f5c017c01d092a1e9c017816f000a07cc0fd8441007e2112017c7a7128a0eac00e8495005e10f411a817f00e6016a017c02f128a0eac00e8137095e0184020815b00060e24184873681270de42fe4091849e0382039c8c303f2246a00ec01d01e1011626885e680531a54390868a803b01cc483801d0ba20de4014403581560232014c0350052252409b80450502251a046c8a1121612e2022c0450b6612e423c849901261882022c5690122183a01ac029003a00d409b849d097216cc2b48045128d00d60468435006900a626885e7003a134433684d100510436055835d1151035e35388610c5500ce33688a90c2d00761c8801d046a00ca00ec907026e12bc10980d700c2007438d40d7872203c44578435092a230c09b80d707a6126c054848b06ce0dd425c810d0b661c2c31f4001816602bc000414589a20dec2fc40f983fe147202dc0f900b6057209ec89d129904de1d5800e826312ac0ed4115892204543bb412d886a2072092c27f1165021e04383a081ff238426885b302aa180a03ac0ff00e901c622c80708243094422d40d58702035208fc4d10b6609bc470410989a219b207ec4511239008619880208163208418f4017832202c400b848501f9041e3c4812b099d040e0bd88e8802f0604302801705fd025625483b1055a0252080c4d10c7902ee05d83a0800f1dc43ac876f0ee61cdc003871c81f710cc00c408b874a022a078c4d10bb103be45c88a2803b) (q (ReplayFast.packedGroup 6 0x175c032801e800700042ed803d0016174c26885d90006007400640058016174c00080050ba2008c1af85710a6e00242ed803d11c61fe4268801f0b96004c2ec4009801e000400585d3002e0016008820d0002002c2e980050bb6126c00480030972045c1fc4005800a058a008c00502c600142ed803d0e66134400885d8800b002c002820d006e00fa002c0150bb600c400a85db0002002c002801f03ca14d42b785cf0016174c48b81dd0ba1001600a85db0002002c2e98005002f1744011889f039a0092002c38300090056005800109a217640018123024e139c07585a6800300042ed8015029a171a00ac0010bb6128c249801502be005c2e5822f04961eec021804501e5005e00085db002a073c10a800b0ba604640af84a30b82009c2ec801b0346005c2ea85d7126e115c01c84310566066a013c5c1018e128c10a80cf02be06640ee85d7020e12d40598722804b08442e440018016174c00a80010b8212ac12780250bae13442ec81a7004e00cc06785c7003e048c01d85ca802b002c2e98015032e176c006802589a201a42ec40158016174c00a80cb0b96171c2eb83a5073608dc01a800f0056110c23082230bb1006e204891f0b99002e00585d9005e23dc01685d50036173c00585d90946173419882af080603940a085d0803710ec1c380410baa009400d802880830e1c2e6843b07260f6415c8041055e12543c18237118611ec2e084b50b96033c063872480830e0c03f402f89a2176a016c3a90016176426885db094624dc09082110af60504017802d07a6010421d89450275001e09c85d70f26083400380190b8e17240e68188808b06cc067403183ba02ca017c02f00361f0421e807700610106252816707a500e622b82fc803b00740914029805e1b32012c4a3123e05043dc84930752096401c8029004a252c0b387a703ea040a012c7ed0f820d541598025126500e612c84570752046c251891f02821ee43da849304b610f445d885502ce00944388915007202c2005c435038211dc005845510b5007e00f85d2801f003c106803f8f72176a007c00f120d00f6007890701ea17a2010c285004100c645d86cd018600c44084039873a05e201bc00f001a24a201ac1cf0232228c0a38113116a16240da820d0a7a0864130403390ce041a004c009001900be1d484a512661f0c0d782b3121100b645d8855018500ae0e7802b014e1502015c14708321fe2014c4ad0752006c0248353053a24cc4a88148804b06bc025850703ea00da007c025001e176a012c4a70979008e2e782890ba1007e08c85c680330e0c25f40178232007a007c20d049e13442ec81c104cd0036483800f092e003400084af03c602240eb803e801f0004006800f002b015c21f8005073e232401c803e801f0004257800f019600fc02987630049003e218800f00a60d0c19086a301321102007c76300e200aa006c3b7001a000c00084af001e078c0ba81ba801f00041db800d000612bc0074005800a06fc05b400f872a08dc10980e302e605ba002c005025206f2006c12300050006483800d001e102c2038001095e005400b823508620e4c00384c9016602bc10986b8802f071419e85cc802b0004006840b0b9a003c1ff84070046010c3038457012900360008029092e003421f8018801b005420984af093600342688029002a00041cb802d002e15b431e402d886e0d040ce8375097216cc49080d8805300a412580e1005200040208027845e092c023847f004e133a014c0010052005401681a70212073424e83a5005d00b600081a7008900a60208015074a00a424e81cd0ada00bc31a4029800200a42b68119039e228c06d88aa805300a41ba819c802b000400a843f005a125c1cb8798805b0054016824b01c100b600a8033000213440d386b30c5e00b43554033807a00040c784d10936005c026809b11c200d42d986a10a6200ca026c62d0c4a0de409a802e807310fc1c98799090600e201ec24b014500560268001007a005406a85cd009e134434a404f810216cc1bd88e0802b00041cb84970862230c08080010862020408c84d10b66005c47081df06ea14cc027858d0029013e22b84a90242042c0cd821f10510136000803d086e02740cc80a50c8e173424e837b097216cc04085e0808708bc1c9882308fe120c218824b026609542678421104202c418c805904c900f601e80418082026c268868f006a1872020c081023d00f601e86470082186c34683790069010624e80810b660ee425c403d8332000201cc15110c601540a940298c3200d43404001876e000200fc01f1145008e21680fc8003000425781230ae603c200bc1cf00d90046008800e8003000407840158c0e023c2f140018006083400b800111ae005447a80690886174c2eb85cb0b9e022c2e04017920e000a005c22508ea0d343b182648007000c01c8001002e002c0148023007a070c47a81a5095e01cc028403d91ea115c0d281c900ba021401f4023800602440018039005223d400081a5049e005c005823703920214131803f049e12ac11b81d3123604f401140398006093c0008017000a002a001c001002e002c0018039049600f412e86bb007e05dc13b403d8002005c00584af0375000e0008017001612bc0018039895e000400b8025001500ae11b84cf08fe0922001c24b007e) (ReplayFast.packedGroup 2 0xc49280070006001405480010b9e002c2e9841b0bae058c0c685d0800f176400180050002128c24980a90b9e002c2e9801b0012001c1c180bd003217540a1848f070a0484152807b0b9a04ec01081590bad002600585d30ba212d40f883c5072a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15580 : (runProg 6 (evenMask 217) (s15580,get4 s15580 0) p15580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h90 h96 h111 h112 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2435 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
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
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u26 := (R (R (R (R (R Z4752 u12 12) u20 20) u76 76) u84 84) u90 90)
  have u43 := (R (R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84) u107 107)
  have u45 := (R (R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84) u109 109)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15580 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1384,Z2671,(R (R Z4864 u12 12) u76 76)⟩,⟨(R u7 Z343 7),Z1712,(R u121 Z2951 121),Z5212⟩,⟨(R u1 Z823 1),(R (R (R Z1921 u69 69) u103 103) u109 109),Z3447,Z6897⟩,⟨Z1125,(R u112 Z2279 112),Z3738,Z1125⟩⟩,⟨⟨(R u1 Z39 1),Z1485,Z2761,Z4961⟩,⟨(R u65 Z428 65),Z1759,(R u57 (R u43 Z3034 43) 57),Z5470⟩,⟨(R (R Z911 u84 84) u90 90),Z1976,Z3534,(R Z7038 u80 80)⟩,⟨(R u71 Z1161 71),(R (R u112 (R Z2506 u80 80) 112) u128 128),Z3823,(R u71 Z1161 71)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z1577 u32 32) u63 63),Z2821,(R (R Z5090 u20 20) u84 84)⟩,⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),Z1820,(R u126 Z3204 126),(R Z6716 u80 80)⟩,⟨(R (R Z968 u67 67) u84 84),(R u112 Z2070 112),Z3594,(R Z7186 u116 116)⟩,⟨(R u96 Z1217 96),(R (R Z2582 u54 54) u58 58),(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84),(R u96 Z1217 96)⟩⟩,⟨⟨(R Z298 u69 69),(R (R u96 Z1654 96) u128 128),(R u64 Z2883 64),(R (R Z5138 u20 20) u84 84)⟩,⟨(R Z701 u80 80),Z1839,Z3357,(R Z6867 u116 116)⟩,⟨Z1077,Z2164,Z3691,(R Z7510 u116 116)⟩,⟨(R (R (R u26 Z1311 26) u30 30) u58 58),Z2632,(R (R Z4780 u12 12) u76 76),(R (R (R u26 Z1311 26) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1390,Z2678,(R (R Z4896 u12 12) u76 76)⟩,⟨(R u71 Z366 71),Z1729,(R u121 Z2957 121),Z5255⟩,⟨(R u65 Z847 65),Z1925,Z3473,Z6925⟩,⟨Z1129,(R (R Z2292 u76 76) u107 107),Z3775,Z1129⟩⟩,⟨⟨(R u65 Z67 65),(R Z1497 u125 125),(R Z2769 u125 125),Z4999⟩,⟨Z440,Z1764,(R u127 (R u121 Z3055 121) 127),Z5548⟩,⟨(R Z915 u90 90),(R u7 Z1990 7),Z3548,Z7064⟩,⟨(R u71 Z1169 71),(R u121 Z2535 121),Z3833,(R u71 Z1169 71)⟩⟩,⟨⟨Z247,(R u96 Z1581 96),Z2848,(R (R Z5099 u20 20) u84 84)⟩,⟨(R Z620 u5 5),Z1824,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6755⟩,⟨(R Z1044 u5 5),(R u112 Z2074 112),Z3611,Z7339⟩,⟨(R Z1231 u84 84),Z2593,(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84),(R Z1231 u84 84)⟩⟩,⟨⟨(R u7 Z315 7),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2897,(R (R Z5151 u20 20) u84 84)⟩,⟨(R u7 Z707 7),Z1851,Z3382,Z6885⟩,⟨(R (R Z1098 u30 30) u54 54),Z2185,Z3708,(R Z7562 u116 116)⟩,⟨Z1347,Z2656,(R (R Z4811 u12 12) u76 76),Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1427 96),(R Z2691 u20 20),(R (R Z4909 u20 20) u84 84)⟩,⟨Z387,Z1746,(R (R u121 Z2964 121) u125 125),Z5275⟩,⟨(R u65 Z854 65),Z1951,Z3501,Z6978⟩,⟨(R u7 Z1139 7),(R u126 (R u112 Z2386 112) 126),Z3783,(R u7 Z1139 7)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1535 126),(R u126 Z2806 126),(R (R Z5061 u20 20) u84 84)⟩,⟨(R (R Z487 u76 76) u90 90),(R Z1788 u3 3),(R u64 Z3088 64),Z5702⟩,⟨(R (R Z940 u3 3) u20 20),Z2042,Z3564,Z7133⟩,⟨(R u71 Z1175 71),(R u121 Z2544 121),Z3858,(R u71 Z1175 71)⟩⟩,⟨⟨Z287,(R u127 (R u96 Z1588 96) 127),(R u127 Z2853 127),(R (R Z5112 u20 20) u84 84)⟩,⟨(R (R Z650 u69 69) u109 109),Z1828,(R u64 (R u62 Z3275 62) 64),Z6767⟩,⟨Z1058,(R u121 Z2117 121),Z3645,Z7358⟩,⟨(R u57 Z1248 57),(R Z2608 u116 116),(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R u65 Z1689 65),(R (R Z2926 u116 116) u128 128),(R (R Z5179 u20 20) u84 84)⟩,⟨(R u7 Z719 7),Z1862,Z3388,Z6889⟩,⟨Z1107,(R (R u43 (R Z2210 u41 41) 43) u47 47),Z3715,(R Z7728 u116 116)⟩,⟨Z1364,(R Z2660 u116 116),(R (R Z4823 u12 12) u76 76),Z1364⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z1469 u30 30) u61 61),(R (R Z2741 u54 54) u61 61),Z4922⟩,⟨(R u65 Z418 65),Z1755,(R u57 Z3020 57),Z5428⟩,⟨(R u26 Z882 26),Z1971,Z3517,Z6997⟩,⟨(R u7 Z1146 7),(R u126 Z2393 126),Z3803,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u126 Z1546 126),(R u126 Z2813 126),(R (R Z5068 u20 20) u84 84)⟩,⟨(R (R Z492 u76 76) u90 90),(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z3095 u58 58),Z6130⟩,⟨Z961,(R Z2056 u48 48),Z3572,Z7178⟩,⟨(R Z1205 u20 20),Z2563,Z3866,(R Z1205 u20 20)⟩⟩,⟨⟨(R Z294 u69 69),(R u96 Z1633 96),(R u127 Z2866 127),(R (R Z5133 u20 20) u84 84)⟩,⟨Z654,Z1835,Z3351,Z6772⟩,⟨(R Z1073 u69 69),(R (R (R Z2157 u41 41) u46 46) u58 58),Z3663,(R Z7393 u116 116)⟩,⟨(R u121 Z1279 121),Z2613,(R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z339 7),(R u65 Z1698 65),(R u57 Z2941 57),(R (R Z5184 u20 20) u84 84)⟩,⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R u45 Z1879 45),Z3427,Z6893⟩,⟨Z1119,(R u43 Z2245 43),Z3729,Z1119⟩,⟨Z1373,(R Z2664 u116 116),(R (R Z4846 u12 12) u76 76),Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1385,Z2672,(R (R Z4865 u12 12) u76 76)⟩,⟨(R u7 Z344 7),Z1723,(R u121 Z2953 121),Z5219⟩,⟨(R u65 Z840 65),(R (R Z1922 u69 69) u109 109),Z3469,(R Z6899 u116 116)⟩,⟨Z1126,(R u112 Z2280 112),Z3739,Z1126⟩⟩,⟨⟨(R u65 Z64 65),Z1487,Z2764,Z4963⟩,⟨(R u65 Z430 65),Z1760,(R u127 (R u121 Z3045 121) 127),Z5471⟩,⟨(R (R Z912 u84 84) u90 90),(R u7 Z1981 7),Z3545,Z7056⟩,⟨(R u71 Z1163 71),(R u57 Z2509 57),Z3824,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z1578 u32 32) u63 63),Z2825,(R (R Z5096 u20 20) u84 84)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),Z1821,(R u126 Z3207 126),Z6732⟩,⟨(R Z969 u67 67),(R u112 Z2071 112),Z3595,(R Z7300 u80 80)⟩,⟨(R u96 Z1222 96),(R (R Z2585 u54 54) u58 58),(R (R Z4734 u12 12) u76 76),(R u96 Z1222 96)⟩⟩,⟨⟨(R u7 Z305 7),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2884,(R (R Z5142 u20 20) u84 84)⟩,⟨(R Z702 u80 80),Z1845,Z3359,Z6870⟩,⟨Z1079,Z2171,Z3694,Z7518⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z2651,(R (R Z4781 u12 12) u76 76),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1393,Z2680,(R (R Z4898 u12 12) u76 76)⟩,⟨(R u71 Z367 71),Z1741,(R u121 Z2961 121),Z5265⟩,⟨(R u65 Z849 65),Z1931,Z3489,(R Z6939 u80 80)⟩,⟨(R u7 Z1132 7),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3776,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1498 u125 125),(R Z2771 u125 125),Z5002⟩,⟨(R u26 Z459 26),Z1765,(R u127 (R u121 Z3057 121) 127),Z5581⟩,⟨(R (R Z916 u84 84) u90 90),(R u7 Z1993 7),Z3550,(R Z7066 u116 116)⟩,⟨(R u71 Z1171 71),(R u121 Z2538 121),Z3837,(R u71 Z1171 71)⟩⟩,⟨⟨Z264,(R u127 (R u96 Z1583 96) 127),(R Z2849 u63 63),(R (R Z5103 u20 20) u84 84)⟩,⟨Z631,Z1825,(R u127 (R u111 Z3254 111) 127),(R Z6762 u116 116)⟩,⟨(R Z1046 u5 5),Z2075,Z3613,Z7349⟩,⟨Z1235,Z2596,(R (R (R (R Z4754 u12 12) u20 20) u76 76) u84 84),Z1235⟩⟩,⟨⟨(R u7 Z316 7),Z1659,Z2908,(R (R Z5152 u20 20) u84 84)⟩,⟨(R u7 Z710 7),Z1853,Z3384,(R Z6886 u80 80)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2187,Z3710,Z7639⟩,⟨Z1349,Z2657,(R (R Z4814 u12 12) u76 76),Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1444 u76 76) u84 84) u90 90),Z2719,(R (R Z4915 u20 20) u84 84)⟩,⟨(R u1 Z389 1),Z1749,(R u126 (R u121 Z2992 121) 126),Z5303⟩,⟨(R u65 Z856 65),Z1952,Z3503,(R Z6980 u116 116)⟩,⟨(R u7 Z1141 7),(R u126 (R u112 Z2388 112) 126),Z3799,(R u7 Z1141 7)⟩⟩,⟨⟨Z141,(R u126 Z1536 126),(R u126 Z2807 126),(R (R Z5062 u20 20) u84 84)⟩,⟨(R (R Z489 u76 76) u90 90),(R (R (R Z1813 u67 67) u103 103) u107 107),(R u64 Z3089 64),Z5783⟩,⟨(R (R Z942 u3 3) u20 20),(R Z2052 u48 48),Z3568,(R Z7135 u116 116)⟩,⟨Z1177,(R u121 Z2547 121),Z3859,Z1177⟩⟩,⟨⟨Z288,(R u127 Z1592 127),(R u127 Z2856 127),(R (R Z5127 u20 20) u84 84)⟩,⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z1830,Z3318,Z6768⟩,⟨Z1060,(R u121 Z2119 121),Z3649,Z7363⟩,⟨(R u121 Z1274 121),(R Z2610 u116 116),(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84),(R u121 Z1274 121)⟩⟩,⟨⟨Z334,(R u65 Z1692 65),(R Z2928 u128 128),(R (R Z5180 u20 20) u84 84)⟩,⟨(R u7 Z722 7),(R Z1867 u116 116),Z3390,Z6890⟩,⟨Z1114,(R (R u43 (R Z2212 u41 41) 43) u47 47),Z3716,(R Z7792 u116 116)⟩,⟨Z1368,(R Z2661 u116 116),(R (R Z4838 u12 12) u76 76),Z1368⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1472 u30 30) u61 61),(R (R Z2744 u54 54) u61 61),Z4933⟩,⟨(R u65 Z422 65),Z1756,(R u57 (R u43 Z3021 43) 57),Z5449⟩,⟨(R Z887 u20 20),Z1972,Z3519,(R Z6999 u116 116)⟩,⟨(R u7 Z1148 7),(R u126 Z2394 126),Z3806,(R u7 Z1148 7)⟩⟩,⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z1553,(R u126 Z2815 126),(R (R Z5069 u20 20) u84 84)⟩,⟨Z493,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z3118 u116 116) u128 128),(R Z6562 u116 116)⟩,⟨(R (R Z964 u67 67) u84 84),(R u112 Z2067 112),Z3574,Z7179⟩,⟨(R Z1206 u32 32),Z2570,Z3868,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1634 96),(R u127 Z2869 127),(R (R Z5134 u20 20) u84 84)⟩,⟨Z657,Z1836,Z3352,Z6775⟩,⟨(R Z1074 u69 69),(R (R (R Z2159 u41 41) u46 46) u58 58),Z3675,(R Z7449 u80 80)⟩,⟨(R u121 Z1280 121),Z2619,(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z340 7),(R u65 Z1700 65),(R u57 Z2946 57),(R (R Z5185 u20 20) u84 84)⟩,⟨Z811,(R Z1894 u5 5),Z3428,Z6894⟩,⟨Z1121,(R u43 Z2250 43),Z3733,Z1121⟩,⟨Z1374,Z2665,(R (R Z4847 u12 12) u76 76),Z1374⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1387,Z2674,(R (R Z4866 u12 12) u76 76)⟩,⟨(R u71 Z363 71),Z1724,(R u121 Z2955 121),Z5224⟩,⟨(R u65 Z843 65),(R (R (R Z1923 u69 69) u103 103) u109 109),Z3471,Z6900⟩,⟨Z1127,Z2282,Z3756,Z1127⟩⟩,⟨⟨(R u65 Z65 65),(R Z1495 u125 125),(R Z2766 u125 125),Z4976⟩,⟨(R u65 Z431 65),Z1761,(R u121 Z3046 121),Z5529⟩,⟨(R Z913 u84 84),(R u7 Z1984 7),Z3546,Z7061⟩,⟨(R u71 Z1165 71),(R u57 Z2512 57),Z3825,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z1579 u63 63),Z2826,(R (R Z5097 u20 20) u84 84)⟩,⟨Z599,Z1822,(R u126 Z3208 126),Z6743⟩,⟨Z1023,Z2072,Z3609,Z7308⟩,⟨(R u96 Z1223 96),(R (R Z2586 u54 54) u58 58),(R (R Z4748 u12 12) u76 76),(R u96 Z1223 96)⟩⟩,⟨⟨(R u7 Z306 7),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2885,(R (R Z5143 u20 20) u84 84)⟩,⟨Z703,Z1846,Z3376,(R Z6879 u116 116)⟩,⟨Z1082,Z2177,Z3696,(R Z7520 u116 116)⟩,⟨(R (R (R u26 Z1314 26) u30 30) u58 58),Z2652,(R (R Z4801 u12 12) u76 76),(R (R (R u26 Z1314 26) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1394,Z2683,(R (R Z4899 u12 12) u76 76)⟩,⟨(R u71 Z370 71),Z1743,(R u121 Z2962 121),Z5273⟩,⟨(R u65 Z851 65),Z1937,Z3498,Z6955⟩,⟨(R u7 Z1135 7),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3780,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1499 u125 125),(R u126 Z2800 126),Z5018⟩,⟨Z473,(R u43 Z1770 43),(R u121 Z3059 121),Z5667⟩,⟨Z917,(R u7 Z1996 7),Z3551,(R Z7075 u80 80)⟩,⟨(R u71 Z1172 71),(R u121 Z2541 121),Z3840,(R u71 Z1172 71)⟩⟩,⟨⟨Z267,(R u96 Z1584 96),(R Z2850 u63 63),(R (R Z5109 u20 20) u84 84)⟩,⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z1826,(R u127 (R u111 Z3257 111) 127),(R Z6764 u80 80)⟩,⟨(R Z1049 u5 5),(R u112 Z2076 112),Z3620,Z7353⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2605,(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u1 Z1663 1),Z2920,(R (R Z5154 u20 20) u84 84)⟩,⟨(R u7 Z713 7),Z1857,Z3385,Z6887⟩,⟨Z1103,Z2188,Z3712,(R Z7641 u116 116)⟩,⟨Z1358,Z2658,(R (R Z4816 u12 12) u76 76),Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2735,(R (R Z4916 u20 20) u84 84)⟩,⟨(R u1 Z398 1),Z1752,(R u126 (R u121 Z2996 121) 126),Z5307⟩,⟨Z859,Z1961,Z3505,Z6988⟩,⟨(R u7 Z1143 7),(R u126 (R u112 Z2390 112) 126),Z3800,(R u7 Z1143 7)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u126 (R u96 Z1541 96) 126),(R u126 Z2809 126),(R (R Z5063 u20 20) u84 84)⟩,⟨(R (R Z490 u76 76) u90 90),(R (R Z1814 u67 67) u103 103),(R u64 Z3090 64),Z5784⟩,⟨(R Z943 u3 3),Z2053,Z3569,Z7158⟩,⟨Z1182,(R u121 Z2550 121),Z3861,Z1182⟩⟩,⟨⟨Z289,(R u127 Z1594 127),(R u127 Z2860 127),(R (R Z5128 u20 20) u84 84)⟩,⟨Z652,Z1831,Z3326,Z6769⟩,⟨(R Z1070 u69 69),(R (R Z2131 u107 107) u109 109),Z3651,Z7366⟩,⟨(R u121 Z1276 121),Z2611,(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84),(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z336 7),(R u65 Z1694 65),(R (R Z2929 u116 116) u128 128),(R (R Z5181 u20 20) u84 84)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z1868 u116 116),Z3422,Z6891⟩,⟨Z1115,Z2242,Z3719,Z1115⟩,⟨Z1369,(R Z2662 u116 116),(R (R Z4839 u12 12) u76 76),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1475,Z2757,Z4934⟩,⟨(R u65 Z424 65),Z1757,(R u57 Z3022 57),Z5451⟩,⟨Z897,Z1973,Z3524,(R Z7032 u116 116)⟩,⟨(R u7 Z1149 7),(R u112 (R u111 Z2481 111) 112),Z3818,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z1574 u32 32),(R u126 Z2816 126),(R (R Z5070 u20 20) u84 84)⟩,⟨(R (R Z514 u3 3) u12 12),Z1818,(R (R Z3119 u116 116) u128 128),Z6713⟩,⟨(R (R Z966 u67 67) u84 84),Z2068,Z3589,Z7181⟩,⟨(R (R Z1207 u20 20) u32 32),Z2576,Z3875,(R (R Z1207 u20 20) u32 32)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1637 96),(R Z2874 u103 103),(R (R Z5135 u20 20) u84 84)⟩,⟨Z663,Z1837,Z3353,(R Z6777 u116 116)⟩,⟨(R Z1075 u69 69),(R (R (R Z2161 u41 41) u46 46) u58 58),Z3689,(R (R Z7451 u80 80) u116 116)⟩,⟨(R Z1282 u90 90),Z2620,(R (R Z4772 u12 12) u76 76),(R Z1282 u90 90)⟩⟩,⟨⟨(R u7 Z341 7),(R u65 Z1701 65),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R Z5187 u20 20) u84 84)⟩,⟨(R u1 Z814 1),Z1903,Z3430,Z6895⟩,⟨Z1123,Z2256,Z3735,Z1123⟩,⟨Z1376,Z2667,(R (R Z4849 u12 12) u76 76),Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1389,Z2677,(R (R Z4895 u12 12) u76 76)⟩,⟨(R u71 Z364 71),Z1726,(R u121 Z2956 121),Z5231⟩,⟨(R u65 Z845 65),Z1924,Z3472,Z6918⟩,⟨Z1128,(R u112 Z2285 112),Z3763,Z1128⟩⟩,⟨⟨(R u65 Z66 65),(R Z1496 u125 125),(R Z2767 u125 125),Z4997⟩,⟨Z436,Z1762,(R u121 Z3048 121),Z5532⟩,⟨(R (R Z914 u84 84) u90 90),(R u7 Z1987 7),Z3547,Z7063⟩,⟨(R u71 Z1167 71),(R u57 Z2518 57),Z3830,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u96 Z1580 96),(R Z2847 u63 63),(R (R Z5098 u20 20) u84 84)⟩,⟨(R u45 Z609 45),Z1823,(R u126 Z3209 126),Z6748⟩,⟨Z1032,(R u112 Z2073 112),Z3610,Z7316⟩,⟨(R u96 Z1228 96),Z2592,(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84),(R u96 Z1228 96)⟩⟩,⟨⟨(R u7 Z314 7),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2888,(R (R Z5145 u20 20) u84 84)⟩,⟨(R Z704 u80 80),Z1848,Z3378,Z6884⟩,⟨Z1088,Z2183,Z3707,(R Z7529 u116 116)⟩,⟨Z1341,Z2655,(R (R Z4810 u12 12) u76 76),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u26 Z1398 26),(R Z2689 u20 20),(R (R Z4906 u20 20) u84 84)⟩,⟨(R Z386 u80 80),Z1744,(R u121 Z2963 121),Z5274⟩,⟨(R u65 Z853 65),(R (R Z1945 u46 46) u54 54),Z3500,(R Z6957 u116 116)⟩,⟨(R u7 Z1137 7),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3782,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 (R u96 Z1530 96) 126),(R u126 Z2803 126),Z5051⟩,⟨Z484,(R u43 Z1773 43),Z3071,Z5669⟩,⟨(R (R Z938 u3 3) u20 20),Z2030,Z3563,Z7084⟩,⟨(R u71 Z1174 71),(R u121 Z2542 121),Z3854,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z268 u5 5),(R u127 (R u96 Z1586 96) 127),(R Z2851 u63 63),(R (R Z5110 u20 20) u84 84)⟩,⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z1827,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6765⟩,⟨Z1054,(R Z2079 u103 103),Z3642,Z7355⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2607 u116 116),(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u1 Z1672 1),(R (R Z2925 u116 116) u128 128),(R (R Z5178 u20 20) u84 84)⟩,⟨(R u7 Z716 7),Z1859,Z3386,Z6888⟩,⟨Z1105,(R u43 Z2198 43),Z3713,(R Z7683 u116 116)⟩,⟨Z1363,Z2659,(R (R Z4822 u12 12) u76 76),Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1461,(R (R Z2740 u54 54) u61 61),(R (R Z4918 u20 20) u84 84)⟩,⟨(R u65 Z415 65),Z1754,(R u126 (R u121 Z2997 121) 126),Z5421⟩,⟨Z864,Z1962,Z3506,(R Z6990 u116 116)⟩,⟨(R u7 Z1145 7),(R u126 Z2391 126),Z3801,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),(R u126 (R u96 Z1542 96) 126),(R u126 Z2812 126),(R (R Z5067 u20 20) u84 84)⟩,⟨(R Z491 u90 90),(R (R Z1815 u67 67) u107 107),Z3091,Z6030⟩,⟨Z958,(R Z2055 u48 48),Z3570,(R Z7168 u116 116)⟩,⟨(R (R Z1203 u20 20) u32 32),Z2560,Z3864,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨Z293,(R u127 Z1597 127),(R u127 Z2862 127),(R (R Z5132 u20 20) u84 84)⟩,⟨Z653,Z1834,Z3341,Z6770⟩,⟨(R Z1072 u69 69),Z2136,Z3653,(R Z7368 u116 116)⟩,⟨(R u121 Z1277 121),(R Z2612 u116 116),(R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84),(R u121 Z1277 121)⟩⟩,⟨⟨(R u7 Z337 7),(R u65 Z1695 65),(R (R Z2930 u116 116) u128 128),(R (R Z5183 u20 20) u84 84)⟩,⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z1871,Z3425,Z6892⟩,⟨Z1118,(R u43 Z2244 43),Z3727,Z1118⟩,⟨Z1372,(R Z2663 u116 116),(R (R Z4843 u12 12) u76 76),Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1484,Z2758,Z4952⟩,⟨(R u65 Z427 65),Z1758,(R u57 (R u43 Z3032 43) 57),Z5461⟩,⟨Z909,Z1974,Z3531,Z7037⟩,⟨(R u71 Z1158 71),(R u112 (R u111 Z2485 111) 112),Z3821,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z1576 u32 32) u63 63),(R u126 Z2818 126),(R (R Z5088 u20 20) u84 84)⟩,⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z1819,(R Z3120 u128 128),Z6715⟩,⟨(R (R Z967 u67 67) u84 84),Z2069,Z3591,Z7184⟩,⟨(R u96 Z1210 96),(R (R Z2581 u54 54) u58 58),Z3881,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z297 u69 69),(R u96 Z1643 96),Z2878,(R (R Z5136 u20 20) u84 84)⟩,⟨(R Z699 u80 80),Z1838,Z3355,Z6865⟩,⟨Z1076,(R (R Z2162 u46 46) u58 58),Z3690,Z7508⟩,⟨(R (R (R u26 Z1310 26) u30 30) u58 58),Z2623,(R (R Z4774 u12 12) u76 76),(R (R (R u26 Z1310 26) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R u65 Z1703 65),(R u121 Z2949 121),(R (R Z5190 u20 20) u84 84)⟩,⟨(R u1 Z817 1),(R (R (R Z1919 u69 69) u103 103) u109 109),Z3446,Z6896⟩,⟨Z1124,(R (R Z2268 u12 12) u48 48),Z3737,Z1124⟩,⟨Z1378,Z2668,(R (R Z4863 u12 12) u76 76),Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15580 ok15580)
