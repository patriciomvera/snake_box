import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s36271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 7305658333195195957270) (lf 57349)) (node (lf 1335331) (lf 1117018061242564708) (lf 936856481612562500) (lf 1335331)) (node (lf 69823350956087) (lf 9150611983537613340730) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061472918) (lf 7305703361494888349704) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 900799099506311300) (lf 3293515) (lf 972862188887408666) (lf 900799099506311300)) (node (lf 7046897673) (lf 918820094346887196) (lf 7046897673) (lf 7046897673)) (node (lf 98531217821735768159698950) (lf 9150548940839411433544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 7010438364923710062604) (lf 7181492323) (lf 7181492323))) (node (node (lf 11879456905) (lf 3187075) (lf 792723701350400036) (lf 11879456905)) (node (lf 7583703087) (lf 8855464070661142249516) (lf 7583703087) (lf 7583703087)) (node (lf 120410416439491) (lf 8855473108646722584676) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 7969876222341210996748) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5972860937) (lf 1116992772475125814) (lf 792726999885283370) (lf 5972860937)) (node (lf 135802102669463) (lf 8412553067204515938358) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027399313) (lf 8781325793804024987656) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 7969759133148945661972) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1138823) (lf 3457321) (lf 8191210135125922136086) (lf 1138823)) (node (lf 1351717) (lf 6641602571436743295004) (lf 1071975465952804952) (lf 1351717)) (node (lf 4362477601) (lf 1117002666804314176) (lf 4362477601) (lf 4362477601)) (node (lf 14564384969) (lf 7674701293364533772296) (lf 14564384969) (lf 14564384969))) (node (node (lf 42333143965709) (lf 3473749) (lf 96764002959392) (lf 42333143965709)) (node (lf 6862972516324592599178) (lf 981870489130188828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852103) (lf 1117002667207360584) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603336999258325028) (lf 7969687071156861091852) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 14161240211) (lf 1026906486276390940) (lf 7969885242734605287460) (lf 14161240211)) (node (lf 3959857203) (lf 8486340042399976734772) (lf 3959857203) (lf 3959857203)) (node (lf 114912724082829) (lf 5534653800828964536328) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 7453160227091591118868) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590957988797898440714) (lf 102263910547514) (lf 7305766433879904206896) (lf 85232590957988797898440714)) (node (lf 3825655861) (lf 7822320307239519846454) (lf 3825655861) (lf 3825655861)) (node (lf 14698569875) (lf 747672307484590088) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543862660726840) (lf 7674701299961603538964) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 738675003700281370) (lf 2483134469)) (node (lf 1026919682631049348) (lf 9150395794262824747036) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8338874188302428700867) (lf 1035945568885194816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245066907) (lf 8781541966586139164680) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 647185) (lf 3318163) (lf 936857579513495584) (lf 647185)) (node (lf 97318390292621) (lf 6863008545114027376684) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877828) (lf 9150548947436481200212) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143526599) (lf 6789140486433576091660) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 954862087519248530) (lf 963864884028997643) (lf 792724800862027814) (lf 954862087519248530)) (node (lf 11363446580124630417428) (lf 900818889976905780) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6375989319) (lf 5534689829625983565832) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913600174) (lf 747678904554356756) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 15944730714125) (lf 131950455947328) (lf 8191210153817619808312) (lf 15944730714125)) (node (lf 136901614297269) (lf 8855464076158700388406) (lf 136901614297269) (lf 136901614297269)) (node (lf 117112082825364) (lf 7231862342004387381256) (lf 117112082825364) (lf 117112082825364)) (node (lf 991345) (lf 8191264177221939052564) (lf 991345) (lf 991345)))) (node (node (node (lf 1105927) (lf 3195205) (lf 6789149501329412243482) (lf 1105927)) (node (lf 7046750245) (lf 981870486714056732) (lf 7046750245) (lf 7046750245)) (node (lf 125907571875973) (lf 1117019159478976576) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070927) (lf 6272559594774731063308) (lf 14967070927) (lf 14967070927))) (node (node (lf 1695919) (lf 3457387) (lf 747687705076613156) (lf 1695919)) (node (lf 7449468971) (lf 1080958476085624876) (lf 7449468971) (lf 7449468971)) (node (lf 972888033719779464) (lf 1026938371241181270) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274597) (lf 7969759128750899150860) (lf 7047274597) (lf 7047274597))) (node (node (lf 963870386419851398) (lf 954862086377865268) (lf 855775195645329446) (lf 963870386419851398)) (node (lf 34638441930775) (lf 9150566944242804670516) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553901283135817486237712) (lf 8781316786604770230280) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 109960223506504) (lf 1071957873766760504) (lf 2080595991)) (node (lf 12550758555) (lf 1035930175722225722) (lf 12550758555) (lf 12550758555)) (node (lf 119311441748119) (lf 8191102041038283653128) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 792716001010778134) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3440925) (lf 7010555464011580047382) (lf 155659)) (node (lf 3422871587) (lf 1117019160754192486) (lf 8781560015069509140550) (lf 3422871587)) (node (lf 96114251522628260181950494) (lf 9150639005135377612858) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526426882133) (lf 8781442887394336833544) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 109960827576452) (lf 3440973) (lf 855774093314916384) (lf 109960827576452)) (node (lf 1400875) (lf 8486457122796149047324) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 981894678385999944) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 7674521151578461880332) (lf 15369789603) (lf 15369789603))) (node (node (lf 1204243) (lf 3383707) (lf 828752498369429540) (lf 1204243)) (node (lf 7583834161) (lf 1035922480751755308) (lf 7583834161) (lf 7583834161)) (node (lf 8634058124478226456714) (lf 1053967665586847844) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 7969885229540465754124) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5973155873) (lf 102263910039610) (lf 7969885246033140170794) (lf 5973155873)) (node (lf 105015642742935) (lf 900819985864589366) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 6272586614173472079880) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 7674638249566820237332) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3309867) (lf 7674728322658879438870) (lf 1204363)) (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 1117004865827602496) (lf 5033730115) (lf 5033730115)) (node (lf 16711885013) (lf 8781505937789120135176) (lf 16711885013) (lf 16711885013))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 972878680487821344) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 9150638988642703196188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964745) (lf 9150548943038434689100) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369781412) (lf 747674506507845644) (lf 15369781412) (lf 15369781412))) (node (node (lf 5704425491) (lf 1116978478555529244) (lf 972867686445547556) (lf 5704425491)) (node (lf 12282405043) (lf 954862082686713908) (lf 12282405043) (lf 12282405043)) (node (lf 936861435992506508) (lf 6124949611188743929864) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 675621314945531924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073885339) (lf 116553870213131) (lf 882802290967740464) (lf 120409073885339)) (node (lf 466999) (lf 7896125297933001785398) (lf 466999) (lf 466999)) (node (lf 1531272257522516036) (lf 882780298318970888) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708208312) (lf 7453367392674450538516) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 855768595756744730) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 7379517370382741323804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042054213) (lf 117656200593472) (lf 55531042054213) (lf 55531042054213)) (node (lf 122060489179290) (lf 7969930263337716285448) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1187975) (lf 3391845) (lf 999910174259494944) (lf 1187975)) (node (lf 11879686309) (lf 837764092986343468) (lf 11879686309) (lf 11879686309)) (node (lf 119310502125765) (lf 981901275455766612) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805726941351) (lf 7969732107153134878732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1237015) (lf 1035922481624170540) (lf 7453313359374526644262) (lf 1237015)) (node (lf 101716973740197) (lf 8043735278220454035508) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448519) (lf 6124985639985762959368) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 882786895388737556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1279038238836817932) (lf 136348770959424) (lf 7674728341350577111096) (lf 1279038238836817932)) (node (lf 136351858475188) (lf 9150620988537844842550) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106587159) (lf 7969732104954111623176) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 8191327227616722354196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 581639) (lf 3211591) (lf 8191102050933888303130) (lf 581639)) (node (lf 3825524745) (lf 1116978477548437532) (lf 3825524745) (lf 3825524745)) (node (lf 125908377182341) (lf 128651317035072) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610245099727) (lf 7231790286609372577804) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 2214731789) (lf 3342703) (lf 7231889378995314442276) (lf 2214731789)) (node (lf 11879702699) (lf 9150485875051465343020) (lf 11879702699) (lf 11879702699)) (node (lf 58829174317131) (lf 9150666042126304673878) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274569) (lf 7969786150348663422988) (lf 7047274569) (lf 7047274569))) (node (node (lf 3825393685) (lf 1035926879402246196) (lf 891803992664358950) (lf 3825393685)) (node (lf 93696104730989123407855654) (lf 1026919679543509044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027448525) (lf 6124994647185017716744) (lf 14027448525) (lf 14027448525)) (node (lf 1666396739890462770) (lf 8191093040436098662420) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375596055) (lf 116556688949259) (lf 882809987549134910) (lf 6375596055)) (node (lf 102816351084699) (lf 102263037624378) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804250415303) (lf 6789167505832317108232) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 936831191234117654) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 7305739397988488773654) (lf 548883)) (node (lf 12013838499) (lf 1117021359777448042) (lf 999907975907491910) (lf 12013838499)) (node (lf 105015844192430) (lf 1116994970625966138) (lf 105015844192430) (lf 105015844192430)) (node (lf 66526426865737) (lf 7453313342881852227592) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 352267) (lf 3178833) (lf 90166933094432) (lf 352267)) (node (lf 58827831861283) (lf 954848891365916700) (lf 58827831861283) (lf 58827831861283)) (node (lf 8486466154191170060422) (lf 1026930674659786824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772442819) (lf 6125012663782550487052) (lf 15772442819) (lf 15772442819))) (node (node (lf 10134659219) (lf 837755301926486044) (lf 7969849213937586257956) (lf 10134659219)) (node (lf 97318457409680) (lf 1116987274044571692) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535388921925) (lf 9150639029324633423974) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139946) (lf 5682272796012252938260) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10330573028833030733832) (lf 963872580610506763) (lf 1071950177185366058) (lf 10330573028833030733832)) (node (lf 7010591510958326464662) (lf 981884780365217846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 7231817306008113594376) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 7231952420594004721684) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597587) (lf 3506477) (lf 7969885235038023893014) (lf 1597587)) (node (lf 125906229502117) (lf 6862999529118679597084) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1026937269984591936) (lf 13624713411) (lf 13624713411)) (node (lf 1794139) (lf 7969876220142187741192) (lf 1794139) (lf 1794139))) (node (node (lf 112710479126669) (lf 3359067) (lf 936853181466918944) (lf 112710479126669)) (node (lf 24741897609229) (lf 1116978477951549468) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 8634103159368411021388) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 882782497342226444) (lf 1892455) (lf 1892455))) (node (node (lf 46732801187861) (lf 837764097751072812) (lf 7453250308979743342630) (lf 46732801187861)) (node (lf 12550856883) (lf 1035926877187342388) (lf 12550856883) (lf 12550856883)) (node (lf 1695823) (lf 7010393326728413020168) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 6789095454835348815892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6862900449933387776138) (lf 119852807749643) (lf 936845486496284720) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 9150539923744552026166) (lf 4362543157) (lf 4362543157)) (node (lf 1531272257522401300) (lf 972852292208558088) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8523735135) (lf 882786897804951572) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 936833390257373210) (lf 13221568645)) (node (lf 819750800901554310) (lf 837755296893321244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111478853827) (lf 1117012562409111616) (lf 117111478853827) (lf 117111478853827)) (node (lf 52232909938767) (lf 8781623031379431981064) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1302667) (lf 3539301) (lf 1071975465952673824) (lf 1302667)) (node (lf 792728653582860428) (lf 900814488306450476) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119310502125705) (lf 1035944470984310868) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720846502) (lf 6494001588452941152268) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5838921751) (lf 94567060717612) (lf 828753597881057318) (lf 5838921751)) (node (lf 99517816152213) (lf 8855392017465150701620) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966972619) (lf 7010429355525432049672) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 972858889278324756) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537361549) (lf 918844284475113544) (lf 7969885253729721565240) (lf 10537361549)) (node (lf 34638576050203) (lf 1080963974583681078) (lf 34638576050203) (lf 34638576050203)) (node (lf 47834326425623) (lf 6272640657369000624136) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 6051225692985136201750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3342663) (lf 7305739400187512029210) (lf 1630343)) (node (lf 3288637449) (lf 7896107269240841109532) (lf 3288637449) (lf 3288637449)) (node (lf 8412670170696942895236) (lf 8486421118188385828936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14899937488) (lf 7969660049559096819724) (lf 14899937488) (lf 14899937488))) (node (node (lf 3288473609) (lf 3424627) (lf 765702103586127908) (lf 3288473609)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 99740291179273090748661770) (lf 1026940570264436826) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 7231952416195958210572) (lf 8121032805) (lf 8121032805))) (node (node (lf 5972959255) (lf 98964502642699) (lf 936839988938145830) (lf 5972959255)) (node (lf 105015777091763) (lf 1053941277307781172) (lf 105015777091763) (lf 105015777091763)) (node (lf 16174948559) (lf 7010438362724686807048) (lf 16174948559) (lf 16174948559)) (node (lf 1859795) (lf 6789149498030877360148) (lf 1859795) (lf 1859795))) (node (node (lf 14966579355) (lf 1035945571368353878) (lf 972881980096708670) (lf 14966579355)) (node (lf 1532061) (lf 9150503897146556252218) (lf 1532061) (lf 1532061)) (node (lf 122609976631447) (lf 7453250292487068925960) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277079) (lf 6125057705276382412822) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 7231979443291280621590) (lf 1138821)) (node (lf 15235080355) (lf 136347898544135) (lf 972891875701358672) (lf 15235080355)) (node (lf 860289795624386718) (lf 981894675969933376) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12691900403601495457864) (lf 828737105206640648) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 1400971) (lf 3342673) (lf 91266444738592) (lf 1400971)) (node (lf 129204227498147) (lf 8412697168098940895260) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535120453701) (lf 1035937873914544200) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 7231817308207136849932) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403111059) (lf 900805696709787676) (lf 7453367401470543560740) (lf 10403111059)) (node (lf 131953275027600) (lf 8043600170231632674868) (lf 131953275027600) (lf 131953275027600)) (node (lf 1495239061920104516) (lf 9150666053121420951658) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856929895) (lf 6493929535256949604372) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50031738724379) (lf 1053944576715079738) (lf 7969822198936891752496) (lf 50031738724379)) (node (lf 9076653869361651826838) (lf 1080963973643763766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698602707) (lf 7969687068957837836296) (lf 14698602707) (lf 14698602707)) (node (lf 1117028512710705334) (lf 828743702276407316) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 872488965) (lf 3391797) (lf 909809595080851478) (lf 872488965)) (node (lf 1026919682631049378) (lf 8412526031313100505116) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161600707) (lf 1117009263874179136) (lf 14161600707) (lf 14161600707)) (node (lf 1558297154224209946) (lf 7674737322161552801800) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 7526974222789667537028) (lf 3539291) (lf 936856480001851424) (lf 7526974222789667537028)) (node (lf 1351104630041640972) (lf 8486313016404165951532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57730333810761) (lf 1053954471447314508) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029808136231) (lf 972854491231813644) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108525670533) (lf 94562295316491) (lf 7305703377987562766374) (lf 117108525670533)) (node (lf 12550824083) (lf 98964502741044) (lf 12550824083) (lf 12550824083)) (node (lf 7449747535) (lf 7674476113383164837896) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994831) (lf 7674539170375017906196) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 8043618172539877081226) (lf 126452897726528) (lf 7231979461982978293816) (lf 8043618172539877081226)) (node (lf 532537) (lf 8855419040162426601526) (lf 532537) (lf 532537)) (node (lf 119311307415701) (lf 6272631650169745866760) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884494345342271550) (lf 8191246162823429537812) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 900805692213428252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182403) (lf 1080989262411497536) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913288357382577569822) (lf 5682263784414951669772) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1433735) (lf 3539303) (lf 7010510435711887654948) (lf 1433735)) (node (lf 4228259887) (lf 981879282807078956) (lf 4228259887) (lf 4228259887)) (node (lf 119311039013001) (lf 1117009264277127252) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870067985174806694) (lf 747674510937079820) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 118209782210711) (lf 98965375156276) (lf 7453340380972290916390) (lf 118209782210711)) (node (lf 12148056213) (lf 963869284760207412) (lf 12148056213) (lf 12148056213)) (node (lf 16040845519) (lf 7674512142180183867400) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 6272631656766815633428) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214846491) (lf 1080973870792310856) (lf 909828286778523704) (lf 2214846491)) (node (lf 12819325099) (lf 954865381221597242) (lf 12819325099) (lf 12819325099)) (node (lf 103367511432038939215151126) (lf 7305658325498614562824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 8191048005539336503318) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139273) (lf 3162443) (lf 8191210137324945391642) (lf 139273)) (node (lf 7046733833) (lf 9150485866255372320796) (lf 7046733833) (lf 7046733833)) (node (lf 56630687899719) (lf 8412670170690432434248) (lf 56630687899719) (lf 56630687899719)) (node (lf 1769680) (lf 675616912067182604) (lf 1769680) (lf 1769680))) (node (node (lf 5436219409) (lf 3408249) (lf 7305703376888051138596) (lf 5436219409)) (node (lf 16040452263) (lf 963864886713696300) (lf 16040452263) (lf 16040452263)) (node (lf 129206509478091) (lf 1053962168028708954) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161865) (lf 7969822179145682452492) (lf 7584161865) (lf 7584161865))) (node (node (lf 2214764553) (lf 981884783653765174) (lf 7231916403891613597738) (lf 2214764553)) (node (lf 105015777091735) (lf 7379535399074901999670) (lf 105015777091735) (lf 105015777091735)) (node (lf 16174948557) (lf 7674521149379438624776) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 747678908983590932) (lf 2023543) (lf 2023543))) (node (node (lf 2214846493) (lf 117657073336406) (lf 7674737355146901635140) (lf 2214846493)) (node (lf 102266662387868) (lf 8043744288718243676218) (lf 102266662387868) (lf 102266662387868)) (node (lf 9076798002144061571270) (lf 765686710423339016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522841) (lf 738672809240461334) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 7969741119849947774998) (lf 155653)) (node (lf 2617548835) (lf 125353654730852) (lf 972885278631592004) (lf 2617548835)) (node (lf 34638576148527) (lf 1026922978078392378) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798001593970114710) (lf 7969786148149640167432) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 900799099506311300) (lf 3342667) (lf 747687700647411744) (lf 900799099506311300)) (node (lf 10920940896786848202788) (lf 7896161312436369653788) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 118210990497987) (lf 963880279876485192) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779))) (node (node (lf 14026940553) (lf 3219847) (lf 8781442902787499622436) (lf 14026940553)) (node (lf 4362477613) (lf 9150611975841031946284) (lf 4362477613) (lf 4362477613)) (node (lf 129207314768067) (lf 9150621013826612281444) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 8191237151226128269324) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5973155861) (lf 100064014286859) (lf 8781442906086034505770) (lf 5973155861)) (node (lf 105015642841255) (lf 8486340043499488362550) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178546321) (lf 693629111553441800) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800679) (lf 765693307493105684) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1204359) (lf 3522857) (lf 855766399552307222) (lf 1204359)) (node (lf 3557138469) (lf 774704902110019612) (lf 3557138469) (lf 3557138469)) (node (lf 11806208975238511067168) (lf 109959619084352) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16711885015) (lf 7969849198544423469064) (lf 16711885015) (lf 16711885015))) (node (node (lf 42333143932933) (lf 3490133) (lf 855785088431357984) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 9150611967044938924060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 9150539935839179931724) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727093284) (lf 693631315408535564) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7748434236364146507923) (lf 1035913685262712860) (lf 891802893152731172) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 9150422829054728552500) (lf 3557187619) (lf 3557187619)) (node (lf 112713566560397) (lf 5682227753418909384712) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 7674521155976508391444) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 85232590957989897410068490) (lf 109960223064128) (lf 7674701315354766327856) (lf 85232590957989897410068490)) (node (lf 3825655861) (lf 7896107283534492270646) (lf 3825655861) (lf 3825655861)) (node (lf 8043744303020015894674) (lf 792708304429383688) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775325369) (lf 7969849205141493235732) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 747682203089240090) (lf 4630618117)) (node (lf 1368103) (lf 810733703289798684) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1053959967663112256) (lf 1613893) (lf 1613893)) (node (lf 122610245001371) (lf 7674755336560062316552) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 647215) (lf 3342687) (lf 972886377069330464) (lf 647215)) (node (lf 11611234469) (lf 819749694476828716) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527523827993837576) (lf 963886876946251860) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131407143526567) (lf 7010501415318493364236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 954862087049461892) (lf 981879282806915083) (lf 7010591501604692099110) (lf 954862087049461892)) (node (lf 1387137825643986964) (lf 9150503893848021368884) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 7449731143) (lf 5682263782215928414216) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 792714901499150356) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143888187405) (lf 131948912050187) (lf 855785091249979448) (lf 18143888187405)) (node (lf 12416630964) (lf 9150611981338590085174) (lf 12416630964) (lf 12416630964)) (node (lf 118761551593620) (lf 7305649318299359805448) (lf 118761551593620) (lf 118761551593620)) (node (lf 991297) (lf 8781559987581718446100) (lf 991297) (lf 991297)))) (node (node (node (lf 73735) (lf 3227973) (lf 7010510430214329516058) (lf 73735)) (node (lf 3825606695) (lf 1026906483658850332) (lf 3825606695) (lf 3825606695)) (node (lf 125908377247941) (lf 126452293746752) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 6493920523659648335884) (lf 14967070879) (lf 14967070879))) (node (node (lf 7600842271574581133446) (lf 3260783) (lf 8781397866791225835556) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1116987273641459756) (lf 4228243495) (lf 4228243495)) (node (lf 972891882211819656) (lf 8634112172065223917654) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129454243913) (lf 765688909446594572) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7896026205551422750854) (lf 963869285364187188) (lf 7674728331454972461094) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 981883683269722164) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716465226540220432) (lf 5682272789415183171592) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 811091) (lf 7305649324896429572116) (lf 811091) (lf 811091))) (node (node (lf 4228112411) (lf 1117004867103031372) (lf 7305793463174249873470) (lf 4228112411)) (node (lf 105015911276715) (lf 1053944574500143162) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 747672311913824264) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 828744798566613014) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3473693) (lf 7969786155846221561878) (lf 286731)) (node (lf 6644097059) (lf 126452293746699) (lf 7969930297422576746566) (lf 6644097059)) (node (lf 105015911309487) (lf 1053944575842664506) (lf 105015911309487) (lf 105015911309487)) (node (lf 5973401685) (lf 7010591485112017682440) (lf 5973401685) (lf 5973401685))) (node (node (lf 1138699) (lf 3457357) (lf 882795691481792544) (lf 1138699)) (node (lf 58826892337187) (lf 8634031075386093895708) (lf 58826892337187) (lf 58826892337187)) (node (lf 127008023109831) (lf 8486529204579442917448) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772475619) (lf 7969669056758351577100) (lf 15772475619) (lf 15772475619))) (node (node (lf 1543675923) (lf 136348770959367) (lf 7231979450987862016036) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 1053936879261270060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8634058123378647646346) (lf 9150666049822886068324) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 891789699013197836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5973155849) (lf 900822184887795723) (lf 891806191687614506) (lf 5973155849)) (node (lf 135802505322663) (lf 918834384642506806) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167571) (lf 6493947543058389352456) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7969786154746709934100) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3375405) (lf 8191237156723686408214) (lf 1335435)) (node (lf 99517413499043) (lf 9150359765465805717532) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 112158642372672) (lf 5033746499) (lf 5033746499)) (node (lf 136903762026697) (lf 7305793433487435923464) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 999900278654697504) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1053928083168247836) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 963882478899740748) (lf 57729259986953) (lf 57729259986953)) (node (lf 125909249589412) (lf 792710503452639244) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3557007381) (lf 1116978478823964700) (lf 1071946878650482724) (lf 3557007381)) (node (lf 12550840499) (lf 963869282075672628) (lf 12550840499) (lf 12550840499)) (node (lf 114362968260748) (lf 6272523563778688778248) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332299202606) (lf 693635708623208468) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120407194820755) (lf 117656804573248) (lf 891809490222497840) (lf 120407194820755)) (node (lf 8120639543) (lf 9150503894947532996662) (lf 8120639543) (lf 8120639543)) (node (lf 1531272257522515988) (lf 891787497707929608) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708208312) (lf 7674728321559367811092) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 882790193923620890) (lf 9463472261)) (node (lf 100617059360931) (lf 7822239228152575868956) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042086981) (lf 1026940568519524416) (lf 55531042086981) (lf 55531042086981)) (node (lf 120410617757850) (lf 936823496263729160) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1302673) (lf 3424613) (lf 111057654333472) (lf 1302673)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 9150611997831264501844) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407143297191) (lf 8191093036038052151308) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3691175955) (lf 1053936879865249836) (lf 7674674288259443916838) (lf 3691175955)) (node (lf 101716973740181) (lf 8412670159695316156468) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966989007) (lf 6272559592575707807752) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 891794094777696276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1279039888305586188) (lf 9060728896) (lf 7969876246530466807864) (lf 1279039888305586188)) (node (lf 16644513974) (lf 1035927978309894198) (lf 16644513974) (lf 16644513974)) (node (lf 52232775721031) (lf 8191093033839028895752) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 972858890352525332) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122439) (lf 3227975) (lf 7969759136447480545306) (lf 1122439)) (node (lf 7046897703) (lf 85770363207708) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172896167502018) (lf 1117024657037197376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610245099679) (lf 7305577262904345001996) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3288473613) (lf 3482023) (lf 7305676355290286866468) (lf 3288473613)) (node (lf 11879702695) (lf 900814491930394668) (lf 11879702695) (lf 11879702695)) (node (lf 58829040083011) (lf 1080981566769725526) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129454227529) (lf 792710507210866700) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5972877333) (lf 1035926879670681652) (lf 909818391173873702) (lf 5972877333)) (node (lf 93696104730989123407855638) (lf 8634112153373526245428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595533) (lf 6272568599774962565128) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023651) (lf 738671709728833556) (lf 2023651) (lf 2023651))) (node (node (lf 6375858207) (lf 981902375839809622) (lf 7674737351848366751806) (lf 6375858207)) (node (lf 855786745484361882) (lf 7822320309438543102010) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 119311441649815) (lf 7010528434717234380808) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178773) (lf 972859988789952534) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3277089) (lf 7969822184643240591382) (lf 548899)) (node (lf 15235063971) (lf 128652189614186) (lf 1071965570348154950) (lf 15235063971)) (node (lf 105015844192414) (lf 918844280247222336) (lf 105015844192414) (lf 105015844192414)) (node (lf 5973385289) (lf 7674674271766769500168) (lf 5973385289) (lf 5973385289))) (node (node (lf 614411) (lf 3211601) (lf 792724797103849504) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8043744272225569259548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466157489772093574) (lf 8634112164368642523208) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15772442787) (lf 6272586616372495335436) (lf 15772442787) (lf 15772442787))) (node (node (lf 10403094675) (lf 85766202163211) (lf 8191210142822503530532) (lf 10403094675)) (node (lf 131953275027628) (lf 819754092523339828) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388921869) (lf 9150666050922397696102) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 675621310113693716) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1269787) (lf 981886982677020730) (lf 7010591507102250238000) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1026920777310011446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698586323) (lf 7305604282303086018568) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7305739396888977145876) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597603) (lf 3522861) (lf 891795196571336726) (lf 1597603)) (node (lf 125905692565637) (lf 810733699129049116) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 1035944469373550656) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 8191237149027105013768) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552868493) (lf 3440987) (lf 972881979022753824) (lf 112711552868493)) (node (lf 26941055082509) (lf 810742495222071340) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 9150611993433217990732) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 891789696731185164) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 83418980840616371454885892) (lf 837764092583575563) (lf 8191120071929467584550) (lf 83418980840616371454885892)) (node (lf 12282388643) (lf 1053941275965259828) (lf 12282388643) (lf 12282388643)) (node (lf 5436465227) (lf 7231754255613330292744) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 7010456383720266088468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 8043492070650799079562) (lf 119856096297024) (lf 8781587024572645507120) (lf 8043492070650799079562)) (node (lf 66524816023605) (lf 954863185017077814) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530437) (lf 999873890375434248) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523735103) (lf 7453376399873705295892) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 10000375941) (lf 3211583) (lf 972862187813208090) (lf 10000375941)) (node (lf 1035923583015338118) (lf 7822257242551085383708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571876035) (lf 119855223881792) (lf 125907571876035) (lf 125907571876035)) (node (lf 69825364451415) (lf 999873891047030792) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1433739) (lf 3359079) (lf 130849266532384) (lf 1433739)) (node (lf 1433647) (lf 918828887084367916) (lf 1433647) (lf 1433647)) (node (lf 119311039013061) (lf 9150639019429028773972) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071983720075411622) (lf 6789149493632830849036) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 84023517546408279781031942) (lf 94566456066059) (lf 8781478932684030279718) (lf 84023517546408279781031942)) (node (lf 12416622757) (lf 9150539922645040398388) (lf 12416622757) (lf 12416622757)) (node (lf 16040714443) (lf 7231790284410349322248) (lf 16040714443) (lf 16040714443)) (node (lf 16175186128) (lf 999880487445200916) (lf 16175186128) (lf 16175186128))) (node (node (lf 10537312397) (lf 963880277192015879) (lf 891813888269008952) (lf 10537312397)) (node (lf 1414164371814629418) (lf 1116992771602710582) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232641372183) (lf 6494001586253917896712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3408201) (lf 7969822186842263846938) (lf 1122313)) (node (lf 7046832165) (lf 8412616103305648078876) (lf 7046832165) (lf 7046832165)) (node (lf 8412670172895966150788) (lf 9150503904843137646664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1818840) (lf 8191020978444014092300) (lf 1818840) (lf 1818840))) (node (node (lf 5435957257) (lf 3506547) (lf 6789194542823244169252) (lf 5435957257)) (node (lf 12819226795) (lf 954857687458938924) (lf 12819226795) (lf 12819226795)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047258185) (lf 7305739392490930634764) (lf 7047258185) (lf 7047258185))) (node (node (lf 3825393673) (lf 98965375664180) (lf 972868785957175334) (lf 3825393673)) (node (lf 101717107957927) (lf 1080962875072053300) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 7231799291609604079624) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 7010510426915794632724) (lf 1859763) (lf 1859763))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 8781623061066245931070) (lf 12819095703)) (node (lf 1482925) (lf 918836587021303866) (lf 1482925) (lf 1482925)) (node (lf 118211661586583) (lf 7674611221371986198536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 6493992586751244533782) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7305766419586253045782) (lf 1204357)) (node (lf 12013887651) (lf 136348502573176) (lf 999913473465630800) (lf 12013887651)) (node (lf 35738356228129) (lf 1026930672914726976) (lf 35738356228129) (lf 35738356228129)) (node (lf 14564384981) (lf 7231979435594699227144) (lf 14564384981) (lf 14564384981))) (node (node (lf 1663115) (lf 3375445) (lf 972870983906312224) (lf 1663115)) (node (lf 129205167038635) (lf 8486484144393913319452) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933166964805) (lf 9150639012831959007304) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339076) (lf 7305604284502109274124) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 12013723795) (lf 954848891969896476) (lf 7674728330355460833316) (lf 12013723795)) (node (lf 131953275011216) (lf 819754096684089396) (lf 131953275011216) (lf 131953275011216)) (node (lf 1495237412451287052) (lf 1117021358905032810) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 6789077440436839301140) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85231410240267290920763402) (lf 1080966174210916410) (lf 828759095439196208) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 1116992771199598646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134467) (lf 8191047997842755108872) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 7231979442191768993812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 936831192845123606) (lf 1409359877)) (node (lf 1026915284114751620) (lf 8486313007608072929308) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235342531) (lf 116556688949312) (lf 15235342531) (lf 15235342531)) (node (lf 1558295504352788506) (lf 7969885227341442498568) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 7527046280383705464964) (lf 3162463) (lf 999906875724562464) (lf 7527046280383705464964)) (node (lf 1351106279510409228) (lf 8855247897879028072492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933703852041) (lf 9150666036628746534988) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214782563847118798918) (lf 76972793528332) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136283269) (lf 954857688062918700) (lf 7453277330577507614758) (lf 117110136283269)) (node (lf 1482805) (lf 7527172400960118521908) (lf 1482805) (lf 1482805)) (node (lf 5302214727) (lf 7969624018563054534664) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796814) (lf 7969687075554907602964) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1286173) (lf 126450682822667) (lf 7305766438277950718008) (lf 1286173)) (node (lf 8120705081) (lf 9150566945342316298294) (lf 8120705081) (lf 8120705081)) (node (lf 118761551708356) (lf 6493992579054663139336) (lf 118761551708356) (lf 118761551708356)) (node (lf 1040505) (lf 891794097059708948) (lf 1040505) (lf 1040505)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 7969732114849716273178) (lf 13221666949)) (node (lf 3288653861) (lf 918820090991345692) (lf 3288653861) (lf 3288653861)) (node (lf 125907840344261) (lf 1117018059967332416) (lf 125907840344261) (lf 125907840344261)) (node (lf 12913288357382309134366) (lf 666609712812425228) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 1695879) (lf 3359083) (lf 7305658340891777351716) (lf 1695879)) (node (lf 7449485359) (lf 1026915279751872556) (lf 7449485359) (lf 7449485359)) (node (lf 972891882211819716) (lf 8486484176279750525014) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129454243941) (lf 7010528436916257636364) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 819742003734659206) (lf 900818886352863243) (lf 7674701309857208188966) (lf 819742003734659206)) (node (lf 828761849185206420) (lf 8412697181293080428596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1712209) (lf 7969660047360073564168) (lf 1712209) (lf 1712209)) (node (lf 16174940336) (lf 6493992585651732906004) (lf 16174940336) (lf 16174940336))) (node (node (lf 2214846487) (lf 1080973871060746312) (lf 7969930289725995352120) (lf 2214846487)) (node (lf 12819325083) (lf 963872580610555962) (lf 12819325083) (lf 12819325083)) (node (lf 103367511405016791359471638) (lf 7453232278088559411208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293453) (lf 693636812966674454) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899086345) (lf 3195211) (lf 855768598575562778) (lf 4899086345)) (node (lf 3825606665) (lf 900805695837372444) (lf 3825606665) (lf 3825606665)) (node (lf 98530627489893313900199942) (lf 9150539933640156676168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683))) (node (node (lf 9731940489) (lf 3449251) (lf 7453277329477995986980) (lf 9731940489)) (node (lf 16040583343) (lf 8855419034664868462636) (lf 16040583343) (lf 16040583343)) (node (lf 120410282221763) (lf 9150666044325327929434) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032777) (lf 828739304229896204) (lf 8121032777) (lf 8121032777))) (node (node (lf 3825475605) (lf 1026920779927552054) (lf 7305703380186586021930) (lf 3825475605)) (node (lf 135802505339063) (lf 7527109351664846848054) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027432081) (lf 7969669054559328321544) (lf 14027432081) (lf 14027432081)) (node (lf 8523817079) (lf 8781397857995132813332) (lf 8523817079) (lf 8523817079))) (node (node (lf 4362346525) (lf 1117012563684425818) (lf 7969885260326791331908) (lf 4362346525)) (node (lf 1564735) (lf 963872583295090746) (lf 1564735) (lf 1564735)) (node (lf 8191327264458147414166) (lf 8781415865796572561416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162395) (lf 6272640665065582018582) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 747680008495218710) (lf 286725)) (node (lf 2885984291) (lf 1053968765970890854) (lf 999906876395864132) (lf 2885984291)) (node (lf 69823216705591) (lf 9150620990736868098106) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777753) (lf 8191147077034557440008) (lf 1777753) (lf 1777753))) (node (node (lf 109960357789828) (lf 3375437) (lf 792723697592205344) (lf 109960357789828)) (node (lf 10920940896786177097736) (lf 8043735265026314502172) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 127007486189767) (lf 8486484168583169130568) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772459235) (lf 7305586270103599759372) (lf 15772459235) (lf 15772459235))) (node (node (lf 14027202705) (lf 3416479) (lf 7010591500505180471332) (lf 14027202705)) (node (lf 7583703085) (lf 1026915281496997932) (lf 7583703085) (lf 7583703085)) (node (lf 8043708269824413548682) (lf 1035953267077333092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 882782499758440460) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3825475593) (lf 102263641604154) (lf 7969822195638356869162) (lf 3825475593)) (node (lf 105015642841239) (lf 8855274924974350483510) (lf 105015642841239) (lf 105015642841239)) (node (lf 16174948497) (lf 6051225685288554807304) (lf 16174948497) (lf 16174948497)) (node (lf 8523800663) (lf 6789194534027151147028) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335431) (lf 3195179) (lf 7305793441184017317910) (lf 1335431)) (node (lf 6778363941) (lf 7379472334386467536924) (lf 6778363941) (lf 6778363941)) (node (lf 1597507) (lf 954875276826345536) (lf 1597507) (lf 1597507)) (node (lf 136903762043081) (lf 8191210127429340741640) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 42334217805837) (lf 3539285) (lf 882806686598234144) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 1026906485403975708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535120453641) (lf 954875279644983372) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909316706469) (lf 8781343810401557757964) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1220629) (lf 1035913685531148316) (lf 7969930278730879074340) (lf 1220629)) (node (lf 3557187603) (lf 900818886352961588) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 630578716770140168) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833839) (lf 7969669061156398088212) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120407194837147) (lf 109955995140107) (lf 7969849220534656024624) (lf 120407194837147)) (node (lf 4362543159) (lf 9150485880549023481910) (lf 4362543159) (lf 4362543159)) (node (lf 1744981) (lf 828737101985218568) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 855765300040679444) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 792718200034033690) (lf 2483200005)) (node (lf 3691372583) (lf 6863008536317934354460) (lf 3691372583) (lf 3691372583)) (node (lf 46734412161093) (lf 1080981565829988416) (lf 46734412161093) (lf 46734412161093)) (node (lf 122060489244874) (lf 8191264170624869285896) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 108858631045152) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 9150404810258172526636) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485861384) (lf 8855419056655101018196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 127008828350631) (lf 7231862344203410636812) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7822230220957683957892) (lf 1026915282100977708) (lf 7231952430489609371686) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 918833288486420532) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 7449862223) (lf 666607513789169672) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 828743699054985236) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1279039888305635348) (lf 136348502523968) (lf 7305793459875714990136) (lf 1279039888305635348)) (node (lf 136351858475188) (lf 1026920779055136822) (lf 136351858475188) (lf 136351858475188)) (node (lf 1761367) (lf 7453223270889304653832) (lf 1761367) (lf 1761367)) (node (lf 925761) (lf 7969930269934786052116) (lf 925761) (lf 925761)))) (node (node (node (lf 188423) (lf 3342661) (lf 7305658335394219212826) (lf 188423)) (node (lf 3288653833) (lf 1035913683047809052) (lf 3288653833) (lf 3288653833)) (node (lf 117111747289221) (lf 1080992560946430016) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 6789068428839538032652) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 3285391) (lf 6494019616045590200356) (lf 1187857)) (node (lf 7449468967) (lf 94566456229932) (lf 7449468967) (lf 7449468967)) (node (lf 972891882211803272) (lf 9150621006130030886998) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584161895) (lf 7010555458514021908492) (lf 7584161895) (lf 7584161895))) (node (node (lf 2214780949) (lf 1026919677798285323) (lf 882796793409601574) (lf 2214780949)) (node (lf 34638307581975) (lf 8855464075059188760628) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396716465226540187664) (lf 675614713043927048) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 7674584206371291693076) (lf 811059) (lf 811059))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 7674728344649111994430) (lf 6375596059)) (node (lf 105015911276699) (lf 1080966172667019322) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653084887) (lf 8781397851398063046664) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260687) (lf 855766396733489174) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3490077) (lf 792716004769005590) (lf 548875)) (node (lf 11208532131) (lf 126453166358630) (lf 936857581124190278) (lf 11208532131)) (node (lf 105015911309471) (lf 9150666026733141884986) (lf 105015911309471) (lf 105015911309471)) (node (lf 5973401673) (lf 7231952413996934955016) (lf 5973401673) (lf 5973401673))) (node (node (lf 106507) (lf 3490125) (lf 891802890870751264) (lf 106507)) (node (lf 58827831877675) (lf 8855392004271011168284) (lf 58827831877675) (lf 58827831877675)) (node (lf 7896134315035445444742) (lf 8855464086054305038408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007363) (lf 675616916899020812) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812111379) (lf 810733703893778460) (lf 7305766427282834440228) (lf 1812111379)) (node (lf 132503030849709) (lf 9150666019036560490540) (lf 132503030849709) (lf 132503030849709)) (node (lf 8634058124478159274122) (lf 1080989263351119972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 909804097522712588) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10330573028833030750228) (lf 900822189384204346) (lf 936842187961401386) (lf 10330573028833030750228)) (node (lf 135802505322647) (lf 954863182198341686) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107603027) (lf 6789095448238279049224) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 792714905257377812) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3440941) (lf 882787997316579350) (lf 1597579)) (node (lf 125905692565667) (lf 774704906270769180) (lf 125905692565667) (lf 125905692565667)) (node (lf 6644359235) (lf 963886874261880896) (lf 6644359235) (lf 6644359235)) (node (lf 16711885001) (lf 7453367386077380771848) (lf 16711885001) (lf 16711885001))) (node (node (lf 81000834017453136398098442) (lf 3227993) (lf 101162049536032) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 9150566957436944203852) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909249589412) (lf 828739301008474124) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5704491029) (lf 85770362912779) (lf 6789167522324991524902) (lf 5704491029)) (node (lf 12148170915) (lf 981883680853590068) (lf 12148170915) (lf 12148170915)) (node (lf 112713499443340) (lf 6493884492663606050824) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361574202983892762670) (lf 6051225691885624573972) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 120409073901723) (lf 117653516058635) (lf 8781560002974881234992) (lf 120409073901723)) (node (lf 8120639543) (lf 918834387998048310) (lf 8120639543) (lf 8120639543)) (node (lf 12544182333624451366932) (lf 909801896485847048) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16711876792) (lf 7969876226739257507860) (lf 16711876792) (lf 16711876792)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 891797393312579610) (lf 10000343173)) (node (lf 127005875298467) (lf 9150404801462079504412) (lf 127005875298467) (lf 127005875298467)) (node (lf 97926090784102505085681668) (lf 1035947767908483136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999919527894007962) (lf 8191327221019652587528) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1433745) (lf 3457381) (lf 114356189265952) (lf 1433745)) (node (lf 11879686285) (lf 9150422824656682041388) (lf 11879686285) (lf 11879686285)) (node (lf 119311039013063) (lf 1026937271729553492) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805189808295) (lf 738667311682322444) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3691241495) (lf 1080958477629521964) (lf 7969822193439333613606) (lf 3691241495)) (node (lf 12148170917) (lf 8486457135990288580660) (lf 12148170917) (lf 12148170917)) (node (lf 16040730831) (lf 6493920521460625080328) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 909808493555613716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86322065875085) (lf 8456241163) (lf 882806689014251576) (lf 86322065875085)) (node (lf 16644513972) (lf 9150639002936354357302) (lf 16644513972) (lf 16644513972)) (node (lf 52232775720983) (lf 738665112659066888) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 8781623037976501747732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 3260743) (lf 7969786158045244817434) (lf 1237127)) (node (lf 7046750217) (lf 7527172387765978988572) (lf 7046750217) (lf 7046750217)) (node (lf 7822338331541218279556) (lf 131949851967552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1004422578034032798) (lf 7453151215494289850380) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 5435957261) (lf 3359091) (lf 7674611236765148987428) (lf 5435957261)) (node (lf 12819243183) (lf 918828890439909420) (lf 12819243183) (lf 12819243183)) (node (lf 58829979623499) (lf 1117010363788755030) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161893) (lf 8781442889593360089100) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214780937) (lf 1080962874132037643) (lf 8781559997477323096102) (lf 2214780937)) (node (lf 93696104703966975552176150) (lf 1035926878798266420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027448521) (lf 6493929528659879837704) (lf 14027448521) (lf 14027448521)) (node (lf 2023635) (lf 8781388850795878055956) (lf 2023635) (lf 2023635))) (node (node (lf 10671579287) (lf 1026938371845161046) (lf 891817186803892286) (lf 10671579287)) (node (lf 1532085) (lf 7896107285733515526202) (lf 1532085) (lf 1532085)) (node (lf 135804250415255) (lf 7231889363602151653384) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 999881586956828694) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 8191183113528157863958) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1117024658312331376) (lf 972888577166475338) (lf 11476983971)) (node (lf 105015844126878) (lf 954873077803057216) (lf 105015844126878) (lf 105015844126878)) (node (lf 8120901717) (lf 7969822176946659196936) (lf 8120901717) (lf 8120901717))) (node (node (lf 1155211) (lf 3244369) (lf 828753594659684384) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 9150548916650155622428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489704943750) (lf 8855473093253559795784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8634112179769926238370) (lf 6789095450437302304780) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 12013707411) (lf 85771235622940) (lf 855774096133701668) (lf 12013707411)) (node (lf 1080961229026328720) (lf 7379517383576880857140) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 42336231399437) (lf 1080990362862747750) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207784521898) (lf 6051207677487115059220) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 32437673631771) (lf 1026922978950807610) (lf 7231952435987167510576) (lf 32437673631771)) (node (lf 9076653869361651925142) (lf 1035927976698970166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916739) (lf 7453178234893030866952) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7674674278363839266836) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 8781541974282720559126) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 7379508363183486566428) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 1053958868151468096) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224275530) (lf 882780300735184904) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 112711552966797) (lf 3473755) (lf 104460584468512) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 7822230229749414133804) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166948361) (lf 1026932873683042380) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029942616103) (lf 909804095509102604) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108525670547) (lf 837764098019508268) (lf 6789194543922755797030) (lf 117108525670547)) (node (lf 12282388627) (lf 1080962874132135988) (lf 12282388627) (lf 12282388627)) (node (lf 5436465223) (lf 7305541231908302716936) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058063) (lf 7231817312605183361044) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8043618172539944263818) (lf 125351036977163) (lf 972874283515314224) (lf 8043618172539944263818)) (node (lf 466997) (lf 9150548930943806783542) (lf 466997) (lf 466997)) (node (lf 119311307530389) (lf 74773770272776) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523604031) (lf 7674737328758622568468) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 11074117765) (lf 3277119) (lf 84669374922778) (lf 11074117765)) (node (lf 1035927981061849222) (lf 9150422815860589019164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289283) (lf 1035953265466703936) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825364418639) (lf 1071931485487693832) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1695883) (lf 3408231) (lf 6494001601647080685604) (lf 1695883)) (node (lf 3288719403) (lf 954857684640202796) (lf 3288719403) (lf 3288719403)) (node (lf 114912455598217) (lf 1053958869493825620) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108012517094375590) (lf 7010510422517748121612) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 100615985488019) (lf 837768496066019380) (lf 7231979452087373643814) (lf 100615985488019)) (node (lf 12416622741) (lf 954862085505450036) (lf 12416622741) (lf 12416622741)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (node (lf 16175186096) (lf 81370840039444) (lf 16175186096) (lf 16175186096))) (node (node (lf 86321998758028) (lf 981894679258415176) (lf 8781541992974418231352) (lf 86321998758028)) (node (lf 1414164371814629402) (lf 900822184887844922) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65426780905495) (lf 6789149491433807593480) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 7010456384819777716246) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73733) (lf 3457353) (lf 8191183115727181119514) (lf 73733)) (node (lf 3825508361) (lf 8486403079600620503068) (lf 3825508361) (lf 3825508361)) (node (lf 8412670172896167501956) (lf 918844283602698312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1818832) (lf 666609717644263436) (lf 1818832) (lf 1818832))) (node (node (lf 3288604689) (lf 3252619) (lf 7010555471708161441828) (lf 3288604689)) (node (lf 16040452267) (lf 8855401020266358947884) (lf 16040452267) (lf 16040452267)) (node (lf 113813212455107) (lf 1035947769519194202) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642313) (lf 7453313345080875483148) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972877321) (lf 837769595577647158) (lf 1071947978162110502) (lf 5972877321)) (node (lf 101717107957911) (lf 1116991672091082804) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579145) (lf 7305586267904576503816) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 7453232284685629177876) (lf 1728691) (lf 1728691))) (node (node (lf 14966579351) (lf 1117010364661170262) (lf 999903577860980798) (lf 14966579351)) (node (lf 1482909) (lf 9150539925943575281722) (lf 1482909) (lf 1482909)) (node (lf 135804653068487) (lf 7969759126551875895304) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326231) (lf 7010501420816051503126) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 7674701301061115166742) (lf 1335429)) (node (lf 15235113123) (lf 136347898544139) (lf 1071971067906293840) (lf 15235113123)) (node (lf 35738356162593) (lf 1035937872303685696) (lf 35738356162593) (lf 35738356162593)) (node (lf 119311441764553) (lf 7305766411889671651336) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1155085) (lf 3391829) (lf 855780690384781344) (lf 1155085)) (node (lf 129204361715875) (lf 8855419025868775440412) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729259987013) (lf 9150666034429723279432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727339044) (lf 7453178237092054122508) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 8191237164420267802660) (lf 14161207443)) (node (lf 1466419) (lf 837768491032854580) (lf 1466419) (lf 1466419)) (node (lf 1495239061920055308) (lf 1117024657439916144) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 7010438369321756573716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85232590831888008332066826) (lf 1116994971498381370) (lf 8781478938181588418608) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 100064014368822) (lf 1515577) (lf 1515577)) (node (lf 14430134419) (lf 693629116385280008) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 7305766418486741418004) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 972859989864153110) (lf 4630585349)) (node (lf 1026919682161262724) (lf 8633886960198017777692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14161633475) (lf 981902372551442496) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287405265141786) (lf 8191246156226359771144) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 7527046286980976582794) (lf 3244383) (lf 107759119400992) (lf 7527046286980976582794)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 1080976069211586636) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118798886) (lf 6125057699778824273932) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 810733704834072708) (lf 954857684640038923) (lf 7674638259462424887334) (lf 810733704834072708)) (node (lf 1387139475112869924) (lf 7822320306140008218676) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6375989323) (lf 8190984947447971807240) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913796782) (lf 693635713455046676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143888236565) (lf 126453166161984) (lf 7674701319752812838968) (lf 18143888236565)) (node (lf 8120705081) (lf 981884782781349942) (lf 8120705081) (lf 8120705081)) (node (lf 118761551708308) (lf 6789140484234552836104) (lf 118761551708308) (lf 118761551708308)) (node (lf 1040497) (lf 7674755343157132083220) (lf 1040497) (lf 1040497)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 738675008263716890) (lf 13221798021)) (node (lf 3825524773) (lf 954848888547180572) (lf 3825524773) (lf 3825524773)) (node (lf 125908377215173) (lf 125352782102592) (lf 125908377215173) (lf 125908377215173)) (node (lf 105785658223678075989245982) (lf 6051198665889813790732) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1433759) (lf 3391851) (lf 7453232293481722200100) (lf 1433759)) (node (lf 3154468903) (lf 1035922479140831276) (lf 3154468903) (lf 3154468903)) (node (lf 7969930299079227113608) (lf 9150566962934502342742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500755045) (lf 7305676342096147333132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 963857191810515078) (lf 954862086109429812) (lf 7969849215037097885734) (lf 963857191810515078)) (node (lf 1499191) (lf 8486484157588052852788) (lf 1499191) (lf 1499191)) (node (lf 62127843418185) (lf 8191020976244990836744) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 6789140490831622602772) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 1117002667811340360) (lf 936849884542795832) (lf 4228128799)) (node (lf 12550824107) (lf 981886979388473402) (lf 12550824107) (lf 12550824107)) (node (lf 122610110882003) (lf 7674593206973476683784) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326221) (lf 738672804677025814) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598025) (lf 3244363) (lf 7969885237237047148570) (lf 598025)) (node (lf 7046897713) (lf 7822338307344378200092) (lf 7046897713) (lf 7046897713)) (node (lf 98531217785703672605851654) (lf 954873080621727816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 6124994649384040972300) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456909) (lf 3473785) (lf 7674638258362913259556) (lf 11879456909)) (node (lf 1450033) (lf 9150566939844758159404) (lf 1450033) (lf 1450033)) (node (lf 129206375243971) (lf 1080983765792981082) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 855760901994168332) (lf 1925227) (lf 1925227))) (node (node (lf 5972959253) (lf 1035927979182309430) (lf 7674638261661448142890) (lf 5972959253)) (node (lf 101717107859607) (lf 7822257256844736544822) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579089) (lf 8191029983444245594120) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 6494019607249497178132) (lf 8121147495) (lf 8121147495))) (node (node (lf 4362346513) (lf 119855223881739) (lf 891820485338775620) (lf 4362346513)) (node (lf 35738356244535) (lf 9150566947541339553850) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002144061571222) (lf 6789194527430081380360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195163) (lf 6789149499130388987926) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548871) (lf 3391773) (lf 765694407004733462) (lf 548871)) (node (lf 2886000675) (lf 1080990363735162982) (lf 909835983359918150) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 1035930177333149754) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 48934106603593) (lf 792708308187611144) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 109960827576454) (lf 3391821) (lf 828752495148040224) (lf 109960827576454)) (node (lf 10920940896786848186376) (lf 8412670146501176623132) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 127008023060679) (lf 9150566955237920948296) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789635) (lf 7453160222693544607756) (lf 15369789635) (lf 15369789635))) (node (node (lf 936845489248239752) (lf 3359103) (lf 7969822192339821985828) (lf 936845489248239752)) (node (lf 62126769446957) (lf 9150620983040286703660) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634004080183119200394) (lf 9150639028225121796196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 7453376395475658784780) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5972959241) (lf 102258876825611) (lf 828755796904312874) (lf 5972959241)) (node (lf 100617327796375) (lf 9150422830154240180278) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855378520966094717072) (lf 6125012661583527231496) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986798679) (lf 7010555462912068419604) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3260715) (lf 7453367393773962166294) (lf 1597575)) (node (lf 6778429477) (lf 7527046286976412385308) (lf 6778429477) (lf 6778429477)) (node (lf 4765294659) (lf 1026932871938015296) (lf 4765294659) (lf 4765294659)) (node (lf 14564368585) (lf 855758702970912776) (lf 14564368585) (lf 14564368585))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 891813885987192864) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 9150620974244193681436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57730333745223) (lf 8486466156383682871372) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369781444) (lf 738667307118886924) (lf 15369781444) (lf 15369781444))) (node (node (lf 1946329107) (lf 1080949681536499740) (lf 936838889426518052) (lf 1946329107)) (node (lf 3959873587) (lf 918833285130879028) (lf 3959873587) (lf 3959873587)) (node (lf 114362968260804) (lf 6051162634893771505672) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438291503) (lf 8191029990041315360788) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407060603027) (lf 109960491499584) (lf 855780693203468336) (lf 120407060603027)) (node (lf 4362543159) (lf 900819989488533558) (lf 4362543159) (lf 4362543159)) (node (lf 48933972254741) (lf 855758700152094728) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712122552) (lf 7305793440084505690132) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 828746997589868570) (lf 4630683653)) (node (lf 6912663591) (lf 819740898383806492) (lf 6912663591) (lf 6912663591)) (node (lf 55530505183301) (lf 1117010363385823296) (lf 55530505183301) (lf 55530505183301)) (node (lf 122060489244826) (lf 909801898499457032) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1187979) (lf 3375461) (lf 972888576092618784) (lf 1187979)) (node (lf 11611234445) (lf 819749698637578284) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614661) (lf 9150566961834990714964) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805726941383) (lf 7305649320498383061004) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 954862087519248516) (lf 1026915282369413164) (lf 7305739406784581795878) (lf 954862087519248516)) (node (lf 12416622771) (lf 7896161325630509187124) (lf 12416622771) (lf 12416622771)) (node (lf 14027448523) (lf 6051198663690790535176) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 855765297221861396) (lf 1974385) (lf 1974385))) (node (node (lf 1279039888305635340) (lf 136347495432203) (lf 7453367412465659838520) (lf 1279039888305635340)) (node (lf 136351858475188) (lf 8855473083357955145782) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106587207) (lf 7674584199774221926408) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162371) (lf 936830093333495828) (lf 3162371) (lf 3162371)))) (node (node (node (lf 319495) (lf 3162439) (lf 7453232287984164061210) (lf 319495)) (node (lf 7046832167) (lf 1053928081825726492) (lf 7046832167) (lf 7046832167)) (node (lf 125907840311429) (lf 1117021358502264896) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 7010429357724455305228) (lf 14967038111) (lf 14967038111))) (node (node (lf 1140957193) (lf 3309935) (lf 7010528450110397169700) (lf 1140957193)) (node (lf 7449600047) (lf 7822320301741961707564) (lf 7449600047) (lf 7449600047)) (node (lf 1663051) (lf 1035945570495938646) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 7305703363693911605260) (lf 8121032807) (lf 8121032807))) (node (node (lf 1543675913) (lf 1026919680415924276) (lf 7453376409769309945894) (lf 1543675913)) (node (lf 93694038668630720082395158) (lf 9150611980239078457396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858317001) (lf 6051207670890045292552) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 7969732111551181389844) (lf 679987) (lf 679987))) (node (node (lf 4228112407) (lf 1117009265149542484) (lf 7969876249829001691198) (lf 4228112407)) (node (lf 105015911211163) (lf 1116994970222854202) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881943) (lf 6494019600652427411464) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 891795194289324054) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3522845) (lf 7010591492808599076886) (lf 286739)) (node (lf 11476967587) (lf 1080992562489983082) (lf 972886378143219782) (lf 11476967587)) (node (lf 860289795624386718) (lf 1080966173606936634) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120901719) (lf 7305739390291907379208) (lf 8120901719) (lf 8120901719))) (node (node (lf 221195) (lf 3539277) (lf 972867685371379744) (lf 221195)) (node (lf 58827831894059) (lf 9150539909450900865052) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812127763) (lf 810733704162213916) (lf 7674701308757696561188) (lf 1812127763)) (node (lf 132503030833297) (lf 1080958477025542188) (lf 132503030833297) (lf 132503030833297)) (node (lf 1679437) (lf 1117018060370149476) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 972854492306014220) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10330573028832359645192) (lf 954865381221548043) (lf 972870984980430890) (lf 10330573028832359645192)) (node (lf 135801968320663) (lf 963870381587300406) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107619411) (lf 7010456377123196321800) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7010591491709087449108) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7674737329858134196246) (lf 1335443)) (node (lf 125906229436579) (lf 6715425576528734748700) (lf 125906229436579) (lf 125906229436579)) (node (lf 13356277955) (lf 981901273039798336) (lf 13356277955) (lf 13356277955)) (node (lf 1117012018962530504) (lf 7674728314962298044424) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 112709673787525) (lf 3277145) (lf 882809985133166624) (lf 112709673787525)) (node (lf 26941055131661) (lf 1080949680932519964) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 981896877409255500) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369535652) (lf 855760899175350284) (lf 15369535652) (lf 15369535652))) (node (node (lf 5704687637) (lf 810742494416699403) (lf 7010528451209908797478) (lf 5704687637)) (node (lf 12148170899) (lf 1026919677798383668) (lf 12148170899) (lf 12148170899)) (node (lf 114362968211596) (lf 6789032397843495747592) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090855) (lf 6125012668180596998164) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120409073868947) (lf 117657073008704) (lf 7969930285327948841008) (lf 120409073868947)) (node (lf 4362543157) (lf 7896161326730020814902) (lf 4362543157) (lf 4362543157)) (node (lf 1531270608053633044) (lf 936823494652723208) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800639) (lf 8191237155624174780436) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 909811792090497050) (lf 11074084997)) (node (lf 127005875364007) (lf 819740902544556060) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 1080983764853276736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 972852293282758664) (lf 1826911) (lf 1826911))) (node (node (lf 1695889) (lf 3506533) (lf 118754235842592) (lf 1695889)) (node (lf 11611185293) (lf 837764097147093036) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614601) (lf 9150621005030519259220) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720846534) (lf 6272640659568023879692) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5838725143) (lf 1116987274916986924) (lf 8191183122324250886182) (lf 5838725143)) (node (lf 12148170901) (lf 8634031088580233429044) (lf 12148170901) (lf 12148170901)) (node (lf 13893198023) (lf 6789068426640514777096) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 936830091722489876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537361557) (lf 9329164352) (lf 7674737348549831868472) (lf 10537361557)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 48934106488855) (lf 8781388844198808289288) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 999880488116797460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3293511) (lf 7231952423892539605018) (lf 1368199)) (node (lf 3825606693) (lf 7822320292945868685340) (lf 3825606693) (lf 3825606693)) (node (lf 8412634141899923931268) (lf 136347898544192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967054545) (lf 7674512144379207122956) (lf 14967054545) (lf 14967054545))) (node (node (lf 2214731785) (lf 3391859) (lf 7969759141945038684196) (lf 2214731785)) (node (lf 16040468655) (lf 8855392013067104190508) (lf 16040468655) (lf 16040468655)) (node (lf 99739700883462732043010058) (lf 9150612001129799385178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 7010591487311040937996) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3825475607) (lf 1116991672963498036) (lf 7969930279830390702118) (lf 3825475607)) (node (lf 93696104730989123407757334) (lf 9150639001836842729524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595529) (lf 6789077433839769534472) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 6494001592850987663380) (lf 2023603) (lf 2023603))) (node (node (lf 12819095707) (lf 1035945571099918422) (lf 936853183077679166) (lf 12819095707)) (node (lf 1532077) (lf 900822188511789114) (lf 1532077) (lf 1532077)) (node (lf 122609976631495) (lf 7305676339897124077576) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 82470351667222) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 828744801788035094) (lf 1106053)) (node (lf 12013854883) (lf 131950456062064) (lf 1071967769371410506) (lf 12013854883)) (node (lf 105015575691422) (lf 963880277192015936) (lf 105015575691422) (lf 105015575691422)) (node (lf 8120901705) (lf 8191183105831576469512) (lf 8120901705) (lf 8120901705))) (node (node (lf 1269899) (lf 3260753) (lf 972868784883023904) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 963856090620674076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7010456379322219577356) (lf 1876069) (lf 1876069))) (node (node (lf 14161191059) (lf 900805696441352220) (lf 7305793448880598712356) (lf 14161191059)) (node (lf 1080961229026328720) (lf 7822239241346715402292) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 44535388872717) (lf 1117019159881777254) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 6124994653782087483412) (lf 1957999) (lf 1957999))) (node (node (lf 32437539397651) (lf 1035930178205564986) (lf 7305739412282139934768) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 1053942375476887606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 7674539163777948139528) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 7969822183543728963604) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3375413) (lf 7674755344256643710998) (lf 1089541)) (node (lf 810742502000967812) (lf 8043591149838238384156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13624729795) (lf 1080980466318344256) (lf 13624729795) (lf 13624729795)) (node (lf 1558297154224275482) (lf 7453376393276635529224) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 6346382602072256233604) (lf 3490139) (lf 891820483057057824) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 7896017206044386557996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 57729259970569) (lf 9150621000632472748108) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273252903) (lf 936825693675978764) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136283283) (lf 94567060209708) (lf 7010555472807673069606) (lf 117110136283283)) (node (lf 12550824099) (lf 1116991671687970868) (lf 12550824099) (lf 12550824099)) (node (lf 6376005711) (lf 7453115184498247565320) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 7305604288900155785236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043618171440365453450) (lf 125353654517824) (lf 1071953475720249392) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 963870384271835190) (lf 8120639541) (lf 8120639541)) (node (lf 117112149942421) (lf 6125057697579801018376) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 7969885233938512265236) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221601413) (lf 3309887) (lf 6125057707475405668378) (lf 13221601413)) (node (lf 1035927981531652230) (lf 837755301054070812) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840311491) (lf 1053967664244621376) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913148743045081579550) (lf 5534689831825006821388) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1302663) (lf 3457383) (lf 6789149506826970382372) (lf 1302663)) (node (lf 3288719399) (lf 963864884029161516) (lf 3288719399) (lf 3288719399)) (node (lf 119310502109321) (lf 1080980467258097748) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720617126) (lf 7453232280287582666764) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 118209782145171) (lf 98960341893131) (lf 7305766428382346068006) (lf 118209782145171)) (node (lf 101716973625493) (lf 8043744285419708792884) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040714439) (lf 7453151213295266594824) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 6125057704176870785044) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1302559) (lf 1035937874786959432) (lf 7674755362948341383224) (lf 1302559)) (node (lf 1414162721943142426) (lf 918836583665762362) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103367511432038939215151174) (lf 7010510420318724866056) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 7969687076654419230742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899020805) (lf 3490121) (lf 828747000811290650) (lf 4899020805)) (node (lf 7046897701) (lf 8855337961075482624028) (lf 7046897701) (lf 7046897701)) (node (lf 1630279) (lf 7896161336625625464904) (lf 1630279) (lf 1630279)) (node (lf 14899937488) (lf 8781316788803793485836) (lf 14899937488) (lf 14899937488))) (node (node (lf 5436088337) (lf 3375481) (lf 7231916400593078714404) (lf 5436088337)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 120410416455883) (lf 9150639022727563657306) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121098345) (lf 7674674273965792755724) (lf 8121098345) (lf 8121098345))) (node (node (lf 5973155863) (lf 100064618348598) (lf 7010555475006696325162) (lf 5973155863)) (node (lf 105015777091751) (lf 837769590544482358) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 7453160220494521352200) (lf 114912724066449) (lf 114912724066449)) (node (lf 135255098540210) (lf 7969741118750436147220) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14966841503) (lf 117656200593419) (lf 7453376426261984362564) (lf 14966841503)) (node (lf 1417373) (lf 954865384040333370) (lf 1417373) (lf 1417373)) (node (lf 122609976533143) (lf 8191120055436793167880) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 7969732112650693017622) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3408169) (lf 7969849206241004863510) (lf 1597573)) (node (lf 8338730055520019054755) (lf 136348771008632) (lf 999917871512141912) (lf 8338730055520019054755)) (node (lf 4362592289) (lf 1080973869248479296) (lf 4362592289) (lf 4362592289)) (node (lf 136903762043093) (lf 7453340364479616499720) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 24740957921293) (lf 3424597) (lf 972874282441244704) (lf 24740957921293)) (node (lf 129205167022243) (lf 9150566931048665137180) (lf 129205167022243) (lf 129205167022243)) (node (lf 40136939708425) (lf 1080973870188331080) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134550210374361710628) (lf 7674539165976971395084) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12013756563) (lf 963856091224653852) (lf 882795693897973796) (lf 12013756563)) (node (lf 3691421747) (lf 7822257255745224917044) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082885) (lf 5460866824533992112136) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 7305586274501646270484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85232590957989897477251082) (lf 102263037575179) (lf 7231979457584931782704) (lf 85232590957989897477251082)) (node (lf 35737953558581) (lf 7527172402059630149686) (lf 35737953558581) (lf 35737953558581)) (node (lf 14698569923) (lf 738665108095631368) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 7453340371076686266388) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1409392645) (lf 3506485) (lf 999881587628425238) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8855247889082935050268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 1026938369496236096) (lf 15235375299) (lf 15235375299)) (node (lf 122610245066955) (lf 891787499989942280) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7527046286980775231620) (lf 3277151) (lf 909835981346619424) (lf 7527046286980775231620)) (node (lf 11879686315) (lf 810742499382820908) (lf 11879686315) (lf 11879686315)) (node (lf 57730333745161) (lf 1117004866230616140) (lf 57730333745161) (lf 57730333745161)) (node (lf 108203214755541699262988326) (lf 6493992581253686394892) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 954848892909928580) (lf 963864887317676076) (lf 7969786164642314584102) (lf 954848892909928580)) (node (lf 1387139475112869908) (lf 8412616116499787612212) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 7449731147) (lf 630578721601978376) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 738671705165398036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888236557) (lf 128651921014848) (lf 7969849224932702535736) (lf 18143888236557)) (node (lf 991289) (lf 8486529194683838267446) (lf 991289) (lf 991289)) (node (lf 972894631594852500) (lf 7010501413119470108680) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1040449) (lf 7969903248337021779988) (lf 1040449) (lf 1040449)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 6272640667264605274138) (lf 7231862348606289805445)) (node (lf 2617548809) (lf 963856087936139292) (lf 2617548809) (lf 2617548809)) (node (lf 117111478853765) (lf 1080990361923141696) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070935) (lf 6124985642184786214924) (lf 14967070935) (lf 14967070935))) (node (node (lf 1695903) (lf 3441003) (lf 7969741127546529169444) (lf 1695903)) (node (lf 4228243499) (lf 1053936877918748716) (lf 4228243499) (lf 4228243499)) (node (lf 936859236700815496) (lf 981902374967394390) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498697) (lf 7453250294686092181516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 963870385950048390) (lf 954862082686615563) (lf 8191210143922015158310) (lf 963870385950048390)) (node (lf 34638441930791) (lf 8855419039062914973748) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396576851988690042896) (lf 666607518621007880) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 7010501419716539875348) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 1117002668079775816) (lf 972878681561825336) (lf 6375612447)) (node (lf 12550824091) (lf 1026922976333267002) (lf 12550824091) (lf 12550824091)) (node (lf 119311441748167) (lf 7969741112153366380552) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 747680004065984534) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79174032212100) (lf 3260747) (lf 7969903251635556663322) (lf 79174032212100)) (node (lf 7046832137) (lf 9150503880653881835548) (lf 7046832137) (lf 7046832137)) (node (lf 98531217821735768226848774) (lf 8486466154184659615816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 6272568601973985820684) (lf 7181475939) (lf 7181475939))) (node (node (lf 14026940557) (lf 3539321) (lf 7969786163542802956324) (lf 14026940557)) (node (lf 35737416622125) (lf 981879285223211052) (lf 35737416622125) (lf 35737416622125)) (node (lf 129207314784459) (lf 1117012562812010586) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7305793435686459179020) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3825377289) (lf 1053942377691824182) (lf 7969786166841337839658) (lf 3825377289)) (node (lf 135802102669479) (lf 7896044233139708969014) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948553) (lf 675614717875765256) (lf 16174948553) (lf 16174948553)) (node (lf 8121147479) (lf 7305676346494193844244) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625612834976808796176) (lf 1035953267949748324) (lf 7969930296323065118788) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 981886981804605498) (lf 69823350956091) (lf 69823350956091)) (node (lf 9076770979996205891734) (lf 7010555456314998652936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244315) (lf 7010510428015306260502) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p36271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25405f40bb812a02ea128c06f04a1141e04d85068a17026c285425980de096212ac06f04a9094e037825284af01bc12b42a981320aa2150c09905410a8e04c82a2854b0264152522f813248ba153c099054d123e038848e82b701b40ad416180da05820b1c06d02c5021e03580868173025405c40b7812a02da05ec0950179057e036815e82bb01b40ae408380d6020a0d9c097036506c604b81b0836f025c0db449180e21242249c07109251236038848ca6db1e343d2525f886e497a921c04f2485488e0379222a6d70bec97d53699aae070469b481980da20629b3c69100694d9641e882f91d620ba986c62510ab1e3c3d248018122078c1e8880103351946329865110aa102224ac0710929200614b930d1001215e46088569107216444153638fa61fee48087faa6c329843df8aa0a6bf083411d535d890e17fa96fc4a325bd20964128296a4630264918535b85ea1d129acc06b009e020a3f2c8e5117e1962062c7e501894afe025806b257d4d5e0279274a6ab04142a580e280ff009400e807ea6a74b940554a45948a1004528408980a202229a8c74d0ac14d3e2bf875aa69b1ff4434534b8b8a19b29a4c6bb11ab23bc46a532788564c9a9a3c86910f7240c43d534581320ba40714509813614229a1c30f01c54d063db865ca67f0e2420c450d8136143299ec06f05d6038a99dc4b10abd4ce62bc875aa667078c0479332a66f0d944ba53358a9619b2999c10f06ca4b52998c0cf06314cbe2a38674a65b1d4c18c532b807202aa3f4c7e901894ca62ad8674a64f1bfc2795325a5c211fa3efc7df0189215642a80c491df24144778768a4b7016492d48558fca239442a53238fde1ffa962c015018a4b143e44829918220a2990c2ef0e894c7e03681f50bce0572431c8f510c54c7608892bc90e3216443852e5a5ca031298dc20f046d1f863f080c4a58f0f4406292c7033548fe0628565247e1f7a98cc2ef0ea54c5e07e8310a5a7083496952b3822201b4959429387a20a4a95ac06f25694c560f7931385da1052988c09105254c3e0f7839a909b2414426530d91ca209a981c06b26054bb644c88590fb91f6e41488c10fb52d3e1ab83cc9517025407e82cb25d91f3e3e78898947b2a2c5a7812d14792a2e095812f15154c2e41e882191d62082984c0cb01ae4b6295ac2eb25691f9e3f380c4913b241444e530786420cfa982c32107a94c0e08092d8a6030c8419e52ff8f86346a97ecafd0ca62bda97dc54d01c54b8e07d92e2a5f3156433a52bd80da07cc95e52f786ae08da979c32125e5209606292c510494bd63e18ae4902f23d440b52d580ca031496a8152a5e70cf494f83d49097242442552f198ce4bbe3dd8c688fab240c3ea525d8ed2497446352ed80aa02da975c90310494ba60ec81bf25cf031405492e58fbe24043e952e3812a012c05b52e190e21f3e06287cf0fd11f8e3f180c4a5bf031423e87e310d723d443552dd8aa219b296dc42b0ba6120296cc04d00fd4b5e04d854701c51fbe47a87eea5ab1fbc47a87e2a5a70bdc037837704a14b464728800a59f131c23752cd882a07dc33a52cb85ee0e5a3fec9030ff9219e4808866a59322442af52c78ffa4b1648187e0a5872004472887e836b025c0da52c181960c4295fc0fb00fd2066088815a8fe31fc44728818a4bb242447642418132090240dc09b24b91f363e6881a91bb241446e52bd86f2056a120c2f3054908e611c801d04814aee26b80848373025c08c81b8a573032c0668418a56f01bc17b92b5841a0942959c1f302b502160358084a56301bc17b820d04a54abe00f92ad806608da040c05101014aae04b81b8a553155433644138aaa19c2208c41301ba1042424c0df08291f463e88848a53f4a7c42552a7842e08643bb462b8c561e92952c199038920e64828838a5471e1c23c85d6a543498401a48439212210a94fc909106d4a762c685aa86d705441b548f191e21da294dc809113f23ec44f48b19162242440252998af21d4a94bc8b7118a214294ac89b2527242445852919136229e48488a6a51f202441dc8fb10754a3610e82f505454a2e0a885d8a5130bcc150528785e20a8a942c76b250718a43d2528189fe149a93fc60724fb162c2d4527b803600c42365279841e0b0c15052778bee17bc091527580d6040403f523b886e48ea939c09b0a9e10dc2865271822204f2937d26f1c92128c71d526fa4d6392c2538e38a4db04f4017823ca4d712e42508e3ea4d301c424787930919499e436926591ca1fc2931c0d501b600d2930c21104261dda2fdc7930bf601c42a7848ea4bf01c42a7848ca4bb1544286525b86ae04f292cc0710f4a1e343c78494a4af1d4c3ad82ef24ab15640715253822e168a928c76b0ee217f23d5c78d0f55493e035807e9177240445d524d822204fa925cae524930fbc5f4524795c60fbc5f352458c5a1eb2921c06b0202020a920c55f10ce48fe4808890a47b0bbc3a1523b8136153c28246018c021db42fd5235813610c491a52398a9201c4263842f091d48de0358549099e123a040c06b0206135404052358a3e151c2825233846a08bc01a523185ea0a92917c2150541232648288c8a45b13b431d522b8ada160407149079212241a914c7710eda1b5436782f904a1489e2ca85970069489619383fd07a5488e10a82f104b1) (ReplayFast.packedGroup 6 0x3d469254ab870a056aa54c5f308721252a53c1ef07ce06c2a52c6472469528e2ab8492a9430ba415e820f0541527e0189477244e04faa4ed49d1c0e09a48a0549d84fa098c13d8de2a9371f0c63154938f82524aa4cc759292f5254a4b87bd0f7e31aaa4bcd1d0f8a31baa4ac7c10f76524e3e18c6c8907120c01a503580da40d2a48c67f0d41523e02e9396a91b144c2888e68a9171e3c31187a4a06b01c4300436fa06640d435a900086cf0d9c3b0836ea913144c05454878c6613baa41c2af2905521602c8142a907029c3ed9310a9031b2c12c547f83c2043c0cd547d8e2249ca085c10b021e3962a3dc05d006951e610282b1262151de34694758f2a1ddaa39c0cf019a1d02a38c5430d6611f2a37c0e1019e094c00e8082a8db07b408c8162a8d7178ca34c5550925513e2a7944ea8cf1e441e087a89017029428e880b0391519630d862108d90c6e07e80ba86270c6c0668312a8c719f434e546191a6231aa2fc8c90d3951763c887a6a8b716643234147822606c20a0c14700360502a2cc7710d4d515e3308506a8ab164c2dd545385ea49e2a28c6292879513e21b848ea89b20ec983544b915a237a23ac689045a1aa2235c46b003e11d2a24c0ff0175511e218846ca88b1e94a21c76b0d515106420833ca87f197c339543d8b2616f2a1dc4ff27cd50e644e88c90d361d8c2d4463d8ca618f2a1bc5930b8150d63cb8602a8671e5c1ca54318afe19e2a17c7710d521a9c02e843308d950b62c885bca8570ca41ad542991b620aaa13c4630d59509694f9306a8471a14387542189fe1912a0fc45d0d4d50763448034a8372184449541982721702a0bc6890d0e00d29a1c5930c890c361869342a82b04c40e45413911e20cc15c541190962012a07c29b0e21503634286a8a817222c45a540986420f5aa03c20f054550162a5858501c5282e33f8704937726ec3df8a0aa807163431d480b9116202aa00c01b046d4ffe21784c90919235646a86bca0f3015c05c440987a21022810c5090a1a10c42974fd986ae016411e4fd59faa07848104fd59fb23f540f490789fb3079c0f181eb1fb140860f281e320414ff63ea8868a7f701942e988ed24ce054a9fcc1c3014d4fde345870e880f0b6420e87e710ae101a9fad3f51b5a039c75a53f581de03a469b46698cd24fce2cc8644a7e307b408c81b0a7df1a2c3a053ed8e921acc39453eb823e0cac0d853e983da056a9f3c5990cbe19129f2c42f0bee4e3a9f1c0ed0086145c05553e1836206d40908644a7bf0fc405b53dd89b2021a9c8c7510e864e443a053678d264d9a9edc6c10d8e1dda9ecc6310cd94f5e34a8776a7ab1d4418a53d38c5a0f329e8c37507024f3e21d84390eed4b1e04882df258d4f361fa813e904b024416f83d110494f2e96d846ca793152424753c785da0c429e2c58d0c694f0e9b282b4a783155424a53bf8a6e1f7a9dec02902b54eee03681f301c54ee644c8564a76f07d40ad53b58036493a9d9c019249d4ec634286a6a6eb07cc1769374a75f0fc420a53ad85de0c429d5c67d0d414ea617087e2a74f0f440f1819aa74b0bb40fb9354a4ab07dc92a53a38e861d049d0c68b0e294e7e213847aa73b1cc4071539b8b8a05729ccc05d08d94dae0f9806d26d54e5e96d8470a72b222c28c525585f649529c9c6850e294e4634586d4a71f155424652e981ea070c01f92e8a71b0c841e9538b8a2e02a29c4c103249d3c1e78386b71e194ba615792e8a70f00cc11e53858a9212329c1c0cd019610529c0c42f08d94dfe019846ea6fb498411d537b8ba6054a9bcc02f047d4dde1aa83c2a6eb0de42075373885e12529b8c3cf08314d4e2ab9341885e123a99dc42708f94cce2a48494a65715d43ad532785f6105a97bc0ff0a4a02ea974c0a70fb60a52926c111249a186c0ae52db886a10cc3bb52d983ca1f7a936c04d249d0e660e08398a4d70fdc473490990020572482c04f249d20063cb839287330434400439187221dbc1cc4903811a4d4a480c0e925d117ee2fd85fc90030b7c400429381220a4a079c0f3267523ee29b856491eb024c99348f38a8a4d02478c2e3266523b629e92da91d7016493648e9811a4caa473c05925ed239625d926a8337023c0cd40ab811a02aa14ac09105290676047819c8347023c0d1447d80d211f2053c08d014d13c604984f088f701a423d448180d2120223fc06908fd067e047819e8493019c124415380ca054a277c09309dd02a604680a8815b0234056429781220a5a279c09309e5068604781a0919701b496c48c591f623c2423c8fb108d22b647d88ca910f24144434807920a201a00ac8f5002921e647a88ac8fbf24043ef47c792021f1a42ec90110f1210642e884090672174419482390ba208a407c85d101d1fe642e87f8916f231445b48a3918a228a446c8c5111921de4628876901b231440648e191d6238246bc8eb11ad222e475888a90eb23ac43a48cd91d623323e5c9090f95236e48488da91a72424469485990b223a2461c8591185226642c889890cb216443248c19182239a45fc8e5117d22be47288ae9027239440947c992061f22430c90310c11da647987688f9723b43b440158f9600523e4c7c900291f1e3e38014a6df0f440f182df080d4a3604c928ca50f0264943528981324a2293cc09924f1141604d8504817f)) (q (ReplayFast.packedGroup 6 0x38f603580711c7a39342538e529c873f3c038806b2056390c3378e3d1ca6127485d8e329c873f3c81595cb2b9a390c24c806b217638d2721cfcf2056572cae6806b1c9534e672185151a71573603584a3093a42ec71755cba0563f3c038806b1c72572c25790bb1c5552f6a5e86baab9740ac03580711c7d40ae815849f096e12c403895cb0cde4842ae5c07100da40bc0b690c0a05740ac7e755b9897a47f285dc5b92b2140ae0118017205616e4ac7502b80e201b481584a5217356e4812502ba05640a40b690b8a05719bc815816d2175572670c849d1c19571e718849d1c9d571625b920eab5b56b425d84bd241d56b690584bf24193f3e7e780712b5a3ed4038806b2b87355425e8fbaab5b3f3c03580711aaa3ee47dd84bf0cde3eda7e7d5ad094a12ac2548fcb1f8e19bc7e755ad80d6357403595ad2b83129c6af55ad80d6356c33795ad1ab1082610582090f9556fe24e8e2eab7b1a0c35455bb8ee21dac2ff5585ab0a378a480c08f12011b5e41c83448da71b5c3b586d2a09b12a48e94e9b9d3641340e08eb29d37070c0de8e9aab7305b485b55b780e201b47f381671e954d1e9a384eeab6b10ac27755b387e24aaaad8c227260156be6c18d451a3e06fc6a14d83ab5e34940e08d82ab5f070c0de8d22ab27564c70755ad80e201ac6af84a31aa956ae038806d00d635fc2518d74ab5301c40358db5094636aaad3c4791c7d569633e869aa547162c9515593894a12c48e2414d80da01acac9414b829a052c96255a3a7fa02a286dd0db04e244e2ad0c78f2b39567e12d825f1c055106a209462a4bb0c7c113867d28c61e2492e559d80e201b42c885fea7df1b549f786d6ab2f565c036806b1b62566e6b281771b49565e036806b2b2e38540b88d6eab2f01b4035818902de35eaac9d58d2b26565cacccd4f02de3502acbc06d00d605ecacac1651add564e036958d00d635946a281691b49564601180172b1f04fc1fa8142ab1b56340c2816d02f23c6aac6d58d1e8a05cc789558d82ce05fc7f149e193c21efc4d1415384921fc40a9496992d20fd4491558b9af256260b28d58a15705b4855558780da01ac6be8db302ca3572ac2c25b1c0d560e1b290b49e4705b40bc8f22ab0312ac81d557f8d6e3522abec2671b7555ee6d082671b4555e6136827f21255366037806b29b155de0979307107e228ca6d55759f1a35341368f6eaae75344983557184ca097c879556f80e201bcab6c6830da955ae00b8025047a0fcc11d55698e161c34367556785520fbc151556583da558e2f5815caac3109c24d847aaabf16ec0a155498096552295dc05125755576931848eaab7155c2475559a142099484c533f85ee4cfaaabc0cf019a1d12a41c4310a09200e08681c103390016953825080070f4415780050336000c0079482800b200c96888290fb20a4c00280a6aaab18cc0d1548385aa520aaa9c1e1021e054aaa8c43f0eed553e16e8248aa9b07340a3554b89ee19a2aa4c0fb0105551e0e78146a06b18843389035245555162a98707087e141a45ac8e111692d2e46d8836947305741cd495d89ce1c0248dc91b025604bc543491b947204b45a5490d92ba2434097891a92bb04b4095895caa8701bc129802b01c522c645881c6aa831644a9fc7970eed4cce270933309c954f60268084aa771e443d25539889216c445088a5119a21043508765068154de22495358cfe1a6a3afc75f0ec25352a99c5990c8a513c3015531888e1bbc34d54538d0a4e4ca29870eaa5f13fc296552d8d061a9aa95c88d119d511e35486a700ba511aa94c7970bf1549e22984610069549611283030575548e02b80bea743026c04c93a0aa4337548a2849f228d547e1d5824722a1547633f869d28835104468551b81ce00e44815519813602643b58714aa2f04b4a6d5515844a1a8aa89c62529913a2604d80970c913a0ea898e890a223a0aa89c5130a2a40a2a88c78d0f4d543e21592c4aa1b034ca85c02b04a1542631194c8aa0f15cc33c5501813602649c98095005a0064a8047698ed2541645185a8aa07145c2d84f319e8a3cc40df8e64aa0314b4295857308e153fe31385baa9fb1a74a7dc8cd107953e618f812b067d53de18f833ea6bb1e4c9ae54f58c3650b2a79d17705663b6aa78c72b11821f9aa77cf3f037e39729d9c0c7276553b615882ad1dc953ae76182af21e9259e111822512cd53a604d809529cf15e429554e5844a538e33f869ca9c31bb434e54df8cfe0a3438154dd89da18d2a67c61f10a9258604d8097299d247648e812d0256258248ec90f025e2472788cf111cae06fc789436b8f160daaa6dc58b0c1616aaa6ccf411a8a09b47aa52918f160544305812d0bb24a442d554d78cfe0a342768704a9ab16aca69c33f29a3210445254cf8b26192a9dec0d12779531e466869a9d5f0894a314e979d2e531c7a381c11d5d412642688449d2f3a5c82454cd8136025c2cc864aa9971eec4e754c98f1e1ea274fc1c3037a3a7a799cef9037e42a274bcf3303863a5aa63c1bd037e399aa62c1c11d71530e970847aa9830bc410a8252a97f0baca5c54bd8eba1d8c2eb421b843608743bb54bb81220b543f354b9841a094aa5bd44907ee02e2a5ac53b085612049a384f28f8f019c10187c6a9671ae423f54b1812614f43ef54af84fe52748a854ad81d6) (q (ReplayFast.packedGroup 6 0x58a39dc73b01c21cf24cdc2eb04a525a616c80f90e9e48fa49dc057016d148e6ad81731e490c5e256851701da14d421383172482558218bc4ad0a2e010c076860b089a506c2af414f884e14d428b804327c6240c3eb814f10d611ea06dc087010a033c00f848c80c301b44f9806101b60c5c25484ab20790c5e036806b1af6129c6bf40db80c227cc06d8317095601b40bc8fee862f0c5c337806d00d601844f980db1aca35f4ae6893b0a46348249dc54100da01ac06480172b7252dc4cd8d730a1e14846b184271aee04340de863309de4b0c0ce452380da01ac030831713e619bc6be95cd1aca036c06b8023007e03a46bf849d1ae6148c15583f707de0fcc9fc890d03621f4c2d98d630ff6529440186331aed148e035806100da01bc6b4852304c2359a291ca0f2b8d0c5e036806b00c20c5cad58d78862f27cc030806d094a5602030c0db02ce018406d89f300d6059429143078b1a16a2030d5a9092e5724ae389f301b60494037806b2baa059caeb893b00c236846d786b729ea19bc4f785d32b0d01860b38497127618a4013801700c211bc341956f0d521e541a983c680c3125c0b3893b0d620494a7a849702ce24ec314812500de01ac0308da11b5e56e428f866f0af234946d69587062e14ec47681e91b4621c4183493b804e005c23889690d0655bc49d87a30c5d25a6037806b2bae25a435b8da092d32794097812d12d1575e0358db4abab059406d55a981b605944f984a52b51574e39786d2aba30afc18849298c8606ca493c3d924f1247e11b86ac8deb4c4441494ba862f036406b80c900d6008c18b83f7059a0fbc0d88d831252247c49385d30dea394aae7c49f2401572e2d18776ab93036c0b395c89d43070c0de8ea0ab93036c0b580db00d605946d855c781b604940a655b98192005c29294b6a17342e425884b7241956de1648a0e93e7036cadc81252b6e27ca4cdc0d70192008c00b81d1133602daadfc25f21f156e64f9817901b5283e00b802506a608da4f9c07100d6036c6d5806b00e201b44f6c1651ae926fe0e189be8f93024410387c8937f03a405449638eda16f24a6c6a7128b1dc42e045239b5201ac24e8db4860f023416b80eb0fd1036e29180db00e201ac18395c91c1d0c1e29189bf00e201ac18395c71aa924ee038806f0f261b52183c307137e036c291893a927f128cadf493b80da01ac49f893b1afd24fe035849d2b8e354a49dc5d301b201ac012893b06a625146af8d3f129a5644507893707e2186c70382a1127e0abc6fc494586a6005c01282cf046d24ee2e9864f00d6357c71a8dcd0d5e0d54ac889370c3624ec4b1822913d924ee49f95cb0c361ab449d84491289148e4f984b70a4626fc038806d2b72573c0b69010ab9f01c47dd95c786aa564431483ccab7301c486254658f26180a85dc2b3015542e6adc91f893e701c406d852300da42e2291c4ab093e036c291849f01b612ac0b690bc8a4701b481640db937e0c1c24b806d004e005cae380db08da16e44f984ab0a463ca24f9c06b092e009c00b846d0b7201b46a08d5f0ba6519431486fb13e5036e4df90bb01b55736036806b03be07a46b247cf913a16b206dc3072b8e1f3cae680db0956148e0b68f5481b707a4287854101b60364037806b00c235646a485231abe147c29285790d6e355c68f8d4511da10ac074886910d621ec3f184f105ca1bf43a08d60ab9b01ac0368d4109563ca23e7d5c700d612942518d5e8ac71f3c2b14523811a024c68f85231aad570eae18fb4a44b0a3491255cb80e201b43b8876b0c05571e4df90bb00e201ac03695c59aaa3c7c0b68f4aab4322944208344ab2f565c70784b52389565e254849b1c19551e25384b31c5526fe4df8306a06340c48fd84bf23f940c625a95c49c87127c25584a9240526fe3278672926f008c00b83f3126d0c1e7218307137e12a4255806d219e40ae0b6903c9f9f08a4726c3451c7b53ec3514a17895212ac2529218937f390c183807100da26fc818816d2185283e16488e6937f0c1c25f807100da2546862816d2065248e1fb8316860f390c038806b060e49bc71f807100d649bc727807100d649bc2508e4a860f390cacb8fcf1c8601c4036806b060e248c4a884a71aea05c46d5499b87de06c24a8c92300da01ac6bf81711b69252e71f849b1c69248e038806b1c76571c035849712a234ec013801708de393c1aa806b1b6201bc6ef80711c76035c35b894b07de0fdcaa38d99037e248cab7936d0f2a0f124a5c0d90192266c188894a933701bc03582671bbd25460648017296d0c1e721830700e201ac4a88985ab8e38ea4a8c07100d6254471584b31c7d2546035849b094e38d24a6c023002e04f2183cfcf060e0d540118017004a239c7ec83f708c60512183ce430af2036406483070632252e038806b12990c1e7e783550046005c4a582fd1f9e390c71e851f0a4a125c1aa8579060e2544ad083cc92a3035caa380db060e19b42db864a929b381c70084a71c05252e1f8813c926f0fdc09e493190ea1312183c0db01b201ac0138023002e0094238814507ee0a849d1939312620c1c6968dbb0562379a498c0d901ae1054035894d1262252c4a8893707fe1c6c714430781b2035c20a806b060e283c4cd8a1713820a341ff8dea860f01ac1838985139626fc146871b1bf5) (ReplayFast.packedGroup 6 0x1ec60808310883f0fc420f87b115561efc53347b187de5a641f783f1083e223c56f8b0b09ce296c65887bf14c619fc114844b2d0e531428388c70066007c21888db047e44743d887009963296cb318ab1154a5a1c114844b0a0e5314019801f087a10c4467823f2c86445c88e88a3152e162c2e585a894b72a043df8a5a961728b43df8a2295bf0fc4b14488f94861efc519441f87de5a641f7841f16e204c40dd84e719622b7c0528b0b0f7e223c62b4b0b9a12223e225888e95bf2c2c3df8ade99630fbcb4e8cb11ec232e2781c43d2aa12dc65b887bf1665107e1f79699083d32aeade86d30eb2561c95a4af9844256f220fc3ef1e062be43df841f09ce5a6c09881bb1f4e0294b3b888f088a316c6558c1a9f4f1efc6138f61845259bc1f796870a0e00cc00f843d028a08fc3238f6907b61ed47af4af9883e139c1f78f032d3604c40dd966f15f20294b3b888f1a1e11146488cab8afe584a57cd663197e32d411496870a0e00cc00f843d0862590c0a2823f19563d847b18f690892172c63a862d1ecd107e1f78f0309ce5a6cb4e81310376107c3df8adb089659bc1f796870a0e007c21e8431028a191c7d783db0f6a3e6a20fd66f07de5a7409881bb2cc62c44582844b15ca5a1c283801f087a10c40a286472c863e9c7d7819307b62be42e58f9b083e5812447c1310a362224447889f101e16bca0a85890326191ab4ecaed0f7e2b4ab4dc7c30f764bd461580a518ba59de114844b2ced4bd63dd92f49e070fbc7819699923e141cb4bc5470aa61d4a48fc033003e247ab43c0e1019e5a1a781c3ef0376598c273964f2d2a19fcb4b844b2d32029428d8889110a22b446d869b0e021c5c3a985472b8e15fc283846b087e3bfc781962f0d661ec45b65699957e1efc5595697968a1efc5935695965e1efc5b45693814a146ab48c10506215a3e38b968d8afe1d4ab45c229014a0ae21a1c84106855a262a980e2abf757ec15156878622589248fc43f0862247ab42c061122d5a0e02a80b8ad0359ccb14c7c32c5159f646788d11082228cb3e8342ac5b58b4532567f8e462cc2b3ec7670b5d59ee07f80b8acf3228c2d85677a98a54ac28d5675887e1a52b39cab10f7e29a2b38cc290f7e32fab12c5472c4959be2d081af0c8d59b61139462acd7151c2835669889649f2b33c7930d9d59961989476acc710dc2a78506acc3136c02884e2acbf154c3a2565d85f61d5ab2dc7930db118d63298634acb314342a3852eabf3026c01a813d2bf1595e06f8416a8331194a0c5655aca61efc3dd8c50aca7314c3e18cfea52f4a5c1eb55ffa5fe1efcaff52ff98761f0c66c52f1a5e21efc97f564fac9e59463e19558ac9f2dd43df8b36ac9b07bc20a564b8062007c0a15649803e08f2b23c125067d15de2bb80e2ac8b166c01a56438c4659063c785f8ac7f228c467563d887e10c4353563b843a083c354563988b654b2b1bc1ed023206cab1ac8f92c6720e444e833f0ece16aab18c6832c5f1e34367562d848e0db2b15d2530eed285e2ce877691cb285c47252958b1a500c94a85a8ac531eec53556278b3a055ca1a56258aa61d5aafdc2e92bf5588e3df87c318215886a04929f260130deb108c3b0f7a30dab10c7bf0f8a335ab0fcc2d2c3b1efc661561b88f21aeab0cc7c519d5237e46288df0e09585e1ff8c00ac2b112493f56138c5a19c2b08c39f29ed51361ce944cac1f582cb06c7bd0f8a2ce2b05cb730f7e2cd2b04c5790ce9581e17a8756ac0b04c42d89603a5360712b00d5a10b6157fe3dd8c38abfb1eec62e55fb85ea1d52aeac21505e20aa2abcc113028955663dd8b3880070b6400154af80e652ba963c1e3258d20960f18824a9db55e4aac54eba9da53aaa8fc6e72a3d56a629b865aa7f707a49fd440985be10229f6c54327d94ba616a92e8a51b1dcc94655718ab656a285dc041217540c613495708f93019c3e4493f895624fa721ce43206155560f29554a967150ca59538b81da4e2a948c58b252118f62c7863c85270b7c14948fb81ee23ea47ac53b11e923ce0f588f291db01a44764217842e575286dc53321b555960f88928937f00fc4df533f83e64cfaa56c1192ac903c607894aca9030be4a40532783ee4c9aa5bc0ff296d4fa608c93e891d3039c474492785e6249a917c2f1245d57e621885c0abef023c0489408abeb033406782a30066141aaf9c5592be30bd407155ef8aaa178c9ff55ed8f7a1f144e655eb84520ae20d4c1a9294957a61068250abcf04bca6d54e1844e5382af2c6290f51578e30e85baabc31db43d24eaf8dc23abaaefc2eb04ad577637082252bb70a14a3195d99192207aaebc02f003608f2946c3eb07de4a32aeac37304a957361068254ab931dd41cb55c781fe02f239fc55305ea1c2c39f554f840e553aadfc059028956e68ec91e10dfe461aa62c44b29213a8675094c520a556b63c3877f0f0a345a0c1c1831a8156ae3cb8795092156a625290b8ab0f1e5434186cea4df1bdc3728c96942f285c93748e5942e392c4728e4e942f285cad655818f2e17dc1cb556f8df21bdc64752a98bde4aa2ab0c20f047552962c98646a83707c40a353f98eee4b6c961c68f00694a1e2179384a1b710a428884ee941f085494349f3a1b60994adf49ef809212bc34c844e93cb1a4427e870e8e7b1b4c367838f0f26)))) (q (q (ReplayFast.packedGroup 6 0x487abe7c33500695f368d38e2704ca4582be5c2f904a55f268c791f107a24202be3cbe7080a2e6a7b0cb970e462e52599cf6116655f16604872318095e4e138825b1ba95e46bc99790af8738648cd826522a15f063cb859d066a1ddabdfcc630dd2308abded0ad1c3205b480b57bba44e00d409a85bcaf73308c615844518755cf63ba839287675ee41d9973d16e95ee663783b716710ece1d996ce96ff0ffc2008b7eaf6f31bc611861118755ed67058f8f02f2428abd9d135206237f2bd8c7990eed5ebe02d846d02860ca496d5739876a5ce2bd6c3b907522e6abd5cbd9080a2e32bd4c40107fe2e1aa1ac15928695276a4e828104fa09ac6e957a7822a045c3bb57a5866a0e4a937d79b226a09b46fe4c95a4de32543738c9caf472f441fe8c0eaf431684323579f8cce05643014b6f879a2dbabcec77d19cd5e6e133827f1ba95e5e589840516395ceeb9d96d5876e5b52661ccc30c265e5a661ccc30c1a31f2bccd79b0c265e62bcdcc2d0c1a3052bc8d79118715e4e30a9792af33182c60b57978c16320abcac55509c55e4e3078c2caf17184c6104c81af16184c3058c8089eb13d429557918c16311abc7c5790cf113d681084f510352b9e30a861715cd5e363c986d0af1733043068c7aaf13522ca4b53b79c7a0cf22fcc5ff276e17e2bc3cc1702a22e22a98c67f2a615e162b8866ca8af515c32557838f7e2dd2bc0c0cd0196105abbfc42f09215df62bf84e293bb01844ee528b8ca64a2abbdc8f90f415de62bf86212e655dde2c6858b18794a2e2c7928aaea3112cba85775889659c2bb9c6212a0d5dc61e187a6aa7304bca9c54d1a9a20c1abb7cc9f0f7e307abb6cae30f7e2c42bb5cca12ed31efc6105725ae4a0c1abb3c3c32a115d963c88cb0aec718b4a185761ae1a0aeabafc87b11255d7667a975b8f1a32c2bacc62d2a0d5d5e067866c99fb1efc3e28cfcaeab314cba9c7bd189d5d462248c72ae9f11243799514998b30bc3e28cc4ae9b16342c78cc0a45b01844d1457b8ae6138a2b4c57b0ad2038a45ac8b524595c9eb93833cae971c0445a8638ae931e4c3bb92c38d1a4b0aba3d6b100695d1622a85c0ae8701742379741806608ea9fcc79327f15cfe3b38636ae7b0ebc6375713915a20ec1a2833d024a1d94b8985c0ae775b34b9cc3b9166d5cde02e823aae6b105c17d82f70da55cce24384daae63166ca3b572fa5da157ab96c85d0fa51bd616a86f4a9ab1634a6a572b863e0e8c88e5729ac7e5312a6ac12f0c265352b93d4fb29215c96b1f9490ae47502c28c511989da4462b90c0c5117e195ab4dc12f2d355c7e30f942ca6f301649bc571d844e2afab8dc44919495c66114830305695c5e3c8971587821e9ab89c4430d415c4633f8702a6cb08a415c936506895c3e15c970d90662342b85d64711dd5c26114951cabbb091caee5707848e1af22bbc01d005e050a2b3c5670aed5c1636f9462ae0713b428c57018452598ab7fc61f26d95bf61128ad8adf71d6c9ab84deadf34f3c24a56f7ac7e1a8ab7ac05302855bce0979600ade30be400256ef825e534ab76c6a700ba08dab75c59b24655ba608e815e8a13154428456e78b361ddab51c31f04465a8ab72d5270d4d31fe3c18c7ea23b04bc88e56e38aa2141ab70c44524fd5b7e3419666adbb121c27156db8d061aaab33c4872ccd5b6644588a0a52b13b494a56d7803a00cc23654758d0651d2b6ac3ad07762c4ab69c48d0da55b361db83b12d995b463bd87810efa2f2a5b7c15d07212d0e5b78b4309da2d82b67c3bb16710cde19b833900695b361d08b9aacb359642964441888200d2b65c4632d9310c428356478b121d9cb2385c0ad8f1db42d987a4ad8b088c19e555d8d121a0caae56c38daa1b44b60c557091918d62c78634ad7f10c428556418b225902b5ec053016d5aee2a3963d0a0d5ae6a7d9462ad6f02940fd8eb2ac83187cb2056b58e6e1b4cb21c2eb0ea9009e0139642ad6700c400f813cad631e543478776acdf12e425984a723f1590eb4e8674abf304940e4441f80b611ba0d4cc2b014a2b92013c41f0352164cb379609004d0c963c98776802b0c9400a532fac865242013d32f0a0e00cc013801f2bf15abe2c9805d00b21702b56d5d905055aae3b786d4ad530cc41f556a78f862d4aa82d5352a0a233a66ec58b19b95a9609785aaad470e8419e56a19a1e1efc62d569d8a8e5a72a1cc44b28715a7e3e18c2aad3b15e42845697819e0384188441fac12107cb4b8508acbf4c64b2f569b8c2654e2a69d4d30b6159fe0979679acf2233ab3bc6e1048e4382b0dc6810e46586aa0ec6af0d52119ca0e5663863e0cf2b21d4fb06894c6698c875aa6434c843ad5613866258163ca8396aaa31664a94441fac12107a88ed4d32bcd445e45287f903213e9e2bc8670831b22943fc818c9ec359fc59c4ecb8aea1d4a65cc51b2a561a82658c62d0f492c2eb438506883f0fc420f8b0b15221efc52e4b0b87de5a6420f8b0b197232c2762c39d0f4d342602a80be99731efc1f883ef15aa5a1c6128c310a0e02941148033003e10f405f823f0c8e3b2c1ed87b51d8532c620f83ef15be2c2c1f88ca519b22bcc66680a50452333465296632d0e141c019801f087a10c405f823f2c863b147658ec71986111c2e58c7d0c5a3b22585cb550f7e2ca256fc79b2bfd) (ReplayFast.packedGroup 6 0x1ddab73c58d0b5d5b2e0fb84148cd31914325866903e2038ab4cc7950da908461fb8210ad0f016c0a155ad866a4aaaa68d7f518dd4fe68a1825f1c154f0e34486a8a5e71e5cb7352adab5a5e723b4d1291c9e097c8b9421187ea084214ecc210c0e311a108d73907ea0a74a96876908b256f402e868304221814a00823726365bb4012802b041a5fccb6593f92d861db43ca85bd078a073ca9e815f0c9619e433985710cda4b0493797bc8ed30a74a9695bd04220fd43b449dd865251da3b4c6052f1e4ab214ec3f50ed25a6497982110c0a5a64b4389dd07e20a74a6893c2ad330844302978f2d0e0fc4b4c981327855a66b4383f130265342b43c21122ff1eec3e1861718450a76342917f12c250f4a2a805b039e1164a5286790cc60a72877c73330461d5a14ed7bb280a0a743998710856b0a3415a4ee98cbe516a108c76907e20844877952d2b7a110c1108ee90af2118c295968720420fd433a864303aa0494b2796012bfd3ba61fa82112b7a54b402e868307e243bcb4c92ad280208dcb768459004a00ac10693f92d861db43ca83c51dd2192c0e7946d010a5656ac68da52b2a353a774c2110d0654b4ade92ad08b2017411b820d28025bb4012802b27f25b0c3ca83c507e243bcb4c82211dd215c404096d30ea25e2c9e192f12caa1f0c615926f09da4762bc5c55b08861eec97896552c9e1efcbc58c29272a20f29fcc59127f13ba6ade952d00ba1a0c3a987352f4108461fa83f104225ecc77493c398de2c445ba8c112fc60c0c11193c32fd13ba63e197bf1dd15ece1fa821107e21eeca68d7b325e2593c3df8c6117ce1a0439194bd851a5fa45a5cb4b0e050846a68821107ea0f349d88469297a02146508d1700fa1ba470c54bd842252f4bedc7c32f7d52f610883f507e252f2a68c21107ea0fc43b498130af214bc295844309fe534466c8b1116ea304467f82232fb55e861fa86a90eb608dc96086790cea5f7c33654d18f8630ecbd094d118a5603e23c8ceca97b1f0c774cc632f421df447fc84111fe1e82108c7691dd20844979c57908c614ba108cee922fe0fd41f887bb281a08443df8c210dd23182108c5932d5e08dc93087790d0a4c6c388871704220884b2787bf184231845f392f326021ed4202883d106e2e6c46b88a72a7e311c23c94bca5e74c0441b884b120e4bcc9c6819305125294388864f0e2e1ee28bfc3f507e21a148bf86a89dd31a143b48ee90d5a603cc15c5790a5d603e110980f0f761efc61c8c21088a30a2c07c3f52c9e5bccaff4ee988860fd4b2795ff0f761efc5718ee92de5601e22c85950b814e562769394afe71cbc38856cbad0e5b2ab12d6970eb145fec0394a12c49285e3c98a16a1df1a14ade872f2fe61c44917978c9dd3088c59b4edba9d645dc76d82b321cd3b8604d980e9d933b248bf8ee9056243fa764cec9055a0acc7704ec99d920abc8774ac188020ffc5605829af9e54fac13c0c701a60c42bf5c68708ae1a9abc6c6d32f1a497abd0cb3915ca088cbf541a7834e5e82c12c2e9054954fe2cc953eada75e34b69491f923e141ac11c2e905de1c42c09c3f130265032c10c2e90541607e0288084b03b07b40ae57d78d0a5f5ac0dd1931dde0acc88257d78d526044beb581986060a1a960c0dd25814ab602e92ad08d9605e9c193c6b02b555c9d6538b80864e2ac02c20f054d5896bf9962530095b3e3dd96ceaddb1dcc10896ecac4b1cc4b1294228a47148c0bf81691af5604e34294472fe550060179400b0230174353580f886200d2c06c4312c4a1412b67c3b72d9d602e285868708621ab2a6ac32129a9600ec0198099ea2356c0b68f24b00f1a1438887150e62601648f8504b00760046bd81791fd560060b281671b615ffe23686870d515f4e07e97d2affb1bfc14a57dba9a24c02bdcc43d0a095ede2e094f50eda1dd42cb9227041a25361cb839303e605723b4c1d30ed25f6c4a6578b867a4c0418f8b86add75fc4bee96ea8ed30fc41fa97db07ee1da430286792ffa0154356801d0d0a0a9c2bc978b2f6e1f0cbdc578b8ed21eec3df978b18715d5e3b8864aa233032cbab476987ee5f6ca9697ff0d5a19ec34386890d0a0a9c0e898012232600c3dd87bf185231446108b3717ce318461c844506421e0c2c68768b00715e4293881b0ce94466c0186751036149c88c58038af25a7488cd1192f732c445ba8cd9194232fcbf18223088a43a288cd2f12caa593c3e18ae518565ee41119118b0031dc4323864b0cc2197c28385790c5e19e2bffc3f72fb6015411b86890d4d5ff62bc9448aff70bdc12957f985f61d12bfbc555091d40ae867902b1c9d5f8ebf18b10afeb30441fe8bd2afe71a14a118715041e5f62bf8c3292a7d24264848390afdf16840d394570c8a191c28381a724c53376ba68cdd198d5fb60d28646af8f1e54be78776af535ea4be34b7987fe2de2bf5cb3926022fa2bc9cbe9051a31a2818d7931b7a40c486b57e984464c02bf3c3972fcb04743bb57e39a360a3460857db87ee4bdcbed80fd26320c42bf0c4a3097a383abefc5dd0bca4982beec797142d5f6e1fb92f70eb55f6638a873305415f5e342871526361aa2beac32d065e00d2be7c3332f9d5f4eaab8756a5ef015c97b57d18bda17843bb573987661eecb9c57b38f7e2b8abc9d7932f65487e91091f10f6e)) (q (ReplayFast.packedGroup 6 0x644406980190056094c6ec8261048e370c4bd83c1047964563708a00b22700b400c89e308e613b44b089fa964300b400c857f29d2138c59084deb2231e9c06a80d3005654643c8874504b227c672086b51bb1275e50489f113fe1bcc37689d72efa281a4f8c9ff01a60344014801900561bcc12989d71bb24c34135826102ba27c47078dc31aea05443d1823d2e2a25f2c87c0d501a64db43a2590da72602646f7809b1c6e390437f8a112c622812c85c57508b614bc3578a8b265564262318945284d641e32598b90c894e4e04c809b272564163e08c44b2070aecb8686a0b2031884c7fc65f0ce163f63dd8c48b1f74cf4368552b844e2a929c3c05d270e11c228ec51d2a561a8a46cc76506791f463e888d890bf219c42f50798a4a41e2c7cca8f025e2902c7bc7bf19d963d639b86d0b1e71cdc3aa58f18f2a0e6aba5c4ed2e950f5e190828d07ad0a6e14d829f04755c1e3c49706b1df623caef8754b1db10f431f850cb1d75e9c01a57e787260e5c0f997e72a820572a0dc64b283619129bfc01d26fd604e02980beab0b08c4ade5141b02600d281fc5992f712f8e123832706d12dae5b595851b992dae5b5826504be44025b5d0e104e24502590c4730c4e11ba577c1e103ca40fa55cc30915dd02ee55c8b21051a2daa025c04b0175209602a944883fb0f4429f86ff104a07f45f158e98b2250b42dd805b24e16386a7a861b2fe7016c2dd43d3880a0c9c1e954dd8b1e5372809c5592025411e34597f29a17638468581c1208d639e08981170c8d578e2c895e2b1cb15e429358e38e5e4fdac70c1c31a15637e0e181bd1d2163768dd86b722855cf63b6973cb0af318c5f084051729485e0ee80f70fd1482617a82a8a2db1e241239856a2d7152424950f3a2da43cc8b5919b04b64542879d0f304e6098489a50f3a1e6099c86b516da2da09f413b826b21a945b68b5825d04de4502818d49d206145ae88090e104c644228b3c4470d35412e758916b240e1ae490b4eb19d62459c359916c9d631adc35a92089d333a640e081bd1d613a6674c81c320953ab67568e6a9d2b3a5472f58db803e020ac6cce711e7606fc7a84f2f9e6a06fc7a44ead9e9606fc79b4e959e5e06fc7a04d0b9d5a06f474a45a78936169c5374d019a02342a5b3c223044a2d9a680c6e70de21bdc6804d0bb1b2342c3728d02b1b31b843768d12b1af1bcc685550baa16038ac6ac2651db1404e17d874091d70d5c4754e03a026380c0b8816f1c29380e8098d6f031235ea6b6cd6d030e05b48054d6d9c0635b2c31d8d5030e618a701c1711c0563566e481711acd404e0c3818502da404ac69d401027937d66fa8def094e37e2c68c25704a60dfc95358cf805a11bac66c21b0541632e0f783e727c163267e384a51f75631e2a89482b18b05c46a058c3a9ea19bc0fa85bd0b2e0572c60c16d1e5162fe2378031027962f62639286ad93151cb644f1f82da3c7ac59c01b316562ee19383d4b17307c40d858b783ea0582accc17b2b315eee78c97bb1a995666ac69598b16b32a40a88baab16700c423758b182ca05bc732436386c6451c1b291ba86c70d8c1b09156b15f0144040808309ae19e2c56c517137e27bc432c8650fb94f7608193dcb157013c353823cb15308541788250b14f0444984815ab14b57a4c51c04f31430334927589fb0e6095c08e80dd02b5627612b80dd02c1607608c981cb13701340a1589982c2057c065801b0105625e2a784370929625621896e28e5b1514396589389fe192ac48c11102bd623e17c8256b11b14cc2b0588b849a08da3e7c8a908861f3ac44c12d0b61621e34684890da962163b886470c9610fcb715117a22e16c2c41c68b0da1620691385ba8cab1954062587f8e621c42c3ec59d0bfd61ee02e8ee0b0f31ae435a91d2a62310ac29d8069012607843f487e111064bac3ea84ef26220664056535181f24d42c3bc1cd03650a96385987505ea1c2c15f82a4b0eb0fb40135873a54e0952c38c217092a5be4019837f04a961be29d842b08f561b608681d9033961ae15282a1043a1c3aab2c1192ac94dee0f4937ab0d303fc2a385210172007c2824f1982f205b478c58678d0a1c42c32c89d10e5618e0b68ff6a81f1a2ca0750aba51e071280ad0152156385ac30c70b0a0d617e2c585d6b0bb1b74a31585b82ce05946da585986421f2a35fd4610d7d3f7e037806d00d635a48028fdf04f205e47f883571e2d615e19383fd06d161564a286acb0a71174a96569dad3a4082c28c2f5309f086cab3584d8d965f2a204c1e3081142ee07590baa93f00cca4f414f80ca053a0a5c0650295101e0ee8406b097013c950584980b649ec09f529b83f64a6a71dc47900fa38eac23c12b260d61160268082b087232435158418cde1e92c1fc087300560f60989306b077016c2365839a54a4a3c983529b8b1a04b42d5929b25494c8699087529f2f148c7cb8e1502ce404ac1bc05700b6075236cc711245e1b62296c095013614b2c1ac0970136192a4c2ce43130960ce0ab85ff2fee17f2c18c157072d60be17d8754b05b14f431995b4b0275f3cbee437b86f61ddabffc76d0ede048a05dc0fb01755fd634384590d4d0a7614e8c38af7f03ac00157bdaffe1ababddc17902ca35b2bd9c7bf13915e763dd979caf431dcc3b58394af3b1f0c4e7578b8d92) (q (ReplayFast.packedGroup 6 0x192a04fd3b31006027c06980d1047e21f45048a0d132e10544de83ff0f22034c00c802b2e2a094c11e88819bae09846df487d847e027c49086b70dc2034c068802b1406265420a89b707fe094c6eb423f813e2484069801900560fb41f7823f10fa1adc370894712ce094c6db487d803200ac1f683ef047e034c06389ff12d6252411482530622219eabe8db69007027c49081e50d6e1bae50687bf13790796069802b04b203540688099012e37446c381e50e8a15ec3b984171bae0fac269c3d1131225d420089a083cb034c01582590136376c04c84d31bca1acc3898a0481431dac3b780d3005609640688099012e105c1f580a10af607944bf457b8136026438a41e5940a284c4cc86b7080a375a050d3bd01a600ac12c80d501321bf43a280a103ca134c35b897d141a10144cb44d39ba21bfc6f241e59bd61bfc71440a181a600ac12c809b1c3e35dc6ed8eb106ca25f204fc0d301a2027c0508795082d028605084d3013e25ec0f244d381aa034c9f740a18dd6134c0508149013e248406980d1018e0064015857b0ee2180c20b88032e2a1e9c11e841512f60fbc18888670ba627e43df89ae90cf372c6f0825b1c09200e345809b13f628444fa85d31c8a13b4a7489e28af71b5404f897b0af51bae04f809b012e192c3b687710daa25ec0f2857b96421e9c50086f313bd07963d38e368143027c3588921013602540168019012e02840f28d211aee134c31889610c961db43b886cf0af635cc238847316425404809457b885614ec24e8515268e11f2269c1e512420354068802d003219b432e87930c9a134c310866f08e224fc4ef44d3940215ec269464d8b22186c2ff41e5813e248406980d1012a00b400c809703ca17142f885e7299a1974500857b09a616942dd942d08de4c7424b864d1a7636c46cc81bf275e24aa326c09b0c3222ac433986f1c2206246d6457ba9d22854375857b13bd134e4f38a01124200b400c847313c6138422589df094e38c20f2c0d501a2026c014809702c619b41c497572d31028604f809b0132025c0508d891be235ac6fb863309a50286050809f01a200a40f2815b01360de41c48e1104d6376a0f2c09f03ca134e068802902b6026c04b879506f20e24b4c87710c9a1e9c4fd41e58d6224840688029012e079443787cd09a6056a0f2c42b0a761ac4068802903c9134e1ae83892a9e361c3198de083cb4e6c24040a18d62248404d8095005a006404b8d631a4235f46bb86330a82079421580a109de21f443f886b25a2120423e88030b96125c24e8d411af635cc0a5c5b908e102866be809b1aee025c6b1863301423a244fd40a18f1a026c6bb80951a4200b400c850f0a2a35cc237862b08e5027e358892100d2026c04a808b005a006404c8097322225cc9de89d102963f540508d631a4235ac6be8d770c660b7c2a0842b11d635e404f88f509e613bc6c086fd0a1e1454c878d7309a611ba04fc2df0c660f44440887f110620a496887e92aaa067c04f800f052523ae03480ed25bd14a6435847c829725cc9de89d10cba258447585290132026c6f880951a561e3401680192eb61e94238866f029637b2294c65d12c21e3404d8095005a006404b83d11a463654bad87a508e219bc6c8814b8a5224fc0a548ed90e2485a475c65d12c21e3404d802d0032026404b975b0f4a11c4325866f0eea24fc1f5898c8cbb0354068948b0cd902863c689732a224ef44e886b1012a00a404c8097014234f46cd8df707a20b7c32e886925d61ff4a3c947f1b9606ec0e0925b1ab9197604d8e45085614ec016801908fa125c24e88eb1c6502863c686b1013600b400c8099012e15042e980a11b2a37c41e882df0cba120423f8427092e38b4475d28308e1197604b809b1b2a02646f880951a6e21a497587fd28f251fc6e281bb11d64da2050c6b1012a025c47688690ffa19740508d2307a2043caaa465d91da21b445f92650ba615040f38099012e362408786332aa64d34202865c81431ac4476886b0a82079c03480d501a6022c04b82df01421f8c07580ed1b16365ca8693910da52746358809b012a022c04c80971a62387c6c78deb13a235c40508e2493a3026c70f80951a621e3401680192eb64a0c3d284710cde24fc70d8529029714544e840a183c2043c215853b0ba618cc9fd88ed296a21a43fe887b2aaa0674277828f05220284051814a92e71e343d3809701325aa41e0991312e636e44ca86f32eb626326dcc019005608f404c809707fe26dc6dc895892e70064015823d0132025c50189a112e636e61138db8b2270064015823d1b7e034c0638029003209841398dd71bfe0df41888d711b4e05941fb813d1aa136e66c283d11b71000e0f181bf000538de71b8a00b223280471b86f31642277a9a6c099012e36246b58df7266f23b49a6955481e3025499b80f11a594cde07580e91b4538de3768a149a6b34ac6dc82b31bcd275e1e88e1c92f7034c0688377082d24864bd89212742284404c8def013638dc37f8e411402035406993a329d22c844f1991313be111c71549218f1a1e9c04b8d93012a34d400c802b13ae0f0411e8dc3266e36ac1fb81bf121e089c4905337b04e09cc70049d781a600ac1288dd9012e364c04c8def01a200a400c82611b8608ec1f7815b081e35d470e83d1266d25ee4eb99150dc2) (ReplayFast.packedGroup 6 0x25bc3989319136626544de84a51b6a076c07b853505fa264c6f188f11b3a07c431480e3061a03f44cbc99700b605946af48f185c601a404788f10fc611e42e885d5102e09241018209103a0a1a4dec96f0ea61d6c397897312a226644d989951c9643344de925703ea27560b6903a937b1d6c3a9872f12e625444cc89bd0f4626cc866830f01fa18a44cb805b02f23f1a4e8c97d223126f6866818523b926ce3a9872f12e625444c6893f135e480424f8e4a935f129424c8e3493332394080808300a22664253849d094647fa4ccc9992402126c90c4999893212849014973a8d651a42fa87a492a325cc4b787530e624c643ad898d11ca38fc85c8995218a25441868999030a474a4ccc629132a038c07e87a3132e006c02d931f1f76616c8194997932e50344cc846d06a608dcbeb97df09fe44624ccd2db06924aba4cbc46b08e210c42954995803200b49c9862908e125464b9898d1c7e07d44a8499392ea16ccc68498d92fe1d6a4b9c75b12fe25ca4c4c10101112606257920a92ff040404349738ea61cc43ad800311ca25cc71c8dab095e38ac4be948b0c5219b40fa8d7525820fdc1f98165028235524bec7530e621d6c4b786290cc60c3492b80fd12fa13fcaa2897a92fb14ac235940d28a60fb4beb497ba88e11aa4b9c4bd12e643024bad4bf281a25d412c8979803a00cc23849758f221e9c1298217003a4e5a4b9c629291612f485c8185239e1e8c4b9971502f205b47da902f00b604440a14973b16e05b4817496f93c201841ce814d8f5a18a4ac8814c92d71644192496786221d524acc58b0c1216aa4aac58d025a16aa4a4cea131b1251e313943080075e74001493588ba5164a7f492588c614b248cc45d2bc5245631385bc9223258401480192b1d243e136827f1edd0a2e06980c70515242e3c68ec491d70ac41578f5a8007000c06a802d10fa522c246975b0929134e2bf932085170fcc188423f8ede1dcc36741e5a14605b48074021895642e2001c00310fa09e413f80210f22034c0638019013200ac04b87a7078208fc1458311046e079482c90e506ee0f4487a428b8f221e9c1e0827f04da02540148019012e0fdc09e828b059223ac269890f03f63d0c75581c12089134e13f84d3003200a409e81fb02563d0a475c019005204f404a809712b224540958e951e860df478c428b803200a409e8279012a025c1458959122a04ac375d4ef1e590a2e00c8029027a09e404a80970516243c0fd865d9d4e41040e08f3e851709e414584d380fa32c448c428b803200a409e81fb02563cfa11fc27904fe00a400c823f07de0fdc4c48955027a24440fd812b1e860b2479f423f84f209fc03180d3018e026c04a808b003202640158097062208dc0f2905921f23afc87290fb04a60df41bb853b0856039c01c93a11fe65aa487a899903c2043c49a82df05164b120f2c0d3018e0064015823e8043008406880d5018e034ca858019005607941f683ef047f0c4411b819683cb008404d802b012e079432e823f0dd648a4325423f8cba026c04b86b10dd21b94325865d047e035406987710af61d1465887a513b619bc3a941e58136025c324802101a2035406380d32a1609b40f284170136026404b84d320be44c48978633132626cc1fe897889a7008406880d5018e034ca85826d03ca4ef404b84171faa018c04d80950116134c83390651d223f4c831853d0956039c2e982df25c261ba269d3bd01a6034420b826d00420354063950b0136134c8ac8fff22ae18cc2e984ab13aa4c344f541e581a6034420b8099012e44cc8af84d320d1065e136827f04f243520cac53b2a1d02861f78310813f06540cb92c48007027c050800310fa00a400c879127665c54a2e87a503ca025401480190056025c0ea83f711ce050c2dc86ae91571adc72041e5827a22ac492896b137a04ac0f248ab803200a409e802b01a6094c4558cb111d522ae04a80971b0655fc14840f183823aa2001c09f01421a0cb4c800301a6031c188809f01421a0cb4c800301470b24ade4003a7661e5406980d1012a00a404c80972a5a56f405183f307de10541fb887d0f4e496c1b980f128ea5b1c00140a3a726006404c802b046e5c5c1f68a11133a253c1468de706062722001c91d1aa2353468f8d4b1a8a000c6a140a1813e028406a80d301a20084063950b2ada1e3443e40a181460284c1341e583f63512050c09f07e64ecc9c980d501a622acbb880a10e8a0794c8648ab878a0fbc06980d1081e00ac12c8981139225bc4ce8a09073e0ff4c6e42919d363ab2051c0a301a6034420b428f9a6a0a3c69382ad1a590a3e15782b11b75028e04f9393013602540458099012e4ecc4a4890b130228444e4897311564ef44ce896707fa363c6f58d311c3e37fc6b8828f051a0a44075853b085607840879311018a4b1427692d101460672455d39301a6251c455497383ca28224a4c09f276625cc4a481e5137925ce04f93b32726035406989490e8a07943aa897283cb034c04f939301aa1d14015825903ca27c24b9c0d301aa1d145038a0d12fa281438d84011c512526069894892cf026404b8def13ae364a0f2c6b703c92526341878d0daa251eaf495bc924319bc3ad48eb924a1ba448c48ab8da6026404b83eb251a5aaa43ed7b3143d200e72e86991cd108fe04d80970eda))))) (q (q (q (ReplayFast.packedGroup 6 0x20d672c81190c8656ccab2430b8a6a01a4251827d04ce09cc7328e5f1cba4b4c72d8e6703ba0c2ca38800d12d10c2e41a8cc304e6397413e8e651cb6099c72f92d31cce07743a680f905b60c2c155853500d221bc43588c10fc64fb404886fd141e3982661c27d04ce09cc7328e5f1cba4b4c72d841d1ccd20d6251874d01f214d49dc883498ff39d413093571cb931d635c84270a86120260cd553264651fa603cd0b1e612f2eb0b8c5a978b615c60383fd17952e065e28c5d07fa300a567cacf172610145ef4acf88020ffc5c04ac3b0ae10041ff8b828bd317a42ef877695832b045618ac9080a2b92560cac1158e0ff45674bfb97f636c485481731fd52feeacd817503163f8a5f6d7a929a12fae0ba8181030e3c4a5dbc0cb249d2ea661c8a6902622cda5d1d7cf28652e860ac8b798f2e17f2510cb79145204bc5104b79825604b455a4b6ba91a3eaa590cb211f7a14547374b218a2e14447364a839506439416c90e695070b5416f90f49477155cc2686cb0066125250ac53509421592509c01f091d283602e84729413144450286ff140f224c43d84f0828b016c0a24a058a226232501c3cd286528063c689ff8e5e620a4fac9f5221245444fcc25f1c3127d64fa826d04c236f24fad0d704f237524f8c9f121c20a046db49f184ea09dc6f149eb951204bc51d49e793ce27ac69682671a5127ae136827f1da1279e77598d51a7d2786a4e926f2f85276ea76957b1b69275e097812d148526f6b768238932f4f740cb499584c209b46e7497392e6420c1368d9e92fb3fbcac1909892e709e41308da090cf55d44338d5f04ca3de2487c11f0361219e48782671a91169e2d3984106c1065e5b58995032e219a4b7c2530735176608198448b4f25f41b0854b12de1db43b7876b0f1a1e443c7951911e225cc2c285790cde50143d681f503ee07c433185a70e2a0facc6385050062007ca5b85d906aa557a2ecc1d50106265c14889490106330c4ed85d91c8657022d3c3610ed623c42c295d10b4d265e4ef98028b4f0d843b588f10af226f43c8878d244654644b7940503e207dc0fa866f0b0a25cc3c7897d0eaa1c2c4cb81d50b4e0884a0689d7307e277e4ef8a830c2629c24efc60d0c1629ba4ebc94905223a5c23589d702fa04b474c816b09363fbc34c8c7893af3c4474a81710b9e0d947a68e5b1e9214545d445a7aa320d844b7876b11e250140f889970af226f433781f50b0a1e344b9878f12fa275c2d349db8302360a2d3d40d08d6169c7fb8f6702ca423a2d3c5a702e205f478a49d7a6b2600c4e8ccc30f7e5e624ded4b7058e007415083f12b8d169e0ea908b211a3cfc32e85a692eb25d453d49b388022de24d3cbb317ee0ff461d499997f62edc1fe8c48932f0d8433787ad0f224dda4bed2830c520d84a8c896f0ed623c4a0286630af21e343c8876d0b7648d438787150ea216ec2de805b0f5a0d544be83f705865034c5f499596d609cc13c82611ba525f62dd85bd00b60d544be499396821efc592497da44648d4040931b2fae25f44ca8b6b13261bcc3df8c54932b264c68286f316d5264e3748b6a92fb264c3df8c9912fa32424c9cc1d183625f63708b6a92eb1efc52c48f1b04623be39987548bb3252474b85d9080a2e8c3058ba08bb32fb43058bea86c319e4314948b11e24ec430283610ea61cbc98c875b0c9e23bc63e8c99190632443c385d9174e1e44b8a897516820c3c07e82270dc208e4297911f089631d22ecc58b02a24a442ec8a7b11520fd444e95e7168125d661187912e2a0c445a083b907de264a477c629291623c49d8860506c21d4c39793190eb6193c3df897d12ea446460a8c1b183a305cbbb867d11de1e44b8a87a706222c941ce83ef133123be60b97871712176494888a914b223bc1f8832717a925d6314948b11e24ec430283610ea61cbc398875b12de198c94089a712ea306c60e830d11422b444668eae92fb1e1463f4975982e304c60d9669182923c647887530e624c643ad899508860d84397864f291618a44ba897d0cda07d40fb8605132e1efc60a860513661e9c4a883910ef204942d8889b114e305c5c4928b183126ce302839d0f46306460b83070f0a226c453928b17125c541cd8331164a2666abb8bd4932f31f46448c991906163418387871136229c2ec8151174e1e44b8a839107360cc45a0839d132755dc5f74951ab1a5654acc8d4502d23592478c9890eb50d863ad89b313121d4c3ad872f12e625444cc86290ea61cbc4b98951132e0d8425184ab0eb626646d788f10f4605bc70948f18ea61cbc4b98951132623c40fb899706c212ac2518e210eb64c644d989751bba1adc1b28daf137a2f2c3df8b94937b1d6c98c87530e5e25d4b8a839b066a5a1cac448f1a9164c643a987310eb61cbc4b98951133226cc4ca896f11e1265e4c987530e5e25cc4a889970956128c6bc499793261d4c397897312a226f42528d7e93271d6c3a9872f12e625444cc89b3132a1cc498c896f03ea179c478c9d101c50d864b787530eb61cbc4b98951133226cc4ca89bd094a36d41b08e2724aa0c3c07e97810c521e444cb87a686c31d4c397897312a226f425289b30eb6266498c88f106ca0d846f189931c3123c63a9872f12e625444de84a51b6a23c40b78e1891e31d6c3a9872f12e625444cc87a3073a) (ReplayFast.packedGroup 6 0xfac10383d107b20a4c14b82ab0dfe39b420d80c525a2068c11d86311cba206c1128e730f6e300a20dc11b023200c40118029029214c42a285390a86141c7398e6f1cd6159c93b938487b3023c0618109104e4bac96887e10346150c29f86311cd649cc736438982323964047811d0236030c1ec835d071e0e241be87771cce39940f186cd1cd601a47898f790d1639dc6f595d50a86398440187e710ae4dbc20d8e5a9007006c072924f1aea347a366c3d9023604741c78777005e1b1412944198d8a1b343bb40c385a600bc75f80c304a109de73781031ba1030e6e28e77083239ac13b8ebf01860424014814906ba0cd47b786b10d861ce47bc8e752fba04742d08e570cda39cc9bd93fb0fea39b4438870b1c52398425188031cdd3dbe75f82d31e2700bc1294dc584ee3afc169802f0e2e3f4c75f82d3005e094413b82e11cc21c341738e670e2e106475f82d3005e0e2c3678252883309dc75f84191cda3c4c73b82e71b8a399a789c031005e52043658707066a3c4a6e2c2d31d7e00bc1288029083239b42a78e451d7e0e241bb8950883309dc75f82d3005e139c20c83351ede399c1c48dc51fa74fdc1294dc580621b2c24a859d1b8a048a7b7c33504ee3afc01882e705be39dc73086cb0e123c4ebee849488333afc16983d9805e094213bcebf04ee39dc1708e612baa0b9c1ec42779d7e0b4c084802f04ee15342ab85590aa639bc7358e731cda106412c835d1e623c4c72b85d326f6499cc374f13805e3afc169841904b204741c783891cce61447894f31894a348468f4deb866a04641c48f30883309dc2ab8e6b0aa639b421585591ce615347378ebf01860424018801b004600a43588e75094611f443487fd08320f3c19b95551ef2048472c441984ee1ac42a98e6d0ab239cc2ab8e6b1d7e0b4c084802f02920aa473082df1cce106499f835d27f6395a13bcebf05a6008c014802f0292038c7b782a91cc20b5416f8e631cce361c68f8deb1cba09dc95a4f6f80520b4c0118ebf0062006c01783371ede3ef61298f798d865e2a7b7c031079e3afc1698109029204742d081210b3a395c2868e591cda1d1435886cb1cd64cdc3368e729e630fbc50783ea9d7f397c1718e6705a6052420a82dd1cc20b8c1ecc3d91ccd200e40182dd1cbd281e29c855b1cda2c8475f86ff0852281a6cdc1df1b353cb66c38dd09e330b942e986b91bdd3c4e16f8e6090b339ac42c86b31ce9216673584270a6a125c23e886b112a216447d4f119cd239ac213853500d2026c24b8e41029215447888e771cb63c4c03581011b0e4cf49a282ed1cbe398473386b903ba14a46bd4f138ab6137a788c5510ab605241778d8709bd3b466988e749d7f39042ad8e6d16423ac6299855e9d5b0bec755c149082d3aa617792fa9d430b84bfe4e9b8206021a722c14905a60b6c6c38e629c8303dc72d4e339a3e09b473a490589324e7a0a4c1491cbe24147194e3784ce397a482c9051ce9379e10d82a89a6b1a2c38586d0920b05241368e5e8e57378472d41498292395c06580dd120a347c927801d009e094472e837d0e563992482c1491cae396c06e81851cca379c1be95e8829324140a48dd0920b032c06e8251003a08349278de71a3d052669a80cb049a052473a807f1cc609cc4828e5c9a6b032c06e8d349bcf379c72e4e339a3e032c927804f1cba098473a4e298ba611fa712c00d1cc2120435894c09c430d741284d8f8d9612562ab849490c307cc0b1427787120ddc72b81731cc9085610a98a904ee01fa401c2d505c2398c73b81050a9a4cf2085c5511ce501fe08082eb04a6493c3ca8e571cb637b473a801f006e013c02888031c420ddc7338d8f1cd239d473784af1cb603dc0328101010e042c2688e6b0a6a109c03f886910da21ac43088bf1af6113c730850f164255a4b71850b1ce618c42e986569b1f396c9ee8d8e9c43395cc588e5a84ef39d41be8e651c42013c13b8e5c9c4304149274e1f80de0e1c3bb92db023a489c2d14e058a6610a427848598e9239d2395c2771ce91ca6215847c82a7133cc6d923680171ac40058e6f05e239841758e6305f239dc03282d3297623040a9872b0e9639d20a9c7b71ce619bc085cd8f1cb5002e1788e6101220bac73182f91cee019416980e101ba03e429c874d0fd21f8442c87fd0e521cac37f87b71cda39cc33686310c86396408583d103450026004800b02a537de2e286b1092e121c7358069264937c616982eb05da397c733820706ca37be12487f12aa537b60ed81dd1cae0e247334deb9cea033c06580cd018e379c68f8d871a85379e13c8e749bc305b472b4ddb82365f926e9c16d1a3d374668f816d1cb5372e0b6815b1cad371617b802f023e37143bb97dd0f2609626e2c02f05ee1b0c1294db9895639d26cdc537247d364e7378103099a396c68f81871ce1364672d84d11b1f05c47384d8b8d6a39d26c4c97f1cc5361e035810101c5360e0ee82d90fbd35ee04882df0fc535d61408e749ae74b6ca3d407f88fa51c435886b71cee397c03f97ca9ad703e424c8895140a1d3c73a4d6383ea0572690c4991cd201446904d4b9cba350e1398e629a7b040473182731ce934d603f82529a6303e43a785649a5b1544c764d2384ce39d2690c4970109342e28f96c8998703d472d496986ba105a437c11d2f8d)) (q (ReplayFast.packedGroup 6 0x39dc04880c305d6398c66180a11cae019417b8e6703ce1fa4441807f01c20424017814926960e2203fc0131cb21b3473586310c8623d473640238046028472b80c11cee01fc6e840c180263964090811f005e3ef203fc6cd1cd6028401782511cea01fc1858e628047002473980a11cae008c01481491cde152c72d80e30206374a004c02f0012397c06082f71c42002472f80c105ee028472b81e90d9a39ac2e980131cb2048408f80c3021200bc9bd87f510e2068c96a8091012600347308e6d09020f9c35895d504b21c341c58776834700bc10440c18012397c0178e67034603046618e6305d6082613b86b104a5030673382090d9a39ac08480a11cae068c9bd87f510e21fbc0048e5f03d2174c0098e59023e0194061802f25aa35ec0068e6109020bc435880c104b239dca1987b713ed08263668e6b0212028472b81a326f61fd443887ef0012397c0f485d300ca030c10492d51af63892104c0131cb204846618e6305d6634435882768347002472f841b1cc6330c1ae80a11cae07a4366864f00263964090802f04aa0944a32800a8013028472b800906ca092473340099a46398c3668e6b034639dc35c82090142395c0f485d30186042413b800925a909266918e630d9a39ac0d18e770d7208240a4896884131b3473580a11cae042417482ed1cc2399c1b2856726f5068e6918e6305de068c060c0131cb200c40178091012639840608e6c8347348c73182ef0346028472b81e90d9a39ac2e980c302124b541ae83651d5a399a062c70b241103062a9870b055206bc2864013818a397c06080131cee028472b802902920bbc0d18f2d002639dc0508e5703c2023c3668e6b00ca030c29885530ab215343f48e6d1ce639bc438842b0ba63cc423d42038c624462009c0c51cbe030410186cd1cd6031472f86b90142395c17482ed1cc2399c1038df106ca3c642e780131ce639c4720866f1cdd080e3668e6b018a397c35c80a11cae042401180290292082410180e51c8209dc0718e6f06ca152c2a38e671ce639b49b893368407028472b80c51cbe004c1b28e6704123aaa009c6cd1cd6150c0508e5703c2030c04780650fd221c43f387cd018a397c35c82491a46004c1018e6308fa397424b807d2486347a104c6cd1cd6150c0628e5f0d7202840c997ff1cae0784047806501860424011802902920d7419a839702460e742c482770fce1fa496a87cd10e2174c2ea8d23049239cc7318013040608249aa847d103a39bc03e84a3050d09de3668e6b0142395c0848023005205240728e4101c639bc2a585471ce64fec73640c5805e031413b8cc31336398a13bc193018a0fec017840705e20bdc1758e611cce398c14d8276880f031478943fb8d9a39ac0508023005200bc0a485310a86150473b8e7305f209640718335024616842ce911884ef028472b808f00ca0f442038e5a818b064c3668e6b0142395c011802902921cb417c80c50a6214d413b80e2818b028436681930e5a0be40d186c31cae07840478e6b00ca030c08480310036008c014802f0292031493283fb26f6554c73985c50ab219b42d097c704a11cb6bff823f0d9e1dc409146cd8142395c00d86cd1a3e3644042472b89a219da366c0a10e55159e3f8954e88370bac1fdc02f1c410e2696a829b86ba0952060cd231cc5028605080c11cc60bac72f8c7f1c6503060608d1f04fe39d2060c0a1019a4ed2050c02901420e241fd8e5e8143030473383891cbe033c05042978f7a1962050cd231cc631fc68f82691cca02849ba40c18712397c03381191cb2023c0618109005e078c06081a305364b4420d85310aae15642a987e91cd639cc73688830c66555421583d1052e13ca20dc3891cbe00a41fdce7507b30524133826d1cc6361c68f429b8182068c08c8e5903c60e2472f8067011e047408d80c30062008c0148149018a14c4071829b1ce60f6429a85331cd639b42fb93db312d0f66018811b023a030408c8e5903c6023c06183891cbe019c0d180c50052008c0a4853101c60a6c7398e6f26aa040c73182651a3d0a6e29b85411cd64f6c6c9955a8347008c014814901ca3904071854d1cdd030608c8e5903c60e2472f80c3004600a401781491cee068c0728e4101c639bc2a4854b0a8e39ac7398e6d0d721edc31980c111c621fc39688f5052f1bf4ab38e6081833904737854b1ce6151c736863301821f920d1ce77023239640f183891cbe019c04780c303460a5c06287e3117e21ac14d85c507b239ac63a94b31cd2125cc0f8db91a3d0f662e281191cb2078c0188023005205242fb8e730f6e23ccad486310c6639bc73693c90ace48ea14dc1191cb2023c06181e30712397c03382970fce23043e6829b1ce6362c3db83891cbe030c01781490e5a1bf4ab38e612a9e0d740b0429b8712397c03381191cb2023c06181e3052e1f8c43587e70f9a00c49e08e6b0d720a6c732835f049209746918269002639747318d1f08fa125c921429bb16e0e2472f86b900ce046472c808f0186078c3f387cd023a046c00d802f06ba0e04aa782490eee39841018d232ace397473186850536528214bc11b023215142a1853f1ce639ac7369277312d068e0a481a30f261e540b041a39cee046472c81e307f60e2472f8067011e047408d80c3021200c400d802f0eee1a2c34195671cc2) (q (ReplayFast.packedGroup 6 0x29726c4c321276d0c2e342836500fe54bc1078055058a0c2a6bec45b0d5d2de636e944089072de4a948157090535d60d881b703e219126b5ce2f0a2638b26a5ce83204d350e02d964b08e134f61dc83a91711348e9e7848c9a430074017813e9a3f00bc01996d7283a11c2661c05b272d31fe1ab948498eb5d6ca9e4b4d8a6a24024f5c9eb025a04ac5a64c038262580226ed23b16a213725fdc3fd080a308a5a8c5470a092a3629e9486832b024c0ca4a3f822e59123e8cbe30fa25c1a50ac6a727621a1cb2c49dd86522774ba34a09822606ca503cebb0a2a42f24fac0532cf502e602980b893e34f3c24849e58b42167c919499bafaa1dda4cacb7f171d09ae4fa826b13e109764fa89f104d209746e6496980660a8415382f513c92076113881d068923d6349836491e723cc47a8da304be424a47ac27104b63682479d0851b3e099484148e3805e006c11d450baec21a7221fc43f0a152306a06805d2761220e44191752256097c72a4883932a379413c90e290ff638c823923b2ad121c6397940e90b31ccc9ce4857a8be207a34dc44b0d3520d63b8823508d21ab2413c72f1d952076a7d869e90070dcc12697dd1ae51fd68e1918707a241da3f8c2272a391fbe243956c8fcb0ca434196eb2b791f863cd96548e7b0fb49c1472d8a5e14ac218850c8e1b1c34096812f147d1c36546812b16a11b363668a8502562d22366c12d025e28da346c09b00de0be4b4445d58baa0abc15890f70a2e43f22eac5d5056645e428b917c8bab43a428b90ec849309247758ecd055a3b8a2b9c5730a5d172e19895ac8b633e5c0c185b11e3606046b745b182ea05ac6a74567a02a159c7f681731b65159e0c2816f1af914c63b68775072914a606e82528a471a44979448189da5c8ca6e443d80de004a20dce0317f5101e09895730b610fee14683d287b302049ab875a871300d4349829f06cb13fc38a430b816e033407f928105450bc607f80b685d31dcc3b583928307148c0bb818b03050a6e0a0959484ef044cc3b424984924604158910084930acc15790f0842b0bbc9ea41e781ee4efa0a4c2eb0621042e27c93f6802708346b940098012347c00980091c650306217848c814321ac06140138142397a005d2a704a5002610a86b10012002c0098e62801700240858e771cea000c0358149001639bc2a681e68017002410a86b1049239ac0858e771cea000c03581490a6a128c00582f901c6154c0608e6d112a10ac2944009842a1ac41248e6b021639dc73a800300d6002406681010206398c7378535094609dc72f86c904e609f472e8e65009e57a41068373006a3de46b98425087a39a423e8e6d10d635aa13bce75019e033400183d8842b39d400182151cbe09dc06680cf07b109de1248e6b1cea085472f86b70026099c7314013849239ac0858e771cea000c0358149002608247378e6d1c8214d4251842b08fa21ac44a855f315e523210ac10b1cee0be4be594b9003a397469e924e83cf038c17c8e36821739d4001806b0012042c35886b50d66397c73594c11cc2054c7378e410a721d2410a8e5d009e0834a5c8035019a1094217843703ce39a473684971411085669e8e7502161ac43598e6b02a639bc35a8e5f29823984001814903ce125c2658e69140e153c99e8d4283cf020ca378a1282a7040c0a9410b8216397c6918c7f1cc5042e10a89bb049239ac2a18e75021639bc0408e69093a109c23e887100d2396ca608e6105c209dc6f687e91986398ca5f81e684ef39d4aef95cd1a9508561248e6b0a8639d40858e6f010239a424e842708fa21ac03487170006396c035800902921b4c10a804f041a00d434686cf0e7a1e5472b92b531524adc0ed8e631cc2399c6618d7a842b1c5c12486d31cea042c7378e5d03ce08546a141e79cea042c73780811cba079c1248e6b0a8639a424e842708fa21a49758103000605247308d4b040a4cf417585470ade39b418a82ab1d41079e0858e9b1cdd042e1248e6b1cea0c2c731897f021639c41248e6b1cea0c2c73184a30e92390472d84d71cd2030c42c886b1ce62254788829a8217042c4dd82491cd639d425187491c82150c0348003142a225444c886b08fa11fc21585cb0b9e39b47398e5703ce154472287e8821709247358e750616398c08084a30e9239042a1871700060524369933d04ee0ba473484d71ce2285444a886b08fa11fc21585cb021639b2174c2491cd61c5c36982771cea000c0a4830b1cc6040499e84a30e92390472d80c310b221ac73988950aa20a6e5028e6c84ef39d41858d88849309242aa85490ce9092673a800300d600241248e6304ce09cc13e8e5f1cba3994027820d006a10bc21c843b31560d2420c877704aa1e5cc3842499cea000c0a48101267a31fc72f42098aa60bbc6c341e79cb605240ef81d9106a39ca0d1c04f0109030e29a84992675030629a8d211da1028600481491cb6372c0c28e6506fa378203fc6850d59008e0ef94b08027041475440098062028472b86cd1cd6004c72c80090a62150429d85351ce639b473786430a0a396c2b98e9b1ba500260508e57003600247318e5b02da49d468f40098012002e6918e5e8013396c011800905e2398404880c305d6398c66180a11cae0bdc73381e7003605b40058d1f1bee0212004c0091ce6008c1788e6105f2) (ReplayFast.packedGroup 6 0x53d47f6813d022a044401490c30b2219cc33c8667246a02047f181270bea48e4bd386831d42143c2b482d3032a3fac8638db11d7201940f090ab2a3506560df8d931d15049e86186791fc653d47f6813d02221644831864d0f2e5cec1e38f32808b1ed41de840707ee0fcc1f782ab0282223c3338665036a07f403685f7008a3cec7db808f00d219e44a48f5130d20b1c16782cd1fc607647df8f811ece3e2c7d6853b08560b54102804901ea027c37a404587de0fdc0da83f3163e1b340cc907d00d20fbc1f983f7163e1b340cc891d036a050433c894930d20b1c16782cd01fe038c169905320fe41b4835905b01ea011410281f9024e06520fec3ef080e0fdc4478667036a0fcc0a087b5077a17140fe8411082a0bb41ae82d305f619e44a4986914ba2c7c84b81990d9929767a88f3b1e4a3e2c7e68fbf011e076408780f50a7e4b520fec88f0cce19943da83bd03fa19e2486c51314b907f61f7840707ee06d41f9814112920254c3482c7059e0b3407f890d01c63ddc17c8713211e3d4479d8fa31e4a3f347b38fbf1f02019410281fca11f425c0de90b321360f4458f4f779eee423c84bd05302ca3f5a847c1bd211e427c12d90969eef3d9c7c5825b1eed24360a0806b121a602258fc12b025a2c7a861c5910b7542ae29d853f218643449ed923894bb14cc48141c5838a2024402883b25265cfc19f488f877a19ca3dac3f707e6223c1f7840707ee0fcc3da8a418f761efca458a688f6b2a8452b8a6b07621ed454894cf2d011ed64eb8a5c877b1ed43df87b50c36188c20383f307de0ef452090ab0f86304494d8cfea1570ec40fd812b0f862fd4c1c8cc694835a9c52087c3164529063e1929b16c10ef63da862307ee0fcc1de87c314810ef61f9862307ee0ef43da861b080e0fbc85587c3151d42ae85587c3153d42ae85587c314a942ae52e90698f862d4a52ed57325391ed630d86210c46101c1fb83f307de1ed48348a61077a29745288a3329aa2962834c6232c9e186c31195ff0c4659540988623253a22944208be907664c1a3dac3f707e60aacb4095ff2c9e59543dd81310b1a491c94e819911364a4c42586370f6a4c12203c3f707e60fbc15590690cbe42ac33996810c421814b9c90f11dd2197ca4b95ff2c9e43ec5f48c23080e1114b048c2aa1f7593caff860527e21eec9238c2121f6101c3cb8443089254cca968c5aa15741a41f997390f860fbc8788ee903260fdc83483f316a6593cb4087bf18224c1c0fd90aa96a763e4096812b16a543ee0a08411078e5ea49f89064a1e3186ca1f50ed82464b0a874cba9260e2cda872c3fd3175438e1ff83fd149d41a61fb83ef0f1e1664774865f0c4641a2860cf552173616c7f750938ee637c23f8c3210fe117ee2cc85faa11b1dcc19a96e4a1170b44a608196877b422c52083bd1465422e1db83b114d142169ee852ea1070c343aa507988320e6a2fdc5fb0c8941a69f885fca0cf10641cb50659f1e428c0b2900ea0c71e3cc7485fe85c70b8c16f912c8bf71664a2d93f10bf5417e32f86749703179c9f8945a959f2b3c5c04de78ede1dd46f348618236218282cc11f036d175e2c786530bad38a62a08e28935f128c4d75045874a45b2820c53926a13e5e0178f96a04f189ca83501583c65efa7b7c2651edd404e29d95b49c0b144470249058a6a2412104c09b0411085608282149fef1e4cc434ff3837a61b23bdc79b0ef53fb62c898e0837307b40dc4fe381fe41e27eac02d293d3f4e93d97ae9f7b01acc25414f8932053a334c5990cd13e5e00d97ee9edf0bf4a574f3182d660023bdc77b255932063cb979e98ef31dc640427d84fa5e6a796c6872ab93c6e19996b09e3310bc21c85c09e27497c943852a8aaf1c3c38a85572be13c462a7944f24be177c20c96d29dd701649504ed1827a050402d94549d7f14f428890db2ebe03ca291c06d0132083c0888059006a0bcc94481f3280e0f8c40c852302b9206e321881a9d5b0bd438594069d571db4ae44cab83d61edca7844858ade1cd42428caa9d53564c8e74e758ed61dcc4f846098cfa1b743048e749d4310bc96743db87b64c525f1c78917c539de3c696312ada56f417c95e89ceb39a493e4e73905e0aea738c4e526e6138a10fc24d043d0dae193836a9cdf19f4b834e6d8c5219ca735c44b2cd239a6a6388a09ccf164cb57937c9ccb0d640a04e638dca29d2730c13103890d861b093209cbf33fc0cc8ab08e371c6c68987231a311c6e38d871d1a21397668b8d1d0e32346a0f2c1e51c15396e484815a9cb330ec0988a6a8cd719acbf64e57844608945b242a98d161a3c1544e4585a20fbc9044e418afe18ba71bc45b0d4d38ce38a870f05ea1d0a63bc6170c1e185463b4e2d8b72350a0a5c05b0295389630d865f27ce342c33b4e21a80256fa192c6830649380e02d85b924f6050a6fbd6b9068937c61ca839705ee002a6f6d0951ffa05b46ea4deb833207ec1fe92a5282262ea3d4c76d0b6a0d543d44de18c521eb245ac4ed116a1c026e9c1993175374619496ea9b974a9cbe54dc5903e0a12432c5350ac11136021844d10ca02a26dcc229119220e446c869c9b670d943b8989284d74d9c38a425d84d60972220c5e7303904e609c85b90881367e17d81f7275d364e0b681711a7536463b9833506665b926c5c12b025e)))) (q (q (ReplayFast.packedGroup 6 0x1ca407c88690faa401c74682c50095401e01f81c12911075e0eb8aef809e21be063924e83af114c75d82f92bd20834be586c326ae3b8426584d706fe252482d804f00d64234a93886f2a4e114cbe586c30d620be429a8069092e40e480690072f823edc09080930e5203e416a8fdb10d61f8c0eb8aef0ab219b275dc04f041a3aecc524ee1841a013c770905931520944070906d1f5b10c47d65059841a013c75dd0591d753eb622d98670a0d3b86218804f00d60834770809b05f257a4be78fad08b6173e2e7935ea0b7483c7dd817d21893aeec508252929325241bf84d71eaa05ac867412188a6025ca9381212f8d252626b837f02ca41aa2e7c04f20b50dfe26b85cf314a3aec83480290062045c027820d00d605bc0b8924f23be03347ec94b906fe2522834d8a5009e493c027820d00d6031c066907920d13aeec52806b1d76232c0888387071e031c0094ebbb14a08340358ebb31463f6493694b906fe0dcc34180c72f4e004a75dc5cf09ae3aea83cc79529714156088930902b93aee81e8189202d173e26590c50102433429a84d7219e013c106806b26ae629492792bf21420d7406380cd01ca3aeca5c808d0f2a41a408483350222044c08b8fef20aa3de42e781e121a60b6c96a50699ae6549c1a8823ca0b34164834506d847a0fcc9af506b82e23f2a834c04f20c74d7c82dc20d07e608f282cd587099654b24a4d5bd0d062522829d0d3218a1ae484c50498b6e494a822c5850ead40162dc8140852b081c16e82949fd71a4c14c87109faf3f5c70581691aa13f5e0b381731f1d3f3678e900f02fe35c2120d22f04820e4a7dbc06f006a094c12885a128e93eb62a997cb290616847bc4f818aa661827bbc9051ecf4ff49f14f3b813257ca1f2c08f25b1008e29980f700464b220fec1ef07ca243a08ac1fd022a295a522c67d044e29126cccd9924a13cce032806720093c96035804d31d53976112971c91d723ac004437baf9e0dea38dc71b1cb93ace07780e71d653ae698582869d4315e43ad852b01fa24ea1d9c3b308ea549a285c303044a142a34dc44b2cf21a6a745c76f0ee61b4249dc52b1276149a520c22714821b84b5c48b58b1e066445a4e61ab7a0b243ad44c18c0e49fcc3284c09cbf0fdcb404e458aa6520a5d0c6df0cfa459a5bbc3ff15612916370869e94830ebcad84a1ba1ca24768249044921b06dc0da9637024200c406f848f0c0523fe0f881b49173584494f90e4907723fc983464d93662fba31bc1b7024200c43cb9059036a58dc06f81f1286a07bc83c848e878f0064c6743bd891e50d217bc0ed121901161fb83f3078e0bdc02287c30779101e2a98504877b0494a7a964f0f7e33640988ab0808b01141e3863707fa0c9c17b840707ee0fcc3269783073e0cfc41b884b077a62ea326c7c3078d18e67f18e44808b0f1c02282f70c031efc3e18bd285ef01141f99766838b1efc3e18a1a82a7199c5d0404590765e240a98b770afe15e4022860526da1e5c1e383f707e607142c88fed29ea430cace98bf0c9a29020e2c153008a18149b68a45038a01143028672838b0114302815326da18dc1e3840707ee0fcc0e2415382a620ec022860507e60fdc0ab863929ea19cc31b83c7080e0bdca4581c485ef0fcc1fb81570c7253d445c4153808a18140a986010cce0fbc17b83f312390bde3cb85ff0a620bdc20a4db1882a0bb4b2e415382a62dde0228b378c0a19e245cd48b1489054e02283f302a622e448ed48b079922e6302841a8827152420942d184a6530417582d0876722e435341c58c9e0ecc0e28a910c2a2ac20e2c1fb038a185467f891d16e907165aa81c51991275e4eb8a9102562d52522c3c707ee0fcc8344637a91618da41dc7bf078d18e60a08fed027918de1f79623078d0bde3cb82f6878f0f1c5228b3707e60fdc41d948b29ea3fb46d896cc878f0fbc41d8b37148a2ddc1f983f7080e0114302948b29ea04948618fed05560cfc41b884b078e18dc5348e5f18a118de19f883710964a4c3dd8a6b18a60664a0486730cf20a2432792350c7218dc38a876318d21bfcba594970af230aa5bbc31d063e0c84aa08b769cbf31bc0cc93052f5236c6be0813c9b270a248234a45a9161bd4522883b008a18143b5959d2916364ca4b4d99afee56ea522c83b2916525c37a80450c0a1dacace94f51fda16445224d93a9ea3fb41fb83f324e21dac0228605218616442fe95bb0cce199491c830d0eb52cde1f9948b14bb556459b4a45a58604442fe95bb0cce19943609082948356f4341845912935e9c775483b808a181441d8672923b0664c1e928f1cc122e6a0b82330d5d223e23a96e49077011420383f707e60fbc155864f107630bc30a948b18a120ee41d948b2bfd20ee41d8a4114d520ee447883b0c2a522c923483b8b1a066431b88b3117220ec407948b0f762d4c87481892549223e2c689d717d22ce430a819918de18dca84944d11651ed603884e3245907160cc81c48deb532c4e4464d8f86287a17bc5ff0a620bdc755419581a65f3c0ca43c7a48e1eec5f443bd8f7e397a0feca45022b438c08a8a6a828b49ec0a241958f2e4b2c5d141278f765ea208ac405148d01161fb83f3077a01147f694f5218604f40888113022a3f5c33c80811b3205b4829411587ee0aac1f98407077a1ed402294f5126e) (q (ReplayFast.packedGroup 6 0x5a1c4a8520989c6598492751d78f761f0c3788c5ca2db04ec8b645ef8ee217bc36751c78ee21b1430150c3afe616f2237cfed0c3611bc86151819dd617028bec5491a4545e60fb80e2a2eb197caa8516d826e00d28b3c24d2d31457e0888396a2b3166c8715141a23e5daa899c61b218544c630d8672a25f1e4c43f511f8f761f0c6114bfba686342c33a49b3b1525e32326c64d171219345fd8bd48c9b19341fe89b3174d43ee193863b851a18ea10dc21b054d237e14688de9def0c7c5bc4c8b8dce322a31dc4ed0b1e066494b863a916322c431d4b15918e236cb8843af993a16f21d3c3af074e2c5277ac28d14150d261a48d72940f25cc5034d399dee34e428985111de134e68e385171de9100e2018d390a22145c69b4ef79dee475c28a91c8a1e303f405e50ed814a142a747c30d0eb5005e00b8e8e9d0f005c7434f3b802e3cea4a4c0171291167e00b859e8b9f005c2e74d4b802e352a775c0171dd50ece00b83b286f7005c1bd4195802e06522abc0170aad223e00b888e84d7005c1354139802e04e26c8c0171b211f9600b87e493cb005c4f24d1f802e347a401c017100528fe00b8a3ea1d3005c96150e3802e5d22241c0170905266e00b899a93bb005c4ee4859802e2162869c01725ad35ce00b8d72a1a3005cc3d4ba3802e2e8a865c0172f8d42e600b9416a157005cc404669802e19a284fc0172f6d426e00b98289ba3005c6e85099802e5f522b4c0170ad1425e00b97ce866f005c19b508f802e5072846c0172a4d406e00b93449fab005c7ea430d802e0c32800c01728093f7e00b92549bb7005c9d24dbb802e495a6b6c0172465038e00b80e29ad7005c9154035802e00d264ec017244d323e00b922880d7112cb34963f00d531eeaf383b12b4129b62258a6c9437233c451806093b350e4bbd49cb8332286a36cc68b0db11196a718c9d11a111562c59504853f11543b6829e88ab13fc342871507c2624a1c4c45508ca0e224e2c77306624c9c3884365817e548c02985c0861750bc322429f802e0fc49c9868506160d94233829f07ba25224dccc7b2ea2323a1c4c01708de624c0d783889357258c3bb497786720cac09e4963802e4d9a3edc44b182906d61f381b4840b01041588205014e1f6c1494937820a4cf2479c11102b91a6e6ed815c880735ac69943699afe06147f7424582e605bc6da414d864e0914201836881b31854096869a81930bf405282ba80df1e34941406d8dc24972035c6e12b490186305927c804b23cc6b6818702e2618c12d8d68802f01ac06480d900c20c440378025029a065c4738867002e08dc03689db2f7605944d582671fbd245e941862912c501c64b990911b6a097c84c406180e201840a6806f00da01ac49b95b729b225cc85c407192ee05341ce807103f60fdc1f996852ec60f32030c977029a0e74030807100de01ac9a789db03f60fdc48b497781b20324037806b0632065c4bb956a935701b4035816502f235fa4bbc14d073a01844bb89d900de01ac06c80c90632065c11889a3879a5d941e1497780de01ac06c80c90632065c0a6807100da0c244bb8231079a276c6b697bb0c5256424bbc071061201bc03580d901920c640cb814d00da00947ec97bb13b50676087819c91b314d423d419d8c6206723dac7750b81105e32f953286c735940b58d4486bf52dc0ea41c5919220e446c94e0829b05340e2807081af098c6dd407180e21eec4e540718f6a036406b807100de01b44e2908d245a268ca8489ab211e1e343c88417137225dc23c836320360d7c800508f8f6a1e9c4e2508d938a49143dac7b5139527061388dde8f6b1ef44e0839d211a48b42bf806b0c5a1ed2846c7bb1389420e3bb83e93199340e8418d030de6325a841c6e90dc2323a4d7c9af1c96573c906423f8ee61dbc3ba86d52de208fa4d7d571135e38fa4acc12d12b13ade37582549d1f5e9c2db8eea8dd71a2410686a88cbb197437541bd837a07040df8f4e837b00240de8eb68cbb19740e181bd1d1d40560df9014a0f33bec0e190ac993b20cc15a4c8d993a1bc4ab786fb1919327683c98d7193941e6376956ea0db1eec516506b8996607a834d5bd08e1260624e8980a0b7480c90784992431004e00981a290bf145c0218499084e030c42f844e9ecf3d9c0614e9d811a024c74e50598c7e1544bdc503995622a7c3298a94a06f03441f684149fb72c3c1818c6c8a87150c23f4fb78c4219b2503ca0721953b866238c6f0ca6314275dc30306122c32055c5330a26157c97680aa9d1b189c2e14e87a44e1702741c40517c9352e979914090a70be4128440983c610241e888530ffa067a617c58f185d25263bb859f8b42167c01a47298e522f0c1dd8b928e530eac1d28c5a8d872f3c63583fd1819173e3b890ec847b3a0c6a5823d1d0d0dfe88c8674847b145c81b4013809e493c06694b9002654b4831412183824b1a009c04f249e0334a5c80130d06418a009c4d702426294027924f019a01ac1068003047a52e43ca80132f821ddc2d08081009e493c88c8676847b0cd419495270479075e3df8cea8243135c040837f02423f1c90c817d2199048602785cf1d760be4af4820d2f961b0c35886c926ae3b8424b84cb09ae0dfc4a4905b0a6a013c035845308b6075c04c908d2a4e5f047db81211c3e3ca481c900d1fb6) (ReplayFast.packedGroup 6 0x3a72430c38510c1485e2ca9744827316d409c409f811e027a788c4371e211f463c487d0829f03b40a74d1f803a347a6c1c0f51b05079e0ef81e68cb7077c32d521185d663428ebc1df03fd441e3dd9020a1c747348e9849923b941b69029211093e394a821d1ed1c4e127c8f4503fa466141c06f814724a940de3bb92db0b6e60ea22fc45f29fd3b3e2c894f51fda04dc8714e9582ce40f2715c0d3206d30be3cd86050b7a31da1b5c40506d52f166178c2c88bf117c228916d193a245218dd38909b50b2e165831a952f00cc21c8c8e8b2f057cc4885970b791e760c981c68e83403c0ba8e0a81931e6c06494968adf15343a040c9819238ac49a91d689a7117435740c981920fdc71584d3207e15bc39a875289a703248eb80a307e6134ca9695bd088608843ce96d5152d134e2698e2a952f1e6c54b4649804e1922561cac3178939ce2fe84c90c0503c674a98df01e2410a695c773065a0cbc84686a6819338ac064857f2d1a4be49904bf381021aba064ce2b128e0322242c45f08a242621fecbad077730ac1fe8bf2876f5e4c57240c981921e6c8eb952d2b7a110c11083f52c9e0edcaff40c981920fb471591d72c72000c3dd80a3019256f4117952d2a461214c02857f269e4a3c98c92c11b0e1e6c3e192f120422fa4572828d1a5609b476743ab87760eac5ce4cab83324a52601c54519552c6e02c8034958f1cdc3694a97a53e57fa3cfc7c30f762e72064ce2b220e614cb1c952d2b7a110c2308221046e08343f780a301921e7c1d58a970f762afa54bca970f762bca54bd06d063e4b623cfc7bb158d0326715879f07561eec3ce80c914862d145aa8b59269e029493e82fd1ce62282064d6a3107a20fc41788a301922a4493e8a968193300c65280c9269d1e7e05187bb0f3e1e745d98a4f18062c6a3f7c7930fdd441e88387bb242d441e11c8e2b01461e6c3dd879f0f3a1bc45b482230792441c313891b02823d72239d2db08e5237e19388dea5bf5b6428d52d98f3a4b5e09894d29c571bec88f493fa46650f2010c021127e38ac2578e38a5a75f8470984ab239d4b3e8e884ab1c2903fe07f9682a59750040d952c995b6315c1fd8bdea58b05040044c838f7e320a94fd64f18065a02947d2b531e60942943c7bf18b149c623591b8a4bb04446b145cbb03a172c1cd522daf4e04fa905c60509c231da8c0c11d0729426e341956d085e5b0a31cc59d252d055622c8154876f0edc31c4e8f8cf2160493640a38146525231cc6152de5045e08b968687671a1c344916c85d31dac3b987711be204440ae80dd03e60ba20aac68308d2489a051d03f23ae028c31c857f00060ecc49a879b2a5a1e54ade84852b0a4a7c74781552d9e0f341fb829a8c7318e481fc7bb0dce526a31cd1d701464d3c2bf93190622040431c80031b2254b43ca95bd0d06118411789491c3e0dfa810c7c3035258a270fc6212db918e68eb80a32d1a15fc98c934f0006364449a83112582040431c95570d0a5034beb8e37280240fcc4b925d27a6057490546398afe54b43ca95bd08c208dc375956d099219e2051d1d7014618e49388e1f000611d464e97f5212e51d231cd1d70c724c643ad800301465fd470f9097062219d433c861b2232164c3dd94752fb53fde33186749c3f006c2348e1f250d18e68eb80a30c7249c270fd7f500061a9c3b8876b230118e62b885852fea000c3ca952d2b7a1a0c02e92a101c6054cb61824d244d054e2c8861b02a516c61ba93ca8b3712ac2518d5881471e6c8eb82110b36200c0519270828b11d4357940d0c71028e8eb942f08ea1e6c00187952a5a56f4341958524f6051402e928f288e10bcb32956d0026028c3ad92c5320e387ca3a83730c5e16c2051c0a323ad200e94c93390af2200c7fb855326420b24a064ff78af20b3429548038af239822cdc79b23ae08442cd880324e127762c285712775200e001952d2b7a01744018031086627749574803aa5a56f402e86830f2a000cb61928f212e093494c93391d422524397873515165a722cdd1d70f36084440192710f2e1a0c8108ff70b360e1c3bb48038f36475c10892710f2e000ca9695bd0d064a848108ff70912166cb3292af1006180c19496cb28654086ade92c50eb62a2c915952d00ba1e5c341922d00064a3c84d90211d414b1634192a10f2e48b400185790b0a50bc94780e309123202961d36b0ea94adeb4b9320a4bb000c73884e3019e4972956d4c12f961c42904d29b24114a9e3989482a07f1e5c001868527625f04447877708c25f5c98d903f0aa61c42952c2532f96590a174c68904a60ba2950c7950e6e093c368529f8996004cab6529b892a1d4a94bc79730654a3e35393990d514a2e2d98776a513044409e8059250f000c35786a908d242e293fc1a3303e1aba93bcd6d0d0e37426ccc6871b3115ae2be856b01c549c63dd97daa4df05741ca495da532257475052678f8657f2932d2990af2597c750495d8e2e2572863c4ed218d4976c4b85569d1f000c74752578066007c11d52478de2491a92ad4a50aa248ca923c6e71a0919ae2cc866aa47f141401982a099171bc437d8c8aa46f61ac38952338b26506a916c73509161b3a915c72f0ea521fe413887ea453164c3bb5227993a432a911c2f305511036205840d01c5485e3788b049fab007c7ea520b89be))) (q (ReplayFast.packedGroup 6 0x30428f5c67d0d76518434e51e58d6a1acc8ab505ba0b647948f184af23d5416e8f6935523dd25a677e91ef0a2e47a2348c69109fb25a427e4b7f819a033c3a149998d224a424cac999132a10145bf8bda930331843df8d16895b1eecbb444a1930259bc2569201094247f24c0d05b130247fc25191fa895b12b424d920ca6a3389c8f784a523d9332e9a8937119954a1eb4087bf15c6029461445fb8cbe17ea5bec7bd250d269e4d397ab07fe10045be5371888a11246595351888e11246514741929e0a344ce417382e64d443a0536f993a117a9b4c7710af632729b3c171201d4d5624c91e8a3cb128c24e91e4993f1f143df8c9ea3cf479c71184b723e105ce80f8e2302e646fa9a8c177031635c29a6c49f214d07960f2934d030a05bc6b8534d9fca05cc6d35237891e556ca2780e1246d4a46bec870e9343061c0c590ac8cd733b466c9291156119a600197c9243e268227ec4fd0e29140633585010cd146468d8917104b6449a131d17323be098c8da502da05a12648194fa9a7423ea2134cc072b5e09a40784489891208fa172c2e505ba46429a5c54b0b0d3a567e58e951c9d17962f28776a68b398c53b5221a42a48848c753238b72612297ec2eb0009430699195ae9c8706fc1024dc9a18226160bc98c089674d146e484bf096612e4717494b930a390caa3894aa2b34bf46bf4fa98d16285a79ac2912b5e127c74c8009269606fc79a4a17942e456401a4b6ba90638ca590cb2116d63ea29a5cf49093e3d2a9a4c68b12d54d1e6e68e07055a37e29a2cdc9268a12d42568e4aa68b38d425d9200a687092425f828e95cf2b9c3098af0a67f00c4238533b8d060ba26e4cdc9267612bc2588e4ea677392425b9218a66f616c6bf53258cda19d24d9c72f31c626cc82346d98e5e1b6286ad203130a435472753238cba097c07852fda07612c4816504da09a477a8ead87f0a09140628080e2a1ff43fc6ea513fad821d62801cca9197e194c6564ffba5fa2c427f8cff1229a05d47fe4ff1831605cc8014e7d9fe23fec1588e7c9bcb379435a86b723a937968a386b322a522ae4558dd90d66379286fd56121bd43fe8a384a522950bd617a82a0a1bf1c44389809b12c5372690191ff097a38c24e0c9c12b3e372413290fe938344fc4e090dea63b016c916519780b611c2455c6b5115537ee16e82e51bf5465686b8ed3056244b21b4d197232a127c6fe4245848a0da2910c6ff24414c6e23883f32e814c46018801f027d43562589385243126be13d827504d24352010c021135d4bee2c792faa617391c6fc86ff1ca9252e721894aa4271554060504da09a3862903c5550ce9462e90992070dfe462a96ed2dd261612f42578e0ca617386425891cca5f34b4c70c91dd094a474a660ccc102a22ec28e5d2f923954c1622496792a6d4bee23c9348a3c347548a986b723c14be670a849f23a14bcebfd8396a5df4b4c87152dda3ba384c25b91c8a593207c1435295a172425caa04e259c4a44ca92ac59313f210c43254ea9a8ee43a48654c1f8ec616ba3edc4470fb52f16276969295f35ddc5e24ad3afd635b48244a238c8607c496e49f98b26515ca5240bb93f202ec505c61515bd27e605d8617223e251ca4a4959983e1ef461149258f364bc205dc7c301764bba3b0c2272cc502ee05d879e8e530cf43b087a0875b1a0c4b540bba92a1e6c1e58729019202ec1d6927f1c3201f488f40bb8f360f2c1d680c90e52477c05d83f30afe24d49a7862126324b04c13969724aa361c856816d1c310e8e22c9098817702ec39480c90f860e8c3c083ad0f4223e441c89592ca10e8e1d687c30f021e8447b88f9107255641d18af92cc50e8e4218045124a0c7c1d181512c592566b518a2281770fd439487810f360f2c06496d50f4223e441c83f712b20884a0096630176521410891df269e18849ab815f12a102ee1f896d50f360f2c05d821092b31ca43cd80c907965b54ade98ef12b102eec0280c930a6461cae6951f017525668ef86af2212454495d89f8909b091c59847298f021e6c064895914161ca43d088f9109a4bcc1f687c325923172505c7c325e625643c080c9075a1e8447c88c911ba538ca9a844307da2b4c94a98e509ce282c3dd83b695a71e041d687a111f22324a71879b079654d4221913325f2447c569982b0af2639495f925f1d52126424f8e12a5f3189c8ef4ad3a23e54c41128ad2a5e70fcc4ac5295844a2b544ec8ad292b31f0c06487812daa1e8447c883925f24a544ac80c90f021e8447c88c910720114979495981921e04b6a87a111f220e497c8925113a4bec4ac8d8b29ed2566519895916514bee06487812daa1e8447c88c92a6a110c33f879b2c9e20e418f970aa5f30324b6a87810f4223e4464883907ee4bce9798adb2d462cba979d4e325c3089c1128ab2a5b304ac1a2529f8f7630aa511d4f70256288a2ecc5d9093e386294acb2f0746298a947c12d025e28d292ad1df202e39048e350cfa07a6244c4c8fcb1c9e05e486751c7b16e19d2492cb2b0746297a1d9d427124a0eccc844d998d063662681c76b238d17be3c985ee9917322c681500781da401a8ebc623287d175e3c285d69a3f00ac68f465b8a6e196a847c0f723ad4126bf5908e822f16dc08b43a3874653e20dac1ef036910ce21990489f2f00c47cb4e9d811e) (q (ReplayFast.packedGroup 6 0x10441e58bed2f5a5a848dc900f316a112c660470998a210cc38488df129210441e58bed2f5a1b0c88244db956232fc588933709b623124a4d4970866125405d48dfa81a5b6c22c903e918b029473d471998222ac467f933709b606647e8470988663144384812508220f2c38c8bed2f5a3d0c551822522091c6605d8495292d1c26628944319a51b0e26d87bf170e2b8a26dcd0f044a2c4224ac72f0d161d544789691245510ce62887990866125426d863a8d2b441c777463b882204fc69083cb009a09543048bed2f5a1382304c3bf04aa0f2c20883fd09c34fe488244db8f3210cc62884db2786252400f805b0e323cba26dc799086631445dd8495827648a44b18e7887fb2b3c4d384950f76112c1fe4495959e2b0c4ca8609134d10ce31d8c510866525c3cc8c95027e4c44026805b24a61a543bb8709092a1382219c4110c7631440db879902760f2c26d843330e61ddc4b1843f0e1202ec4a388c52f5a322c3fa4433978610cc2da867928624e248a044db82761e6458689630eee165421985b509b64d2a31dcc510f32334c60680bb0d8633a49e18ac53016095446f863b269e15fc95b4cd3827642e49fb86ac93330c0c8bb470993321a4c384934c933348c44cc4c5187960d6a606c68518192fc6c1380c701a60354aa18bf097fb086485c80d304a5252685c894897e3493c0cb4bcfa62e1d6a51fd2bb147d2f265f884ed17f92f0e4a3953c97771a1498e807e89b7136c9994bb1976254f251fd2bf2109160605f80bd003628fa26dd24f019e1604b7c84da976b571c33c4bab93e6376412d8e00916b3aec6358ebb116926e64dc9202970f089462d4495b12e125258acb1529c5125624a8712960f111423c8efe955b30a463384ed18a1293693093d693cb013c4f042cb80aa0b2a48ec4ed19a51e2605284ed19711afe3c482470dc21afc75748c581762f9c5668a5506062c1a45ac30515c5173e3b985ce8f0f62a469a47198ee2279435646c381761e1c66e891d17861a043618bb5170e29345e78bab116a2eea361c681155a0c9c38c88c50dca1b0a5e1cbc31a251c66123868111aa231438c86c3909e1b0a3c3cce5176a1e1c5e44ce58f121e2c6724d1188622c2a667d393074601fa5e6caf7014a32a248ec0bb179a319c48e8aa8992b4c449b88c8b2a7a43523b4d17322521da412d9303236930160528cac88cb119452a4bb1a0ca493a5d2c151048e39f2553c67f044a0c0c23290ed17e124766028c0891bf2a7c53f8a9514aa2a9c5268aa92e9a13b43c388de8c772b141818bb1160e2e941938c05244a247431d4ba5974a2eac5da8bbb179a11143038caa980b33dc4e58d10960f30145c38bfd17e2302412384ed014a44ec8788ed6958b2b145838acd1456272c57e4bf58df232525d8ccc71762333c4e58bf4961b02ec58650df91c6437a8eacf99202e059c70c48df8d02237a86ac62f18ee43548a0474b8e960ad287dc7c51a19374ea4b856b0eb115a62b4852a99f7603c6504695a622348434a4c0da7aa1ab2556cbe70f8a3032361caad181a1b0c5e78dd319f517668e991cd0bb2438a7f0c7732132119c3564e71af2a39c217dc2fb276d3f5eb3a87769e5f506c28396e301be051c3234f238ed61db49dc93b69e075dd4aff4e99ace2111cbb549b9999626e2683d1d525212f2e5e58d0e8c7718ec6024cf39fae341a31dcaa719ca33cc65b863b160d39e681f8f0324652c3667487c5161937ae74c8f2f00113496791958a99df02940048d2502ce39e2674cae314d22e6c6148c4717ce314487d8c6698030a4425595ae97871f146304aa39546316c5e18cef1bd63002586cd1919762f3c6748b0d155a33ec87d8c0c916b1c6445a4f4395c62b345628a2b1bd62bf251fc0cb036117f601a8a3f022217f26d1d7bb1e86368c0b38fe0a69719cc88c934b0cf14fde2db8776a7db05b478a4f5991d63d629ead2db2b95411605b80fd2089138626f8e4109c14f4e3cd87bb0f86595497884ed18551a5634a962aa783216438853bf8ee24edcbd093f11ac6191a296c02d0136031c296893b0aea11c227ec96309fa00d29dbd64d2d96191a2bdd3b70af54ef601a850304d5429609b813b006a4b6c85245f18be219ca9dcc2fb05e61c429dbc77130694ebe3cd86ef275d4ece89995fea75f5a348a053a58e5e1a2cb335045aaae41129d0d8c91abd2e1664d8c7309da321a590c3ff08022e12201cbe9064e2e7211ecb210806059c11e539d97da183c4ca539b8b724dc29ccc0e104b14e467d2902302ca42d29c4c94b0b7615243b68d229c373e6c70d8179215d4cde676815117a537266e493371abd2616713898521694dee71390b502f23e928f1d4a322d61d4a821cf352d01369e8f19042933360943aa4185806626620bfc17f1aa206147a3417f82fe05ec6d353759ae60d6a855d359248642aa536ca6f14da29ca8f1d3751c3612ac8f15375896e127470e4177831205da9b8d311232d4da63979047269b60843aa50ab8b0a1d6a832c5810cf13f968328fe502f605bc78e4fe59e8e05a47f2417782ee3f92852c13b2155104e2098492874711a41d147b58f6a0d6a5bdcb7b080a10045eb4b7b96f60ffc5c54fd798020a345814e89a6d217022cfce890b3e191a6d2cda5269a42927e6cfd71f994d56235894aa3ff0384b2b51fbaf8a) (ReplayFast.packedGroup 6 0x2fc3cd834f104e1eec3bd434fa23e1e6caff8611069d23b638b8eca817f1a5c05f86f111da0fcc3cd88ed00ea088468492570f761e7c88383ab0f0228344e786a307da0d4c1ac88cd08223bbca7a88fd273a1e82506c79b2bfe28342258f0491db02fc3e186f12daa1eec03a82212ab208e405d879b0f3e525c476831f10e22de4631407580f201d493349f3808a0fe203ac3bf00e9252622585ae80eb01d405fc7c3253d01d64a48075017d147611282b880eb1e6c4e794970f761f0c03a80a307e6441c57282252a2a1474468855b10660aec17e875a938b0294a9240bf8f3601d40519629017e57fa4a4c0751292028c3dd89c52ca21f0cb1483ef15ca273c4ecc12b1f9d273e3cd8447223e24fe313893e938b01d405187bb0f3659443e195ff1cb2112c1138e4c907704ac307877f107525263e180751292594405187bb17d21fc463449498f8601d405187bb1672089c476c7bb0f362fa4a4b83211b122de422388ed18c524fea18949680eb0efc3e186f10f3601d419d8227078a442203ac79b0f762ce44e783ed07e601d2476c485223d237e3cd877b8f861e7cb278c630ef62b92179c0dd05e64f0246ec0a509da3c3220bd3e7289e105a443c12f18f51afe33e86be8ec31b847374501805a14021d0c3a10ec118e60188638843f1a3c10f4139826a04e2424d2890281201e3ca90668f970b9c60147b581ee366a3c5c3e313891b360dd86cc8f0f48441cd477b84523bda3afc61b0cf11c661138aba8e1b112c2238c7c8e13112c351470191da11ea37bc2271ded19ae3e0870c886715fcc804079ab7a10cc03c42e982ae37c20d3cd630ce502ae07680aa80f31e6ca4b940d05d201e43cd82110d521abc2bf845308c219ec344875326324c8438b855901aa037c9318671034e40d4302877b0f4223e49e988dd0e024bc2269c1671fcd0ba6174843381b25b3a174c2e90cd6134c8bf42e98f761bdc06c807905d21dec3d088f910721f0c5f48b39308e29aa174c66b0f761bdc21980d90f360ba4b4f940d07de01e437b877b0f4223e444384430e124f4c883851a8e135034335846912c21bec85c86a885d30f3417446fb835e495237bc66b09a610cc06c845e8d871a1438a92a730cd19ae06c96cf0cd51a563dd8c3a8cd7282c33544178f2e105c5c091748cd701e406c834f8f36593caff834f2c5118ee07088488c2b27cc5d58dc28c131dc484945db88d2116494a4581927e50f4a2a8431207d136e32598950c8d125633a85dd0cf1087e199821e85d31aac1749854885b1644a1690c30859117ea7a8fed0b22186c216d6b3252e04f21dbd7a51ac60e421b6c24719a10d3e098875f2c6a1e82196cb410aba2d1218ed6b3207d082e4ca864d08f22b0a0c7d1052286096c8c94153980e5a020a6c5b30c365ec206cc3f301b1051e9f8930f028d03661fa95bd07da1abc06c845b2a4601e4a0693c3054e1eec3e19107076e3b8a06cc6af0f7601e406c940d292a054c932879b029a110c68893e70f865a04aff965525e230ac6558be882a71e6c0a683bf0c5e1dec3d088f9113a5e3c3cd911f0f8657fc61596e11891053630b861518f903663dd83ed2b7a0efc0a6913301b20efc0a69855027604dc35583290ed642e45fe80d11c5628e20a6d5bd08ba1164a0683b300f205342c880d908ba11a422c861b02a64a5c5f89294829b110c248818f207e110c0c785930ef6548c92a8c2f03261e849f8879b0299063e8bf877b0f4223e444393d30f86441c28d8c2a829b5a0447c88070f86447c8838c63189207240e3847902ca3a1206cc3ed0f36036403a83b300f202ec03f844308b61eecb40879f2bfe447c1d587810c221e8447c889d311103669c980ba817f036430a875d13b101d603a84330f861eec05d92672d021e7c8839497075630ac57280bf044a053461d844b2a2a231c46788d111a6223441996930572139c144871331c61c5c7378c62829b186c5da83cb1d8102fe92386fb0de21bdc88f93a51a1901e6a0680c880eb0d3c03a8079017e1b0c94387bf029a3c0c62d40bf80f201d41a780bf065a1dd436192870f7e053462d845f1d31027e65180a515e101e61a78079017e10441e597ad17da34ac3178c77237d01e605f877307461ab203ac34f017e0cbc18e8c11156232fc58880a500f2027c03a414d88222fb476195232215027e0af84db30261604a9194370e3101e61a78ab1197e2c440528c11017e0c7424a807599da33642c58bd30f1628645589337075219ac09695170c16226c4528843114e1f2c3fc880f029a0db42ed842d031e0724105854100ea01e404f4495869e02fc1968775199e0e8c15385c13026624430444858e5e5a321fec25d24ea43ca1a7c433017e0cbc19687730ede02ec1a7949725220ff431d8787208d0ff605f832d0176525c9b480bf08660d3c1e5832f02be0ff4971895087fb0efc1e5841107fa1a521a7c3bf017610cc05f9497069e0cb43b9929107960cbc0af876f0eea1ed42de84852576497c36c8c8b23a910cea0680ba817f10cc24a80be8c132ac465f8b11266e5f8c0528e7e817f3144bd683cb082204445f6900f266e006c05f92871ddd1256384843318a2006c01780bb281a525c24a94970c123254462d24f0b07160c080875a8e1310cc09b8c50886710cc62887091292057c09f805b2b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330410683ed18ce0894109828111c6495c4a6843d049e4d7c009805508ca4efc2b78cd9298a233c50696810b13228ca8b456f8a5e60ac2b993850ade1b3a232c21318ce168cb2c841919b2482c22597252ca90a061df8bfd18f61a5c1098cc1044a319c1ce879506520fb4120942b024a215c988824f043e006c029805b05024efc3bb858904c60bcec15857319290a061098c6719ba5964131caf119b1087e63d839d28560fb41df8bfd19821e5446f922d02225e8439e9817249e5af41478281049108365fe83bf1982062c06b879518f60ca434b839d07da0904106822106b2238c92b8e67129a10f49af8e8d00aa59646338cd9043e1bcc1dc8c20843f538cb409655118e2a9c46d94d717cd0836194942b043e3f548b6418b98f60fcc5fe8c7b01ae1e541f686d9292d035e63d83f5073a31ec106879706521a5c131818b07e6035c92b8a4d04f63aac958943284f71dc419497d10be1035e34b83bf17fa31ec13d83ed0f2e035a13dcd010ef5062e63d83f3077e2ff41ce8c7b041a330430d8fed29ea098c3cb832907da0d645d89541214a090410c83930e7a605cb5e828f03163b22131cc7b065208343cb8465073a1a5c1f9827b07da035c4718263003a4a941cb839302b24e0cc0b88590ea9098e8318963072e0e4c179890881af0efc5fe8cc1044a31ec194839d28563484952826307260134c0b80d688cb53d409b85911fda26aa13dcbfd292d083663d83f50419084e1dc8c38841b2ff41df820d0426333c63d83f30d2e0efc5fe8c7b0ef60e741f6835904f630bc9888d210eda4a94131801b00b6014cc15873084f733041f68c67044a0d643bd813b178641149328dcd1d9a336413d80a508c91dee45a83131955084e5fe83bf199e31ec1f9820d18f61a5c1ce83ed06b2084c6068d210ed64ab4131804d04b9098e1df8bfd1982089463d839d11be04441c89383302e493c06b4213841a0efc5fe8c7b06b2084c5e18cc1044a373413d9101258223cc848816f1ff1084e6608697116a0c4c1128ca8841b31ec1948bfd077e1a5c1ce83ed06b60fcc4719257199e098ca4b8213181a1db43988579121208343bd4909921226e406e8db08e63330463394e5119e223466c8b0b320e57fcb2a968108962f12109ccfb003a084c106909f2fce1db448a92652e85098e1df8bfd073a31ec1f9832906b61a5c47183ed19ca30343b589e50e62007410690df0e6626e4720857f042a31dc13149b9a59a2426484839103ea19d2398d25711c608ec956805500ba60ac3988e410afe31dc4dc4731a1de49e43888d070e622b147fb890893cb0c4c4f2801d041a437c67489e093cb08ec95689e499cb31ec194839d06b61a5c1f988e307da339467d801d04260834bf3876d122a0214a4e92c1302e242267dc8e3047601742e0876d254a2532672c39d0626339400e820d21be5274674cb7f249d339611d805d009e17044f08771255933661dc8c28999f1b846674cd387da0ca41c983970e7a605c961875a98cf0ee46334ccf87723182660c3b915c532de1dc8c6a99571cec65548578f2a215a655c71b236d32a66809100992b0c4c45a8c94895b1bcc2564c95991a440236cc4850db131ee5fe973893ff1e54823922f13fd31466e6897f22012c961dc8b24985f0fcc6064c25acfe56921dac3b9076a2cc255dc30906062aea38cc2250e31303619483f517e20d6c601c8e3129a4ac4a5c839501ba05725c0c3ed17012c961da8b2497fb1e447624bf19a4214a629497fb22be2532294c395072614a447948eb801223ac1598f7c935f3d6c13d8d4684eb43dc13d8dc084df09bc13a8d4c81af26bc06b8db697a75acc78c4bbb866a60c25dad6b3242d2eae09e9436970f04bc9824b41ac2658141c88eab05f63a2a59dc8c92e092c3659d83b118252bc6b948948958b4e0c9dd8eab276d2a8e99c846b00412836c7b8c4685e3015417849dd997e112c66c470d8e1a5c6a4e7ccfb1a2d23f66548479196d237e9e6942a90af5814088894c8db3638c92f86d88f3f040c29743bd832a1054b6580df07791e06194802901a238ac937477baf9652fc3ab47618892111c61242f38b0a0bcc4ee469181ba037c3a2438987120f761fb80be87570f746454389871215e4a4a43898de202fc1f8879b017602fca4a83f5078a0e2488f83ab07bb1a2c4d943ab8d2248dc99c897f25f10e26a4a8947141602fca4a80bb090a0fd43cd8389078a1e8447c88c907561d4c3ad91df0e624b047db867487571044940844323865694561434f9dd60a0e0199648817f1eec1d5879b292e0d3c05d80bf07ba1eec3e1879f07e615e49158ae5044a318c308867d048e231c42b828311a60bf43b086ef8e2e1d52308cc631d5e2b9227cd1ed0d7245821a7c79b292e0d3c1eec6dd0dde02ec05f87bb0f860f7488f440385fa4ce21eec82718c50d3ea4a834f017e02ec3cd83dd07de0afcb6884f9008a251c88f92990e2e59543dd87c318c6100c624867d25f513e605f80bb069e0afc1ee879b2caa57fcb2787bb0f861e7c2c6806d18c50afe2bc872f208e0afc3ab43dda9d215e427f92810a56015c05982cd058e1d5c6d9826b035621621c4c7810f3d0d3e1a78947017e02ec1a783f929d215e434b83890f76237c39798e3208e1d5c27c83dd25824d2499243898b260e24940434f8176) (ReplayFast.packedGroup 6 0x25cc503897d173d13061e5936d03011286070933086c7327c4ac418186a60602153ca6d1c35085e10b8d252161085e25e84a31c3906061d983f5042e060415380870206036cc0f85c309410a9e1f983ed042e0f2c0c082a706c61e8c1a38213098215e475080211a3e19d42d38d2d1fad130623585f10ab610446d38ac3134e2654567847908921b7c26045f1804216fea34867486c7085c0c082a708260d8c2bc88e486c7104c9aa421787e60fd410b82a7079606041d9846b24ca15e42d38674842f0fd40c082a7042e0f2c1aa83ed122e170cc77819706c64a64c1582ef262d0d8e3268411032e16fc96081611c362614536836303f65e1c6b845c392fe4f743ad436384da09e486c421787ea0d8a0c0c3f5042d05ae74a816b030235fa207c01b267d085e10b82a70766103c02e931a881f607c68f82550b850ece1e58355122d085e1a9836306aa0fb410b93dd31324afc04380db010a0334065801b081e06c41d9905b0e6204521d9c64d1d2e29dc7319390842f0d8c1aa83ed07961e8c2f883f30766627c10b89f10822369c6e486e9158517c61f6864d0822170cc4f825704aa033406e801d005e06c41f980b71b923a5c9a245c387e60eca2dfc97321690ece189819686c70a9c1aa83cb076616fc1f981a311c6057c1b145bfabc216fa1d9c5c307da104c1d985a3810e040c33c43b392962744208864d23e2444413c8e22854f0fd41e585f10b461b641aa862906a60fccc77981f1a3e503435483ed0bb649943b882a71fc6342c93d815f1aea0ecc20890c1022a01f44408dc882474f8409146d987960d4ca2245f187e60d4c1e585a306aa245c189981f1a3e09540cb45db8ea660543ad45a386a61aba1b1d8032f322fac4ef81fb06c514a67a78daf02ce3fa21d9d0c1149229d45388ba5144906f6ad781bd094a0a421d7c4930922033cc6d438fab2e472a174cef31a5e127c77842b197a61242137c06300d2383a134cf931a9e127c7c8421fad6604f484b915e841b03bc721413ba28e15048a740d9b04e02644e48a1f133a253c06c83ff133103663a08a1080ab083406c813b18f61f9402a40d9873a31ec02a83f302761e5c10c80d927864a9466942198432016410f40d9873a31ec09d805507e60c4c10c83ed07ea03641348cc1116a09bc48c8d210db201fc35682a70e361cec17491032306014c1588eec84df1e5c357826f2092176c7e94269873a04ec3cb87a6843f08bc1748dd084330ca41ad822f046a0ba46a5413b82761e5402a868318f60ca410c95bd2a5a08bc950839d07e65c5c6b981550be20fb4c0b96cb0eb63904339405580aa31ecb8b852884330e7409d87950f4e525a09dc13b07ea31ea0d4c7bb0f86084c0d441838f761f0c134413b98f6060c1ac818318f6086409d839d043e0ca4a218bf08277060c1ce8c7b04320e3c5fe813b26766124356413b873a036409d933b010a1ab42dc977f075e0ee43bd860d188d0ebe1dc877b18c238ec623421f88ba087a1c7cc7b0432060c5fe83b3073a03641f9933b0d5a116c317978f10f909a62d18c62835330ec6318c4914d6308c0d48b071855084e8b58493294658920c1cc7b06520e7410c835b046a08bc5fe83f3100e0ebca4b978f28620efc63d8329073a0d6c0d18c771a1233041098cd90772060c3bd8a6904d2111405293cb1e0109a663d8329073a0d6c0d18d09303a0e3c134487d98ee0c4c45a8cb717ea46d2403cc7b06520e7410c835b045e0fb45fe83f3100e18bca4b934f254a2a2c9ab9817072260741df8268900f31ec194839d04320d6c11a822f07da2ff41f9936f1d0e118ca4b92a5100e60741c89817305e5932403c329073a0d6c1df92a51a12068c134c39d077209a453447a991e249e4683477b877e308210ccc7b00aa0e7410c8529877e0ee462d421986521e44617877b0a5204dc4a682190f521dda3bdc32906b60fcc60146098ed6182236cc46108a61b6484647319bd60a4424c81bd837a41440de8e9f1e710ba63b886870f2e425c17480348db3055c301819504a5180e3cb8bba8be346043bb45a38f86447c8108c4908f23c2a2b7c39d0f4e5ce22abd2c12d2e19b22a7d469312e124421c864488cb1e44af243bd980a2bf2179c7952a5a56f484d805d31150a06158917a84f739d4bbf86a684eb153c2ab426f803600c40ab859d077a2e8a131c56b0a5d090613789ae843f4cec356405580aa08361df8bfd10f9062eaff92f115e259c20a3c5790e59035e041825c80ab31ec1fa8c7b07e6062c06b879518f60ca45fe83bf0d2e0e7413183ed2e6233040a38221041a087c02a805d0482166432f8ee927e2201c30142418426319cb2c8cd90896531446796812caa22345e2421f8f2a0ca4831937d04f65812106cc7b073a399434597f104f63aac0098950828f0efc5fe8c7b073a0ca406b818b04c63304b98942b024a09d410f805300b6051cb2c8c67044a084c106858d2ca9051e19483ed0f2a50fc32f953f1dd22e046818146843f0e7406b879518f60ca40c5826307da09d4120821e84eb0e7434b8c7b01ae062c131942b1a420efc5fe832919825cc41f687950d163ea4bf88f25263a014c13d8225042650cc179981719b2112c13a426386523b3a0c5cc7b07ea062a106c2630425062e63d83f317fa0efc63d818b01ae1e541948697073a)) (q (ReplayFast.packedGroup 6 0x1a6428b842710be113c35886b710c644dc3eb837d298221e49f141299366028c95d8a3f13322702024d1e923da469c77e89690092109c981808d1f4a4e440e189bf06fa11343e9916102521f1a4ccc17b13721abc4cc49b9936606244dc837d04c245524e0c9b303124afc00481651d0209841be8ed4936706240bd83ca93331a6428b8cb2930b46940b8900892fb099c88a4879a9d653cc4ac418982f6062423ec055077e5eb20c4d2bf1dde03a40c493dd257646f48dc80430a2e11f47f28f8f137e1f5c3ee886b10c6226443c8087010a068c06581010036606c4cc4879892e13448e191bb084e261223ed3dd237a4afc77792bb2372145ca9e804d092e134492791c3237603340808535084e464c3a7828b112a21ac431847d13de1ac4c6e94b92209062695f91bf02fa05c47c7900f2a7a013498481111032415446584970b8a1e5c06680cf0202040c8c991bd031225f48dd8535238634c40518267112a450c43c80130c32169448cc8df2d0d062624b84870bee52a48e1800b138105ee48c817b0312032c4e489b3237e05f47c7953d2a2641524e4c91902f6062408191bd257e2724080981b1dde441495d91b927c6145c3eb886313a254f426891c32376109c4f749d192323f94a2e815a93330574ab185c51eee46ea0c4c919257e05ec77789c9220a021c9278051009a46e47c7817d237e4f7426891bd238646ec21398ac82f7246402a818902f62664927804d1fca056c7d1499980aa2464065899902b63f94316953c9393246492281a29383464c777914323821d3c04689d0936726649b391be933301540b7818902f6407c40c8fa292fb46fc77791bd23720c5c8dd4919923226644be49afa3e25ccc0be81711f4a41548114999aeb6068a4bed2bf133226bc9ee92bb12fa26cc4e0897f2a7a021400d89c9221e3b0c87a910b12c602343a784af06fa4c7c86c911313a3019c16b87b493931a64139919e93835d6c48c49b392325d6c4be83c1123226644d792bb2db64f743c6897f010a006c04380cb2a7a522c941815d01b6258c82d8c79167e09cc0978f8692fb24644cc89af02b626cc4b1975b010e0214066801d04a225f24dcd01902ca3e6a4d9cc75123126be9b68918854f4444153817106fa3fd24ced15d02fa3dca4ccc9190d624afc77e91151332469c159825b22c224244ce91ed09a2036ca9e85eb272124268f8890902e20df4811499da57e3bf49ee92bb23de3d9c8f4499992320404bad808692332464a9e8087010a068c06680cb003a006c129948b02ba4e444b1897d84c225f248cc62d12312616061844f0db60a2a4becf7302ca3ffa48cd53b123125d69708b2f04462b6a48cc975257e2464747891527d207524bac975009e068c927862d20c925d695f89750f464f7495d862d0c4654f40438085075e0334065801d0036416c129815d272225f41cd87730662243c3558e9714e61b8453a497d800a0f0a4bac7a529161e4448c823f1d1e24524b9d11102fa3d7a4b1cf5f02ca3fd24acd10f21ce44347618ff522162a0ca75814e854f0a9c8884625a3e205f47d2415b847e189404380850196006c0ad4919810e0214a9e80cb0036056c48ac91502ca05c47d149159e3a05f480f4909a3e2061c0be81711c4e3e94c53902291df17ac0af487d90fa032439793ae90fb0fd41fb88ef0f3621f405d80550d2e08e41e6910891df1f0c9704881867a593a43ec3f110fa0fdc4ff487d8d1612144d94865877e0e22403c20f07da0a84a5096068fcb385c3198d8c8ef75a0405296708e834a6c26f46d982e205d46da45f1aab64f243a945c3841e0a84a5088ef300914ce36c849d096e36aa293c28d056a50a4b8844c188b608421d9d25f22d65dfc293434784524eaa154c5172482030a153c17102fa061c7fa8f5f314e36fa079c5330a2203ca145c49910c908fe0af816100362eda10bc0dd042d08f6c018beb047a3cc40be8d64847b2facc628d44842f032c18c4025804a2702002c3f5000906060c09115234e09c471341818ef637fc13c90f4800b0d4c1d983ed079613040c0878d000a021c06d808512fe4f7406680cf047e007412887410da628fc3ad82a92a8a4e8a002c347079606041aa84c1051608f41f6878d07e6001468f846b081e4e5c0af80571e26323c3bb868b054e085c6858d7508220c4c6e48da3180204543bd42178822085c33a42a7ac1215e42088217b17206f408a821726a100161aa83cb03021304145823d07da1e342e185f1054e0584b7480dd01be00149f742a78f1a17c41f6828b054d17c6691917d240d170e1f984110b8600846d382a7022a4fa479a85792b8d170e69193cf22fa5a5c2f842a78822369c6e486f3159d0a2e3c686af2136347c12882f901c24ffcb18423d868e0d541f683cb03021e341f9823d08d6103c9cb805706c619342089339258206c474b8974847b0d541f983ed0c9a10441e581810f1a08f49f498b702be0584b74801b0062032c3bb8647016e3a5c3459659054d08f61b1835507e60fb43268411079606043c6823d22fa16144c296b506221dec6d1423d86aa0fcc1f6864d082206043a9875b26320a2c9608311262e098c33a82a722323a5c32086431ef208f42e181fb182512ce259917d12951dee139827f1b7d1d063bb8a972d851b6685b84ab1b5117c689f8aa28b87) (q (ReplayFast.packedGroup 6 0x6d483046c1819e031c21784cb006a123c93486c12f4d148e89680fb1baa42548a8827902f237b486b8f71058a148a2e6c3e3020a452c072855f0a263b4c07e80ab226913c6082914b229e14dc1f180071da603ec07e9135015637540319095020a452c29b80e511220f940c38ded20c252b48a6406587c60414055914a800f04148a5914f0a6e0f8c07280cf011a001c7fe806503d21f7c3f488911186157c28785170a2645148a4923b0c62195c2e285cd27fe4532003c007212912e644c80ab9a624542003c08d020a452c8a7853707c6033425c85c5125221740f380630002001c6ea8101226a1cac8a48513015613c415582b3055e1bf486b940722591cae0318dd5020a1cac92f492987c604148a580e5019e22442af85170a2645148a493ff24be453426581871ba912e68a781df011a04148a5853707c6039425c87df2e422244318855f0a1e144c4d944b987c604140318dd50e56274c2f5867687c704148a583e3229a12e48a845639ee224a48a443e3892e04148a580cf018e26748a884bd095e37548a2810101f6014421793ff2bde44d47699095091e17142f585df229e1d3c0ef8ffd00ca158c16c82db05aa450c8a9912d0d824f6c1f190cb135d158e082914b0a6e023407285632e42143c2898631136748ec8a449af85b24ae48a1499d892e04148a590ff228e1264c0f9144925306ec0df9061022624a2082c1031baa04147b79134933737b40bc85e724ba3dc24ccc8f31ee126164df8f7090a742546ea8ded02f220647b846eb8dd6214a4bec2892e3125ceb568eae92d358e410841219bf236740908d3e92c71e343c9862e92b3181c9514801a12e200248ac1af277924264518c1e91d723ac51a812d167923ae947812b14dd22be6638cad088a321a43cc4290a2a2a34b9680a88a97152c8bc486d8b725a1a42fc85f10da40b481d486d893a128c814485fa06640bc25790248faf43147dd81791c7d1f1e4758f588f3302449d447258e4a13c22b0c7490ac11e1e3c38b67044e2af23c3cb67160512260168489142d1a6602a8d3c8ca7194c30c46718f224a0a312c3c1000910162028be28c33320c60b4547851a2d2c983447f8f1a5c5c23f44e38f2a5c5223fc0050f4d11063df8c9087472df468643618f8a30aa180d8c7246a19c216bd199237e461477c90a9202a41ca153c3c30f220f32116c76b0ee61e1cbd041ab9c16450c13691c2829b0cdc1f540f581ea026c3ad87532632154caa286a70d52520c218805d0596141c7c082c902f63ba433a814d20b2198c6c38679035650040a781d50b7252120d5d22b13360d641a981a500aa1e6492285a6834b3e64856818982f238620bdc6430ce9053607a87532a8a154c35394830eb61aa416584311f02141c915814d288e10ccc4b809b26ae138c31694bf0592017433a90590cc611f40bd823707ea266c1ac83530f32301c051967282f700bc930822f16de1e620a6c75b0d52026c4a392430d4e1d4c9a982c90aa619d433c864306c216e4108847d029e0e8c1a9814d180e4b4c0518a78829f0fe44de83ea81eb026c2a396bb0d0a4ec4a0680f5290610c402e857f0b0a25ec47894a521a606940d681ab1ada00d411683f8825304a40a78e3f04ce37620a7c27f04ca45a2094d1ab1c0209b489c40f78eee498408f90d081eb026c34280f511e2400207ac5472762198ca4140c3af9a030c13f826d226d030e6ff82671bad028664b8ca10e46326a024c0c3009203d44d98189257e02848f48efd01ee54f4936810323de25a40bd82a7222a04a48b082b3217613441be87dd23da408c44c814f06020a2a0bdd2bf018602840c480f724da040c4b491ef019e031ca9e84971dfa47a402480f51366004c1ab916100ce0b5c0bd91ed09a247c44d7817120460e0408893d129523ef20bdc04d0086109c29a890120f6044cc4d813d0b4a06ec22640f7818602848f492bf1dfa010c04680491366062431293911f4a4f741be81c323de25a48b0938b00ce0b5c15387d303ce068c8fa84d1088247b45a6907a8143030c02480f51366062495f827304ce028407b801322aa26747b98ed50386068c268915727ba11fc3a7851727164bb414540f7a1b20df44b140a18092099c13980c301ea0bf44d9818902f64afca9e926d020611fc3a78b4f1d86442c07b90d90a2e13441be910d12b20a2ca6088950d62028223fd10f0026456a153c25b12f904a6484916081ef0a9c86c40c381024aec33c40499366062402480c300a2607c04084cb249e125c0808985234a468c8d391a106fa05f40518535226e3e1c35b811120aa171423f886d04c222bc87a86190b4a31fa061c04913660624061930326ae24541be899d12e6098431240c380924afc772919f130a46940be8f8724da415408191a3062e46842fb867680934afc9ee92bb0252125c268804926ae004c8d18ee5233e469c8d0913701ee14d435b82a8809304a426892bb03124f744d992bf009244548878ec321ea443488593030a2e258c7af89bf06fa1f5c86c886b0d6e030a094d2bb27ba4afc4bf953d010e02148d18ee5233e3e1c065801b0a2e05944df90090fae0574ab1886b0b8a24148d0404983124f744d9804923de468c9818fa102ca40741be826122b501262688497257606249ee89b3257e03dc024812926063b948cf91a10082) (ReplayFast.packedGroup 6 0x195c163906081e7046ca5540b381f637b2021c10701e6425400680cb01f63b4c02181bf038641847b8890f009b01344bb404381664514082914b01f63b4c079800d008642540ed938b0fa61fec0da886103fa44647fe819d20c106d6080913501e6003402190950ee61dbc0659143083a297c34d83b71ffa054452340f3816645140068043212a076c1f18105229603940dd8107020203ec89a8ed30a2e4e2c3ec87dd1026226482091531b3e450c20e81fe81670034021909503b60f8c082914b01ca06d46ea810101f6014489a8ed3011a080c8a695ef09ae451c034853503ba09f41458f7103aa00fc07980a70fa602cc3ef914305b6367c8a9428b89ae54f213ed095036a375402880fb1da6080c8a681dd09ae57bc00687730ede0f8c8a886d51cc629d4373976f1bca29e42d3955683bb003406581bb037e070c8308f7127d616e4abc41db83ba076c8a188611ff9080e84a8043001a1dcc3b780cb02e21a6c7fe41b580e6041e021800d0ee61dbc065869b1bd903ce00687730ede1dd406682ab055e0a2a021c1b5212a010c8a385e30bee45340b88ffc808703cc8a280fb1da6010c082914b0a2e1714482886910f61f5408341b581e64514082914b1baa06d48a38ded0bce453418b82031da506d62f185f71fe103ce082914b01e614d48a395ef0bee09f41c881b5228610bc00683e3018e014426583370c990a2e841912c84fb04148a580f30a6a451c2fb95ef229a09f40dacff11ba903ce0da914d257637540799094836b06d413e8dd5030e425213ec605001a1dbc3ba80c700a209f42ff842f066e425c95c427d801a1dbc3ba8385023617dc2fc41b5a12a450c0da8dd500a209f495d914c84fb06d46ea8101226a0b641018ed3011a171400683e3020a452c06580c702fa05c47b88ffd0bee20648a3909700d21094380420381f6375484a81b581e61b02006c105001a19e2083c0fb1da642544df8f7101ca032c05481b5037606fc318802394124182006c00d020a452c0728023228e041c769827d020244d484a8297228a145c02191510e9e0a2c44a889310d621ec3ea8905036a17141014297a57609f6032800c836b039406589bf0152404c2b14107801a03ec03240f38bce05b47fe40b3883a26946c14065a12a266c6ea402380463b4c07d80fd13c1008e067800d22a257bc8a285e307c604148a580e50a2e008c89a81011baa02cc079915300ca625c8a48a050e8e48f2079c5390ac101968a281052296145c04e800d07c603949ed80651d624522059d09511261f54291898480cb14bc82c4023801a04148a5809d019e45442f183e305fa1d3c01184d1020d008ea348d232ede1b1c3ac400da29e06d48a3800d1da642540468069020a452c29b83e301ca077c01187b50fc602ac6ea8101016644d2011c023020a452c29b83e301623754080913505b20b548a1912d00ca2254449886b10f61f5407991490856144cc378a8d09de174c83086311ffa0f9c0dc40f3820a452c07280cd0e1603cc85d90d7041e501c06282ab07ce173405640f38a1e145c7c08431228902c60ef8105229614dc1f180e5019e02ac44a88bd0abe159428785130a2e45248a294830c620a5a055c07307c604148a580cb018e21ac0c38ded02f2214c8a68f71022223cc2e287970bc2241446c9145084a016c2dc8eeb1231008e0348105229614dc1f180e522a602ac89a8101212a375405891490856144c2af8023112a224c079887b0e4902c68a980ab226a04046ea909500d20f8c082914b019602c413e88fb112a224407988bb0e4e196c6f681790b8a266213ec0ab226a42540ef81011baa04148a5853707c60394067871f0e420aa48a280f3112a22f42af86590a1e18c4a4140f387c6032c43585431c5217147fe8179133102c684a9153011a04148a583e30f6a1d248a840ab811a01a4082914b07c60b6c3a687b5212900360da914700d2453c1f18105229603f489a9095001a452404980ab22a60b6c3a687b481574524215909501fa44d407d8dd500d204148a5914f0a6e0f8c072871701e64514055850f0162157c011889305b20b5443d9143225a60b4c65906081e700f40798511112a224c011827d04e2218c43d82d5089e2c5470240aba292024c84a80fd226a01a4082914b07c602ac89682d50f6a02ce3a791508157015c07e80fb019a40c41629523280e55841fa97d6801b03f489a8105229614dc1f180ab212a03ec0348105229614dc1f180e5112a224443580b303ce0f940068ded20c211ec163c5c5303902ce07e913505b60b548a9912d0e1602cc16395f4816703f489a82d5225a0b6c8a980fb016506d68a784f1036a452421b872b1da603ec07e913505b60b548a9912d1f0202ce0598ead20611cae8a78105229614dc3f487dd1132019489a8101212a1cac6ea47e9a29e13c40da9149086e031c3f48dd5020244d484a82db05aa454c8968f810e16143c93990bb137e435c7b898e7041e2c6a3f4d0950e57148c0bc8f708d83061c8a645cd837e4182291d09500e6032c29141b5820a452c29b80cb0b9a224c43d87d5036a44d407e81011da642546ea8513137e3dc4291c1871bda45342f588f2836b04148a582d905b60b548a19153225a148c76985132176435c10781b5228a01747b78dd50d82261484a41b5a1b64e2c31886330376)))) (q (q (ReplayFast.packedGroup 6 0x360038dd5000200347b8817d229a4ed498f800f09b219d2007c001010d00360038dd50002232a003c07302f2061c6f68f71229a0444032914f000e00342f588ef02ba607442b80df20c24dccc4b8493228a452426686331d7e452a006c00700e6061c8a68065229e05e47b88ded022203bc8a3804120c2004406e800d004616942dc94a5228a548401e8427001e04f4b5980531da606fc43c844d0a2e45242878b512295003e06e807300020d6400740238222000409f814100b2003e1f98311206100361fa81f307e206ec06f80dd01a241848a781df022203bc039886d228a548401e800f02be0d74b9e83932fda1e44006964b2dea18bc769857310f214148a4400da28e109c01e81bb03e6450c06f80dd20c204ec8a781df01de018c2d281d31da6003443c844d07ee008c8a4850f247d003e0399521228a450c830813b228e044403185c50bc217b40068ed300a6003c4d5984e802301040398187229a019400381791ee237b4088800110a605743cb85e12fa20044769809500a642e401c83f52dea18741a780d6807305e47b880731bda061c8a68065000e01040088ed300a64932008c11102ba396c830813b228e453c0ef80ef037e00441fa804c802300e4088815d0b8a023c031800110da010c8a2939f10f221a443580112291013608880730002013409f8059008a4f1c818404d8b7244ca020c073030e4534032813b000e453c0ef81791ee237b408880ef00c6000404b81ed27d2607472d85c5009a3b4c0468041037658dc0d894a70c62103489697210cae0b8445f9153112e4dac2a9914b21fe4524289855e809b025caa681cd04ee1034aa580b8808360742e281ed228e044401c8041229201344368043228a61bc28a95a2808307b40888041009b0fd41f681b080830234c0e85c503da0444031800110da010c8a2939f10d221ac008c7d50fc64e2c16990d32295001e0398187229a01948a781df02f23dc46f6811101de018c00087750ede1dcc0038ed3011a00e4020835d070a0cc41998329228621b48a28043009a451c09d80ab0022418404b81b927e207b4c0e93f30376140486985c5014e3bac8a591951eed004601c914f03be03bc0df887900224522055c0dd05a61a6c3f185c510d64e7a008c09b0326450c01c914f00c600440538023a25a0b8c01140a7811a0a8406282ab22a6029c17392e4809b04442f5815d303a034483081bf10f2452421b98971dd61b4486b80c5040a44b2021c11110da451401c8073092e548425885eb24be452c9c2981d22925acc83081bb10f101060038ed300e6061c8a68065229e077c0bc8f711bda0444077885325664fa4c4888ef01a2037483085c5228e04ec0df807d002341848a1914f001a451402d85b902860d44195909921ae1094218820508f6452489688690c66379c43d86fd09e500368309143007202348a78063000221e49cf914910d221ac3ea8d7b0fc6029c89682d905ce0aac89a9153054a0c52003c7730ede01cc0c3914d00ca453c0ef81791ee237b408880ef00c6014c003800d312223bc0e9922d0b721874b2095212281003e8a3808f225a0b8c9638d7b0fce0044007886b10520a4c23d82ab21fe4bdca90400d83da418404781f3228603740298095229e077c088835d06620ccc194909702b204f40a184250376167c2dc800d225a0b8c1e8802317f218cc8a48437228e04eca9094c280470f44047865107a2023c0cf840925a21952006c2a105820b14818400780a602543b9876f00ca37b408888530d360e141988333065220042e285eb2286553409e8143084a451c09d90610b7204e4047952108f621ac6bd87e3225a0b9c06291528003031c065800d0ede42540008ed301f6375400381bb02f2214c7b8832900a6087a003c0011da603f489a8043229e04148a5853707c6001c25c8814800f000476980b301fa44d407d8043229e4254082914b001a032c847841d22860e1442940018086453c84a8105229614dc1f180e5011a01342af88931122225c3ea8813000e423c0548001008200e40f390d71baa4d5c89a82ff0159001e0558f71212a001c06581bb037e008a026c1052296145c0269144815704148a58043229e425429b83e301ca00fc0e1811b228a0134b9780a8809b001c082914b019e143c28994832291001e021800d0eea18c432380b103760034065811f03620cc40038ed301f6214a003c00d016206ec0fe9143023e032c0d883e905c644b4021914f03d604148a5853701ca013489a8101212a375403180071af602ac8a3404d801a02c40dd811f019606c41f4912d03fa450c1718043229e07ac17e82af01e6375484a81c3009a3dc2079c1052296010c8a78537001a1dcc3b7877501ca01cc031803905ee240c81891490a2e03dc8a240b1a12a041c76981052296010c8a78537001a0f8c07280cb0162450c0798ffd023645140b28f711bda05c4145914c8237145cb97938a8163010c8a781052296041c769800d01960674847841d226a04046ea8ded030e046c0ae914d0bd602c48a3419d8086453c0ef81052296023429b83e301ca204440a88bb1132196447d855f0f6e1d1c289915328e6452438582e3000e1f7c0349146820f04148a58043229e14dc00680e5019603ec07e8dd5226a425403181df016603cc8a1841d05b2423c40888bb07ca) (ReplayFast.packedGroup 6 0x98c3ad8753264204049ed96990cf200dc5a0800d029900de1bc90050cba03f42e78163006e02a46a393ed1e7d05368438dbd02f23d72028c1db033e02bc0ce83ed004e13ec40d83ef07e2073402885750ad605341f5876f0ee615bc1e191090f4e63d4645414da64e376c3aa405180a6076c0cf80af033a0fb401384fb10360fbc1f881cd079e18c4287852f0ea64c9c0a6803700b601446dd865d01ca03f40b180a91eae09b46a34163a0ae09b46c240a9821a068496887d901523a9c0bc8d2681fb3dac848905d1d9a3fcc9b189be80a7076c0cf80af033a0fb401384fb10360fbc29081dd00a6079c3ab80fd27be006c0b141e7a64e0fac19c81638cbe058a0eec19d0a42067c05783ed004e13ec40d84f707de0fc40e696a9081a03f43ad405387de067c05783f1033a14840ed83ed004e073402980fd1b75014e1f7819f015e0fc4971819d0a420fb401384fb103607343ab9327029a014c1e1895083b7067c057819d07da198c01341ad84964a92057c4ff0af636cc47a8713122a06b43998859015e15a20e6c01912c214b20dfc52b2fa624ea0dac3cd0725067e1f083ef033a13fcafd821d141e13dcc3a83ed253215e4774866326724d6c79d820901fa19e429793ff0daa5a643c683c504b90676a7383ef07e206742bc893a833b03f42be875a82fb0e2c005416f865e35b47f041698ee2285a0a1cea109fe499209dcb532589041e083948b08f904e679486b71e2d047e096812b162d041e083839d08fa49143d68de10f4e1e34302876d0ef20ea402a869900fa0ee45c78b8d148e2e745ca811f2a2e11e4450889b10ea235c45384c32c36617c2eb8445172e193c5c894211715047e3748b94820f11f4a458055020e03740b080cd073a1e9c3c6924507ea0ed40438b250dd20912083c47d073a1e9c083811f0f1a49141fb96911d36050a083c139020e15c407080cf073a11f43d3878d0632050a09cc10701c2035406f8d6b019e021a083c3f1027611f41ce87a70f1a1dac09c80df00aa522c0b09245019e038434c8143075e62bc083414380aa0e7412b89e0827704ec33a410780424d64c2286ab020d04fe06f80cf01c203546dd89228277037c06780e101aa36ec18c413980aa47fa08fc055023e0fc4208411f87e2522c02a91c7073a522c9228de10f5a18143d389630926047c1ce80550cea25440f2864f024a265456189a70c9a162c4ac87cf0041047e1ce92452a7a522c02a839d248a6264aa487a70f5a37844b184930c0a0fc4208811f088619d4c5781d50c9e033408091190eb61d0c321852b0d325b5c12c805508220e747f289951586269c2c5895908f222a41b7889d02d216b208fc39d248a5524a45805531321e9c3d68de112c6124c3b583f50d4e14bc0838055074e2c34326978718361f6c80c410780aa217c82d816915862b3c36f8f2902de3d52079c7bf16e503be123800081b31a0c35393ff1ced035e3ad93570d4e5bec21d874080cb035c03283ed27260fcc06c406580ca56f403280d7130203bc1fa83ed07e60d54c03985508ba11a49e18c9d2efe607c079810714d22ac453c8a2b14aa0c0c03e83ff1c02605c70e410781e65dfcc0f952305224fc408386e9023e18549609313045a1aa208fc2532f96530407098670a0e462c9528d18820f2ba463996b7184103cec0f9523020a03cc08f837d020e4a94bb7411f820a03cc4e790c127e25da4083c47911fa33bc57b4105952a11e453c40f381e611e407bc1fb184103ce0fd8c4681df50ac99d86a880cb5c5ca4b835306b2015407781a3045e08c411a832907da601c07980f70b8603ec64e81550eee260410992a50002019408287a90e2a3c8c07a4105b02a278207dd39301b103de1f6822f046208d47438e8901b338ac06c40f38ee21a942e040ef845e08d422e941f0ed64cec3c08e8681af0f0423240c586a63e6205cc771193a08bc35440b3873a1eb423e40b1b1de4382056d52d2b7a39dc02e9380815701944c0404f82f23e62020c2411eba3e141388d4e8073065c6e5803900823954138912a808309fc1398dce807346dc70482792205004e00992bf009e62bc080804508a650346be80cf0a0e135401c8079261a51ccb6f88b50e3626046558eed236646b42898040809f004c357403980261abc23088c48027013c43780130b06004c01c804f21721a9c26a888f01564eb43ad40ab802600e40278aef21721a9c26a8752814f0f14021c98117da010a009c039009e493c06390b90d4e4c34027924f018e00e42298d6d079a11f422e9687211a083c10084d708b6132c85c8103019e4d5c95f80130fde2dfc7d680a7130202ac05190ad1f323becadc918725d2466a01cd30d0072525a055c9810176013c92780cf31fe2daa053c00100cb61e48f0403987b200e2021d8dd238501063728cba8073004c01c86030fde013c986924f26ae040c0208045280101069d883f32aae1d6405d847d0e3622d48ce40398c4216740188029005e004c3f7804f261a010426780430f2e055c84b848307364ec401c93572931010e986804304620f22026c36d1765010e1a994008083013c18d403d819a0bbcc7d40398ab25fe2011c5eb3179004662086e1187d003e3a985a70ab25444990400180024252006c11110d9001e3fb8190800300040038dd5001a3ff40b2926d1ee1)) (q (ReplayFast.packedGroup 6 0x35eb4080d7190e326c6398c2103f6431a06bc0d92ce2111406b965481b3027c03e8d3a81af16342d488a1272a4bc2068c09503b902de978967109da5952055d8110d51029e01e801321561abc021c0810ce900f6009857f0ce900e61308d28806f3b3476c825f1a7d009e81c8ffb014a400a009c037002600f401380b901be010c01c8e61264100e60fb8039002615fc3a880b7014d010e013800f017207dc1fb81f1019611d401c803700264d3c3aa875b0d2219bc0a280ff0d065614119935905865ce41e682d718ee0674bfa92268073009c01b8013017200f406f80390d22035c3aa4039801e56f4a96936d0f1a5d6ca8880d90466426c31483732795009e01b802700724db42ab8920807300dc00980b90aae00f43488754804f00dc88c800f0aae4d3c10880bd08fa00e4009864f01721d5401e875b1fbe07c4348855b2b7a54b40578443029e009c1a98359180d00f688c93351b7500e605c80bb00aa003c03c80af01921e6c01b80132232155c9a7875b0eaa084499a88251fbe07c40b18353029d00de05c8013008a00f433293210b0a004c022948b0afe084433780b9007a199401b80430d0e1a246cc848f254a58dc05587552ff24a344f9803926b2022435740398d0e1dac3b880390d4a0d4c11a894b100202ecbb540ab8086522c2bf82110cde3664b1b80b90026011401e8689254a57ec3b986672002161401b82ef016e4f1c05583eb13e60d4c35780811105010e2c28013008a522c2bf82110cce400405c803d0cca1aa435380af2472010c3aa80b7278e24dc05583530369010e35482f92ff206d46e883ed06a602ec23e8042807b199433386830f2603448008737007a1d52068c7932a5a1a0cade8667001e36ec3ad81011c3e0284a7a97f5002d028602e868308da50bcb6b92af2fe21222009c0a1008a02e400785090142522c0098211304e0344082875481a302540168019005656f4a9681db046e11b405d83290759004e05c968d0afe004c70f810481430354068866c806f00dc06880d50cda00dc38b8755008a609a01bc7170ea61c5c37780b701ae5a342b885851bb6029c80d933d061a5e1410880ab01420fe41e28331006d028638b86ef016e035c6ed968d014e15c42c2901b267a0c34bc280ab001e084487880b90a120fb41a9835511fe56f435780a1130247ec0b7898920961ba48608aad16ee13e2055c00f2d1a084433780b90a1202ac1f688ff03424aa42fa85f71b321aa41a6877683431b4c4c0904b155a0ee46f281cc81575a34b9c81a1000256f40b780aa814f07d496082c907e60fbc16686a908ea56f40b797390ee208b416880a681af522c3a9866f266a511416492c0816f5a340078079059202e405d80b72582003c03c879b0ea619bc6ed9335042218e493b81b4816f1a0c95096910ea5009e53f8aa9152a120454f400faf1e58242bc94e90172009ca4597590ea6003c99c97eb263218942ac87a3091a1d14ab695bd2a5a03641b982c9280210f2013c579004e084426089692ee6035c6be4027804e35f4bc796092b7a15e405c81ed2fa6200c05b81bf2d7a007c2a8990903d614320f6c0271afa60ac231978f0af2582405c84f503d7417c3174027ac1215e4a7480b903d614acc1584f5086234b440d85510d4a01747fb8027267236ec99082c92706432c1fc80bb17da0d6474b967283d715e4545875a83cf1a04a5e41ddaf3a076e001894f125628444f188dd13f507363fa91d9179230220dac0af03434b2c0a7419d8dd627820b7d3c9247205ba0bec4ed1ee905ee97c976a82df10ec3564153ad760c2a082c0d301aa1d1205cc1050d0a02e42bc90ef02a60b3498b4153820a02e42bc868521de054c18888030171054e05c85790a5613fcb04982b2232041418780b908ae119c3428e370af24e4ca45817d042205bc19b83f8820b4ce405cc68501726044a0640f5820a185205cc685281a02e438a94532c760b0c1f68236817302e43aa93930eb6161442c868511e21a9c9a780f512f660342a581ef294902e63429393033a02e40d0968d128e5034353857f08a6118407a8e45059605ec33a9763059211f482c93271b3e0dec7108152834323040ce868530464e4ca0686a701ea58f44bd9243124e619c36183db0ea2164ca5293b70f164c9c6cf86790eee0dec1c6932312a102e60ce8685304603d405c857f0cea067e1f696ca81735034118819d01ea08d4b1e86850d4e608c9c9897b2d2e5a4405c85050ea60fb417d419d8d0a1c54a118751281a0af440397d682fb19d424a85e50cf1058e8e19077215a461c8cd90151df505365668b1107fe2b8a01bc7970369009e1f7803707e20fb411c829f255e3a840a6881b004d05361f7803707e20fb411c8ea10af2642c14f92af0c923ba43308663091a34b44de80af2642053ca3a973481cb1034b5440af841e57ea01bc037053e00dc1f895bd07de15e40df80370af256f427b9320806f0fb41f7819f015e0fc40e6819d09ee13ec013881b1a5a076c01b80e506625aa4206840b02fa15f47bc875281cb009c69698ef01ca4bf449b86c90ea503963ad87550afa1a3201bc3ef006e0fb4054c97500a71efc028ce5d160a088c5b4403783b6067c057819d07da009c27d881b1a5a13dc1f783f1039a0f3c318850f00a6014402a83312d52103420580e50afa) (q (ReplayFast.packedGroup 6 0x240558023002a522c053803d004e01dc8f180630fad01dea45800f2a224db43c6862921364f2c1b980ac804f00240558015001e008ca45803d0006009ca88936d0f1a18a484d942f015a49ec1b98ea8804f004c3398009001e00f400a80a72916478c0318917285e009c011809f0f461ddc31296d701561aa403b8373046e0b240944077807a0054a4591e300c6009c04f87a300ed027e0538107214e05e4707406380121aa4011803d0026003c1ac8e030ce5009e0538015291600f48f18009001e008c08389171aaa3d2c7c9942f24f6009c0af8f1e804f3d2c3c8877706ea3c7a004c00f0172008cb5f80152916029c01e87730ed61a1c34486830d4a4a1473a93cb0f4e60ec93d80570c4a009c0ae981d257a057c06e98372ace0df434880630522027c05780091aaa3d8c79b8f9d1efe3acc10240af91d61ba44f5409fa31628f404f406380c6027c4f58a3d20a605e4985409f8012357c7aa8f6b1e7a3e941068f8280c7018c35b89eb013e02f46a3406381e2018c4f58a7509563522031c6b311563dec25588ea804f009c0118015250a003c01e868730761a0ca458e750d4a1a2405380130172372403195c5013e35746a085d301861adc05740c399c6336c2768ca6817b0984057d2a51a91027e13c826d254a3d5a031c0a7002a522c341803d1cea018c04f80a193da36aa04fc17909a5018e007803d014e005401186a5250a1a1cc1d8dc900c605e40b382791fb9018e007803d014e0054344868300464a14343983b1b92018c35b86b300d205949528da080d33604be58d6880c70054a45803d0ed61e9c3128023250a003c3b993cb24f61a0c00980b913d60fc433a83f7306e4aac2c280dd0d22259a013c015291600f43b587a70c4a008c942800f0ee64f2c93d868730761a0c73a86a50d1202e4b5f80a700261d1c03180271b91018e02b93f529160574c0e92bd02be60dc74e837d0d22412c4f58fc11aae3e7c7e180630f95009e013826d04f24a9486e40279b5a355c0b28d76804701a400a86af2a5a1a9c3b587a7291600f431280230b0a009c3aa8571250a02e4007843f0ee6029cbfc86910e8a0be404f839b0b960574088801b06be028447588668143219c03e89eb0dd2391a04fc0150d4e1dac3d3948b007a01de312977080d30054357952d0d4e1dac3d3948b007a18940118585004e1d542b892850d12478c05380b900ee0fdc16782c304664a94bb881052ff21a4485c85cb021205044f3812913b6219c06180690a7603a40bc89eb11d61ba40904077802a1abc353876b0f4e522c01e862528020054357952d0d4e1dac3d3948b007a18940118585004e1d542b886890ee6522c05c92a52ee25fe43488a38804f1dac3b8948b0592500496093c72ee205741164015802a008e0098674802b00f410880a1004e003c05c80d701a200540958b42802b02e4007803d0142035c5c280af002a004c89897f5270a19cc01380a7004601dc6a290050a6501de06b800f0172028406c80d0804702e4007803d01422e140098673004e029c01188491c0612dc255853302da4092011c0b9001e02840688027020e2ab40fd83cd1e89005605c800f0142035c0688027007a004c0a08b5301ca03dc00a862f01b23d4200ac013007a028406b80b9001e009c0a08b5301ca03dc06880af0b0a041c2e2809f03f205b403b8c87115e00542558faf1f923c9c0118fb880ef01dc276807d18e501de03e8c9a802b14f40318093195a33dc5b08c87115e331c32b84eb00ee4b5c45e83230029027e5a981411ea6011405e813b013e0ef4319960312a903de0a78beb030e58dc7a986331e550396050802716a6050405c800f01ae03440538d4501b307ec55640d7814e003c05c96bb01b2041c06b8e1081b302bc00780b92d760284013803d0026036486480e52fea44c49c290bf0956321c3298ca081cb05045a98f4c81b302e40078013007a009c05080af2d7605e40b6818701b203dc53c40d9896e12ac06c80e52fea19cc9c291f726463eca072c1410c5e3efa06cd13102823efc7d985eb1e4102be05780d7804e0f32068caa9153e13b453f40af814e003c05c96bb0142009c083803d0026386485691d902f23e6410881072d6605044fa8efb0ce6186c7019385239a176428a8c728143009c08380a70026003c05c8079019202841fb8233079a3864057867501fe03447cc813d02260b24161816281a305e485640af802619d4007807901420b2405c80a10ae202ec01e80130eaa5fe4a968795008a19cc84d862f0b660e0c7bc40a1807a08440078079004e028402c98d2814302e405d800f00f2009c01e80af2a5a0bcca7a80a0815f00f41088027017203240078079002602ec1fc86750b0a15c43398d09015e034422f82b10305034619896bb285e39043cb87770d0e17c4b139435036603440724027801e009c03c80a701720324032c10706a60d640d24027807a084408380a70026003c05c874701ae0fcc33a867307da571c30d8065079610445f68eef004e470206bc3f301ae1814b4096712caa57fc096895511422294978976d0ef6222c40784ed0396146c0fd84451841035e33b855b2d76571c06b8145029e036463986131945053e6638613190d051653c8613151d036606c8ae7014a01f4309891d1a6d03665748c9b184207ec05284ed1d69) (ReplayFast.packedGroup 6 0x1749be408b9262228201fc05523be17141ae80970132025404d9081231e3c3c01f903d06fa0de48b991f12f92081c0f1808b1f9604340e0839903361bf491087ff102e0414358954e811701548ef85c5007e40f41ba837d005200ac3b48c7f0b2255042dd86a51fb100fe04a8f0f0132463c04b9081005201548ef835d2aa6043c3f692eb0ffa00fc7e5808b06ee47c4be493a705be51e40dd925b2251022e04b90812aa61fb43ea92eb03c2043c04d9215012a3c3c04c918f018e022c015917305ba1da4473926d0556393c14a80e711d213a496a403f86ba025c84095530fe61f343f687d5021e026c90a80951e1e02648c7805523be070401f900718324864be4837722e61f24aa7842b08521ac490792392405053e03995dc828b19f41d082270dc253f209fc6e1060608944b9413d9b1604ee3df89d6827304c4094c227068a2074484883e8243089cc21411b824a245a089d48b0c49036606c9510802b14cc00a403d84321a0c6e8403b807600f2085c68f22cd042602a96cc81ff1ce408540f7812e19a2078c4970bb103b608881a681d723fc48640e5892e2b9a06cc3c12eb6035ea45800481a30eac64640c98882306a062c7bd2edd030e24b86e900fa11e42a78e3e808f08a433f8321051a4c04b109727107a20dc023882f11c2212caf582b50e061c149c680eb03821454173853f03c64b9a05ecdc906f24dea05cd549010e607c3cf40af860a088c75c96c4815b089c1848287038a207a053c227060636e4964409f888e1bcc1138e3d0741020e1138b3a80f3128c7a54077979a2a52034c0090b0d01961e692f280c703b408d403d807e011c6994027ab4216b2011cd8b1465005686290bd093e36d2009c2a72489003e314978e80130024007934f0afe50c403295bd0d0654b473084c900261db43ba85a10daa10f406381488027002400797630afe0194a968453004e251cade8e65269e4d5c02e8683002a60d432590cb27d20f2c4a8400f8012003c0118015004e004c018801f2fea641cbde83ed07de4aba009c009002a4f9c00780230c8a00f4009866f0b0a01dc325946d004e018c0344077a6b22fca034c23d08360d540a04063801e004c013800900460054322866f0c9602e42c085bd07da06bc76840138012003c01180150c8a19849f3848d007a198cc1a801301724c643ad93211b0e56f4a96805d00ee041c1e5817a802b58f400a403d8012003c0118027017200f41f7806300ca1614b5d86450c96641ca0d866f27e2006c041823c80c700241f78027001e02e4a968e6128ea136cb5d83351ae900f60078009004600f4ade9475069a26f201ec00f0012008c0138013017201942ad96bb0c8a192c3378193007a1dac3c886a901561a9c2218063024a50f4236927b255e0fb4c834063aeda59c44059680807b00240078023306a02e403296bb0c8a198c80081ad0cde4f9c013803d00c616042dd83ed0df60cc41e6894c80cb002405c86750cc24c82031c03d001e009c05c8009004660d42b885852d76054c9f3864b0cc640040d6806307da4facc8393f11be2006c1a997bc80c70fe420681af16dd00f6004800f0172018a013c009001e02e41fb83f5004e00f4108948b0f220bcc031c7a52506176c3378152807b018c01e802701720fdcb46934f1b2251d4c0a4063807a009c00483f50172003c7cb83f707e21db43b887750b32008c65886a90d4e4d3c21e981725822dba01ec009012e025448881d4804f002405c80270cea19e4330875b264200f4ade952d306a4ad4af7876d2ad900f600483f50172009c33a86611fee19e41f8841100261d4c98c875b2642361ca9686eb2bde55b43c683c517da5ce40d5402780120fd405c800f07ee15fc2b88211123e008c322866f07861eb2011c593285d004e05c8009002602ec1fa800f1f2e01e43cd8211128e4d3c2bf9485059619d409f81d52642025c3208d9128e9005600780b92dc659ac33a4013801e01e405c8009002a1a9cc4280231a121a1c3b8952d00262c2c9f386450cc24c842bf81a880471a9c344876b0ee61dc4a9683ef05924a9405d93f10eaa0bec1cd4015802602e4064800f00f21e6c00a8e65020e0f641e681a4802b003c03c80b901920d641a980bb00aa031485683d90311004e05c80c9001e01e449a801303460192009c00f00f20024b5785930172004c2e096b3063a04f40d789f88027002449a80b91c4a003c03c96af0b262584064925508b2004c3308015091a0fbc1ef81af01760d947548182802b0024009800f01721604337875b05920fe2009c00901722fea004c03d002600540118009015601dc73680150012008c01e800f2dae4a9403480b92d7e02ac04f80ad004e522c053801300c602bc05e80c30956324c6428c7104da05f2061cd5d0ba6350205ec6b702723d040b68d48815f18642558d571a921adc0614069801e00f400a8023001202acb6b8077254a00f400a8023001202ac053948b001e027c05e8077015a009c30c84ab2dae02bc35b86b300d205946d040bd804e02f423c80af807a00540118009015601dc092800f2dae1aa4a4580a712a2189405789ea817b00f400a8023001202ac092800f2dae1aa4a4580a712a2189447580af87ee08da056c0090156003c0118015014e00f403189171b92027e93d948b02be51743c885b0804f))))) (q (q (q (ReplayFast.packedGroup 6 0x1614a4b41cba68603920c3d5ab03964e149e481870e7a073cad593c9270a061c71583290d8a093c2f4854b0ce5073e9e4938506525814ac081cd8bd619ca0e5d5ab0396021c067848f091a1cf40c3c3292866061c1c941cb80aa4b720e4ce8318d9071e3df809a837f46ac4bf8e3e836b07ec54941b39c7e54f47dd41af8c265bba0d3c1072a7104fe4668090801f1f8467f800f013604a694182a71bc1003e629800f191233240d781a719e1026e3f08cff2e2e06cc5de83a918a61f8467f809b01b233d4123813f001233c2007d653020e003c09480d916c606d40df8cc9025e522c66f858b2b7a0884a968443004d06fe037800e825333c4629800f0f1a04a49418cc8801f01f404d81c715fe06fc6788cf5001e2ef41d4808307e62d8a041c2470dd2020c1138dc4801f06fc678971716c6089cb8b8b63037e33c467a81c9107a23345228ba1089232bc0078cc8839301549808bff068a0fc40958aa0838f06fc6788cf50dd2089475788d11046071c5de8055050e0c0c62941c7875257720e0c107050d06fe03e849724fe522c67a86e9092e337c13d95a6837304bcb1941b58c2e183467f948b19bd069e0048cfc8253069c112812903670fcc57f41afacaa33f40d981af089632bc316978e83675954370975c835f33f4b2a930d19be162c0d985a9114223340d795a519e906ceb2a930d0c16337a0d7d30d19be162c3c6936d0c0a541443f8cf8834f595409481af1912069c1fa8aa0835f33f409481af0886112c657932b0aea18b4b8b8bbd26da139467a98ef26ae59da0d7d30d19be18b49b68cf50cfa1b8450d869e834f04a422486f3034e5bdc30284493111069e379936d28ce33d45de867d048e0e9434f88d1104601f4142412996c659540d381af19121124379812f025106be113930d110e337a0d3c055073e2ef204dccfd18a5018e15782b321d5005e21b809b098e147c685806300b6069c79680172819040663f835726f1018e28f983a8003018c04390ad0202466c06780cd010a068ca9e80db003a007c8848f99091e096c000816504a2405c1c381878be61062031c08702064774aa48efb23a614d4a9e981f1f324734871907900c504666f18e3f0d723952049c74b0a8d0246370966c811f5c3ca62408d9bea12fc25591888097012c3e1804b0f762732025c0912bda270c08c8091009626a43148187127200249b689b5137606d4b868eae80970244025808f011a04b40e488051012227c08c80932526500c4d8951723ae26b2048c187038202340488303036606bc15b41b383f6012a0d7c04b10622034047808d038d012e02589130f7e24b20c3c187009624b44e681af13fa023c049808d008a27dc2c781fb1161061e0d781b3011e024c3df83ef008a061c4d68851116e18f20d9c7bf136106be0d981af07de267a0d9c1af009624b40d789cd023206e4a28812503660fcc4b841b3811e06cc45c8055130506e60d7811913d2475c4fb81b9109e227ca8b41b9823206bc4e6808f2bee43944b89717130506be08c804b011e02343df891307de0fcc4c389572bee21444069415135257e4a284187930e57dc1f989568097012c08cc9c70f7e2872025c3f707ea072c0df975b137618b4049808d01220fc4bb186790ada19cc02581cf03a207c408c823d099e522c3d2866d0ed6190c7198edf2baa06ba08cc3f1023206e4a1f815c809718b433983f12eb607340e9804b25ee512400d801f047a061c0fa815d287e13720c3c08f012641fc82781871b2907364dd808f011a02447498e9d245e1cfc7488ea50d6a3a8a0e5d759037f07340df895712b624bc04681cb12ca4db44dd867d0dbe142a0e5c0090f8a25b20dfc1cd037d07063df8952837f0fc40e583f1020e023c04881c103b224f40df898e83b350fcb8f913303a6073c33c92351d3907061f88107038207740ec81db132218344c541dd811e024c4a089332bee06cc4288125116e51444a1863d12a5076e0ec936d07e2262c4c8808f011a26ec20984791e12074483e41d9811e02440df41cd8c520fc40e581c112bd072e0e589570f7e25c20e5c107025e06cc4c387bf133d07060478091135224f44c783b1037f088cb1041b5811a024428e41b3a84a57da0d7c093011a3c1c76b41ad87e6238a0d5c1d903be41d20d4c0a300aa1e84394875d29f9069e217841e834b34942944175a2e2458c25b8ddc82d705ac0ba8f28834300cc349829902ad067e902921b0962394a0cac61f0f2e1e920abc711080e1c5209bc7191601019609b81570f2e067ca45859d1ce64d740328355032901960ab8335005e1e5c0328a02833f188409b419582ae0cd4018801b032a067ca194137806206848cb814b026e055c3cb987d085a0694b7f83cc830740ac36c8182834b167419a84190c05068600d859d02ae0cd40188797034206543018325001506860ab83350f2e06840a0900508c6366481b41a1878200e60049496806f00dc01c8d2704da3af201cc279007106766a482611a8d066e2aa925883130504a4283f72801060e6bf81871fdd05f637095da823f047c525812f145d05ee0438085019e284a0b7c5a31ab505b6aeb8c7e82cf124424980332731054e22596f71291043e3df8c4081af0f0465880d6820b43f489e8261232103be1d480ee81cf091c09f40c7878232c43118004812f) (ReplayFast.packedGroup 6 0x55240438e9b12fe068c1fa80852a7a033406583ed003a006c20a83f3147e06c415080750e6229545158a7f156229a41ff85d506063b92015c5a3004a002c4a5402980520d640128055001600ac9778029067609a41f683f507e60bc4174803b1b4a25449f8802d071e4bbc137866f035605e47068e0f1c2e150401f82d324f25a446f482d506d100fe025810d01d2070c3ef89010fd61114099402da0e241bc24f8d8c8057068c014d42b2a7a009402a800b285601f47068e0f093a03c2012c025001600b43ca802900560df4ab6402b8d061e54194805507e651d496d811d00560d6c1f683f5045e35b49f8958705ea02540018e2b304e058a015c5b707ea4c72014c02d0f2a607c005832900aa042c02b92db007e000c0158029035a4dd202bc3f3005a002c02e803d00ae4bdc5e74057805a138c0338025303e0df4005805d2ba65a643b8843502961e5404b83ed07ea1b4c39a93f100ae53d4034850f0af2051c31881bd2ce6028c3dd80fd145a08945524069b03e62cc0ae92c1032d015e238846b0c5e015c774814680cf00b4005802506fa1b4c02e981f11ca1d441a9819680bb00b42719496807f474c70c84a923be052c1ad83f32e6d00c677081fb207100b60169717292d00b601683f5303e002c012800906524e6c472857901da0f1c9bf8797005100b6004981f004a002c194802d070200fc207846b07ea0fcc2bc814300622394be893d4807f0094016837d07025c5c005832929ea0fd4c0f803f11ca630c339403fb03a607c2d9877707e60d4c01880753166548c4c0815d21824b0407a40319d424a643839264805b607c005805528560fcc97c85792e8500a696d916d19850096c0f8029004a0ca4018879525b63724c0f805b20d216e40c1402587e600941e080a30006002c018810b0052607c1f695bd191a27fcafd802d011a1bcc679402d865256f41f68795303e00b401f85b30c5e11ac2ee9608805b00b41cd403f9ef21d543a99697258224da01ec24f158d00c601283c1303e00641aa8dc880530d4c012c329004a1e54b028395049a38ac015945d005100ae96d835b07ea016c8b6922d006a1a0c2074029849a1e5402a981f00160ca421e8029081e00f463b862f259e477a014c15503590096c0f800b0652015401583950a6250cc1c8879129820fb4018805d29724be406980cd01ba038417c83f326be0094c338d0b07ea106c014866f024500c6c0f835b0052510c645904c80575174304981f00160ca402a802b06b61aa41fa8c8b27364132015c32925620e5c3cb981f08362544014c5b90c5d009656980688033028c37489808017009400c800b303e0fb421795ab065200a40158e2b1ae600d402d937506ee0fcc016d817032d00ae005842f065256ac1f68019004a00ac016848f0052607c1cd8395007e1b14c26824f08320f04a9f896b0bde00c41a4948f013203dcac2861701f500c6217848f20d2015c1fa81b707e602ac150846b0e2251f439696910eaa072c64681da805710bc9c793850ce900a621783ed2b560ca4014801b00560304bbf96c101c2033c06f863b07360e5436283c1244e11c423695850292374a015c3ed085e56ac194802b005b038431d848b12dd00ae21797c100520ca424786831d9e103a012c00b085e56ac194802b2fca00942f997f080571dc400583ed085e56ac194802b01825dfcb6080250c76106434197a531660f0494c9496805717ac00593e50ce50066005842f003a00ac01780190d1e42e4248944f091e4f249bf83f5019e011449d4019805e607c21795ab0652006401285f30eed009606080df02b90066017802b003a10bcad5832900324a2c2388d6d11be0f042f4862e8033106c1aa823c8017002c0198031065200b421c801f1d5210ec6a5916b0b7d002e00580190e7a021a00cc0250032019c067848d0bc619d2033c3ed004a061c005837906ee00641e0832906ba18ec247848d0d6217142ef85e301ca5fc49ed832502ea488c07c8067207612dc6bc406780f612dc03381e9033d01ee7258dfb1be6323410387591bde4c546cb406780ce12dc0cf921d231a1514aa7881700f61e6207cd20104da38ba072c025001618ec24685e30bbe171424786b1030e0de41bb801907820ca41ae85e92a5a4f6c91180e501f20bb499640f98eb232348d48e3504ca4592072c4b1095e45646f18e531e6607a429b8e5505ca37e4aa78207102e37bc3cc8d9d01f24c54703400bab560ca400580db0966002c24680df030e0f04ad5862f01ca1a6c479894481cb061c1e0800b0c5e123406a80db09225b0400c95ab06520e6c20c824d193a16d41f988352d2e1d640ec400bab560ca401285eb0bbe0e6c01f848f01c2002a012c67900330ca49c293c9004a00fc00c824f31e217dc339403f865217ac2f486c531e100660c393852792073c2a48e9b004a07341f983c1065244cc1fa83ed06a60d5400c85fb2db6038c31b81590cce63c492886cb245e1d54a3e8711191a0744072816b268d0066899802b0132006404a8003299a00fc0e5823b001228542c341cd804a4f249c2832907e65a4412798f10bee07320e8d1e703a2076e910921f2f92302a012c549039e38ac206802507e6605a012c18706a6061c0ed818706f20ddc74d802483b70ddc4cb41d9991a37220e8c0a30de62f2a0e7c1870782)) (q (ReplayFast.packedGroup 6 0x39c6258009189e039404b86f90d06002c596879100fa04bc0158d5f2f4e5214b4396da81d319c4b2a40e781ca002c0768b2d012e59549b68605013604a402340e5acaa003cbb180ea81c31e3406c9770815b1bb405640799d360dfc0434073888e0382002c00b000900f638b92988077112404b40138076025cb2a8073002500eeb2a948b007a039454d8a6100f2125c549841308f200ec54c8009153a1b8c03e8309037d00ee03c803d1526183424b80e508262a6c23c80e70dbe01f4113803b1c7d039603c936c807b00f40398128807b01cc0a080e7025601e424b807d01ca05bc30980ed00790396039814101ce04ac03c849700fa05bc3098cc480f3039c08386050c4618a4072807901d24d840fd804715f25a94abb88a517ba21041a2822307de2b62076c7bf001d03a60da8c3c80f301f403986230c52050407380e51a8a125c74d80db1eaa01e47a740e780e628dc59681fb29162d5c07486291692545c45287f900fa039a074d53b00e6522c5ab860d165a28dc0fd8b1902a203b4314859701d200249b68b5b16ba1b7c81e40ed820e2d24366818d2a2d03a60398b5f00e6522c5ab8b1902a2183424b87a5219e1e343718b5c81cf041c5a486cd0c260642046c22701190396095812f1509038e37980e1928e025a04dc227034d01ce07696552eb6039404d80e101ea038cb2a80ed020e071c5c88c4d15b25bf407382470d7e05f423b80730c5a5df2073c0f501c603a457d8bb901ce313a07ad7172ca9038e07a80e281d71ef407540f581ea5954076930d0c5a15fc9a78677061e39c4904801f24e903d6b2a975b01db03b4b2a40f1820e0894c0c40ed81ca026c07080ed012e071c53080470892184cc4488a1119a5d3c1f98ad881db18a404a40eb8f7e313a074c7bd0135039600480e38136071cba940e18f7e312a064c12f19ad03163df8046805b00b43c340c398de1ef44a38c6a8157025c6659270812f45040629509012e030c23f80aa818b025c0899140812f031404b80e514b20fc45ea409781c61efc4c9809701c245043c680c9260220fc451948b25061864af38c14818b264c04b80e101924b640728097107e228c06291410f1a522c941803d2a2e1862062c0c501c503963df80e28193088411395bd0191025e07180c3012d038e0618c9922821e3407197712281038e8a0948b0186326430c899301c6308c06482270c3245043c89283110e31f2071d1410f2201544c995bd2a5a4db411092830886181463e812f0b16009a070c90b2281030e061800906c5030e06480e1020e002c0618c23174e039c1f98aea8187032407086e1020e002c3df8b8901c6518c4638843080a030a071c22507e62b42070c0c91326038c3df80e1020e0244468884126020d145ea812b07e22962070c0e11325038e4c98c2301c2041c0648091148223445f7884107e20d140958a7a81c3089c06440d3820e55da061c3ed17a902ae64c80978f7e307204ac7a50f5a1e3c312408d820e071203dd3a10b36570a03bc009165d01a63e2804680cf000497c4065844a343a02fc8ab023101763de8c6280af043c673404ba3ca13e2023cc37007b00246188047007a089c1f98b28807b012c61c8057171a009447c88c9001230c401e985d1865015e0258c39020e0024618803d18660d7405f83f50dee2ca2025c04707e6522c0048c311652089c0258013802632c2025cc2d001230c401e8c330dc230548f1807d08f2448c8558e3e808f041c0048c3115aa011c5948229007a30cc75788d110825fa41a28bd907e2362a023c00915aa30c401e8c331876041c75788c71086011c0058b8d080a0fb45ec4047820e002456f8c3915aa30c401e8c33261a5d94316857f171a19dc0a78e70807b00f434a8c38807b4db4a88878d018e2ca46588c15007e30d41ce800918625dc403e86f3044e538c4688823050e0a1417e8243007900fe34598e3208e1cbc9b69511140258bc91598a906e61334788403d940230d4b8b8b29020e30540048c3129c62344420930117b24ce41f887611b164cba01dc1a3224100c64268b12805b1eec028402b8346607c356402980125252012c0a300aa00a43e187bb004900a6a4a87c30f7600a4505800918ba028c02a804529ea44cc572812508863f3c59c8947001500a6a4a8009014601543dd87c318ba5e743d0877d18c600a42c8804510fa53d47f6913315ca019401590e92fe22ce2014c7c3014601543dd87a10efa318ca4a800918ba1e6c01487970012002c194857f0c425de4243978f2cc211ca015c229035100960128c488053593c11381a8804b1dfc30787a08033012c02340159fb60c141848ae48017002cb8b9140801700a41aa802906a6002c3b587950029002e012802d007600a41e083f507e6015cae383ed0056002c01e80150ee21704317841701d6410a00ac02907820fd402b80751302006401d83f32b8e00ac337802d004a002c194801520da37241be97d1006e00c40618076807b0094016803b00520f041fa83f300ae571c02f8075005619bc1f6800b06520054ade810b007e0bd42a6821500ba161401e806700063a1c071862f02d23202033c0bd0492053202ec8b5191a3e340bc8e0680af00a41e0803b0af2525a01fc6d30d9e0df43b88d030b8218ba01dc02d004a002c010402d805600a41e080250016) (q (ReplayFast.packedGroup 6 0x1a8c46388cf2526228c1838605024a050cc77978f08d64594123814a824b003c39798e30d16411c27398a9278a596c3278fa724750486a4b893f2bfe051c3108433001e04940a481208297180407c414987ea04b4b404121abfe1634bc795ff023604840a984850dc2050a092d4970866003c31081472c9e0494bc789472bfe16340a44125824a53d409795fe829357fc08d844b2cfa048435084850cfa050a0a3c045044a048a008c0112d41024e00880928157004405540c38022030a032c01100c902de00880b6828700444c0413d8022273a099c011053904a600889dc82470044bb641218022062a08ec0111419046e0089670823300445f6411380222ea2087c011143104360088be68217004463540fd802230a207dc011164503e60088b9a81ef004457140f580222c42076c01118dd03a60088d1c817f004465f40a3802233b204cc01116e901ee0088a6880eb004455840598c9e19da020c6df012d00ae2c9800e80530c0c5cc402583f642b2008c02924ce00ac008805507b900460158011008201ec07687710b2a164c07a80a3004a23e446480bf00ea08843518443088e025c07b80e902ae026464e80591d1903de07a80a3004a23e44648011017e01d411094e3124903d61ee802a81db00ac1ee801101da02fc03a40ed804a23e446480a300f6088435184430082111ca7f809681d3007401781a104562eaa020c02b07ba1e6caff80a3004a23e4464804104421c2403dc7c300224a7a020c02b00220fdc03a401180560fbc02080ed067600ac1fb87c313e60042020c041012e03b41c4802511f2227441c88c911ee028c015877f2c2a03a43dd807b0cfe54d422183f714ae6164b238a9080f71eec074807b00560fdc55540e98f7600ac07482ab0f86492a074c38901da028c41d407b8f36525c01580e907ee010404b80ed067600ac0a0857907de0afc05c80f713e60ecc03d40e981da0cec3cd83cd00820e24051802b008a02fc5da80e90af2019e033809681d3124492f98e2808300ac1fb80ed0712009447c88390056010407493070f821eec1f78c0e81d3409c02080ed067619aa020d02701da0cec0a08389004a23e4051802b0f360f34074978f147e03d42b982cd008203de19d813c81eb110c09040edaca20fcc01540e985924ce205fc3f7005502ee322800e81075294007402ba92a020c1fa802b0146015407696511b724bd2015c0ed01d21a5c3cd802b0176121423e83f52ca202fc97a40ed8d2e1e6c47c8025005602ec242847d128e282c01296d10de21e8205fc8391b7208a4b8080a30dba4c045c14083817e020c11492f48107020cb2840bf810602fc01288f91072232405180550f361a743b28880810702fc01288f91192028c04187c30f762b94a728c688107020c05f802511f223243e19495090a1eec30840e987e21eec3e18ae5077e1e6c05f80a3004a23e46dc83ed2c9d039e1ae8b7b0775032662a87bf1a09026e22280968117181c04b40798c5a025c31186290c0a041c04580790136002467580c90b1601f4013911704462c3c63683f703f62aba04dc62d011618a403c80e70c5a025c302809a81cf041c31680970c461814670807d025e162c88b802700a20fdc62e81fb2a5501e604b8079088a32f40048cb4811718b404b808b088a0d82045c1070c0a022c09787670b5a009c4508875025e18b404b86050df201f411184c5222e039c2ae81fb1855022e04581070c5a025c314860516aa329437c807d0aba02bc2628af310e620e419f83f713ad022e083862d012e188c30281af0115039e31680970c0a1be403e84c50aba2bb41fb8a808117025c5a28b59065a1be403e808b2dc103968cb886d0d0a5e9a048c229068901b60838011812203a461f801116565c5c06c8c49171e015c0728ad700da211420283ed17b5039600883f3165500460728c4501d230fc0088091007e1e349b6975b18864a0c3028097011a2e1c023406d91920894757806d00ad020e0058082812363f4623408d8de6025a036c06d1192538c62180e7189200fc3dd8c4680db01b459586f101b2311a036c89d1072041c113806d188e1e3404686f3012e1e943158605008e5a940978767068102360838839044e4c045ed88c929c636e46218ad710e20234622406d820e20e4113930117b6232437894e31b72310c56b88713209004661f8227020e015c0088c4716f20c7c5c7802511f223240484011802230fc113810700da003c076812528a204bc023406d987e01b4023811b187e0044113810701db37dc02b406d80ae089c083858d00da2e3c3c8969b1962025a075d75b00ad03a600480e7988a03963de8c48813f2c7c529812f1461024e68e8c1116ea343c5888d1b0cfe4c1c41e882f064208a4049970881071eec0158009292500ae3e1802a80f31c3404b402ba4ce025c05f886507ea1eec5ce8c2b013e2ce2009c0492145003e076800f00125d52007c0ed1896004c1fa80ed01ca025c03e8107001e2e44b2a8b2d0786020ca888c4c801f5954338965501da039404b807d005631340058b2d008e04bc309809b18960024627800f0e3a01e431185a30c72356c72894852d0e01fc39d407981da31340728097008e2cb4309809b18960024627800f0e3a04bc03e86e9187a01e423c8e3f29461244b258d608057595407680e9008e) (ReplayFast.packedGroup 6 0x1efc07f800b07da049c07c40ffad024bc4008964f025602aa07dc02d204e000408e81d9017715e401680010e5e638c07f8755030a4b0405d40df8232002c04c8a5d07fe03ea012c025002200b4813808c804b0fbc0a680df02860fcc01280ed2c9e00443de815d02160afc978402587e6397c1e6802481bf00b4813818b005a000408e40bba7b219d204ec02b2e250186008814319160182047c02b0175019603e81c080c3062c8f5405982da19ca01ec1850a5500b6a4b802d00ca00f402380ed14ba023c0868059023a162c3c280090022018444d88a510966164420867d0cfe050c978904705124e3404e811880c30164030811c813b0024008808f021a00f452e80552b61023e02383ef031e01b42c580f7007a2974032800900220fc411481132cfa04942d74065807a00b40238a5d00b204742c580090022112c09780fd00ca0fbc07b82252f1e18142d5847d2b410196086806514b900b6aff808f007a593c01e8009005a0164443811c811f57fc1f7803d2c9e588c032c3210212016488e811c807b0fcc047809d0246016408e87bf2bfe0c0c00483ed00220194b11803d25e20fd406f403d807a149a06fc07500120194008812902860664757409d820603dc047822507da04340ee92f101be02742bc852f0a56110c2738147292107761f68047011e0fd408680f7044a01ec09481431d5e016408e81998b12233a094d8e309ce06140cc94031166209c456803b011a1a8a06fc0f7044a011c04783ed021a0a3415c882d105622b446d949129be23b401d408f87ea00240088129018a077407e80f700f6016408e83ed0b160894052844b021a023c97880df028619f437097911cd5023e146808e81bf638c24284e725be037a0eec7bf02530fd407a8075017e029497f80ed06060024008806502522714c81882d0ec619f433f8059023a227c2d4814325e21214045412786ba049c08680f702b20fec1e981db8286364c97841d98316050a0e7c1cf035e071470941cf839e38620e8c1d11c1a06fc8e241d1838e06dc707418fa92e016602c810281a335647e381af1f690006a7a9133299e074406885b903b2063c1e58000831f041c0c783cb23b9063e083953d0796384c0c791da83b3156c33c41d1928e533ca4b4195820e0d12068c19500720342099c06501e90346a6780d081bf011c099809b0b51035606f80cf01aa09d2081c0090021024611494fd012102267cc81d11f225dfc7c981af038a353c7ca8103011107460d381a11f2a45ac7c940a1834a37240da81c5014107363dc86ff0571032604c812b00e901be52e89d900f5018e14781af00c5000e064806f000503260649496832319fc091822502361e24b4040c98afe0322088c011044e593a064c009011a0042033c193001d01763df806c809f00ac2de4003800611742bf804f07461b943e28c54809f013c3e286db00b9013e02786e118bd013e3df86e11a29010e04894fb068d005e6808cb10f22005c5e386ed177d005e37286e11781000e00181a9030e34543df8c5e800700240d4808d0191000608380810002000c70a81af23a262f420d85f72261000e08380810002000c0c781ab1c1e152421798bd268249a4a7a8fed0b22106c2fb81110bfa005c78d80bb1c224fa43f24001820e00040408e19008626848ef4043820e02040278e188003041c8ee80011c3206440df91df23a6186c021977e8003041c0004043808619bc90980668087010c0e68e18809f013c85641cf837e47720e6d0ad0396013e2dc804e839718bc4b187a6812f131404b41c78932025a0e2c4a3012d070e24f8096837f129404b41bd8952025a0dbc4b1012d06d625e8096835f12ac04b41ad896a025a0d5c4a7012d01f603e809683531ba404b41a7895e025a0d0c49d012d067e25b8096833b184c04b41978936025a0c8c4bb012d063e25f8096831b183404b418b88f2025a0c3c6f9012d003e325800e830b13fc007417d8c7e003a0bac4fb001d05b632f800e82d71664007416986ae05b20b1c10703cd057608387f0818f1e8c06340ad820e02b20acc10717c5055e551809682ab041c3e84153820e0a6a053c107014d02be08380ae829f041c0c740b7820e1382031c0b700c63b741568ee680c7018c140414b8afe3a6a0a4c79127ba1e920a3d44b1de90486223809680e301c46e4812102f205946b382611ad104860ce827927d90086010809681a3016400840b1847202c205bd0eb1d8e0abc87c40ab84524cbc0488443107a60ac417809d08060aea02cd497028e052405592f12922233c44680d1001e052c08d80b72e06156c02c875f2bfd01660a481472922233c44697030ab60484463929300b24f120a5c0ab25e20344007978f024305240a386050c365c94aff40d18156197cb0493e709ce197c0a4814725e25244467888d02364ca428c40ab8292051c09080970d2e0344a1d93e70a0611bcaff943f0c0a11f4a9c964f00160fb408c8411079602aa0a4c121012e110c22493b281a3051c090809701a257fc30d81492f1e052a0a4c61b11a220ccbc780450246186c7f6913302421a5c08d830108de62cc1e3818504d60fb41f882892c9e5a2cb4040d1801e051c068964f025e05220a6d6230219052eb82912f02850526b3e96e7024b1a844528765068503462d2800f028e048434b800b01a2)))) (q (q (ReplayFast.packedGroup 6 0x1efc66640b7816e01a402387bf199a002466b40b7816e011cb0e800f00160f04023862300b21efc007804717664db41f68cd113962fda05bc00f016e587c31180c516aa275c113834526da20f409f8cd080b3003c3118058816f003c023839d00aa002ca8480b6817f0e740058055008e2ecc1cf8b548177051466840b7975e0e7c5a3401fb03e4f7404380851f223e54067801f038e123c7c940b58f4e003a02bc7830f0a015a059c0db27ba02cc7dd81a71f6902ce0d081c71f8d02ae01d8454814b0234a8a40a380b641a204ed0cd13aa392a04cd509001d025603e81871c95024e7d2827f1aa101d60e7977f00e902468938dc7033e446a041c19f034238e203dd20d0386392a03ace0f039e474c0da91ce80e704bc0dc800680df46e40cf91c280875dfc8b591b9036e46f2014d511001d002e0079245008601841f68039020e01f40058acf011a3862005c00f008601841f6807d020e00e40058009046203841898ac12b9a2b0c6fe80ef060a00a2021c0610086019e1f684108087010c030d717001d010e007950900863f9411f817f2f69010ec4880430c5a00e40f24043808605cc0bb80128017003c922800f01b2003c00583ed082200e4a8480610c52165c20981730072002c105810700fa383a030c00f0072002c1f6950900c2269c105810700fa383cbbf816709263834818803b094200245674061801e00e400583ed0822542403383f500c1019e1ad832f02be3f32030c03900160fb42088d2104aa02da021c0b3237d00e601c808500360fb41fa8087019606c4066801d000a00044bf981f2a7a068caa4800b08220fcc05c82a100863a5c76d8a271452012404d90ae8087269c08a8ac1025a1f1a01cd54900160fb420881a32a7a0214043897f07ea007400d80cd019609440d8814f022a041c6034035a916003a016c6e1159d00963d6800e8033003c3d687a5012a0a9a008d283001f00e403a800f2c9e525c008801902360484012847d001e01ba012c0252c46010a007c025005a003c000833b0016037c2088107000a46ec06d8034804b0fb4b27801100c20fc400c94972d02046c0528121004901861f781228087010c1f9810700c2030c016406194ba006407e80110242010c1f780ff0219010e02183f1003203f4008847d07ea297403a812100c1010e07b8011003203f401680ed00f6029402187bd044a042c039806725e25244468883305720a3407d4067802200b400c80fd01da1ef40858073044a003c08181430d7e030c00580f88087006400880fd01ee2974016807b014a525c0398025845211f4095936500864cbc0ed4019a92e009400c802d001e0fccb278bb5079a11f42bc802d204e000472f812b2f1e58249c78f93239e16e4c15954903a1009601690270002009419d8107001600141f680b901be104401ac07d1c150096091802525e211f400c801100ce01ec52e812b0069019e3df802525e211f400c8011013203d406480358156525a012c1232c9e009405d9496804b004423e8019005a409c0a18c8b0cfa024409596808033009401a83f1005a409c08383f700ce02740999301107a2334041801901761f14074401981ea043c19d801125e200640558092813b1efc01a406787e2588c01ac3f7020e0fc4086832101da00b4000806d0dea409c007801101ee08a419e818d107a20dc46688431096229c1b585d701f200aca0c80610886170409a80831e3613f401a92f102ea019c1eb4083817e0042030c10d01ee08a404e400f80c2038c19d8107005a0044a4b808300c20cec00780a3292e041c07180b53056110c03740ff82220272071c00f07e20532051c00f07e20534016893f00c20c8400881230452041ca4b80a325e25c9c0d0951c814700b400080a3027a03b40308011024608a40839301107a20bc4be904681471efc05140bf8286322ca3140a3824601d403080110452041c190802d000201b40c58143013a0684090951d25e2525c05d80fc813b02346c44075927e00b2030c00f004b0fd4b27400f820e00941f9800e804b003ca4b83ef004a0044016964f00c203f403a810c80c3593ca4b8025002200b40308083823601d6039806f802200b408880e31b11018600783ef2c45003ea4b81232d02009408d8011005a01cc03a800f002200b4000811d044a1efc3d787b3128e027403084e731c64bc4a4888c711b60234a6f810d07da01ba007c025001d01d601294970106003e03a80f5017e02940168001014603b4008822500e603fc015810925e219fca488cb93206233c2738421101a1e740074109802200b40398225014a03b408181430cfa0c0cc814103814a040a07fc011005a01cc11280a503224bc407f81430207638c82384e70512504cb494083a92e0094008802d0002048c08e9681044a046c039808303224bc407f814331c6139c31a940b2d2503fe081802c810702943c2802d00e6020c04e84e701fe4bc4c7181430207251c0c540ffa922231c46889071066073204ec0a5005a01ccb498cb9111219f433f88ad02864bc435184850959020e01680a500e61efc3278083011e064c2739693197222244428765013a212c1ea8a5d01f70fb40864025a92e0094091802501f6004411292f1005a409c04694e311a2208c07f80ed00fa03c207fd2f1002208940169027011a538c463884b1086) (q (ReplayFast.packedGroup 6 0x33438e8b350e462dc438b8009165e01041ae86b1006202c45598feb07de0954208804d22c102c6020800906ba1ac41558225016103964bc825481bb0024305819d01d62bd2034c07d00d1035e01a806c809f1814086402b80da163c2c580470c4e013c015989101ae483c2e4903281af17442e3903c819f1524a27848f08761c3a066c33b00370d74037400b820e006a002c0050015032e09a800a80e7041c03940c78202002a061c0d700150306063800a817b02f400540b5820e04e2013c107004d02ce153800a8153041ca6940a3a7a2002a04ec1071f9d02660838d88812b63440054091820e445a044c1072239021e0839300810b0df400540838216002a03fc357001501d61b8800a80df0f0c005402189be0082031c0c100bb01740e281b51aa901766af81bf1f75016e004960e80b3041cb794053808e0c0c55c40438f7a0052014c7bf21f5007e0058141054e0aac00f802300520c4c181804304723d6c3e2807a80870aac089807d1a9a607caa48085010e068c03f87c7003a0334151402980160aac0048239054e044c011801f02820c0c03e80531eb625fc6a340259346002a011c00b0282007c02380230786088c07e8107068a20fc4518047033a4a7402c94db00d9008e00582a70786008c07e807d033a05bc0878d5f0166607c7d84023822601da00fc13b0045006e0978fce8027001c548400b8186026400f80090016004c0af95d7003600a4c4e83fc803f0264009816102be02d408180dd005e096400f821713c1007e009811d0049004e0128111013203240e5810700b60264012811100260ebc24991ff0086382a009c0250192002c009801f13ae0264088805d20220594853405d93d6062c02e401f8016009406480130282044400f800b004a0324009815280b7002c01280c90026050404c811100b6041c044405b93ae047c2008023804604b4023401381320094088810700b64f74aa48087257654f433a81d50a5e5e041f88a231a72018c009405b87e2009400581070192026408880750cde016c037899500fa25442b38d6f2c96174c9c28e0e80df1044012811100de382a02dc05b12a101d60838083004a032404c8111039601d2041c0cb004a041c0648099022207440e5946b0ce9016e01280c9001615dc02d8189005209541fe407b9cae04da031c0e716f62eb202ac0071511003606580ff000a0304a9e813d0192043c06b81412c960154248809100f60254006811701ca06241fb83f103a6086c04e83130352018c56e87bf161101ee041807a8123032c00280d70192592c08784912a7a00240ab8e2d02d204940768090812b38bc90081af23f1015606580ff000a04f406b80c101920504a9e809500aa00241fb81690152024204ad64b0312028a02ac0c1019603fc002813d01ae03242bb814100aa49acb6d4055819603fc002813d01ae030406481412a7a05a404880cf012a03140238ccd19ae01545aa4095827e00ec04a40cf8556088c0678050827f38bc13c9200812b02541fb8b00827b03fc065810d000b041400282a6826b350c1a58cc28267269c01d8ace8257011c094c03b0136309a093c7bd1731049617595df04a601842bb400f8292003a03cc079001d036606c800e81c30384007403f807e003a091d445001d035e06b800e818f031c007411d82b6003a08dc917001d0466bb8800e822732c400741118c5a003a087c623001d04363d2800e82171e8c00741098f22003a082c78f001d040e3c6800e81ff003c060976526ee032a07ed765001d03ee007930d1ce103e6bad800e8183003c060862d0cf103de0079763018103ae986800e81a3003ca4580ea81833f1c06880f71f1203047d5819f12fe3562060c00f01a203dc7c4948b085e5b040608753094103467da80d1035606847e292bb1f5503de1398f6501ee3eac13f906b1ab103de0cf81a31ab103d642a800e81df003c658808c81d3001c54340df800e292a03bc187166a023403b40cf819e2cdc00780df01d203bc316916f243209b41338e4926ae46ba077c00f00c25d6cae640e9801e0184074862d2eb6449412b95df04aa03348d7801d04e609c49278e4a81d3003c31680e881db03b48b8827904e63774981810481db098412f825b1c964c0c8d840e9a24a45bc130921881c7018403340df801e02ec3c780d70195025e0ce803b012d033e3df800f019e011c06f8141146604b43de8b3500125d94597808d1f8d037e06780472c1e003c0049765165e067403e803b011a025c43988c92a2a0fdc55940cf8786032e083800f248a032c8ed80cf239e06f40cb8e13303e4722067c00f019e032c06f8e1329920eba06fc00f019e032c8ed81ad23925324bbf40cf801e1eac065c0290cea51ac8e780cb303e073a065c0290cea51ac8e791c903424772064c629001d030ea2e800e817f061c0d48d14811f4db4007402b801e00ac2dd845100024db40cd9897011d02ee002800a816f5d8c00740ad80fa389a034c19d1c45015603e80ac809b1efcbcb4007801e001c0628bb3009a2d540348cd70012038405d8ccc809b003c00380c5176602fc05b85c5008e002c002975b03f60544026805506ce211c42d87c50846335c17e934e80ab0fb44d34007986e011c0fd800f2eca00240308055016e011c061813b018a2d5411386d7031a01f400340c3808e) (ReplayFast.packedGroup 6 0xce3a88996805f1d4c0a58882803b00043588085003a3db42bb92a4803b000435894c10e665f2c04a801d005e00cc2bb816b04d6363c78a806d02fa3d8c2e98f688063000401880470f7e000400880310dc2004c02383f715e605140538bb302120126089807c808321040ca4031802202cc089804100760674612402b800200d40108675081e032c012cd630141005e00080db00de00243a98a3b2d82592c14180a300e1004600b960d002200240794011ad2a583c0008011004a02340188b5516da00ec33e8049033a39a40008b55311200aa024c001004a00c45aa803b002e2afc03e808d014a5764078404583f60242018c7bf002d004607c801080570fdc5214011800200ac01f8b71011e1814046803500fa004455a80ab156d004600081030232005c0078db507ee07ec5218141017a357c1ff8010801f003c4c6402b8d2e005c1558303044a08e407c808d00fa314200bc02b01f200ac0218b2f002e2acc598867d0dc23abc46388d301d62ce402b804b0d7a03f4018402b80562cbc021c009000900ae59c800100ee011c01d801725c21a8c46788770d2e08e43de8b3500fa025c2ad898d1b99005e02d8b39165e0114b07803f16621e0c00c804d00560004597803f16621b8433e8047002e012445088cd11ae1a7cb8386bd1626097c1fb8043146605044bf805f825a357a00bc001008e0434082806d0136005a015cb2f008a583c01f8b310dc219f459c80190f06044408680eb02122c4c018802b07de23541938b1c809b0004023803b08960444bc78b26808b00045978b71004a0234023803b2a6a233c4518b390092023c5988b330089012600080470c0a0fdcc448a32808b0004597808d008e00eca9a88c711a619fc3c186bb03160114036404380022cbc0238109021a1d6c0078605008603ac995805f00d9010e00086e10d6200ec03e8e35270e11ac292908a8047089c04340138002004a00bc08b00cd001601180e300460fb400b80050046018405f812d004f0fd408a4017804e001401180350186005c04180431c4605e48594043802e012485940278f8a009c1fa8022804f001405f812d0f7e2aba011c0012c1e00140978c368023000400883ef013d005e00080470c1601b2008c001003e2882002c0112c1e0fcc00240158dc219f40aa40058022001400b80b10086009c00b87bf0029005e000800500460c4c00b8f8d018e440403d83ed00870184002841100a601fa00bc0050046004400b8061021203bc5b24017806a0014189802300de02ec06c8111002e031401a804d00d900160118005012601841898035022203e40218081002e02bc062c151017e182c7c59891201502fe0008c36815f1b9406840819f1a46d4c48900d02e24282002c0050125008e049800500020c4c040802301d602bc023806d0c1602fc00a80e10222318c37291b4817f1ef401140af8f8a008a049c0112c1d020600880612c1d01fe189808100923d1c03f9089213a09cc85a4081830201fc0498f8680a7014c06640238022008c01a80810176583a040c11307da02ca026c03503ad009e1f68b348047000401a80230222044c07c80fd082202cc013804718da2e640368c5f009a0724123860b23e6623c8ae4027804603f4013805396425e8a013c001004603f4089831301661044013808100fe014c7c340818046044407e8113062602cc208802700fe3e8c7c3830301b9009e08881228047004401a80bb2c150046000833b010202bc023803500da162c30587850022042408980bf018a2b840118223032a009c41b8443007631641f886a717ca19ecc2c40c5800202fc0578047006a01b41f780d317c902fe3de8080802302040578011024d02be3df808080e707ec039408980020312040c035002202245ce8c6d00da04240404089800230dc00887c52c322f442c5860b01a60424607811300fa0fbc587801504460654013883d088600ec4108d0d038254b405f408180020cec089808106422fa41f78ae507e2008a040c18700fa02bc57292490002034c0234011863e004400080470112035a008c001186e584441f88a32bce0044b08883f1146579c07a810f00231f140eb4003833e3d52000c0cf019203542dd808100220424000811b3122000c0c140d58eda0042014c02916fa3172050c0a100ba0692067c0c90cf103360e48b98800b001406140b195762cd204dc4931cea035203ac00714a501ae04d819d025e02a200cc7bf0031019e0c5920e8033019c02586b102f60134059806f0032011c025819d00fa019c0d486b11c9e51ac72987b71c4e01d401a89f080cf0064023804b0352013438e8067166a04bc03e81b30316035a033c019008e012c0d48717001200d4036818b253211ac09491fc8033012c0648018809703f4025405f965e01ac593404b80961c7438b968d17310136025871d0d621c5c0308f6117321d4cc77814b2d1a1ac403e80cf00bd012e38e87bf009a012c05880c1001202ec01c835d00ce0fb4000804706ba1ac412380cd026601f40ce8e3101ca377a066c00100d2011a058c03906ba019c1f681a9039202b2025c04d0f7e0d74391871d0d621c5cb478c65048e0fb420881c917ca056442288c900963adc12a8c591fd63abc570404b8d621c5c8b0804b0dc231640759897284501363df80cd0e3a1c5c59a968d0f7e))) (q (ReplayFast.packedGroup 5 0x23c001801100161efc03c4003817e00340018011007e00dc007801b011a05741f88006801b002c006803d0f7e007201ec03d0076000c008819d025e0fdc1f88041064202a2020c00d00222b2c046809c807b003468280378f7e002a000c00101d100ce00081328063000406f402f80024dc2014c001134d009600080468047000402a4021800201d200ec00119a1006e0008cd4801f0004666400780022fda001c0010006006c23580110016050400780070076000400381310039003e00280010006006c235800b001e008452d801100d61efc18f8a4e80431efc009400f8002008453e8121011a01f40078e34804300040a0803b002204bc0468fb08007002c01480010282246c07480030002050448d801b08d6002c00ec1fb1e91000e0058011033a07ec00180728037001400d80010af2003401a933923c625fc4f5814100c5006e000808f0af200d499c960912fe050400b8021081e009200bd5ef24be6392005c0010022011c00b801d044e006c0818005021a00fc302800b004600ec04680b514ce19fc0ae949114a2231c46d83ef12b9008e000804701d601b46c5858b0b560104452400b803603e4000801707e200441138047007602341fb809900162b2200dc017003e00740068c5f00360004006801f18be004400b8227008e0fc45f08087107a233405b803b011a54541fb8adc8037006c088978e803f1d1c002401d803a0004023800d002203e407580fd00da5cac5ca401d800a00042358017008e00ec008801d003603840078d8b028201f46a9401d8002005c00e83f1008e00ec008803500da49f44528841003e008c5eb401f80020074023803b006a01b493e88a1119a0044113808d0e110076000819d008d006e0008047007600340088a65011a02d200bc0050036003462a8103011e03e40878579267225fc00b802a803700040068c55008e040c0278011184e006c07c812b12ea016200dc001001a315402381030022044c035832107de2f7a006c00d07ee006c000801d008e00c435880110086298c5c981310212050400f804f022606a403e802f02de15e4b0480f728d602e402e402f800204ac2358fb0803b010c00e800d00620fdc014c7bf1549007e01880430051007600081bb000e0044059804f009201ca006c005006200240068b050f7e2b6a006c001003e00040188011001a01bc084800500122c146668c5d00a204bc1818195107a208408981a900c900363df804300622df4018801112ea022400d8b93025e065441f88a3021226dc11c8adb0032013c94e83f117be058c62b801d005e1ccc94e810d00661d6c00687b1262e00dc01e9503184d) (q (ReplayFast.packedGroup 3 0x4088814b0cf1000e002800102220004047857f01f619da000c01f00020014012800b000e002400183ed00720184561802d006601f471a800d022a00bc02f400d87ea000a000c0010017036400140018006000400583f50045002e001806107da000456180078006038c01c80c100d1000600183ed00c2000400381a900a60032003c00900060fb403081a9001600ec00381a9001b000c07180390159002e00180e307da00e40308acf0159001e03e819d004e04b4022400180060fb40308029017e00241fa80310026000401080190029000e021800d000a023c0818035000615e499c960912fe005c0154003801a) (ReplayFast.packedGroup 0 0x50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36271 : (runProg 6 (evenMask 217) (s36271,get4 s36271 0) p36271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h94 h96 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s36271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,Z7220,(R u1 Z3 1)⟩,⟨Z811,Z4688,(R Z7810 u116 116),Z811⟩,⟨Z1560,Z5575,Z1560,Z1560⟩,⟨Z2240,Z6832,Z2240,Z2240⟩⟩,⟨⟨(R Z189 u76 76),Z3668,(R Z7393 u116 116),(R Z189 u76 76)⟩,⟨(R u20 Z990 20),(R Z5011 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1791,Z5678,Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z6908,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z366 71),Z3866,(R Z7520 u116 116),(R u71 Z366 71)⟩,⟨(R u20 Z1189 20),Z5300,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1908,Z5854,Z1908,Z1908⟩,⟨(R (R Z2740 u54 54) u61 61),Z7012,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z561 12),Z4364,(R Z7641 u116 116),(R u12 Z561 12)⟩,⟨Z1377,Z5425,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z6763,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3022 57),Z7114,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3512,Z7262,(R u65 Z24 65)⟩,⟨Z864,Z4921,(R Z7851 u116 116),Z864⟩,⟨(R u64 Z1626 64),(R Z5596 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 Z2273 112),Z6851,(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z262,Z3712,(R (R Z7442 u80 80) u116 116),Z262⟩,⟨Z1070,(R Z5035 u127 127),Z1070,Z1070⟩,⟨Z1823,(R Z5707 u127 127),Z1823,Z1823⟩,⟨(R (R Z2585 u54 54) u58 58),Z6928,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z431 65),Z4100,Z7548,(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5335,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1954,Z6714,Z1954,Z1954⟩,⟨Z2834,Z7047,Z2834,Z2834⟩⟩,⟨⟨Z624,(R Z4420 u127 127),Z7698,Z624⟩,⟨(R u20 Z1396 20),Z5444,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u121 Z2128 121),(R Z6780 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3095 u58 58),Z7140,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R Z7293 u80 80),(R u1 Z41 1)⟩,⟨(R Z916 u84 84),Z4950,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1706,(R Z5620 u96 96),Z1706,Z1706⟩,⟨Z2334,Z6868,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R Z7469 u80 80),(R u7 Z306 7)⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨Z1839,Z5759,Z1839,Z1839⟩,⟨Z2651,Z6949,Z2651,Z2651⟩⟩,⟨⟨(R Z489 u76 76),Z4219,(R Z7586 u116 116),(R Z489 u76 76)⟩,⟨(R Z1312 u58 58),(R Z5362 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u7 Z1995 7),Z6731,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2875 u127 127),(R Z7069 u80 80),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z657,(R Z4458 u96 96),Z7738,Z657⟩,⟨Z1424,Z5496,Z1424,Z1424⟩,⟨(R (R Z2187 u110 110) u122 122),Z6798,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7160,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7322,Z88⟩,⟨(R u20 Z974 20),(R Z4983 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1754,(R Z5645 u96 96),Z1754,Z1754⟩,⟨(R u112 Z2429 112),Z6889,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u71 Z332 71),Z3806,(R Z7499 u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),(R Z5244 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1868 u116 116),(R Z5806 u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u20 Z2670 20),Z6978,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z544 u76 76),Z4276,(R Z7603 u116 116),(R Z544 u76 76)⟩,⟨Z1347,Z5395,Z1347,Z1347⟩,⟨Z2053,Z6747,Z2053,Z2053⟩,⟨(R u57 Z2941 57),Z7087,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4510 u127 127),(R Z7768 u116 116),(R u7 Z716 7)⟩,⟨(R u94 Z1481 94),(R Z5516 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2219,Z6815,Z2219,Z2219⟩,⟨Z3384,(R Z7191 u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,Z7239,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4704,Z7822,(R u1 Z825 1)⟩,⟨Z1579,Z5582,Z1579,Z1579⟩,⟨Z2245,Z6838,Z2245,Z2245⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3674,(R Z7402 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨Z1023,Z5016,Z1023,Z1023⟩,⟨Z1805,(R Z5686 u127 127),Z1805,Z1805⟩,⟨(R u121 Z2542 121),Z6912,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z387,Z3881,(R Z7529 u116 116),Z387⟩,⟨(R u20 Z1200 20),(R Z5306 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1921,(R Z5859 u127 127),Z1921,Z1921⟩,⟨Z2758,Z7018,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z565 12),(R Z4372 u96 96),Z7669,(R u12 Z565 12)⟩,⟨Z1384,(R Z5431 u96 96),Z1384,Z1384⟩,⟨Z2083,Z6767,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7123,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,Z7267,(R u65 Z28 65)⟩,⟨Z882,Z4927,Z882,Z882⟩,⟨(R u1 Z1666 1),(R Z5606 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 Z2280 112),Z6855,(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨Z269,Z3718,(R Z7449 u80 80),Z269⟩,⟨Z1075,Z5052,Z1075,Z1075⟩,⟨Z1827,Z5723,Z1827,Z1827⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6933 u80 80),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u12 Z444 12),Z4114,(R Z7562 u116 116),(R u12 Z444 12)⟩,⟨(R u121 Z1265 121),(R Z5342 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1973 u118 118),Z6718,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,(R Z7051 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z635,(R Z4431 u96 96),(R Z7710 u116 116),Z635⟩,⟨(R u20 (R u12 Z1402 12) 20),Z5455,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6785 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7146,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7298 u80 80),(R u1 Z45 1)⟩,⟨Z943,Z4954,Z943,Z943⟩,⟨Z1726,(R (R Z5624 u96 96) u127 127),Z1726,Z1726⟩,⟨(R (R Z2345 u110 110) u125 125),Z6874,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3776,(R Z7476 u80 80),(R u71 Z319 71)⟩,⟨(R u94 Z1113 94),(R Z5222 u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1846,(R Z5767 u127 127),Z1846,Z1846⟩,⟨Z2657,Z6955,Z2657,Z2657⟩⟩,⟨⟨Z493,Z4236,Z7591,Z493⟩,⟨Z1316,Z5374,Z1316,Z1316⟩,⟨(R u71 Z2010 71),Z6735,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,(R Z7074 u80 80),Z2884,Z2884⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4464 u96 96),Z7743,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5501,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2193,Z6802,Z2193,Z2193⟩,⟨Z3319,Z7167,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3644,Z7329,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z978 20),(R Z4989 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1758,(R (R Z5649 u96 96) u127 127),Z1758,Z1758⟩,⟨Z2438,Z6893,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z336 7),Z3825,Z7504,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),Z5256,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1874,Z5814,Z1874,Z1874⟩,⟨(R u20 Z2676 20),Z6988,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u12 Z549 12),Z4294,(R Z7616 u116 116),(R u12 Z549 12)⟩,⟨Z1363,(R Z5407 u127 127),Z1363,Z1363⟩,⟨(R u112 Z2058 112),Z6751,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7092,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4587 u127 127),(R Z7774 u116 116),(R u7 Z723 7)⟩,⟨Z1490,(R (R Z5520 u96 96) u127 127),Z1490,Z1490⟩,⟨Z2223,Z6819,Z2223,Z2223⟩,⟨Z3390,(R Z7197 u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z7250,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4716,(R Z7830 u116 116),(R u65 Z845 65)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5586 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2256,Z6842,Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R (R Z7409 u80 80) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1041,(R Z5020 u127 127),Z1041,Z1041⟩,⟨Z1815,(R Z5697 u127 127),Z1815,Z1815⟩,⟨(R u121 Z2550 121),Z6919,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4068,Z7535,(R u65 Z415 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5312 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z1925,Z5864,Z1925,Z1925⟩,⟨(R (R Z2767 u118 118) u125 125),Z7037,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z572 12),Z4387,(R Z7687 u116 116),(R u12 Z572 12)⟩,⟨Z1388,(R Z5435 u96 96),Z1388,Z1388⟩,⟨(R u121 Z2112 121),Z6771,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z7129,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7274,(R u65 Z32 65)⟩,⟨Z908,Z4938,Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5611 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2295,Z6859,Z2295,Z2295⟩⟩,⟨⟨Z288,Z3733,(R Z7456 u80 80),Z288⟩,⟨Z1082,(R Z5056 u127 127),Z1082,Z1082⟩,⟨Z1831,Z5739,Z1831,Z1831⟩,⟨Z2613,(R Z6938 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z459,Z4198,Z7572,Z459⟩,⟨(R u121 Z1274 121),(R Z5347 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1977,Z6722,Z1977,Z1977⟩,⟨Z2854,Z7058,Z2854,Z2854⟩⟩,⟨⟨Z646,(R Z4439 u96 96),(R Z7725 u116 116),Z646⟩,⟨(R u12 Z1406 12),Z5471,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6789 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 Z3219 64),(R Z7150 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R Z7302 u80 80),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4966 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1740,(R Z5630 u96 96),Z1740,Z1740⟩,⟨Z2412,Z6880,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z324 71),Z3783,(R Z7485 u80 80),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R Z5235 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1853,(R Z5782 u127 127),Z1853,Z1853⟩,⟨(R Z2661 u116 116),Z6960,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4250 u127 127),(R Z7595 u116 116),(R u12 Z503 12)⟩,⟨Z1322,Z5379,Z1322,Z1322⟩,⟨(R u71 Z2018 71),Z6739,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,(R Z7078 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u94 Z686 94),Z4472,Z7750,(R u94 Z686 94)⟩,⟨Z1461,(R Z5507 u127 127),Z1461,Z1461⟩,⟨Z2204,Z6806,Z2204,Z2204⟩,⟨Z3339,Z7174,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3651,Z7355,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z982 20),Z4993,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1762,Z5658,Z1762,Z1762⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),Z6897,(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z3837,(R Z7510 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1894,(R Z5827 u127 127),Z1894,Z1894⟩,⟨(R u20 Z2681 20),Z6993,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4311 u127 127),(R Z7625 u116 116),(R u12 Z553 12)⟩,⟨Z1368,(R Z5414 u127 127),Z1368,Z1368⟩,⟨(R u112 Z2064 112),Z6755,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2961 121),Z7097,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4604,(R Z7792 u116 116),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5540,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2228,Z6823,Z2228,Z2228⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7257,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4729 u127 127),(R Z7844 u116 116),(R u65 Z853 65)⟩,⟨(R Z1605 u127 127),(R Z5590 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2263 u48 48),(R Z6846 u116 116),(R Z2263 u48 48),(R Z2263 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3696,(R (R Z7421 u80 80) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,Z5030,Z1056,Z1056⟩,⟨Z1819,(R Z5701 u127 127),Z1819,Z1819⟩,⟨Z2576,Z6924,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z424 65),Z4076,Z7540,(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5319,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5869,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2826,Z7042,Z2826,Z2826⟩⟩,⟨⟨Z609,Z4408,Z7693,Z609⟩,⟨Z1392,(R Z5440 u96 96),Z1392,Z1392⟩,⟨(R u121 Z2121 121),Z6775,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3069 u127 127),(R Z7135 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R Z7281 u116 116),(R u1 Z36 1)⟩,⟨(R Z912 u84 84),Z4946,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u65 Z1700 65),(R Z5615 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6864,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z295,Z3741,(R Z7463 u80 80),Z295⟩,⟨(R (R Z1101 u30 30) u54 54),Z5203,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1835,(R Z5749 u127 127),Z1835,Z1835⟩,⟨Z2632,(R Z6942 u80 80),Z2632,Z2632⟩⟩,⟨⟨Z484,(R Z4203 u96 96),Z7581,Z484⟩,⟨(R u121 Z1280 121),(R (R Z5351 u96 96) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1987 7),Z6726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2863,Z7063,Z2863,Z2863⟩⟩,⟨⟨Z651,(R Z4450 u96 96),Z7733,Z651⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5485,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2177,Z6794,Z2177,Z2177⟩,⟨(R Z3237 u61 61),Z7155,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7309,(R u65 Z69 65)⟩,⟨Z969,(R Z4979 u96 96),Z969,Z969⟩,⟨Z1746,(R Z5640 u96 96),Z1746,Z1746⟩,⟨(R Z2425 u48 48),Z6885,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨(R u71 Z328 71),Z3792,Z7492,(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5239 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1862,(R Z5788 u127 127),Z1862,Z1862⟩,⟨Z2665,(R Z6969 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z538,(R Z4264 u96 96),Z7599,Z538⟩,⟨(R u94 Z1331 94),(R Z5389 u127 127),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u71 Z2023 71),Z6743,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7083,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4502,(R Z7757 u116 116),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),(R Z5511 u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2212,Z6811,Z2212,Z2212⟩,⟨Z3376,Z7185,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3661,Z7367,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z986 20),Z5000,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1773,Z5666,Z1773,Z1773⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R Z6902 u80 80),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z3859,Z7515,(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R Z5284 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1900,(R Z5834 u127 127),Z1900,Z1900⟩,⟨(R u20 Z2685 20),Z6997,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u12 Z557 12),Z4340,Z7635,(R u12 Z557 12)⟩,⟨Z1373,Z5419,Z1373,Z1373⟩,⟨(R u112 Z2070 112),Z6759,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3018,(R Z7105 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z759 12),(R Z4620 u127 127),Z7798,(R u12 Z759 12)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5551,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2236,(R Z6827 u116 116),Z2236,Z2236⟩,⟨Z3439,(R Z7213 u116 116),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,Z7223,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4692 u127 127),(R Z7813 u116 116),(R u1 Z814 1)⟩,⟨Z1564,(R Z5576 u127 127),Z1564,Z1564⟩,⟨Z2241,Z6835,Z2241,Z2241⟩⟩,⟨⟨(R Z190 u84 84),Z3670,(R Z7398 u80 80),(R Z190 u84 84)⟩,⟨(R u20 Z992 20),Z5012,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1793,(R Z5679 u127 127),Z1793,Z1793⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3868,Z7521,(R u71 Z367 71)⟩,⟨(R u20 Z1193 20),Z5301,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1914,Z5855,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z7013,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4367 u127 127),Z7642,(R u12 Z562 12)⟩,⟨Z1378,Z5426,Z1378,Z1378⟩,⟨Z2075,(R Z6764 u80 80),Z2075,Z2075⟩,⟨(R u57 Z3029 57),(R Z7116 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3515,(R Z7263 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z875 20),(R Z4924 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1627 u30 30),(R (R Z5597 u96 96) u127 127),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u112 Z2274 112),Z6852,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨Z265,Z3713,(R Z7444 u80 80),Z265⟩,⟨Z1072,Z5045,Z1072,Z1072⟩,⟨Z1824,Z5715,Z1824,Z1824⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6930 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z436,Z4102,(R Z7550 u116 116),Z436⟩,⟨(R u57 Z1244 57),Z5338,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1957,Z6715,Z1957,Z1957⟩,⟨Z2836,Z7048,Z2836,Z2836⟩⟩,⟨⟨Z625,(R Z4422 u96 96),Z7700,Z625⟩,⟨(R u12 Z1397 12),Z5445,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2131,(R Z6782 u80 80),Z2131,Z2131⟩,⟨Z3107,Z7141,Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7294 u80 80),(R u1 Z42 1)⟩,⟨Z917,(R Z4951 u127 127),Z917,Z917⟩,⟨Z1712,(R Z5621 u96 96),Z1712,Z1712⟩,⟨Z2336,Z6869,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z316 7),Z3757,(R Z7470 u80 80),(R u7 Z316 7)⟩,⟨(R u94 Z1107 94),(R Z5209 u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1842,(R Z5760 u127 127),Z1842,Z1842⟩,⟨Z2652,Z6950,Z2652,Z2652⟩⟩,⟨⟨(R Z490 u76 76),Z4223,Z7588,(R Z490 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5371,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1996 7),Z6732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),(R Z7071 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z663,(R Z4459 u96 96),(R Z7739 u116 116),Z663⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5497,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6799,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7162,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,Z7323,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z975 20),(R Z4985 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1755,(R (R Z5646 u96 96) u127 127),Z1755,Z1755⟩,⟨(R u112 Z2431 112),Z6890,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u71 Z333 71),Z3822,Z7500,(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5245 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1869 u116 116),Z5807,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2672,(R Z6980 u116 116),Z2672,Z2672⟩⟩,⟨⟨Z545,Z4278,Z7607,Z545⟩,⟨Z1349,(R Z5396 u127 127),Z1349,Z1349⟩,⟨(R Z2054 u48 48),Z6748,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2945 57),Z7088,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4548,Z7769,(R u7 Z719 7)⟩,⟨Z1484,(R Z5517 u96 96),Z1484,Z1484⟩,⟨Z2220,(R Z6816 u116 116),Z2220,Z2220⟩,⟨Z3385,(R Z7192 u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3455,Z7244,(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z4707 u127 127),Z7823,(R u1 Z827 1)⟩,⟨Z1590,(R Z5583 u127 127),Z1590,Z1590⟩,⟨(R u12 Z2246 12),Z6839,(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩,⟨⟨Z194,Z3675,(R Z7403 u80 80),Z194⟩,⟨Z1030,Z5017,Z1030,Z1030⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R u121 Z2544 121),Z6913,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3966,Z7531,(R u1 Z389 1)⟩,⟨Z1206,(R Z5309 u127 127),Z1206,Z1206⟩,⟨Z1922,Z5860,Z1922,Z1922⟩,⟨Z2761,(R Z7020 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u12 Z566 12),Z4375,(R Z7671 u116 116),(R u12 Z566 12)⟩,⟨Z1385,(R Z5432 u96 96),Z1385,Z1385⟩,⟨(R u57 Z2086 57),Z6768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7124,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,Z7269,(R u65 Z29 65)⟩,⟨Z895,Z4935,Z895,Z895⟩,⟨(R u1 Z1672 1),(R (R Z5607 u96 96) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2282,Z6856,Z2282,Z2282⟩⟩,⟨⟨Z270,Z3725,(R Z7450 u80 80),Z270⟩,⟨Z1076,(R Z5053 u127 127),Z1076,Z1076⟩,⟨Z1828,(R Z5724 u127 127),Z1828,Z1828⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6935 u80 80),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z452 12),Z4116,(R Z7566 u116 116),(R u12 Z452 12)⟩,⟨(R u121 Z1268 121),(R Z5343 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6719,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2850,(R Z7053 u80 80),Z2850,Z2850⟩⟩,⟨⟨Z638,(R Z4434 u96 96),(R Z7716 u116 116),Z638⟩,⟨(R u20 Z1403 20),Z5462,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6786 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7147,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7299 u80 80),(R u65 Z62 65)⟩,⟨Z954,Z4956,Z954,Z954⟩,⟨Z1729,(R Z5626 u96 96),Z1729,Z1729⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6876 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3778,(R (R Z7477 u80 80) u116 116),(R u71 Z320 71)⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1848,Z5777,Z1848,Z1848⟩,⟨Z2658,Z6956,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z496 12),Z4238,Z7592,(R u12 Z496 12)⟩,⟨Z1317,Z5376,Z1317,Z1317⟩,⟨(R u71 Z2012 71),Z6736,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,(R Z7075 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4466 u96 96) u127 127),Z7744,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5502 u127 127),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2194,Z6803,Z2194,Z2194⟩,⟨Z3321,(R Z7168 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3645,Z7339,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z979 20),(R (R Z4990 u96 96) u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1759,(R Z5650 u96 96),Z1759,Z1759⟩,⟨Z2440,Z6894,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z337 7),Z3830,Z7505,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5257 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1877,(R Z5815 u127 127),Z1877,Z1877⟩,⟨Z2678,(R Z6990 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u12 Z550 12),Z4296,(R Z7621 u116 116),(R u12 Z550 12)⟩,⟨Z1364,Z5408,Z1364,Z1364⟩,⟨Z2059,Z6752,Z2059,Z2059⟩,⟨(R u121 Z2955 121),(R Z7093 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4592,Z7777,(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),Z5522,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2224,Z6820,Z2224,Z2224⟩,⟨Z3412,(R Z7198 u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,Z7253,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4720 u127 127),(R Z7832 u116 116),(R u65 Z847 65)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5587 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u12 Z2257 12),Z6843,(R u12 Z2257 12),(R u12 Z2257 12)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R Z7412 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5021,Z1044,Z1044⟩,⟨Z1816,Z5698,Z1816,Z1816⟩,⟨(R u121 Z2551 121),Z6920,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4071 u96 96),Z7536,(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5314 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z1928,Z5866,Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7038 u80 80),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z599,Z4392,Z7688,Z599⟩,⟨Z1389,(R Z5437 u96 96),Z1389,Z1389⟩,⟨(R u121 Z2115 121),Z6772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z7130,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R Z7276 u116 116),(R u65 Z33 65)⟩,⟨Z909,(R Z4939 u96 96),Z909,Z909⟩,⟨(R u65 Z1694 65),(R Z5612 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,Z6860,Z2310,Z2310⟩⟩,⟨⟨Z289,Z3737,(R Z7457 u80 80),Z289⟩,⟨Z1088,(R Z5195 u96 96),Z1088,Z1088⟩,⟨Z1832,Z5741,Z1832,Z1832⟩,⟨Z2619,(R Z6939 u80 80),Z2619,Z2619⟩⟩,⟨⟨Z465,Z4199,Z7575,Z465⟩,⟨(R u121 Z1276 121),(R Z5348 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1981 7),Z6723,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,Z7059,Z2855,Z2855⟩⟩,⟨⟨Z647,(R Z4440 u96 96),Z7726,Z647⟩,⟨Z1407,(R Z5472 u127 127),Z1407,Z1407⟩,⟨Z2164,(R Z6790 u80 80),Z2164,Z2164⟩,⟨(R u64 Z3220 64),Z7152,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R Z7303 u80 80),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),Z4969,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1741,(R (R Z5631 u96 96) u127 127),Z1741,Z1741⟩,⟨Z2413,(R Z6881 u116 116),Z2413,Z2413⟩⟩,⟨⟨(R u71 Z325 71),Z3784,(R (R Z7488 u80 80) u116 116),(R u71 Z325 71)⟩,⟨Z1129,(R Z5236 u96 96),Z1129,Z1129⟩,⟨Z1855,Z5784,Z1855,Z1855⟩,⟨(R Z2662 u116 116),Z6961,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z519,(R Z4251 u127 127),Z7596,Z519⟩,⟨(R u94 Z1325 94),Z5380,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u71 Z2019 71),Z6740,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7079 u80 80),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z695 94),Z4477,(R Z7752 u116 116),(R u94 Z695 94)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2207,Z6807,Z2207,Z2207⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z7358,Z141⟩,⟨(R u20 Z983 20),Z4996,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1763,Z5661,Z1763,Z1763⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6898,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3840,Z7512,(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5276 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,⟨(R u20 Z2682 20),Z6994,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u12 Z554 12),(R Z4312 u127 127),(R Z7628 u116 116),(R u12 Z554 12)⟩,⟨Z1369,(R Z5416 u127 127),Z1369,Z1369⟩,⟨(R u112 Z2067 112),Z6756,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2962 121),Z7098,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4614,Z7793,(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5541 u127 127),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2230,Z6824,Z2230,Z2230⟩,⟨Z3428,Z7204,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7258,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4730 u127 127),(R Z7846 u116 116),(R u65 Z854 65)⟩,⟨Z1612,(R Z5592 u96 96),Z1612,Z1612⟩,⟨(R u112 Z2269 112),Z6848,(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3707,(R Z7430 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,Z5031,Z1058,Z1058⟩,⟨Z1820,Z5703,Z1820,Z1820⟩,⟨(R (R Z2581 u54 54) u58 58),Z6925,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z4082,Z7541,(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5326 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5871 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,Z7043,Z2827,Z2827⟩⟩,⟨⟨Z620,Z4410,(R Z7695 u116 116),Z620⟩,⟨Z1393,(R Z5441 u96 96),Z1393,Z1393⟩,⟨(R u121 Z2123 121),Z6776,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z7137,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7285 u116 116),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),Z4947,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1701 65),(R (R Z5616 u96 96) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6865,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z296,Z3750,(R Z7465 u80 80),Z296⟩,⟨(R (R Z1102 u30 30) u54 54),Z5205,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1836,Z5750,Z1836,Z1836⟩,⟨Z2634,(R (R Z6944 u80 80) u116 116),Z2634,Z2634⟩⟩,⟨⟨Z486,Z4214,Z7582,Z486⟩,⟨Z1288,Z5352,Z1288,Z1288⟩,⟨(R u7 Z1990 7),Z6727,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2872 u127 127),Z7064,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z652,(R Z4451 u96 96),Z7734,Z652⟩,⟨(R u20 Z1412 20),Z5486,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6795,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7156 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z7316,(R u65 Z70 65)⟩,⟨(R u20 Z971 20),(R Z4980 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1750,(R Z5641 u96 96),Z1750,Z1750⟩,⟨(R Z2426 u48 48),(R Z6886 u80 80),(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u71 Z329 71),Z3801,Z7494,(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5241 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1865 u116 116),Z5791,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2667,Z6973,Z2667,Z2667⟩⟩,⟨⟨(R Z540 u76 76),Z4267,Z7600,(R Z540 u76 76)⟩,⟨(R Z1338 u122 122),Z5391,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2030,Z6744,Z2030,Z2030⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7084,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4504,Z7759,(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),(R Z5512 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2213,Z6812,Z2213,Z2213⟩,⟨Z3378,(R Z7186 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3663,(R Z7368 u116 116),(R u12 Z159 12)⟩,⟨(R u20 Z987 20),(R Z5001 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨Z2507,Z6903,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z361 71),Z3861,Z7516,(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5289,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1902,Z5835,Z1902,Z1902⟩,⟨(R u20 Z2686 20),(R Z6999 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u12 Z558 12),Z4348,Z7636,(R u12 Z558 12)⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨(R u112 Z2071 112),Z6760,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3019 57),Z7106,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z770 12),Z4644,Z7799,(R u12 Z770 12)⟩,⟨Z1553,(R Z5558 u127 127),Z1553,Z1553⟩,⟨Z2237,Z6828,Z2237,Z2237⟩,⟨Z3441,Z7215,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R Z7225 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4696,(R Z7815 u116 116),(R u1 Z817 1)⟩,⟨Z1566,Z5579,Z1566,Z1566⟩,⟨Z2242,Z6836,Z2242,Z2242⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3671,(R Z7400 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z994 20),Z5013,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1797,Z5682,Z1797,Z1797⟩,⟨(R u121 Z2538 121),Z6910,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3875,Z7522,(R u71 Z370 71)⟩,⟨(R u20 Z1195 20),(R Z5302 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z1919,(R Z5856 u127 127),Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7014 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u12 Z563 12),(R Z4370 u96 96),Z7648,(R u12 Z563 12)⟩,⟨Z1379,Z5428,Z1379,Z1379⟩,⟨(R u112 Z2076 112),Z6765,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3030 57),Z7118,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z7265,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),Z4925,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1659,(R Z5598 u96 96),Z1659,Z1659⟩,⟨Z2276,Z6853,Z2276,Z2276⟩⟩,⟨⟨Z267,Z3715,(R Z7445 u80 80),Z267⟩,⟨Z1073,(R Z5046 u127 127),Z1073,Z1073⟩,⟨Z1825,(R Z5716 u127 127),Z1825,Z1825⟩,⟨Z2596,Z6931,Z2596,Z2596⟩⟩,⟨⟨Z440,Z4104,Z7557,Z440⟩,⟨(R u57 Z1245 57),(R Z5340 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1963,(R Z6716 u80 80),Z1963,Z1963⟩,⟨Z2838,Z7049,Z2838,Z2838⟩⟩,⟨⟨Z629,(R Z4423 u96 96),Z7701,Z629⟩,⟨(R u20 Z1399 20),Z5452,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2136,(R Z6783 u80 80),Z2136,Z2136⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7143 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z7296 u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z922 20),Z4952,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1723,(R Z5622 u96 96),Z1723,Z1723⟩,⟨(R (R Z2342 u110 110) u125 125),Z6871,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R (R Z7472 u80 80) u116 116),(R u7 Z317 7)⟩,⟨Z1108,Z5220,Z1108,Z1108⟩,⟨Z1844,Z5765,Z1844,Z1844⟩,⟨Z2655,Z6951,Z2655,Z2655⟩⟩,⟨⟨Z491,Z4230,Z7589,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5372 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u7 Z1997 7),(R Z6733 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2877 u127 127),(R Z7072 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4462 u96 96),Z7741,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5498 u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2189,Z6800,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7163,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,Z7325,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z976 20),(R Z4986 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1756,(R Z5647 u96 96),Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z6891,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z334,Z3823,Z7501,Z334⟩,⟨(R u7 Z1148 7),(R (R Z5246 u96 96) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1870 u116 116),Z5809,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u20 Z2673 20),Z6983,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u12 Z547 12),Z4291,(R Z7610 u116 116),(R u12 Z547 12)⟩,⟨Z1358,Z5405,Z1358,Z1358⟩,⟨(R Z2055 u48 48),(R Z6749 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2946 57),Z7090,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4570,Z7771,(R u7 Z720 7)⟩,⟨Z1485,(R Z5518 u96 96),Z1485,Z1485⟩,⟨Z2221,Z6817,Z2221,Z2221⟩,⟨Z3386,(R Z7193 u80 80),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R Z7246 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4708 u127 127),(R Z7825 u116 116),(R u65 Z840 65)⟩,⟨Z1591,Z5584,Z1591,Z1591⟩,⟨(R u12 Z2251 12),Z6840,(R u12 Z2251 12),(R u12 Z2251 12)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3677,(R Z7404 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5018,Z1032,Z1032⟩,⟨Z1813,Z5695,Z1813,Z1813⟩,⟨(R u121 Z2547 121),(R Z6915 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4058,Z7532,(R u1 Z392 1)⟩,⟨Z1212,Z5310,Z1212,Z1212⟩,⟨Z1923,(R Z5861 u127 127),Z1923,Z1923⟩,⟨Z2764,(R Z7025 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z569 12),Z4376,(R Z7680 u116 116),(R u12 Z569 12)⟩,⟨Z1386,(R Z5433 u96 96),Z1386,Z1386⟩,⟨(R u57 Z2089 57),Z6769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7126 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7270 u116 116),(R u65 Z30 65)⟩,⟨Z897,(R Z4936 u127 127),Z897,Z897⟩,⟨(R u1 Z1675 1),(R Z5608 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u112 Z2285 112),Z6857,(R u112 Z2285 112),(R u112 Z2285 112)⟩⟩,⟨⟨Z271,Z3727,(R (R Z7451 u80 80) u116 116),Z271⟩,⟨Z1077,Z5054,Z1077,Z1077⟩,⟨Z1829,Z5730,Z1829,Z1829⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6936 u80 80),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4119 u127 127),Z7568,(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),(R Z5344 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6720,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2851,Z7054,Z2851,Z2851⟩⟩,⟨⟨Z641,(R Z4435 u96 96),Z7722,Z641⟩,⟨(R u12 Z1404 12),(R Z5463 u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2160 u58 58),(R Z6787 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7148,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R Z7300 u80 80),(R u65 Z63 65)⟩,⟨Z958,Z4964,Z958,Z958⟩,⟨Z1734,(R Z5627 u96 96),Z1734,Z1734⟩,⟨(R Z2347 u125 125),Z6878,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3780,(R (R Z7481 u80 80) u116 116),(R u71 Z321 71)⟩,⟨(R u94 Z1116 94),Z5233,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1849,(R Z5778 u127 127),Z1849,Z1849⟩,⟨Z2659,(R Z6957 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u12 Z499 12),Z4242,Z7593,(R u12 Z499 12)⟩,⟨(R u94 Z1319 94),Z5377,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u71 Z2013 71),Z6737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,(R Z7076 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z683,(R (R Z4467 u96 96) u127 127),(R Z7746 u116 116),Z683⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5504,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2196,(R Z6804 u116 116),Z2196,Z2196⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3647,Z7349,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z980 20),Z4991,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1760,(R (R Z5651 u96 96) u127 127),Z1760,Z1760⟩,⟨(R Z2453 u127 127),Z6895,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3833,Z7507,(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R Z5267 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1879,(R Z5816 u127 127),Z1879,Z1879⟩,⟨(R u20 Z2679 20),Z6991,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u12 Z551 12),Z4303,Z7622,(R u12 Z551 12)⟩,⟨Z1365,(R Z5411 u127 127),Z1365,Z1365⟩,⟨(R u112 Z2061 112),Z6753,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2956 121),Z7094,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4598,(R Z7780 u116 116),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5523,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2225,Z6821,Z2225,Z2225⟩,⟨Z3424,(R Z7199 u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,Z7254,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4724,(R Z7838 u116 116),(R u65 Z849 65)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5588 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u12 Z2258 12),Z6844,(R u12 Z2258 12),(R u12 Z2258 12)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3691,(R Z7413 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,Z5027,Z1046,Z1046⟩,⟨Z1817,Z5699,Z1817,Z1817⟩,⟨Z2556,Z6922,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z421 65),(R Z4072 u96 96),(R Z7537 u116 116),(R u65 Z421 65)⟩,⟨(R Z1231 u84 84),Z5315,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z1931,(R Z5867 u127 127),Z1931,Z1931⟩,⟨(R (R Z2770 u118 118) u125 125),Z7039,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z602,Z4400,Z7689,Z602⟩,⟨Z1390,(R Z5438 u96 96),Z1390,Z1390⟩,⟨(R u121 Z2117 121),Z6773,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7132,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,Z7277,(R u65 Z34 65)⟩,⟨Z910,Z4940,Z910,Z910⟩,⟨(R u65 Z1695 65),(R Z5613 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6861 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z293,Z3738,(R (R Z7459 u80 80) u116 116),Z293⟩,⟨(R (R Z1098 u30 30) u54 54),Z5198,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1833,(R Z5742 u127 127),Z1833,Z1833⟩,⟨Z2620,(R Z6940 u80 80),Z2620,Z2620⟩⟩,⟨⟨Z473,Z4200,Z7578,Z473⟩,⟨(R u121 Z1277 121),(R Z5349 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1984 7),Z6724,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2857,Z7060,Z2857,Z2857⟩⟩,⟨⟨Z649,(R Z4447 u96 96),(R Z7728 u116 116),Z649⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5479,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2166,(R (R Z6791 u80 80) u116 116),Z2166,Z2166⟩,⟨(R u64 Z3221 64),Z7153,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,(R (R Z7305 u80 80) u116 116),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),Z4977,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1743,(R Z5638 u96 96),Z1743,Z1743⟩,⟨Z2418,(R Z6883 u116 116),Z2418,Z2418⟩⟩,⟨⟨(R u71 Z326 71),Z3786,Z7490,(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5237 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1857,(R Z5785 u127 127),Z1857,Z1857⟩,⟨(R Z2663 u116 116),Z6962,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z531,Z4260,Z7597,Z531⟩,⟨(R u94 Z1326 94),(R Z5381 u127 127),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z7080 u80 80) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4484,Z7753,(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5509 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2209,Z6808,Z2209,Z2209⟩,⟨Z3373,Z7179,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3656,Z7359,(R u20 (R u12 Z155 12) 20)⟩,⟨(R u20 Z984 20),Z4997,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1764,(R Z5662 u127 127),Z1764,Z1764⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R Z6899 u116 116),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3854,Z7513,(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5282,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1898,(R Z5831 u127 127),Z1898,Z1898⟩,⟨Z2683,Z6995,Z2683,Z2683⟩⟩,⟨⟨(R u12 Z555 12),Z4316,(R Z7632 u116 116),(R u12 Z555 12)⟩,⟨Z1370,(R Z5417 u127 127),Z1370,Z1370⟩,⟨Z2068,Z6757,Z2068,Z2068⟩,⟨(R u121 Z2963 121),Z7101,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4616,(R Z7794 u116 116),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5549,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2232,Z6825,Z2232,Z2232⟩,⟨Z3430,Z7206,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,Z7260,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4731 u127 127),(R Z7848 u116 116),(R u65 Z856 65)⟩,⟨Z1614,(R Z5593 u96 96),Z1614,Z1614⟩,⟨Z2270,Z6849,Z2270,Z2270⟩⟩,⟨⟨Z247,Z3708,(R Z7435 u80 80),Z247⟩,⟨Z1062,Z5033,Z1062,Z1062⟩,⟨Z1821,Z5705,Z1821,Z1821⟩,⟨(R (R Z2582 u54 54) u58 58),Z6926,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),Z4084,Z7543,(R u65 Z428 65)⟩,⟨Z1235,(R Z5327 u96 96),Z1235,Z1235⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5872 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,Z7044,Z2830,Z2830⟩⟩,⟨⟨Z621,Z4416,Z7696,Z621⟩,⟨Z1394,(R (R Z5442 u96 96) u127 127),Z1394,Z1394⟩,⟨(R u121 Z2125 121),(R Z6777 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3088 64),Z7138,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R Z7288 u116 116),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),Z4948,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u65 Z1703 65),(R Z5617 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2321 u61 61),Z6866,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z297,Z3753,(R (R Z7466 u80 80) u116 116),Z297⟩,⟨Z1103,Z5206,Z1103,Z1103⟩,⟨Z1837,(R Z5751 u127 127),Z1837,Z1837⟩,⟨Z2635,Z6946,Z2635,Z2635⟩⟩,⟨⟨(R Z487 u76 76),Z4215,Z7583,(R Z487 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5353,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u7 Z1992 7),Z6728,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2873 u127 127),(R Z7066 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z653,(R Z4452 u96 96),Z7736,Z653⟩,⟨(R u12 Z1413 12),(R Z5487 u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6796,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7158,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7318 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z972 20),(R Z4981 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1752,(R (R Z5642 u96 96) u127 127),Z1752,Z1752⟩,⟨Z2427,Z6887,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z330 71),Z3803,Z7495,(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5242 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1866,Z5794,Z1866,Z1866⟩,⟨Z2668,Z6975,Z2668,Z2668⟩⟩,⟨⟨(R Z541 u76 76),Z4274,Z7601,(R Z541 u76 76)⟩,⟨Z1341,Z5392,Z1341,Z1341⟩,⟨Z2042,Z6745,Z2042,Z2042⟩,⟨(R u57 Z2939 57),Z7085,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4506,(R Z7761 u116 116),(R u7 Z713 7)⟩,⟨(R u94 Z1478 94),(R Z5513 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2216,Z6813,Z2216,Z2216⟩,⟨Z3380,(R Z7188 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3665,Z7379,(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z988 20),Z5002,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1788,(R Z5671 u127 127),Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z6904,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3862,Z7517,(R u71 Z363 71)⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨Z1903,(R Z5836 u127 127),Z1903,Z1903⟩,⟨Z2719,(R Z7007 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u12 Z559 12),Z4352,Z7638,(R u12 Z559 12)⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨Z2072,Z6761,Z2072,Z2072⟩,⟨(R u57 Z3020 57),Z7107,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z775 12),(R Z4647 u127 127),(R Z7801 u116 116),(R u12 Z775 12)⟩,⟨Z1554,Z5564,Z1554,Z1554⟩,⟨Z2238,Z6829,Z2238,Z2238⟩,⟨Z3443,Z7217,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3452,(R Z7236 u116 116),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4700,(R Z7821 u116 116),(R u1 Z823 1)⟩,⟨Z1574,(R Z5580 u127 127),Z1574,Z1574⟩,⟨Z2244,(R Z6837 u116 116),Z2244,Z2244⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3672,(R Z7401 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z996 20),Z5015,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1799,Z5685,Z1799,Z1799⟩,⟨(R u121 Z2541 121),Z6911,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z386 u80 80),Z3880,Z7527,(R Z386 u80 80)⟩,⟨Z1197,Z5305,Z1197,Z1197⟩,⟨Z1920,Z5858,Z1920,Z1920⟩,⟨Z2757,Z7016,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z564 12),(R Z4371 u96 96),(R Z7650 u116 116),(R u12 Z564 12)⟩,⟨Z1381,Z5429,Z1381,Z1381⟩,⟨Z2079,Z6766,Z2079,Z2079⟩,⟨(R u57 Z3032 57),Z7119,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3522,Z7266,(R u65 Z27 65)⟩,⟨(R u20 Z879 20),Z4926,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u1 Z1663 1),(R Z5602 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2279 112),(R Z6854 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨Z268,Z3716,(R Z7446 u80 80),Z268⟩,⟨Z1074,Z5049,Z1074,Z1074⟩,⟨Z1826,Z5720,Z1826,Z1826⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6932 u80 80),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u12 Z441 12),Z4110,(R Z7559 u116 116),(R u12 Z441 12)⟩,⟨(R u57 Z1248 57),(R Z5341 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6717,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2843,Z7050,Z2843,Z2843⟩⟩,⟨⟨Z632,(R Z4424 u96 96),(R Z7703 u116 116),Z632⟩,⟨(R u12 Z1400 12),(R Z5453 u127 127),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2151,(R Z6784 u80 80),Z2151,Z2151⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7145,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7297 u80 80),(R u1 Z44 1)⟩,⟨(R u20 Z926 20),(R Z4953 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1724,(R Z5623 u96 96),Z1724,Z1724⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6872 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z3775,(R Z7475 u80 80),(R u71 Z318 71)⟩,⟨(R u94 Z1110 94),(R Z5221 u127 127),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1845,Z5766,Z1845,Z1845⟩,⟨Z2656,Z6952,Z2656,Z2656⟩⟩,⟨⟨(R Z492 u76 76),Z4232,Z7590,(R Z492 u76 76)⟩,⟨(R u94 Z1315 94),Z5373,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u71 Z2007 71),Z6734,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z7073 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4463 u96 96),Z7742,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5500,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2191,Z6801,Z2191,Z2191⟩,⟨Z3317,(R Z7165 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,Z7326,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z977 20),(R Z4987 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1757,(R Z5648 u96 96),Z1757,Z1757⟩,⟨(R u112 Z2434 112),Z6892,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u7 Z335 7),Z3824,Z7503,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5248,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1871,(R Z5810 u127 127),Z1871,Z1871⟩,⟨(R u20 Z2675 20),Z6985,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u12 Z548 12),Z4292,Z7612,(R u12 Z548 12)⟩,⟨Z1362,Z5406,Z1362,Z1362⟩,⟨Z2057,Z6750,Z2057,Z2057⟩,⟨(R u57 Z2947 57),Z7091,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4584,Z7772,(R u7 Z722 7)⟩,⟨Z1487,(R Z5519 u96 96),Z1487,Z1487⟩,⟨Z2222,Z6818,Z2222,Z2222⟩,⟨Z3388,(R Z7195 u80 80),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3458,Z7248,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4710,(R Z7828 u116 116),(R u65 Z843 65)⟩,⟨(R Z1600 u96 96),(R Z5585 u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u12 Z2252 12),Z6841,(R u12 Z2252 12),(R u12 Z2252 12)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3679,(R Z7407 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5019,Z1038,Z1038⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R u121 Z2548 121),Z6918,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4060,Z7534,(R u1 Z398 1)⟩,⟨Z1224,(R Z5311 u127 127),Z1224,Z1224⟩,⟨Z1924,(R Z5862 u127 127),Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7032 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z570 12),Z4383,(R Z7683 u116 116),(R u12 Z570 12)⟩,⟨Z1387,(R Z5434 u96 96),Z1387,Z1387⟩,⟨(R u57 Z2095 57),Z6770,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7128,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7273,(R u65 Z31 65)⟩,⟨Z899,Z4937,Z899,Z899⟩,⟨(R u65 Z1689 65),(R Z5609 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2292 u76 76),Z6858,(R Z2292 u76 76),(R Z2292 u76 76)⟩⟩,⟨⟨Z286,Z3729,(R Z7453 u80 80),Z286⟩,⟨Z1079,(R Z5055 u127 127),Z1079,Z1079⟩,⟨Z1830,(R Z5731 u127 127),Z1830,Z1830⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6937 u80 80),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u12 Z456 12),Z4191,Z7569,(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),(R Z5346 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6721,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2852,Z7055,Z2852,Z2852⟩⟩,⟨⟨Z644,(R Z4436 u96 96),Z7723,Z644⟩,⟨(R u20 Z1405 20),Z5464,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6788 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3218 64),Z7149,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R Z7301 u80 80),(R u65 Z64 65)⟩,⟨Z961,(R Z4965 u127 127),Z961,Z961⟩,⟨Z1735,(R Z5629 u96 96),Z1735,Z1735⟩,⟨Z2401,(R Z6879 u116 116),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z322 71),Z3782,(R (R Z7484 u80 80) u116 116),(R u71 Z322 71)⟩,⟨(R u94 Z1119 94),(R Z5234 u127 127),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1851,Z5781,Z1851,Z1851⟩,⟨(R Z2660 u116 116),Z6959,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u12 Z500 12),Z4248,Z7594,(R u12 Z500 12)⟩,⟨(R u94 Z1320 94),Z5378,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u71 Z2016 71),Z6738,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,(R Z7077 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4468 u96 96) u127 127),Z7749,(R u94 Z684 94)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨Z2198,Z6805,Z2198,Z2198⟩,⟨Z3328,(R Z7170 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3649,Z7354,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z981 20),Z4992,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1761,(R (R Z5652 u96 96) u127 127),Z1761,Z1761⟩,⟨(R u112 Z2485 112),Z6896,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u7 Z339 7),Z3835,Z7508,(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5274,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1893,Z5826,Z1893,Z1893⟩,⟨Z2680,Z6992,Z2680,Z2680⟩⟩,⟨⟨(R u12 Z552 12),Z4308,Z7623,(R u12 Z552 12)⟩,⟨Z1366,Z5413,Z1366,Z1366⟩,⟨Z2062,Z6754,Z2062,Z2062⟩,⟨(R u121 Z2957 121),Z7096,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4602,(R Z7789 u116 116),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5531 u127 127),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2226,Z6822,Z2226,Z2226⟩,⟨Z3425,(R (R Z7200 u80 80) u116 116),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R Z7255 u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4726 u127 127),(R Z7842 u116 116),(R u65 Z851 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5589 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u12 Z2262 12),Z6845,(R u12 Z2262 12),(R u12 Z2262 12)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3692,(R Z7419 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5028 u127 127),Z1049,Z1049⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨Z2560,Z6923,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z422 65),Z4074,Z7539,(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),Z5317,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1937,(R Z5868 u127 127),Z1937,Z1937⟩,⟨Z2825,Z7040,Z2825,Z2825⟩⟩,⟨⟨Z605,Z4404,Z7690,Z605⟩,⟨Z1391,(R Z5439 u96 96),Z1391,Z1391⟩,⟨(R u121 Z2119 121),Z6774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z7133,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7278,Z35⟩,⟨(R Z911 u84 84),Z4944,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u65 Z1698 65),(R Z5614 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6863,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z294,Z3739,(R Z7461 u80 80),Z294⟩,⟨(R (R Z1100 u30 30) u54 54),Z5199,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨Z2623,(R Z6941 u80 80),Z2623,Z2623⟩⟩,⟨⟨Z476,(R Z4202 u96 96),Z7579,Z476⟩,⟨(R u121 Z1279 121),(R Z5350 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1986 7),Z6725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,Z7061,Z2858,Z2858⟩⟩,⟨⟨Z650,(R Z4448 u96 96),(R Z7732 u116 116),Z650⟩,⟨(R u12 Z1410 12),(R Z5480 u127 127),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2171,Z6793,Z2171,Z2171⟩,⟨Z3231,Z7154,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3611,Z7307,(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R Z4978 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1744,(R Z5639 u96 96),Z1744,Z1744⟩,⟨(R Z2423 u48 48),Z6884,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u71 Z327 71),Z3789,Z7491,(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),(R Z5238 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1859,(R Z5787 u127 127),Z1859,Z1859⟩,⟨(R Z2664 u116 116),Z6965,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z535,(R Z4263 u96 96),Z7598,Z535⟩,⟨Z1328,Z5382,Z1328,Z1328⟩,⟨(R u71 Z2022 71),Z6742,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7082,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z705,Z4496,Z7754,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5510 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2210,Z6809,Z2210,Z2210⟩,⟨Z3375,Z7184,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3658,(R Z7360 u116 116),(R u12 Z156 12)⟩,⟨(R u20 Z985 20),Z4999,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1765,Z5663,Z1765,Z1765⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6900,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3858,Z7514,(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,⟨(R u20 Z2684 20),Z6996,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u12 Z556 12),(R Z4318 u96 96),Z7634,(R u12 Z556 12)⟩,⟨Z1372,(R Z5418 u96 96),Z1372,Z1372⟩,⟨Z2069,Z6758,Z2069,Z2069⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7103,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4619 u127 127),Z7797,(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5550 u127 127),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2233,Z6826,Z2233,Z2233⟩,⟨Z3433,Z7211,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3509,Z7261,(R u65 Z23 65)⟩,⟨Z859,(R Z4732 u127 127),(R Z7849 u116 116),Z859⟩,⟨(R u64 Z1616 64),(R Z5595 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2271,Z6850,Z2271,Z2271⟩⟩,⟨⟨Z261,Z3710,(R Z7440 u80 80),Z261⟩,⟨Z1067,Z5034,Z1067,Z1067⟩,⟨Z1822,(R Z5706 u127 127),Z1822,Z1822⟩,⟨(R Z2584 u58 58),Z6927,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z4086,(R Z7544 u116 116),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5330,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1951,Z6713,Z1951,Z1951⟩,⟨Z2832,Z7046,Z2832,Z2832⟩⟩,⟨⟨Z623,(R Z4419 u127 127),Z7697,Z623⟩,⟨Z1395,Z5443,Z1395,Z1395⟩,⟨(R u121 Z2126 121),(R Z6779 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3089 64),Z7139,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3569,(R Z7290 u116 116),(R u1 Z40 1)⟩,⟨Z915,Z4949,Z915,Z915⟩,⟨(R u65 Z1704 65),(R Z5619 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2332,(R Z6867 u116 116),Z2332,Z2332⟩⟩,⟨⟨Z298,Z3754,(R Z7468 u80 80),Z298⟩,⟨(R u94 Z1104 94),(R Z5207 u127 127),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1838,(R Z5752 u127 127),Z1838,Z1838⟩,⟨Z2637,Z6948,Z2637,Z2637⟩⟩,⟨⟨(R Z488 u76 76),Z4218,Z7584,(R Z488 u76 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5357,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1993 7),(R Z6729 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,(R Z7068 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z654,(R Z4454 u96 96),Z7737,Z654⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5494,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R Z2186 u122 122),Z6797,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7159,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z7320,Z87⟩,⟨(R u20 Z973 20),(R Z4982 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1753,(R Z5644 u96 96),Z1753,Z1753⟩,⟨(R u112 Z2428 112),Z6888,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u71 Z331 71),Z3805,Z7497,(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5243 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1867 u116 116),(R Z5795 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2669,Z6976,Z2669,Z2669⟩⟩,⟨⟨(R Z543 u76 76),Z4275,Z7602,(R Z543 u76 76)⟩,⟨Z1346,Z5394,Z1346,Z1346⟩,⟨(R Z2052 u48 48),(R Z6746 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2940 57),Z7086,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4508,(R Z7764 u116 116),(R u7 Z714 7)⟩,⟨(R u94 Z1479 94),(R Z5515 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2217,Z6814,Z2217,Z2217⟩,⟨Z3382,(R Z7189 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3666,Z7384,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z989 20),Z5010,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1790,Z5675,Z1790,Z1790⟩,⟨(R u57 Z2512 57),Z6905,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3864,Z7518,(R u71 Z364 71)⟩,⟨Z1184,(R Z5291 u127 127),Z1184,Z1184⟩,⟨Z1905,(R Z5837 u127 127),Z1905,Z1905⟩,⟨Z2735,Z7009,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z560 12),Z4356,Z7639,(R u12 Z560 12)⟩,⟨Z1376,Z5422,Z1376,Z1376⟩,⟨(R u112 Z2073 112),(R Z6762 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3021 57),Z7111,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z782 u48 48),Z4676,Z7808,(R Z782 u48 48)⟩,⟨Z1557,(R Z5565 u127 127),Z1557,Z1557⟩,⟨Z2239,Z6830,Z2239,Z2239⟩,⟨Z3445,Z7218,Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36271 ok36271)
